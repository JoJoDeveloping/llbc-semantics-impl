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
import LeanDev.Elab.CompileLLBC

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic Qq
open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic
open LeanDev.ITree LeanDev.ITree.Iris

namespace LeanDev.UnsafeAutomation

/-! ## 1. Pure List, Tuple, and `ModelVal` / `DataVal` Unpacking Automation -/

section PureUnpacking

theorem list_eq_nil_of_len_eq_zero {α : Type _} {xs : List α} (h : xs.length = 0) : xs = [] :=
  List.eq_nil_of_length_eq_zero h

theorem list_exists_cons_of_len_succ {α : Type _} {xs : List α} {n : Nat}
    (h : xs.length = n + 1) : ∃ hd tl, xs = hd :: tl ∧ tl.length = n := by
  cases xs with
  | nil => simp at h
  | cons hd tl => exact ⟨hd, tl, rfl, Nat.succ.inj h⟩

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
    LLBCSharp.IrisWP.ShrTokMatch xs [] ↔ xs = [] :=
  LLBCSharp.IrisWP.ShrTokMatch.nil_iff

theorem shrTokMatch_singleton_inv
    {xs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)}
    {p : LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.Ty × LLBCSharp.DataVal}
    (h : LLBCSharp.IrisWP.ShrTokMatch xs [p])
    (hnb : p.2.2.1.hasBorrows = Bool.false := by rfl) :
    ∃ x, xs = [x] ∧
      x.1 = p.1 ∧ x.2.1 = p.2.1 ∧
      LLBCSharp.IrisWP.ShrPlainValTy p.2.2.1 x.2.2.2 p.2.2.2 ∧
      x.2.2.2.sizeof = p.2.2.1.sizeof := by
  rcases p with ⟨r_l, ℓ_leaf, τ', hv'⟩
  rcases xs with _ | ⟨⟨r_x, ℓ_pl, q, u_pl⟩, rest⟩
  · rw [LLBCSharp.IrisWP.ShrTokMatch_nil_cons] at h; cases h
  · have hnr := LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hnb
    simp only [LLBCSharp.IrisWP.ShrTokMatch_cons_cons, hnb, hnr,
      Bool.false_eq_true, ↓reduceIte, LLBCSharp.IrisWP.ShrTokMatch.nil_iff] at h
    rcases h with ⟨rfl, rfl, h3, h4, rfl⟩
    exact ⟨_, rfl, rfl, rfl, h3, h4⟩

private def evalNatLit? (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  let e ← whnf e
  return e.rawNatLit? <|> e.nat?

private def unpackOneLenHyp (seen : Std.HashSet FVarId) : TacticM (Option FVarId) := do
  let g ← getMainGoal
  let lctx ← g.withContext getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    if seen.contains decl.fvarId then continue
    let ty ← g.withContext do instantiateMVars decl.type
    let ty := ty.consumeMData
    let some (_, lhs, rhs) := ty.eq? | continue
    -- Check if lhs is `List.length xs` (or rhs is `List.length xs` and lhs is nat literal)
    let lhs' := lhs.consumeMData
    let rhs' := rhs.consumeMData
    let (xs, nOpt) ← g.withContext do
      if lhs'.isAppOfArity ``List.length 2 then
        let xs := lhs'.appArg!
        let nOpt ← evalNatLit? rhs'
        pure (xs, nOpt)
      else if rhs'.isAppOfArity ``List.length 2 then
        let xs := rhs'.appArg!
        let nOpt ← evalNatLit? lhs'
        pure (xs, nOpt)
      else
        pure (lhs', none)
    let some n := nOpt | continue
    if n > 12 then continue
    let hIdent := mkIdent decl.userName
    let isFlipped := rhs'.isAppOfArity ``List.length 2 && !(lhs'.isAppOfArity ``List.length 2)
    let xsIsFVar := xs.consumeMData.isFVar
    if n == 0 then
      let hNilId := mkIdent (← mkFreshUserName `h_nil_len)
      if isFlipped then
        evalTactic (← `(tactic| have $hNilId := LeanDev.UnsafeAutomation.list_eq_nil_of_len_eq_zero ($hIdent).symm))
      else
        evalTactic (← `(tactic| have $hNilId := LeanDev.UnsafeAutomation.list_eq_nil_of_len_eq_zero $hIdent))
      evalTactic (← `(tactic| try clear $hIdent))
      if xsIsFVar then
        evalTactic (← `(tactic| try subst $hNilId))
      return some decl.fvarId
    else
      let pred0 := Syntax.mkNatLit (n - 1)
      let hExId := mkIdent (← mkFreshUserName `h_ex_len)
      let tlId := mkIdent (← mkFreshUserName `tl_len)
      let hEqId := mkIdent (← mkFreshUserName `h_eq_len)
      let hLenId := mkIdent (← mkFreshUserName `h_rem_len)
      if isFlipped then
        evalTactic (← `(tactic|
          have $hExId := LeanDev.UnsafeAutomation.list_exists_cons_of_len_succ (n := $pred0) ($hIdent).symm))
      else
        evalTactic (← `(tactic|
          have $hExId := LeanDev.UnsafeAutomation.list_exists_cons_of_len_succ (n := $pred0) $hIdent))
      evalTactic (← `(tactic| try clear $hIdent))
      let hExElim ← liftMacroM `(Lean.Parser.Tactic.elimTarget| $hExId:ident)
      evalTactic (← `(tactic| rcases $hExElim with ⟨_, $tlId, $hEqId, $hLenId⟩))
      if xsIsFVar then
        evalTactic (← `(tactic| try subst $hEqId))
      let mut curLenId := hLenId
      for k in [1:n] do
        let rem := n - k - 1
        let predK := Syntax.mkNatLit rem
        let hExK := mkIdent (← mkFreshUserName `h_ex_len)
        let tlK := mkIdent (← mkFreshUserName `tl_len)
        let hEqK := mkIdent (← mkFreshUserName `h_eq_len)
        let hLenK := mkIdent (← mkFreshUserName `h_rem_len)
        evalTactic (← `(tactic|
          have $hExK := LeanDev.UnsafeAutomation.list_exists_cons_of_len_succ (n := $predK) $curLenId))
        evalTactic (← `(tactic| try clear $curLenId))
        let hExKElim ← liftMacroM `(Lean.Parser.Tactic.elimTarget| $hExK:ident)
        evalTactic (← `(tactic| rcases $hExKElim with ⟨_, $tlK, $hEqK, $hLenK⟩))
        evalTactic (← `(tactic| try subst $hEqK))
        curLenId := hLenK
      let hNilEnd := mkIdent (← mkFreshUserName `h_nil_len)
      evalTactic (← `(tactic| have $hNilEnd := LeanDev.UnsafeAutomation.list_eq_nil_of_len_eq_zero $curLenId))
      evalTactic (← `(tactic| try clear $curLenId))
      evalTactic (← `(tactic| try subst $hNilEnd))
      return some decl.fvarId
  return none

/-- Automatically destruct all hypotheses of shape `xs.length = k` (for any concrete `k ≤ 12`)
    into `xs = []`, `xs = [x₀]`, ..., substituting `xs` when it is a free variable and keeping
    `xs = [...]` when `xs` is a projection/term. -/
elab "unpack_len_lists" : tactic => do
  let mut seen : Std.HashSet FVarId := {}
  for _ in [:64] do
    match ← unpackOneLenHyp seen with
    | some fv => seen := seen.insert fv
    | none => break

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

/-- Invert all `ModelValHasTy` / `DataValHasTy` tuple/scalar hypotheses in context,
    or decode a `ModelVal` variable `x` representing a nested tuple (optionally unfolding `defs`).
    Uses `colGt` so newline tactics following `decode_model_val` are never swallowed. -/
syntax "decode_model_val" (ppSpace colGt ident (" using " "[" ident,* "]")?)? : tactic

elab_rules : tactic
  | `(tactic| decode_model_val) => do
    for _ in [:24] do
      let changed ← invertOneTypedValHyp
      if !changed then break
  | `(tactic| decode_model_val $x:ident) => do
    let g ← getMainGoal
    let fv ← g.withContext do
      let some d := (← getLCtx).findFromUserName? x.getId
        | throwError "decode_model_val: unknown variable {x}"
      pure d.fvarId
    decodeModelValFVar 16 fv #[]
  | `(tactic| decode_model_val $x:ident using [$defs,*]) => do
    let g ← getMainGoal
    let fv ← g.withContext do
      let some d := (← getLCtx).findFromUserName? x.getId
        | throwError "decode_model_val: unknown variable {x}"
      pure d.fvarId
    decodeModelValFVar 16 fv defs.getElems

/-! ### `ExternFun.WellFormed` & `BorrowChecks` 1-Line Tactics -/

/-- Discharge `ExternFun.WellFormed` goals (`MatchesLLBCSig` and `regions.Nodup`). -/
macro "prove_extern_wf" : tactic =>
  `(tactic|
    refine ⟨⟨by first | rfl | decide | (simp; done),
             by first | rfl | decide | (simp; done),
             by first | rfl | decide | (simp; done),
             by decide⟩, by decide⟩)

theorem borrowChecksITree_congr_fnEnv_called_of_all {E : LeanDev.ITree.Effect}
    {prog : LLBCSharp.Prog} {fnEnv₁ fnEnv₂ : LLBCSharp.FnEnv E}
    {fd : LLBCSharp.FunDecl} {t : LLBCSharp.FnLean E fd}
    (hbc : LLBCSharp.BorrowChecksITree prog fnEnv₁ fd t)
    (hall : ∀ fn ∈ fd.body.calledFuns, fnEnv₁ fn = fnEnv₂ fn) :
    LLBCSharp.BorrowChecksITree prog fnEnv₂ fd t :=
  LLBCSharp.BorrowChecksITree.congr_fnEnv_called (fun fn hmem => (hall fn hmem).symm) hbc

theorem borrowChecksSem_of_borrowChecksITree_congr {E : LeanDev.ITree.Effect}
    {prog : LLBCSharp.Prog} {fnEnv₁ fnEnv₂ : LLBCSharp.FnEnv E}
    {fd : LLBCSharp.FunDecl} {t : LLBCSharp.FnLean E fd}
    (hbc : LLBCSharp.BorrowChecksITree prog fnEnv₁ fd t)
    (hall : ∀ fn ∈ fd.body.calledFuns, fnEnv₁ fn = fnEnv₂ fn) :
    LLBCSharp.BorrowChecksSem prog fnEnv₂ fd (LLBCSharp.wrapFnToSem fd t) :=
  LLBCSharp.BorrowChecksITree.to_borrowChecksSem
    (borrowChecksITree_congr_fnEnv_called_of_all hbc hall)

private partial def collectListStrLits? (e : Expr) : MetaM (Option (List String)) := do
  let e ← whnf e
  let e := e.consumeMData
  if e.isAppOfArity ``List.nil 1 then
    return some []
  else if e.isAppOfArity ``List.cons 3 then
    let hd ← whnf (e.getArg! 1)
    match hd.consumeMData with
    | .lit (.strVal s) =>
      let some tl ← collectListStrLits? (e.getArg! 2) | return none
      return some (s :: tl)
    | _ => return none
  else
    return none

private partial def dischargeCalledFunsMem (hMemIdent : Ident) : TacticM Unit := do
  let gs ← getGoals
  if gs.isEmpty then return
  let g := gs[0]!
  let (fnExpr, listExpr, hMemFVarId) ← g.withContext do
    let some decl := (← getLCtx).findFromUserName? hMemIdent.getId
      | throwError "prove_borrow_checks: internal missing hypothesis"
    let ty ← instantiateMVars decl.type
    let ty := ty.consumeMData
    unless ty.isAppOfArity ``Membership.mem 5 do
      throwError "prove_borrow_checks: expected Membership.mem, got {ty}"
    pure (ty.getArg! 4, ty.getArg! 3, decl.fvarId)
  let some strs ← g.withContext (collectListStrLits? listExpr)
    | throwError "prove_borrow_checks: could not reduce calledFuns list {listExpr}"
  let strTy := mkConst ``String
  let listStrTy := mkApp (mkConst ``List [Level.zero]) strTy
  let nilExpr := mkApp (mkConst ``List.nil [Level.zero]) strTy
  let litListExpr := strs.foldr
    (fun s tl => mkApp3 (mkConst ``List.cons [Level.zero]) strTy (mkStrLit s) tl) nilExpr
  let eqTy ← g.withContext (mkEq listExpr litListExpr)
  let heqPf ← g.withContext do
    let mvar ← mkFreshExprMVar eqTy
    let restGoals ← getGoals
    setGoals [mvar.mvarId!]
    evalTactic (← `(tactic| first | rfl | decide))
    let rem ← getGoals
    if !rem.isEmpty then
      throwError "prove_borrow_checks: could not prove calledFuns equality {eqTy}"
    setGoals restGoals
    instantiateMVars mvar
  let g' ← g.withContext do
    let pred ← withLocalDeclD `xs listStrTy fun xs => do
      mkLambdaFVars #[xs] (← mkAppM ``Membership.mem #[xs, fnExpr])
    let hCongr ← mkAppM ``congrArg #[pred, heqPf]
    let newTy ← mkAppM ``Membership.mem #[litListExpr, fnExpr]
    let res ← g.replaceLocalDecl hMemFVarId newTy hCongr
    pure res.mvarId
  replaceMainGoal [g']
  for _ in strs do
    let heqId := mkIdent (← mkFreshUserName `h_eq_bc)
    evalTactic (← `(tactic| rcases List.mem_cons.mp $hMemIdent with $heqId | $hMemIdent))
    let gs' ← getGoals
    match gs' with
    | [] => break
    | g0 :: rest =>
      setGoals [g0]
      try
        evalTactic (← `(tactic|
          (subst $heqId;
           first
           | rfl
           | (dsimp only [LeanDev.LinkedProg.fnEnv, LeanDev.LLBCSharp.buildFnEnv]; rfl)
           | (simp; done))))
      catch _ =>
        throwError "prove_borrow_checks: failed to prove fnEnv equality:\n{← g0.withContext (ppGoal g0)}"
      let g0rem ← getGoals
      setGoals (g0rem ++ rest)
      if !g0rem.isEmpty then break
  let gsEnd ← getGoals
  if !gsEnd.isEmpty then
    let hMemElim ← liftMacroM `(Lean.Parser.Tactic.elimTarget| $hMemIdent:ident)
    evalTactic (← `(tactic| try cases $hMemElim))

/-- Discharge `BorrowChecksSem` or `BorrowChecksITree` by lifting a `#compile_llbc`
    `<fn>_borrow_checks` theorem across compatible `fnEnv`s for all `calledFuns`. -/
elab "prove_borrow_checks " hbc:term : tactic => do
  evalTactic (← `(tactic|
    first
    | refine LeanDev.UnsafeAutomation.borrowChecksSem_of_borrowChecksITree_congr $hbc ?_
    | refine LeanDev.UnsafeAutomation.borrowChecksITree_congr_fnEnv_called_of_all $hbc ?_))
  let fnName ← mkFreshUserName `fn_bc
  let hMemName ← mkFreshUserName `hmem_bc
  let fnIdent := mkIdent fnName
  let hMemIdent := mkIdent hMemName
  evalTactic (← `(tactic| intro $fnIdent $hMemIdent))
  dischargeCalledFunsMem hMemIdent

end PureUnpacking

/-! ## 2. `PL.Iris` / `LWP` Automated Symbolic Execution Tactics (`pl_bind`, `pl_step`, `pl_steps`) -/

section PLSymbolicExec

@[simp]
theorem addr_shift_zero (a : PL.Addr) : a.shift 0 = a := by
  cases a; simp [PL.Addr.shift]

@[simp]
theorem addr_shift_shift (a : PL.Addr) (n m : Nat) :
    (a.shift n).shift m = a.shift (n + m) := by
  cases a; simp [PL.Addr.shift, Nat.add_assoc]

@[simp]
theorem addr_mk_shift (b : PL.BlockId) (n m : Nat) :
    (PL.Addr.mk b n).shift m = ⟨b, n + m⟩ := by
  simp [PL.Addr.shift]

theorem pointsToSlice_split_at {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (a_base : PL.Addr) (dq : DFrac) (vs : PL.PLVal) (k : Nat) (hk : k < vs.length) :
    (a_base ↦slice{dq} vs) ⊣⊢@{IProp GF}
      ((a_base.shift k ↦cell{dq} vs[k]) ∗
        ((a_base ↦slice{dq} vs.take k) ∗ ((a_base.shift (k + 1)) ↦slice{dq} vs.drop (k + 1)))) := by
  have hsplit : vs = vs.take k ++ (vs[k] :: vs.drop (k + 1)) := by
    induction k generalizing vs with
    | zero =>
      cases vs with
      | nil => simp at hk
      | cons c cs => rfl
    | succ k ih =>
      cases vs with
      | nil => simp at hk
      | cons c cs =>
        simp only [List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ, List.cons_append]
        congr 1
        exact ih cs (Nat.succ_lt_succ_iff.mp hk)
  have hlen_take : (vs.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  have hshift1 : (a_base.shift k).shift 1 = a_base.shift (k + 1) := by
    cases a_base; simp [PL.Addr.shift, Nat.add_assoc]
  have h_rw : (a_base ↦slice{dq} vs : IProp GF) =
      (a_base ↦slice{dq} (vs.take k ++ (vs[k] :: vs.drop (k + 1)))) :=
    congrArg (PL.Iris.pointsToSlice a_base dq) hsplit
  rw [h_rw]
  rw [(PL.Iris.pointsToSlice_append a_base dq (vs.take k) (vs[k] :: vs.drop (k + 1))).to_eq]
  rw [hlen_take, PL.Iris.pointsToSlice_cons, hshift1]
  refine ⟨?_, ?_⟩
  · iintro ⟨Htake, ⟨Hcell, Hdrop⟩⟩; iframe Hcell Htake Hdrop
  · iintro ⟨Hcell, ⟨Htake, Hdrop⟩⟩; iframe Htake Hcell Hdrop

private theorem pointsToSlice_reassemble_set {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (a_base : PL.Addr) (vs : PL.PLVal) (k : Nat) (c' : PL.Cell) (hk : k < vs.length) :
    ((a_base.shift k ↦cell c') ∗
      ((a_base ↦slice vs.take k) ∗ ((a_base.shift (k + 1)) ↦slice vs.drop (k + 1)))) ⊢@{IProp GF}
      (a_base ↦slice (vs.set k c')) := by
  have hk' : k < (vs.set k c').length := by simp [hk]
  have h_elem : (vs.set k c')[k] = c' := List.getElem_set_self hk'
  have h_take : (vs.set k c').take k = vs.take k := by
    clear hk' h_elem
    induction k generalizing vs with
    | zero => cases vs <;> simp at hk ⊢
    | succ k ih =>
      cases vs with
      | nil => simp at hk
      | cons hd tl =>
        simp only [List.set_cons_succ, List.take_succ_cons]
        congr 1
        exact ih tl (Nat.succ_lt_succ_iff.mp hk)
  have h_drop : (vs.set k c').drop (k + 1) = vs.drop (k + 1) := by
    clear hk' h_elem h_take
    induction k generalizing vs with
    | zero => cases vs <;> simp at hk ⊢
    | succ k ih =>
      cases vs with
      | nil => simp at hk
      | cons hd tl =>
        simp only [List.set_cons_succ, List.drop_succ_cons]
        exact ih tl (Nat.succ_lt_succ_iff.mp hk)
  have h_eq := (pointsToSlice_split_at (hlc := hlc) (GF := GF) a_base (.own 1) (vs.set k c') k hk').2
  rw [h_elem, h_take, h_drop] at h_eq
  exact h_eq

theorem twp_load_slice_elem {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    (a_base : PL.Addr) (dq : DFrac) (vs : PL.PLVal) (k : Nat) (hk : k < vs.length) :
    (a_base ↦slice{dq} vs) -∗
    ((a_base ↦slice{dq} vs) -∗ Φ (.val [vs[k]])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr (a_base.shift k)])) 1) @ s; E [{ Φ }] := by
  iintro Hsl HΦ
  icases (pointsToSlice_split_at a_base dq vs k hk).1 $$ Hsl with ⟨Hcell, Hrest⟩
  iapply PL.Iris.twp_load_cell $$ Hcell
  iintro Hcell
  iapply HΦ
  iapply (pointsToSlice_split_at a_base dq vs k hk).2 $$ [$Hcell $Hrest]

theorem wp_load_slice_elem {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    (a_base : PL.Addr) (dq : DFrac) (vs : PL.PLVal) (k : Nat) (hk : k < vs.length) :
    (a_base ↦slice{dq} vs) -∗
    ▷ ((a_base ↦slice{dq} vs) -∗ Φ (.val [vs[k]])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr (a_base.shift k)])) 1) @ s; E {{ Φ }} := by
  iintro Hsl HΦ
  iapply (_root_.Iris.twp.wp_step iprop((a_base ↦slice{dq} vs) -∗ Φ (.val [vs[k]])) rfl) $$ HΦ
  iapply (twp_load_slice_elem a_base dq vs k hk) $$ Hsl
  iintro Hsl HΦ !>
  iapply HΦ $$ Hsl

theorem twp_store_slice_elem {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    (a_base : PL.Addr) (vs : PL.PLVal) (k : Nat) (c' : PL.Cell) (hk : k < vs.length) :
    (a_base ↦slice vs) -∗
    ((a_base ↦slice (vs.set k c')) -∗ Φ .unit) -∗
    WP (PL.Iris.Expr.store (.val (.val [.ptr (a_base.shift k)])) (.val (.val [c']))) @ s; E [{ Φ }] := by
  iintro Hsl HΦ
  icases (pointsToSlice_split_at a_base (.own 1) vs k hk).1 $$ Hsl with ⟨Hcell, Hrest⟩
  iapply PL.Iris.twp_store_cell $$ Hcell
  iintro Hcell'
  iapply HΦ
  iapply (pointsToSlice_reassemble_set a_base vs k c' hk) $$ [$Hcell' $Hrest]

theorem wp_store_slice_elem {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    (a_base : PL.Addr) (vs : PL.PLVal) (k : Nat) (c' : PL.Cell) (hk : k < vs.length) :
    (a_base ↦slice vs) -∗
    ▷ ((a_base ↦slice (vs.set k c')) -∗ Φ .unit) -∗
    WP (PL.Iris.Expr.store (.val (.val [.ptr (a_base.shift k)])) (.val (.val [c']))) @ s; E {{ Φ }} := by
  iintro Hsl HΦ
  iapply (_root_.Iris.twp.wp_step iprop((a_base ↦slice (vs.set k c')) -∗ Φ .unit) rfl) $$ HΦ
  iapply (twp_store_slice_elem a_base vs k c' hk) $$ Hsl
  iintro Hsl' HΦ !>
  iapply HΦ $$ Hsl'

theorem twp_load_slice_elem_at {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    (a_base addr : PL.Addr) (dq : DFrac) (vs : PL.PLVal) (k : Nat)
    (hk : k < vs.length) (haddr : addr = a_base.shift k) :
    (a_base ↦slice{dq} vs) -∗
    ((a_base ↦slice{dq} vs) -∗ Φ (.val [vs[k]])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr addr])) 1) @ s; E [{ Φ }] := by
  subst haddr
  exact twp_load_slice_elem a_base dq vs k hk

theorem wp_load_slice_elem_at {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    (a_base addr : PL.Addr) (dq : DFrac) (vs : PL.PLVal) (k : Nat)
    (hk : k < vs.length) (haddr : addr = a_base.shift k) :
    (a_base ↦slice{dq} vs) -∗
    ▷ ((a_base ↦slice{dq} vs) -∗ Φ (.val [vs[k]])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr addr])) 1) @ s; E {{ Φ }} := by
  subst haddr
  exact wp_load_slice_elem a_base dq vs k hk

theorem twp_store_slice_elem_at {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    (a_base addr : PL.Addr) (vs : PL.PLVal) (k : Nat) (c' : PL.Cell)
    (hk : k < vs.length) (haddr : addr = a_base.shift k) :
    (a_base ↦slice vs) -∗
    ((a_base ↦slice (vs.set k c')) -∗ Φ .unit) -∗
    WP (PL.Iris.Expr.store (.val (.val [.ptr addr])) (.val (.val [c']))) @ s; E [{ Φ }] := by
  subst haddr
  exact twp_store_slice_elem a_base vs k c' hk

theorem wp_store_slice_elem_at {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    (a_base addr : PL.Addr) (vs : PL.PLVal) (k : Nat) (c' : PL.Cell)
    (hk : k < vs.length) (haddr : addr = a_base.shift k) :
    (a_base ↦slice vs) -∗
    ▷ ((a_base ↦slice (vs.set k c')) -∗ Φ .unit) -∗
    WP (PL.Iris.Expr.store (.val (.val [.ptr addr])) (.val (.val [c']))) @ s; E {{ Φ }} := by
  subst haddr
  exact wp_store_slice_elem a_base vs k c' hk

theorem twp_pl_loop {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {env : PL.Iris.VarEnv} {body : PL.Stmt} {Φ : PL.Iris.RtVal → IProp GF} :
    WP (PL.Iris.toRuntimeStmt env body) @ st ; E [{ w,
      match w with
      | .val v => WP (PL.Iris.Expr.loop (.val (.val v)) (PL.Iris.toRuntimeStmt env body)) @ st ; E [{ Φ }]
      | .eff (.brk 0) => Φ .unit
      | .eff (.brk (i + 1)) => Φ (.eff (.brk i))
      | .eff (.cont 0) => WP (PL.Iris.toRuntimeStmt env (.loop body)) @ st ; E [{ Φ }]
      | .eff (.cont (i + 1)) => Φ (.eff (.cont i))
      | .eff .panic => Φ (.eff .panic)
      | .eff .abort => Φ (.eff .abort)
      | .eff .ret => Φ (.eff .ret) }] ⊢
      WP (PL.Iris.toRuntimeStmt env (.loop body)) @ st ; E [{ Φ }] := by
  dsimp only [PL.Iris.toRuntimeStmt]
  rw [← show (PL.Iris.EctxItem.loop (PL.Iris.toRuntimeStmt env body)).fillItem
      (PL.Iris.toRuntimeStmt env body) =
      .loop (PL.Iris.toRuntimeStmt env body) (PL.Iris.toRuntimeStmt env body) from rfl]
  iintro Hbody
  iapply (PL.Iris.twp_bind_fillItem (.loop (PL.Iris.toRuntimeStmt env body)))
  iapply _root_.Iris.twp.wand $$ Hbody
  iintro %w Hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  cases w with
  | val v => iexact Hw
  | eff eff =>
    cases eff with
    | brk i =>
      cases i with
      | zero => iapply PL.Iris.twp_loop_brk_zero $$ Hw
      | succ i => iapply PL.Iris.twp_loop_brk_succ $$ Hw
    | cont i =>
      cases i with
      | zero => iapply PL.Iris.twp_loop_cont_zero $$ Hw
      | succ i => iapply PL.Iris.twp_loop_cont_succ $$ Hw
    | panic => iapply PL.Iris.twp_loop_panic $$ Hw
    | abort => iapply PL.Iris.twp_loop_abort $$ Hw
    | ret => iapply PL.Iris.twp_loop_ret $$ Hw

theorem wp_pl_loop {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {env : PL.Iris.VarEnv} {body : PL.Stmt} {Φ : PL.Iris.RtVal → IProp GF} :
    WP (PL.Iris.toRuntimeStmt env body) @ st ; E {{ w,
      match w with
      | .val v => WP (PL.Iris.Expr.loop (.val (.val v)) (PL.Iris.toRuntimeStmt env body)) @ st ; E {{ Φ }}
      | .eff (.brk 0) => ▷ Φ .unit
      | .eff (.brk (i + 1)) => ▷ Φ (.eff (.brk i))
      | .eff (.cont 0) => ▷ WP (PL.Iris.toRuntimeStmt env (.loop body)) @ st ; E {{ Φ }}
      | .eff (.cont (i + 1)) => ▷ Φ (.eff (.cont i))
      | .eff .panic => ▷ Φ (.eff .panic)
      | .eff .abort => ▷ Φ (.eff .abort)
      | .eff .ret => ▷ Φ (.eff .ret) }} ⊢
      WP (PL.Iris.toRuntimeStmt env (.loop body)) @ st ; E {{ Φ }} := by
  dsimp only [PL.Iris.toRuntimeStmt]
  rw [← show (PL.Iris.EctxItem.loop (PL.Iris.toRuntimeStmt env body)).fillItem
      (PL.Iris.toRuntimeStmt env body) =
      .loop (PL.Iris.toRuntimeStmt env body) (PL.Iris.toRuntimeStmt env body) from rfl]
  iintro Hbody
  iapply (PL.Iris.wp_bind_fillItem (.loop (PL.Iris.toRuntimeStmt env body)))
  iapply _root_.Iris.wp_wand $$ Hbody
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
      | zero => iapply PL.Iris.wp_loop_cont_zero $$ Hw
      | succ i => iapply PL.Iris.wp_loop_cont_succ $$ Hw
    | panic => iapply PL.Iris.wp_loop_panic $$ Hw
    | abort => iapply PL.Iris.wp_loop_abort $$ Hw
    | ret => iapply PL.Iris.wp_loop_ret $$ Hw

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
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.onUnwind 2 then
    let e_call := e.getArg! 0
    let e_unwind := e.getArg! 1
    if !(← isPLValExpr e_call) then
      return some (mkApp (mkConst ``LeanDev.PL.Iris.EctxItem.onUnwind) e_unwind, e_call)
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

private def matchSliceAddrOffset? (aBase addr : Expr) : MetaM (Option Nat) := do
  if ← withNewMCtxDepth (isDefEq aBase addr) then
    return some 0
  let addr' := (← instantiateMVars addr).consumeMData
  let aBase' := (← instantiateMVars aBase).consumeMData
  if addr'.isAppOfArity ``LeanDev.PL.Addr.shift 2 then
    if ← withNewMCtxDepth (isDefEq aBase' (addr'.getArg! 0)) then
      return ← evalNatLit? (addr'.getArg! 1)
  if addr'.isAppOfArity ``LeanDev.PL.Addr.mk 2 && aBase'.isAppOfArity ``LeanDev.PL.Addr.mk 2 then
    if ← withNewMCtxDepth (isDefEq (aBase'.getArg! 0) (addr'.getArg! 0)) then
      if let (some m, some n) := (← evalNatLit? (aBase'.getArg! 1), ← evalNatLit? (addr'.getArg! 1)) then
        if m ≤ n then
          return some (n - m)
  return none

private def findSliceElemHyp? {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {e}
    (hyps : Hyps bi e) (addr : Expr) (requireOwn1 : Bool := false) :
    MetaM (Option (Name × Expr × Expr × Expr × Nat)) := do
  -- Returns `(hslName, aBase, dq, vs, offset)` when `vs` is a concrete list with `offset < vs.length`
  let foundRef ← IO.mkRef (none : Option (Name × Expr × Expr × Expr × Nat))
  let _ ← hyps.findM? fun nm _ _ ty => do
    let ty := ty.consumeMData
    if ty.isAppOfArity ``LeanDev.PL.Iris.pointsToSlice 6 then
      let aBase := ty.getArg! 3
      let dq := ty.getArg! 4
      let vs := ty.getArg! 5
      if requireOwn1 then
        let dqOwn1 : Expr := q((_root_.Iris.DFrac.own 1))
        if !(← withNewMCtxDepth (isDefEq dq dqOwn1)) then
          return false
      if let some k ← matchSliceAddrOffset? aBase addr then
        if let some vsList ← collectExprList vs then
          if k < vsList.length then
            foundRef.set (some (nm, aBase, dq, vs, k))
            return true
    return false
  foundRef.get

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
    try simp only [LeanDev.PL.Iris.toRuntimeStmt, LeanDev.PL.Iris.toRuntimeRval,
      LeanDev.PL.Iris.toRuntimeOperand, LeanDev.PL.Iris.toRuntimePlace,
      LeanDev.PL.Iris.EctxItem.fillItem, LeanDev.PL.Iris.EctxItem.valExprs,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      LeanDev.PL.Iris.evalBinOp, LeanDev.PL.Iris.evalUnOp,
      LeanDev.UnsafeAutomation.addr_shift_zero,
      LeanDev.UnsafeAutomation.addr_shift_shift,
      LeanDev.UnsafeAutomation.addr_mk_shift,
      Nat.zero_add, Nat.add_zero]))

private def simpPostPLStep : TacticM Unit := do
  evalTactic (← `(tactic|
    try simp only [LeanDev.PL.Iris.EctxItem.fillItem, LeanDev.PL.Iris.EctxItem.valExprs,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      LeanDev.PL.Iris.evalBinOp, LeanDev.PL.Iris.evalUnOp,
      LeanDev.UnsafeAutomation.addr_shift_zero,
      LeanDev.UnsafeAutomation.addr_shift_shift,
      LeanDev.UnsafeAutomation.addr_mk_shift,
      Nat.zero_add, Nat.add_zero,
      List.getElem_cons_zero, List.getElem_cons_succ,
      List.set_cons_zero, List.set_cons_succ]))

private inductive BlockMemShape where
  | slice (hslName : Name) (vs : Expr)
  | cell (hc0Name : Name) (c0 : Expr)
  | cellSlice (hc0Name : Name) (c0 : Expr) (hsl1Name : Name) (vs1 : Expr)
  | cellPair (hc0Name : Name) (c0 : Expr) (hc1Name : Name) (c1 : Expr)

private def findBlockMemShape? {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {e}
    (hyps : Hyps bi e) (blockId : Expr) : MetaM (Option BlockMemShape) := do
  let addr0 := mkApp2 (mkConst ``LeanDev.PL.Addr.mk) blockId (mkNatLit 0)
  if let some (hslName, vs, _) ← findSliceHyp? hyps addr0 then
    return some (.slice hslName vs)
  if let some (hc0Name, ty0) ← findCellHyp? hyps addr0 then
    let c0 := ty0.consumeMData.getArg! 5
    let addr1 := mkApp2 (mkConst ``LeanDev.PL.Addr.mk) blockId (mkNatLit 1)
    if let some (hsl1Name, vs1, _) ← findSliceHyp? hyps addr1 then
      return some (.cellSlice hc0Name c0 hsl1Name vs1)
    if let some (hc1Name, ty1) ← findCellHyp? hyps addr1 then
      let c1 := ty1.consumeMData.getArg! 5
      return some (.cellPair hc0Name c0 hc1Name c1)
    return some (.cell hc0Name c0)
  return none

private def blockMemShapeVal (shape : BlockMemShape) : Expr :=
  let cellTy := mkConst ``LeanDev.PL.Cell
  let nilCell := mkApp (mkConst ``List.nil [Level.zero]) cellTy
  let consCell := fun c tl => mkApp3 (mkConst ``List.cons [Level.zero]) cellTy c tl
  match shape with
  | .slice _ vs => vs
  | .cell _ c0 => consCell c0 nilCell
  | .cellSlice _ c0 _ vs1 => consCell c0 vs1
  | .cellPair _ c0 _ c1 => consCell c0 (consCell c1 nilCell)

private def blockMemShapeNames (shape : BlockMemShape) : Array Name :=
  match shape with
  | .slice n _ | .cell n _ => #[n]
  | .cellSlice n0 _ n1 _ | .cellPair n0 _ n1 _ => #[n0, n1]

private def buildSliceFromShape (bi : Expr) (shape : BlockMemShape) : TacticM Unit := do
  let biStx ← (← getMainGoal).withContext (Term.exprToSyntax bi)
  match shape with
  | .slice hslName _ =>
    let id := mkIdent hslName
    evalTactic (← `(tactic| iexact $id))
  | .cell hc0Name _ =>
    let sp ← liftMacroM (mkSpecPat hc0Name)
    evalTactic (← `(tactic|
      iapply (LeanDev.PL.Iris.pointsToSlice_singleton ⟨$biStx, 0⟩ (.own 1) _).mpr $$ $sp))
  | .cellSlice hc0Name _ hsl1Name _ =>
    let hc0Id := mkIdent hc0Name
    let hsl1Id := mkIdent hsl1Name
    evalTactic (← `(tactic|
      (rw [LeanDev.PL.Iris.pointsToSlice_cons, LeanDev.UnsafeAutomation.addr_mk_shift];
       isplitl [$hc0Id];
       · iexact $hc0Id
       · iexact $hsl1Id)))
  | .cellPair hc0Name _ hc1Name _ =>
    let hc0Id := mkIdent hc0Name
    let hc1Sp ← liftMacroM (mkSpecPat hc1Name)
    evalTactic (← `(tactic|
      (rw [LeanDev.PL.Iris.pointsToSlice_cons, LeanDev.UnsafeAutomation.addr_mk_shift];
       isplitl [$hc0Id];
       · iexact $hc0Id
       · iapply (LeanDev.PL.Iris.pointsToSlice_singleton ⟨$biStx, 1⟩ (.own 1) _).mpr $$ $hc1Sp)))

/-- Discharge `ownBlocks bvs` from individual `b_i ↦sz ...` and `⟨b_i, 0⟩ ↦slice ...` / `↦cell ...`
    hypotheses in context. -/
private def buildOwnBlocksFromHyps (bvsEntries : List (Expr × Name × BlockMemShape)) : TacticM Unit := do
  match bvsEntries with
  | [] =>
    evalTactic (← `(tactic|
      (rw [LeanDev.PL.Iris.ownBlocks_nil]; ipureintro; trivial)))
  | (bi, hszName, shape) :: rest =>
    let hszSel ← liftMacroM (mkSelPat hszName)
    let shapeIds := (blockMemShapeNames shape).map mkIdent
    evalTactic (← `(tactic| rw [LeanDev.PL.Iris.ownBlocks_cons]))
    evalTactic (← `(tactic| iframe $hszSel))
    match shapeIds.toList with
    | [n0] =>
      evalTactic (← `(tactic| isplitl [$n0]))
    | [n0, n1] =>
      evalTactic (← `(tactic| isplitl [$n0 $n1]))
    | _ =>
      evalTactic (← `(tactic| isplitl [$shapeIds*]))
    buildSliceFromShape bi shape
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
      let hblocksSp ← liftMacroM (mkSpecPat hblocksName)
      let hretSzSp ← liftMacroM (mkSpecPat hretSzName)
      if let some retShape ← g.withContext (findBlockMemShape? hyps retBlock) then
        let bvsStx ← g.withContext (Term.exprToSyntax bvs)
        let vsRet := blockMemShapeVal retShape
        let vsRetStx ← g.withContext (Term.exprToSyntax vsRet)
        let lem ← match kind with
          | .wp => `(LeanDev.PL.Iris.wp_callWrap_ret $bvsStx (localBlocks := $lbsStx) (v_ret := $vsRetStx) (by rfl) (by first | rfl | (simp_all [List.length_replicate]; try omega)))
          | .twp => `(LeanDev.PL.Iris.twp_callWrap_ret $bvsStx (localBlocks := $lbsStx) (v_ret := $vsRetStx) (by rfl) (by first | rfl | (simp_all [List.length_replicate]; try omega)))
          | _ => return false
        match retShape with
        | .slice hslName _ =>
          let hretSlSp ← liftMacroM (mkSpecPat hslName)
          evalTactic (← `(tactic| iapply ($lem) $$ $hblocksSp $hretSzSp $hretSlSp))
        | _ =>
          let retFis ← liftMacroM ((blockMemShapeNames retShape).mapM mkFrameIdent)
          let retSub ← liftMacroM `(specPat| [$retFis*])
          evalTactic (← `(tactic| iapply ($lem) $$ $hblocksSp $hretSzSp $retSub))
          onFirstGoal (buildSliceFromShape retBlock retShape)
        return true
  -- Case 2: reconstruct `ownBlocks` from individual `bi ↦sz` and `⟨bi, 0⟩ ↦slice/cell`
  let some blocksList ← g.withContext (collectExprList localBlocks) | return false
  let mut entries : List (Expr × Name × BlockMemShape) := []
  let mut bvsPairs : List Expr := []
  let mut usedNames : Array Name := #[]
  for bi in blocksList do
    let some (hszName, _) ← g.withContext (findBlockSizeHyp? hyps bi) | return false
    let some shape ← g.withContext (findBlockMemShape? hyps bi) | return false
    let vs := blockMemShapeVal shape
    entries := entries ++ [(bi, hszName, shape)]
    bvsPairs := bvsPairs ++ [mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
      (mkConst ``LeanDev.PL.BlockId) (mkConst ``LeanDev.PL.PLVal) bi vs]
    usedNames := usedNames.push hszName ++ blockMemShapeNames shape
  let some (hretSzName, _) ← g.withContext (findBlockSizeHyp? hyps retBlock) | return false
  let some retShape ← g.withContext (findBlockMemShape? hyps retBlock) | return false
  let hretSzSp ← liftMacroM (mkSpecPat hretSzName)
  let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
    (mkConst ``LeanDev.PL.BlockId) (mkConst ``LeanDev.PL.PLVal)
  let bvsExpr := bvsPairs.foldr (fun hd tl => mkApp3 (mkConst ``List.cons [Level.zero]) pairTy hd tl)
    (mkApp (mkConst ``List.nil [Level.zero]) pairTy)
  let bvsStx ← g.withContext (Term.exprToSyntax bvsExpr)
  let frameFis ← liftMacroM (usedNames.mapM mkFrameIdent)
  let frameSub ← liftMacroM `(specPat| [$frameFis*])
  let vsRet := blockMemShapeVal retShape
  let vsRetStx ← g.withContext (Term.exprToSyntax vsRet)
  let lem ← match kind with
    | .wp => `(LeanDev.PL.Iris.wp_callWrap_ret $bvsStx (localBlocks := $lbsStx) (v_ret := $vsRetStx) (by rfl) (by first | rfl | (simp_all [List.length_replicate]; try omega)))
    | .twp => `(LeanDev.PL.Iris.twp_callWrap_ret $bvsStx (localBlocks := $lbsStx) (v_ret := $vsRetStx) (by rfl) (by first | rfl | (simp_all [List.length_replicate]; try omega)))
    | _ => return false
  match retShape with
  | .slice hslName _ =>
    let hretSlSp ← liftMacroM (mkSpecPat hslName)
    evalTactic (← `(tactic| iapply ($lem) $$ $frameSub $hretSzSp $hretSlSp))
    onFirstGoal (buildOwnBlocksFromHyps entries)
  | _ =>
    let retFis ← liftMacroM ((blockMemShapeNames retShape).mapM mkFrameIdent)
    let retSub ← liftMacroM `(specPat| [$retFis*])
    evalTactic (← `(tactic| iapply ($lem) $$ $frameSub $hretSzSp $retSub))
    onFirstGoal (buildOwnBlocksFromHyps entries)
    onFirstGoal (buildSliceFromShape retBlock retShape)
  return true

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

private partial def plExprContainsSimplifiable (e : Expr) : Bool :=
  let e := e.consumeMData
  let fn := e.getAppFn
  if fn.isConstOf ``LeanDev.PL.Iris.toRuntimeStmt ||
     fn.isConstOf ``LeanDev.PL.Iris.toRuntimeRval ||
     fn.isConstOf ``LeanDev.PL.Iris.toRuntimeOperand ||
     fn.isConstOf ``LeanDev.PL.Iris.toRuntimePlace ||
     fn.isConstOf ``LeanDev.PL.Iris.EctxItem.fillItem ||
     fn.isConstOf ``LeanDev.PL.Iris.EctxItem.valExprs ||
     fn.isConstOf ``LeanDev.PL.Iris.evalBinOp ||
     fn.isConstOf ``LeanDev.PL.Iris.evalUnOp then
    true
  else
    e.getAppArgs.any plExprContainsSimplifiable

private def decomposeEffectBubble? (e : Expr) : MetaM (Option Expr) := do
  let e := (← instantiateMVars e).consumeMData
  let isEffVal (sub : Expr) : Bool :=
    let s := sub.consumeMData
    if s.isAppOfArity ``LeanDev.PL.Iris.Expr.val 1 then
      let rv := s.appArg!.consumeMData
      rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.eff 1 ||
      rv.isConstOf ``LeanDev.PL.Iris.RtVal.ret ||
      rv.isConstOf ``LeanDev.PL.Iris.RtVal.panic ||
      rv.isConstOf ``LeanDev.PL.Iris.RtVal.unwind ||
      rv.isConstOf ``LeanDev.PL.Iris.RtVal.abort ||
      rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.brk 1 ||
      rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.cont 1
    else
      false
  if e.isAppOfArity ``LeanDev.PL.Iris.Expr.proj 2 then
    if isEffVal (e.getArg! 0) then
      return some (mkApp (mkConst ``LeanDev.PL.Iris.EctxItem.proj) (e.getArg! 1))
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.load 2 then
    if isEffVal (e.getArg! 0) then
      return some (mkApp (mkConst ``LeanDev.PL.Iris.EctxItem.load) (e.getArg! 1))
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.unop 2 then
    if isEffVal (e.getArg! 1) then
      return some (mkApp (mkConst ``LeanDev.PL.Iris.EctxItem.unop) (e.getArg! 0))
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.free 1 then
    if isEffVal (e.getArg! 0) then
      return some (mkConst ``LeanDev.PL.Iris.EctxItem.free)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.output 1 then
    if isEffVal (e.getArg! 0) then
      return some (mkConst ``LeanDev.PL.Iris.EctxItem.output)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.allocDyn 1 then
    if isEffVal (e.getArg! 0) then
      return some (mkConst ``LeanDev.PL.Iris.EctxItem.allocDyn)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.ite 3 then
    if isEffVal (e.getArg! 0) then
      return some (mkApp2 (mkConst ``LeanDev.PL.Iris.EctxItem.ite) (e.getArg! 1) (e.getArg! 2))
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.store 2 then
    let ePlace := e.getArg! 0
    let eVal := e.getArg! 1
    if isEffVal eVal then
      return some (mkApp (mkConst ``LeanDev.PL.Iris.EctxItem.storeR) ePlace)
    else if let some vVal ← extractPLNormalVal? eVal then
      if isEffVal ePlace then
        return some (mkApp (mkConst ``LeanDev.PL.Iris.EctxItem.storeL) vVal)
  return none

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
  -- Handle `▷ ...` cleanly (BIBase.later has arity 3: `{PROP} [BIBase PROP] P`)
  if concl.isAppOfArity ``_root_.Iris.BI.BIBase.later 3 then
    evalTactic (← `(tactic| first | iintro !> | iapply _root_.Iris.BI.later_intro))
    return
  let some (kind, plExpr) ← g.withContext (parsePLWpGoal? concl)
    | throwError "pl_step: goal is not WP / TWP / LWP / LTWP"
  let plExprFlat := plExpr.consumeMData
  -- If `plExpr` mentions `toRuntimeStmt` / `valExprs` / `evalBinOp` / `evalUnOp` / `fillItem`, normalize first
  if plExprFlat.getAppFn.isConstOf ``LeanDev.PL.Iris.toRuntimeStmt ||
     plExprFlat.getAppFn.isConstOf ``LeanDev.PL.Iris.toRuntimeRval ||
     plExprFlat.getAppFn.isConstOf ``LeanDev.PL.Iris.toRuntimeOperand ||
     plExprFlat.getAppFn.isConstOf ``LeanDev.PL.Iris.toRuntimePlace ||
     plExprFlat.getAppFn.isConstOf ``LeanDev.PL.Iris.EctxItem.fillItem ||
     plExprFlat.getAppFn.isConstOf ``LeanDev.PL.Iris.evalBinOp ||
     plExprFlat.getAppFn.isConstOf ``LeanDev.PL.Iris.evalUnOp ||
     (plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.callWrap 4 &&
       plExprContainsSimplifiable (plExprFlat.getArg! 3)) ||
     (plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.call 2 &&
       plExprContainsSimplifiable (plExprFlat.getArg! 1)) ||
     (plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.forkDetached 2 &&
       plExprContainsSimplifiable (plExprFlat.getArg! 1)) ||
     (plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.forkChan 3 &&
       plExprContainsSimplifiable (plExprFlat.getArg! 2)) ||
     (plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.ite 3 &&
       plExprContainsSimplifiable (plExprFlat.getArg! 0)) ||
     (plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.onUnwind 2 &&
       plExprContainsSimplifiable (plExprFlat.getArg! 0)) then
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
        simpPostPLStep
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
    simpPostPLStep
    return
  -- 2. Sequential composition
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.seq 2 then
    let e0 := plExprFlat.getArg! 0 |>.consumeMData
    if e0.isAppOfArity ``LeanDev.PL.Iris.Expr.val 1 then
      let rv := e0.appArg!.consumeMData
      if rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.eff 1 ||
         rv.isConstOf ``LeanDev.PL.Iris.RtVal.ret ||
         rv.isConstOf ``LeanDev.PL.Iris.RtVal.panic ||
         rv.isConstOf ``LeanDev.PL.Iris.RtVal.unwind ||
         rv.isConstOf ``LeanDev.PL.Iris.RtVal.abort ||
         rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.brk 1 ||
         rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.cont 1 then
        if isTWP then
          evalTactic (← `(tactic| iapply (LeanDev.PL.Iris.twp_bubble_eff (Ki := .seq _) rfl)))
        else
          evalTactic (← `(tactic|
            (iapply (LeanDev.PL.Iris.wp_bubble_eff (Ki := .seq _) rfl);
             (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
        return
      else
        if isTWP then
          evalTactic (← `(tactic| iapply LeanDev.PL.Iris.twp_seq_val))
        else
          evalTactic (← `(tactic|
            (iapply LeanDev.PL.Iris.wp_seq_val;
             (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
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
        evalTactic (← `(tactic|
          (iapply LeanDev.PL.Iris.wp_proj;
           (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
      simpPostPLStep
      return
  -- 4. `splat`
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.splat 2 then
    if let some _ ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 0)) then
      if let some _ ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 1)) then
        if isTWP then
          evalTactic (← `(tactic| iapply LeanDev.PL.Iris.twp_splat))
        else
          evalTactic (← `(tactic|
            (iapply LeanDev.PL.Iris.wp_splat;
             (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
        simpPostPLStep
        return
  -- 5. `unop`
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.unop 2 then
    if let some _ ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 1)) then
      if isTWP then
        evalTactic (← `(tactic| iapply LeanDev.PL.Iris.twp_unop))
      else
        evalTactic (← `(tactic|
          (iapply LeanDev.PL.Iris.wp_unop;
           (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
      simpPostPLStep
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
            ((first
              | iapply LeanDev.PL.Iris.wp_binop
              | iapply (LeanDev.PL.Iris.wp_ptr_add (by first | omega | decide)));
             (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
        simpPostPLStep
        return
  -- 7. `ite`
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.ite 3 then
    if let some _ ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 0)) then
      if isTWP then
        evalTactic (← `(tactic|
          (try (dsimp only [LeanDev.PL.Iris.evalBinOp, LeanDev.PL.Iris.evalUnOp];
                try simp only [↓reduceIte]);
           first
           | iapply LeanDev.PL.Iris.twp_ite_false
           | iapply (LeanDev.PL.Iris.twp_ite_true (by first | decide | omega))
           | (simp_all only [↓reduceIte];
              first
              | iapply LeanDev.PL.Iris.twp_ite_false
              | iapply (LeanDev.PL.Iris.twp_ite_true (by first | decide | omega))))))
      else
        evalTactic (← `(tactic|
          (try (dsimp only [LeanDev.PL.Iris.evalBinOp, LeanDev.PL.Iris.evalUnOp];
                try simp only [↓reduceIte]);
           ((first
             | iapply LeanDev.PL.Iris.wp_ite_false
             | iapply (LeanDev.PL.Iris.wp_ite_true (by first | decide | omega))
             | (simp_all only [↓reduceIte];
                first
                | iapply LeanDev.PL.Iris.wp_ite_false
                | iapply (LeanDev.PL.Iris.wp_ite_true (by first | decide | omega))));
            (first | iintro !> | iapply _root_.Iris.BI.later_intro)))))
      return
  -- 8. `load`
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.load 2 then
    if let some vPtr ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 0)) then
      let vPtr := vPtr.consumeMData
      if vPtr.isAppOfArity ``List.cons 3 then
        let c := vPtr.getArg! 1 |>.consumeMData
        if c.isAppOfArity ``LeanDev.PL.Cell.ptr 1 then
          let addr := c.appArg!
          let szOpt ← g.withContext (evalNatLit? (plExprFlat.getArg! 1))
          if let some (hcellName, _) ← g.withContext (findCellHyp? irisGoal.hyps addr) then
            if szOpt == some 1 then
              let hSp ← liftMacroM (mkSpecPat hcellName)
              let hIp ← liftMacroM (mkIntroPat hcellName)
              if isTWP then
                evalTactic (← `(tactic|
                  (iapply LeanDev.PL.Iris.twp_load_cell $$ $hSp; iintro $hIp; try dsimp only)))
              else
                evalTactic (← `(tactic|
                  (iapply LeanDev.PL.Iris.wp_load_cell $$ $hSp;
                   (first | iintro !> | iapply _root_.Iris.BI.later_intro);
                   iintro $hIp; try dsimp only)))
              simpPostPLStep
              return
          if szOpt == some 1 then
            if let some (hslName, aBase, dq, vs, k) ← g.withContext (findSliceElemHyp? irisGoal.hyps addr) then
              let hSp ← liftMacroM (mkSpecPat hslName)
              let hIp ← liftMacroM (mkIntroPat hslName)
              let aBaseStx ← g.withContext (Term.exprToSyntax aBase)
              let dqStx ← g.withContext (Term.exprToSyntax dq)
              let vsStx ← g.withContext (Term.exprToSyntax vs)
              let addrStx ← g.withContext (Term.exprToSyntax addr)
              let kStx := Syntax.mkNatLit k
              if isTWP then
                evalTactic (← `(tactic|
                  (iapply (LeanDev.UnsafeAutomation.twp_load_slice_elem_at $aBaseStx $addrStx $dqStx $vsStx $kStx
                      (by simp; try omega) (by first | rfl | (simp; try omega))) $$ $hSp;
                   iintro $hIp)))
              else
                evalTactic (← `(tactic|
                  (iapply (LeanDev.UnsafeAutomation.wp_load_slice_elem_at $aBaseStx $addrStx $dqStx $vsStx $kStx
                      (by simp; try omega) (by first | rfl | (simp; try omega))) $$ $hSp;
                   (first | iintro !> | iapply _root_.Iris.BI.later_intro);
                   iintro $hIp)))
              simpPostPLStep
              return
          if let some (hslName, vs, _) ← g.withContext (findSliceHyp? irisGoal.hyps addr) then
            let hSp ← liftMacroM (mkSpecPat hslName)
            let hIp ← liftMacroM (mkIntroPat hslName)
            let vsStx ← g.withContext (Term.exprToSyntax vs)
            if isTWP then
              evalTactic (← `(tactic|
                (iapply (LeanDev.PL.Iris.twp_load (vs := $vsStx)
                    (by first | rfl | (simp_all [List.length_replicate]; try omega))
                    (by intro h_nil_bad; try contradiction; try (subst h_nil_bad); simp_all [List.length_replicate]; try omega)) $$ $hSp;
                 iintro $hIp; try dsimp only)))
            else
              evalTactic (← `(tactic|
                (iapply (LeanDev.PL.Iris.wp_load (vs := $vsStx)
                    (by first | rfl | (simp_all [List.length_replicate]; try omega))
                    (by intro h_nil_bad; try contradiction; try (subst h_nil_bad); simp_all [List.length_replicate]; try omega)) $$ $hSp;
                 (first | iintro !> | iapply _root_.Iris.BI.later_intro);
                 iintro $hIp; try dsimp only)))
            simpPostPLStep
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
            let vStoreList ← g.withContext (collectExprList vStore)
            if let some [c'] := vStoreList then
              if let some (hcellName, _) ← g.withContext (findCellHyp? irisGoal.hyps addr) then
                let hSp ← liftMacroM (mkSpecPat hcellName)
                let hIp ← liftMacroM (mkIntroPat hcellName)
                if isTWP then
                  evalTactic (← `(tactic|
                    (iapply LeanDev.PL.Iris.twp_store_cell $$ $hSp; iintro $hIp; try dsimp only)))
                else
                  evalTactic (← `(tactic|
                    (iapply LeanDev.PL.Iris.wp_store_cell $$ $hSp;
                     (first | iintro !> | iapply _root_.Iris.BI.later_intro);
                     iintro $hIp; try dsimp only)))
                simpPostPLStep
                return
              if let some (hslName, aBase, _, oldVs, k) ← g.withContext (findSliceElemHyp? irisGoal.hyps addr true) then
                let hSp ← liftMacroM (mkSpecPat hslName)
                let hIp ← liftMacroM (mkIntroPat hslName)
                let aBaseStx ← g.withContext (Term.exprToSyntax aBase)
                let oldVsStx ← g.withContext (Term.exprToSyntax oldVs)
                let c'Stx ← g.withContext (Term.exprToSyntax c')
                let addrStx ← g.withContext (Term.exprToSyntax addr)
                let kStx := Syntax.mkNatLit k
                if isTWP then
                  evalTactic (← `(tactic|
                    (iapply (LeanDev.UnsafeAutomation.twp_store_slice_elem_at $aBaseStx $addrStx $oldVsStx $kStx $c'Stx
                        (by simp; try omega) (by first | rfl | (simp; try omega))) $$ $hSp;
                     iintro $hIp)))
                else
                  evalTactic (← `(tactic|
                    (iapply (LeanDev.UnsafeAutomation.wp_store_slice_elem_at $aBaseStx $addrStx $oldVsStx $kStx $c'Stx
                        (by simp; try omega) (by first | rfl | (simp; try omega))) $$ $hSp;
                     (first | iintro !> | iapply _root_.Iris.BI.later_intro);
                     iintro $hIp)))
                simpPostPLStep
                return
            if let some (hslName, oldVs, _) ← g.withContext (findSliceHyp? irisGoal.hyps addr) then
              let hSp ← liftMacroM (mkSpecPat hslName)
              let hIp ← liftMacroM (mkIntroPat hslName)
              let oldVsStx ← g.withContext (Term.exprToSyntax oldVs)
              let vStoreStx ← g.withContext (Term.exprToSyntax vStore)
              if isTWP then
                evalTactic (← `(tactic|
                  (iapply (LeanDev.PL.Iris.twp_store (old_vs := $oldVsStx) (v := $vStoreStx)
                      (by intro h_nil_bad; try contradiction; try (subst h_nil_bad); simp_all [List.length_replicate]; try omega)
                      (by first | rfl | (simp_all [List.length_replicate]; try omega))) $$ $hSp;
                   iintro $hIp; try dsimp only)))
              else
                evalTactic (← `(tactic|
                  (iapply (LeanDev.PL.Iris.wp_store (old_vs := $oldVsStx) (v := $vStoreStx)
                      (by intro h_nil_bad; try contradiction; try (subst h_nil_bad); simp_all [List.length_replicate]; try omega)
                      (by first | rfl | (simp_all [List.length_replicate]; try omega))) $$ $hSp;
                   (first | iintro !> | iapply _root_.Iris.BI.later_intro);
                   iintro $hIp; try dsimp only)))
              simpPostPLStep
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
                (iapply LeanDev.PL.Iris.wp_atomic_load $$ $hSp;
                 (first | iintro !> | iapply _root_.Iris.BI.later_intro);
                 iintro $hIp; try dsimp only)))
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
                  (iapply LeanDev.PL.Iris.wp_atomic_store $$ $hSp;
                   (first | iintro !> | iapply _root_.Iris.BI.later_intro);
                   iintro $hIp; try dsimp only)))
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
                    (iapply LeanDev.PL.Iris.wp_cas $$ $hSp;
                     (first | iintro !> | iapply _root_.Iris.BI.later_intro);
                     iintro $hIp; try dsimp only)))
                return
  -- 13. `alloc` / `allocDyn` / `free`
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.alloc 1 then
    if isTWP then
      evalTactic (← `(tactic| iapply LeanDev.PL.Iris.twp_alloc))
    else
      evalTactic (← `(tactic|
        (iapply LeanDev.PL.Iris.wp_alloc;
         (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
    return
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.allocDyn 1 then
    if let some _ ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 0)) then
      if isTWP then
        evalTactic (← `(tactic| iapply (LeanDev.PL.Iris.twp_allocDyn (by first | omega | decide))))
      else
        evalTactic (← `(tactic|
          (iapply (LeanDev.PL.Iris.wp_allocDyn (by first | omega | decide));
           (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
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
                    iapply (LeanDev.PL.Iris.twp_free (vs := $vsStx)
                      (by first | rfl | (simp_all [List.length_replicate]; try omega))) $$ $hszSp $hslSp))
                else
                  evalTactic (← `(tactic|
                    (iapply (LeanDev.PL.Iris.wp_free (vs := $vsStx)
                       (by first | rfl | (simp_all [List.length_replicate]; try omega))) $$ $hszSp $hslSp;
                     (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
                return
  -- 14. `callWrap` at `.val (.eff .ret)`, `.val (.eff .panic)`, or `.val (.eff .abort)`
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.callWrap 4 then
    let lbs := plExprFlat.getArg! 0
    let rb := plExprFlat.getArg! 1
    let rsz := plExprFlat.getArg! 2
    let inner := plExprFlat.getArg! 3 |>.consumeMData
    if inner.isAppOfArity ``LeanDev.PL.Iris.Expr.val 1 then
      let rv := inner.appArg!.consumeMData
      let isRet :=
        (rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.eff 1 &&
          (rv.appArg!.consumeMData).isConstOf ``LeanDev.PL.Iris.Effect.ret) ||
        rv.isConstOf ``LeanDev.PL.Iris.RtVal.ret
      let isPanic :=
        (rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.eff 1 &&
          ((rv.appArg!.consumeMData).isConstOf ``LeanDev.PL.Iris.Effect.panic ||
           (rv.appArg!.consumeMData).isConstOf ``LeanDev.PL.Iris.Effect.unwind)) ||
        rv.isConstOf ``LeanDev.PL.Iris.RtVal.panic ||
        rv.isConstOf ``LeanDev.PL.Iris.RtVal.unwind
      let isAbort :=
        (rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.eff 1 &&
          (rv.appArg!.consumeMData).isConstOf ``LeanDev.PL.Iris.Effect.abort) ||
        rv.isConstOf ``LeanDev.PL.Iris.RtVal.abort
      if isRet then
        if ← stepCallWrapRet kind lbs rb rsz then
          return
      else if isPanic then
        if isTWP then
          evalTactic (← `(tactic| iapply LeanDev.PL.Iris.twp_callWrap_panic))
        else
          evalTactic (← `(tactic|
            (iapply LeanDev.PL.Iris.wp_callWrap_panic;
             (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
        return
      else if isAbort then
        if isTWP then
          evalTactic (← `(tactic| iapply LeanDev.PL.Iris.twp_callWrap_abort))
        else
          evalTactic (← `(tactic|
            (iapply LeanDev.PL.Iris.wp_callWrap_abort;
             (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
        return
    else
      -- Bind `.callWrap`; if body has no `call`/`fork`, convert inner `WP` to `TWP`!
      evalTactic (← `(tactic| pl_bind))
      if !isTWP && !plExprContainsCallOrFork inner then
        evalTactic (← `(tactic| iapply _root_.Iris.twp.to_wp))
      return
  -- 14b. `onUnwind` at `.val w`
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.onUnwind 2 then
    let eCall := plExprFlat.getArg! 0 |>.consumeMData
    if let some _ ← g.withContext (extractPLNormalVal? eCall) then
      if isTWP then
        evalTactic (← `(tactic| iapply LeanDev.PL.Iris.twp_onUnwind_val))
      else
        evalTactic (← `(tactic|
          (iapply LeanDev.PL.Iris.wp_onUnwind_val;
           (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
      simpPostPLStep
      return
    else if eCall.isAppOfArity ``LeanDev.PL.Iris.Expr.val 1 then
      let rv := eCall.appArg!.consumeMData
      let isPanic :=
        (rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.eff 1 &&
          ((rv.appArg!.consumeMData).isConstOf ``LeanDev.PL.Iris.Effect.panic ||
           (rv.appArg!.consumeMData).isConstOf ``LeanDev.PL.Iris.Effect.unwind)) ||
        rv.isConstOf ``LeanDev.PL.Iris.RtVal.panic ||
        rv.isConstOf ``LeanDev.PL.Iris.RtVal.unwind
      if isPanic then
        if isTWP then
          evalTactic (← `(tactic| iapply LeanDev.PL.Iris.twp_onUnwind_panic))
        else
          evalTactic (← `(tactic|
            (iapply LeanDev.PL.Iris.wp_onUnwind_panic;
             (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
        return
      else if rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.eff 1 ||
          rv.isConstOf ``LeanDev.PL.Iris.RtVal.abort ||
          rv.isConstOf ``LeanDev.PL.Iris.RtVal.ret ||
          rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.brk 1 ||
          rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.cont 1 then
        if isTWP then
          evalTactic (← `(tactic|
            iapply (LeanDev.PL.Iris.twp_onUnwind_bubble (by first | nofun | decide | assumption))))
        else
          evalTactic (← `(tactic|
            (iapply (LeanDev.PL.Iris.wp_onUnwind_bubble (by first | nofun | decide | assumption));
             (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
        simpPostPLStep
        return
  -- 14c. `loop` at `.val (.eff ...)`
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.loop 2 then
    let cur := plExprFlat.getArg! 0 |>.consumeMData
    if cur.isAppOfArity ``LeanDev.PL.Iris.Expr.val 1 then
      let rv := cur.appArg!.consumeMData
      let isPanic :=
        (rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.eff 1 &&
          ((rv.appArg!.consumeMData).isConstOf ``LeanDev.PL.Iris.Effect.panic ||
           (rv.appArg!.consumeMData).isConstOf ``LeanDev.PL.Iris.Effect.unwind)) ||
        rv.isConstOf ``LeanDev.PL.Iris.RtVal.panic ||
        rv.isConstOf ``LeanDev.PL.Iris.RtVal.unwind
      let isAbort :=
        (rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.eff 1 &&
          (rv.appArg!.consumeMData).isConstOf ``LeanDev.PL.Iris.Effect.abort) ||
        rv.isConstOf ``LeanDev.PL.Iris.RtVal.abort
      let isRet :=
        (rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.eff 1 &&
          (rv.appArg!.consumeMData).isConstOf ``LeanDev.PL.Iris.Effect.ret) ||
        rv.isConstOf ``LeanDev.PL.Iris.RtVal.ret
      if isPanic then
        if isTWP then
          evalTactic (← `(tactic| iapply LeanDev.PL.Iris.twp_loop_panic))
        else
          evalTactic (← `(tactic|
            (iapply LeanDev.PL.Iris.wp_loop_panic;
             (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
        return
      else if isAbort then
        if isTWP then
          evalTactic (← `(tactic| iapply LeanDev.PL.Iris.twp_loop_abort))
        else
          evalTactic (← `(tactic|
            (iapply LeanDev.PL.Iris.wp_loop_abort;
             (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
        return
      else if isRet then
        if isTWP then
          evalTactic (← `(tactic| iapply LeanDev.PL.Iris.twp_loop_ret))
        else
          evalTactic (← `(tactic|
            (iapply LeanDev.PL.Iris.wp_loop_ret;
             (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
        return
      else if rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.eff 1 ||
          rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.brk 1 ||
          rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.cont 1 then
        let effOpt : Option Expr :=
          if rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.eff 1 then some rv.appArg!.consumeMData
          else if rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.brk 1 then
            some (mkApp (mkConst ``LeanDev.PL.Iris.Effect.brk) rv.appArg!)
          else if rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.cont 1 then
            some (mkApp (mkConst ``LeanDev.PL.Iris.Effect.cont) rv.appArg!)
          else none
        if let some eff := effOpt then
          if eff.isAppOfArity ``LeanDev.PL.Iris.Effect.brk 1 then
            if let some n ← g.withContext (evalNatLit? eff.appArg!) then
              if n == 0 then
                if isTWP then
                  evalTactic (← `(tactic| iapply LeanDev.PL.Iris.twp_loop_brk_zero))
                else
                  evalTactic (← `(tactic|
                    (iapply LeanDev.PL.Iris.wp_loop_brk_zero;
                     (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
                return
              else
                if isTWP then
                  evalTactic (← `(tactic| iapply LeanDev.PL.Iris.twp_loop_brk_succ))
                else
                  evalTactic (← `(tactic|
                    (iapply LeanDev.PL.Iris.wp_loop_brk_succ;
                     (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
                return
          else if eff.isAppOfArity ``LeanDev.PL.Iris.Effect.cont 1 then
            if let some n ← g.withContext (evalNatLit? eff.appArg!) then
              if n == 0 then
                if isTWP then
                  evalTactic (← `(tactic| iapply LeanDev.PL.Iris.twp_loop_cont_zero))
                else
                  evalTactic (← `(tactic|
                    (iapply LeanDev.PL.Iris.wp_loop_cont_zero;
                     (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
                return
              else
                if isTWP then
                  evalTactic (← `(tactic| iapply LeanDev.PL.Iris.twp_loop_cont_succ))
                else
                  evalTactic (← `(tactic|
                    (iapply LeanDev.PL.Iris.wp_loop_cont_succ;
                     (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
                return
  -- 15. Bubble effects if an immediate subexpression is `.val (.eff ...)`
  if let some ki ← g.withContext (decomposeEffectBubble? plExprFlat) then
    let kiStx ← g.withContext (Term.exprToSyntax ki)
    if isTWP then
      evalTactic (← `(tactic| iapply (LeanDev.PL.Iris.twp_bubble_eff (Ki := $kiStx) rfl)))
    else
      evalTactic (← `(tactic|
        (iapply (LeanDev.PL.Iris.wp_bubble_eff (Ki := $kiStx) rfl);
         (first | iintro !> | iapply _root_.Iris.BI.later_intro))))
    return
  -- 16. General `pl_bind` fallback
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
  · iintro %loanHVs %Φ_fail %Ψ %hlen Hwp _ Hraw
    have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    irevert Hwp
    dsimp only [LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpWithFail,
      LLBCSharp.IrisWP.unitBackITree]
    rw [LeanDev.ITree.Iris.wpWithAbort_ret]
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
        (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : List LLBCSharp.DataVal → IProp GF),
      LLBCSharp.IrisWP.OwnPlainValTy τ_in v_in hv_in →
      ⊢@{IProp GF}
        (ℓ_in ↦addr a_in) -∗
        (ℓ_out ↦addr a_out) -∗
        LLBC.Iris.ownValCells γt a_in v_in -∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (v_back [hv_in]) Ψ ={E}=∗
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
  iintro %loanHVs %Φ_fail %Ψ %hlen_l Hwp Hmut Hraw
  obtain ⟨hv_in, rfl⟩ := list_exists_1_of_len_eq hlen_l
  dsimp only [LLBCSharp.IrisWP.absMutLoanInputs, id_eq, LLBC.Iris.mutLoanTok]
  icases Hmut with ⟨⟨%v_in, ⟨%a_in', #Haddr_in', Hcells⟩, %hplain_in⟩, _⟩
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_in Haddr_in' with %ha_eq
  subst ha_eq
  imod (hstep hv_in v_in Φ_fail Ψ hplain_in) $$ Haddr_in Haddr_out Hcells Hwp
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
    (hstep : ∀ (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : List LLBCSharp.DataVal → IProp GF),
      ⊢@{IProp GF}
        (ℓ_out ↦addr a_out) -∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (v_back []) Ψ ={E}=∗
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
  iintro %loanHVs %Φ_fail %Ψ %hlen_l Hwp _ Hraw
  have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
  subst hnil
  imod (hstep Φ_fail Ψ) $$ Haddr_out Hwp with ⟨%hv_out, %v_out, %hplain_out, HΨ, Hcells_out⟩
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
        (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : List LLBCSharp.DataVal → IProp GF),
      LLBCSharp.IrisWP.OwnPlainValTy τ_in v_in hv_in →
      ⊢@{IProp GF}
        (ℓ_in ↦addr a_in) -∗
        LLBC.Iris.ownValCells γt a_in v_in -∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (v_back [hv_in]) Ψ ={E}=∗
        Ψ []) :
    ⊢@{IProp GF}
      (ℓ_in ↦addr a_in) -∗
      LLBCSharp.IrisWP.ConcreteAbsInterpG γt E
        [(ℓ_in, τ_in)] [] [] [] v_back Bool.true := by
  iintro #Haddr_in
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro _ Hraw; imodintro; iexact Hraw
  iintro %loanHVs %Φ_fail %Ψ %hlen_l Hwp Hmut Hraw
  obtain ⟨hv_in, rfl⟩ := list_exists_1_of_len_eq hlen_l
  dsimp only [LLBCSharp.IrisWP.absMutLoanInputs, id_eq, LLBC.Iris.mutLoanTok]
  icases Hmut with ⟨⟨%v_in, ⟨%a_in', #Haddr_in', Hcells⟩, %hplain_in⟩, _⟩
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_in Haddr_in' with %ha_eq
  subst ha_eq
  imod (hstep hv_in v_in Φ_fail Ψ hplain_in) $$ Haddr_in Hcells Hwp with HΨ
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
    (hstep : ∀ (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : List LLBCSharp.DataVal → IProp GF),
      ⊢@{IProp GF}
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (v_back []) Ψ ={E}=∗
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
  iintro %loanHVs %Φ_fail %Ψ %hlen_l Hwp _ _
  have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
  subst hnil
  imod (hstep Φ_fail Ψ) $$ Hwp with ⟨HΨ, Hcells⟩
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

/-- Framed `ConcreteAbsInterpG` for a single mutable borrow input `(ℓ_in, τ_in)` and single
    mutable borrow output `(ℓ_out, τ_out)`, threading an arbitrary linear resource `R : IProp GF`. -/
theorem concreteAbsInterpG_mut_single_framed {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset) (R : IProp GF)
    (ℓ_in : LLBC.Loan) (τ_in : LLBCSharp.Ty) (a_in : PL.Addr)
    (ℓ_out : LLBC.Loan) (τ_out : LLBCSharp.Ty) (a_out : PL.Addr)
    (v_back : LLBCSharp.BackClosure Eff)
    (hstep : ∀ (hv_in : LLBCSharp.DataVal) (v_in : LLBC.Val)
        (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : List LLBCSharp.DataVal → IProp GF),
      LLBCSharp.IrisWP.OwnPlainValTy τ_in v_in hv_in →
      ⊢@{IProp GF}
        R -∗
        (ℓ_in ↦addr a_in) -∗
        (ℓ_out ↦addr a_out) -∗
        LLBC.Iris.ownValCells γt a_in v_in -∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (v_back [hv_in]) Ψ ={E}=∗
        ∃ (hv_out : LLBCSharp.DataVal) (v_out : LLBC.Val),
          ⌜LLBCSharp.IrisWP.OwnPlainValTy τ_out v_out hv_out⌝ ∗
          Ψ [hv_out] ∗
          LLBC.Iris.ownValCells γt a_out v_out) :
    ⊢@{IProp GF}
      R -∗
      (ℓ_in ↦addr a_in) -∗
      (ℓ_out ↦addr a_out) -∗
      LLBCSharp.IrisWP.ConcreteAbsInterpG γt E
        [(ℓ_in, τ_in)] [(ℓ_out, τ_out)] [] [] v_back Bool.true := by
  iintro HR #Haddr_in #Haddr_out
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro _ Hraw; imodintro; iexact Hraw
  iintro %loanHVs %Φ_fail %Ψ %hlen_l Hwp Hmut Hraw
  obtain ⟨hv_in, rfl⟩ := list_exists_1_of_len_eq hlen_l
  dsimp only [LLBCSharp.IrisWP.absMutLoanInputs, id_eq, LLBC.Iris.mutLoanTok]
  icases Hmut with ⟨⟨%v_in, ⟨%a_in', #Haddr_in', Hcells⟩, %hplain_in⟩, _⟩
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_in Haddr_in' with %ha_eq
  subst ha_eq
  imod (hstep hv_in v_in Φ_fail Ψ hplain_in) $$ HR Haddr_in Haddr_out Hcells Hwp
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

/-- Framed `ConcreteAbsInterpG` for an output-only mutable borrow region (`loansIn = []`,
    `borrowsOut = [(ℓ_out, τ_out)]`), threading a linear resource `R : IProp GF`. -/
theorem concreteAbsInterpG_mut_out_only_framed {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset) (R : IProp GF)
    (ℓ_out : LLBC.Loan) (τ_out : LLBCSharp.Ty) (a_out : PL.Addr)
    (v_back : LLBCSharp.BackClosure Eff)
    (hstep : ∀ (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : List LLBCSharp.DataVal → IProp GF),
      ⊢@{IProp GF}
        R -∗
        (ℓ_out ↦addr a_out) -∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (v_back []) Ψ ={E}=∗
        ∃ (hv_out : LLBCSharp.DataVal) (v_out : LLBC.Val),
          ⌜LLBCSharp.IrisWP.OwnPlainValTy τ_out v_out hv_out⌝ ∗
          Ψ [hv_out] ∗
          LLBC.Iris.ownValCells γt a_out v_out) :
    ⊢@{IProp GF}
      R -∗
      (ℓ_out ↦addr a_out) -∗
      LLBCSharp.IrisWP.ConcreteAbsInterpG γt E
        [] [(ℓ_out, τ_out)] [] [] v_back Bool.true := by
  iintro HR #Haddr_out
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro _ Hraw; imodintro; iexact Hraw
  iintro %loanHVs %Φ_fail %Ψ %hlen_l Hwp _ Hraw
  have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
  subst hnil
  imod (hstep Φ_fail Ψ) $$ HR Haddr_out Hwp with ⟨%hv_out, %v_out, %hplain_out, HΨ, Hcells_out⟩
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

/-- Framed `ConcreteAbsInterpG` for an input-only mutable borrow region (`loansIn = [(ℓ_in, τ_in)]`,
    `borrowsOut = []`), threading a linear resource `R : IProp GF`. -/
theorem concreteAbsInterpG_mut_in_only_framed {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset) (R : IProp GF)
    (ℓ_in : LLBC.Loan) (τ_in : LLBCSharp.Ty) (a_in : PL.Addr)
    (v_back : LLBCSharp.BackClosure Eff)
    (hstep : ∀ (hv_in : LLBCSharp.DataVal) (v_in : LLBC.Val)
        (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : List LLBCSharp.DataVal → IProp GF),
      LLBCSharp.IrisWP.OwnPlainValTy τ_in v_in hv_in →
      ⊢@{IProp GF}
        R -∗
        (ℓ_in ↦addr a_in) -∗
        LLBC.Iris.ownValCells γt a_in v_in -∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (v_back [hv_in]) Ψ ={E}=∗
        Ψ []) :
    ⊢@{IProp GF}
      R -∗
      (ℓ_in ↦addr a_in) -∗
      LLBCSharp.IrisWP.ConcreteAbsInterpG γt E
        [(ℓ_in, τ_in)] [] [] [] v_back Bool.true := by
  iintro HR #Haddr_in
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro _ Hraw; imodintro; iexact Hraw
  iintro %loanHVs %Φ_fail %Ψ %hlen_l Hwp Hmut Hraw
  obtain ⟨hv_in, rfl⟩ := list_exists_1_of_len_eq hlen_l
  dsimp only [LLBCSharp.IrisWP.absMutLoanInputs, id_eq, LLBC.Iris.mutLoanTok]
  icases Hmut with ⟨⟨%v_in, ⟨%a_in', #Haddr_in', Hcells⟩, %hplain_in⟩, _⟩
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_in Haddr_in' with %ha_eq
  subst ha_eq
  imod (hstep hv_in v_in Φ_fail Ψ hplain_in) $$ HR Haddr_in Hcells Hwp with HΨ
  imodintro
  iexists []
  isplitl []; · ipureintro; rfl
  iframe HΨ Hraw
  dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs]
  ipureintro; trivial

/-- `ConcreteAbsInterpG` (`pureShr = true`) for `&'0 T → U` functions that keep and return the
    caller's shared-loan token `(ℓ_pl, F_in.toShrFrac, u_shr)` unchanged under `unitBackITree`. -/
theorem concreteAbsInterpG_shr_keep {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset)
    (ℓ_pl : LLBC.Loan) (a_pl : PL.Addr) (F_in : LLBCSharp.IrisWP.PosFrac) (u_shr : LLBC.Val) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a_pl) -∗
      LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_pl F_in.toShrFrac u_shr -∗
      LLBCSharp.IrisWP.ConcreteAbsInterpG γt E
        [] [] [] [(ℓ_pl, F_in.toShrFrac, u_shr)] (LLBCSharp.IrisWP.unitBackITree (Eff := Eff)) Bool.true := by
  iintro #Haddr Htok
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro _ _
    imodintro
    dsimp only [LLBCSharp.IrisWP.rawShrTokBag, LLBCSharp.IrisWP.rawShrTok]
    isplitr []
    · iexists a_pl; iframe Haddr Htok
    · ipureintro; trivial
  · iintro %loanHVs %Φ_fail %Ψ %hlen Hwp _ _
    have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    irevert Hwp
    dsimp only [LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpWithFail,
      LLBCSharp.IrisWP.unitBackITree]
    rw [LeanDev.ITree.Iris.wpWithAbort_ret]
    iintro Hfupd
    imod Hfupd with HΨ
    imodintro
    iexists []
    isplitl []; · ipureintro; rfl
    iframe HΨ
    dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs, LLBCSharp.IrisWP.rawShrTokBag,
      LLBCSharp.IrisWP.rawShrTok]
    isplitl []; · ipureintro; trivial
    isplitr []
    · iexists a_pl; iframe Haddr Htok
    · ipureintro; trivial

end ConcreteAbsHelpers

/-! ### Instance-Clean `linkedProgGS`, `cast`/`wrapReturnData` Helpers, & Fractional Splits -/

/-- Reducible `LLBCGS` builder for a `LinkedProg` so `toLLBCBaseGS`, `toPLGS`, and `invGS`
    unify definitionally with the ambient `LLBCBaseGS` at ProofMode `.reducible` transparency. -/
@[reducible]
def linkedProgGS {hlc : HasLC} {GF : BundledGFunctors} [base : LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect} (lp : LinkedProg Eff) : LLBC.Iris.LLBCGS hlc GF where
  toLLBCBaseGS := base
  adtEnv := lp.adtEnv
  adtEnv_wf := lp.adtEnv_wf

theorem wpWithAbort_cast_arg {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {Eff : LeanDev.ITree.Effect} (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff)
    {E : CoPset} {Φ_unwind Φ_abort : IProp GF} {A B R : Type} (h : A = B)
    (f : B → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R)
    (f' : A → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R)
    (hf : ∀ y : A, f (cast h y) = f' y)
    (x : A) (Φ : R → IProp GF) :
    LeanDev.ITree.Iris.wpWithAbort MSpecs E Φ_unwind Φ_abort (f (cast h x)) Φ =
      LeanDev.ITree.Iris.wpWithAbort MSpecs E Φ_unwind Φ_abort (f' x) Φ := by
  rw [hf x]

theorem wpWithFail_cast_arg {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {Eff : LeanDev.ITree.Effect} (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff)
    {E : CoPset} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {A B R : Type} (h : A = B)
    (f : B → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R)
    (f' : A → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R)
    (hf : ∀ y : A, f (cast h y) = f' y)
    (x : A) (Φ : R → IProp GF) :
    LeanDev.ITree.Iris.wpWithFail MSpecs E Φ_fail (f (cast h x)) Φ =
      LeanDev.ITree.Iris.wpWithFail MSpecs E Φ_fail (f' x) Φ :=
  wpWithAbort_cast_arg MSpecs h f f' hf x Φ

theorem wpWith_cast_arg {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {Eff : LeanDev.ITree.Effect} (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff)
    {E : CoPset} {Φ_panic : IProp GF} {A B R : Type} (h : A = B)
    (f : B → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R)
    (f' : A → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R)
    (hf : ∀ y : A, f (cast h y) = f' y)
    (x : A) (Φ : R → IProp GF) :
    LeanDev.ITree.Iris.wpWith MSpecs E Φ_panic (f (cast h x)) Φ =
      LeanDev.ITree.Iris.wpWith MSpecs E Φ_panic (f' x) Φ :=
  wpWithAbort_cast_arg MSpecs h f f' hf x Φ

theorem wpWithAbort_cast_ret {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {Eff : LeanDev.ITree.Effect} (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff)
    {E : CoPset} {Φ_unwind Φ_abort : IProp GF} {A B : Type} (h : A = B)
    (t : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) A) (Φ : B → IProp GF) :
    LeanDev.ITree.Iris.wpWithAbort MSpecs E Φ_unwind Φ_abort
      (cast (congrArg (LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff)) h) t) Φ =
      LeanDev.ITree.Iris.wpWithAbort MSpecs E Φ_unwind Φ_abort t (fun a => Φ (cast h a)) := by
  subst h; rfl

theorem wpWithFail_cast_ret {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {Eff : LeanDev.ITree.Effect} (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff)
    {E : CoPset} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {A B : Type} (h : A = B)
    (t : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) A) (Φ : B → IProp GF) :
    LeanDev.ITree.Iris.wpWithFail MSpecs E Φ_fail
      (cast (congrArg (LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff)) h) t) Φ =
      LeanDev.ITree.Iris.wpWithFail MSpecs E Φ_fail t (fun a => Φ (cast h a)) :=
  wpWithAbort_cast_ret MSpecs h t Φ

theorem wpWith_cast_ret {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {Eff : LeanDev.ITree.Effect} (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff)
    {E : CoPset} {Φ_panic : IProp GF} {A B : Type} (h : A = B)
    (t : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) A) (Φ : B → IProp GF) :
    LeanDev.ITree.Iris.wpWith MSpecs E Φ_panic
      (cast (congrArg (LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff)) h) t) Φ =
      LeanDev.ITree.Iris.wpWith MSpecs E Φ_panic t (fun a => Φ (cast h a)) :=
  wpWithAbort_cast_ret MSpecs h t Φ

theorem hasNonStaticMutBorrows_false_of_hasMutBorrows_false {τ : LLBCSharp.Ty}
    (h : τ.hasMutBorrows = Bool.false) : τ.hasNonStaticMutBorrows = Bool.false := by
  cases hns : τ.hasNonStaticMutBorrows with
  | false => rfl
  | true =>
    rw [LLBCSharp.Ty.hasNonStaticMutBorrows_imp_hasMutBorrows hns] at h
    cases h

theorem hasNonStaticMutSignature_false_of_hasMutSignature_false {fd : LLBCSharp.FunDecl}
    (h : fd.hasMutSignature = Bool.false) : fd.hasNonStaticMutSignature = Bool.false := by
  obtain ⟨he, hp, hr⟩ := (LLBCSharp.FunDecl.hasMutSignature_eq_false_iff fd).mp h
  rw [LLBCSharp.FunDecl.hasNonStaticMutSignature_eq_false_iff]
  refine ⟨he, ?_, hasNonStaticMutBorrows_false_of_hasMutBorrows_false hr⟩
  rw [List.any_eq_false] at hp ⊢
  intro ⟨x, τ⟩ hmem
  simp [hasNonStaticMutBorrows_false_of_hasMutBorrows_false (Bool.eq_false_iff.mpr (hp (x, τ) hmem))]

theorem eraseReturn_noRegions {E : LeanDev.ITree.Effect} {fd : LLBCSharp.FunDecl}
    (h : fd.regions = []) :
    LLBCSharp.EraseReturn E fd = LLBCSharp.eraseTy fd.retTy := by
  simp [LLBCSharp.EraseReturn, h]

theorem eraseReturn_oneRegion {E : LeanDev.ITree.Effect} {fd : LLBCSharp.FunDecl}
    {ρ : LLBC.RegionVar} (hm : fd.hasNonStaticMutSignature = Bool.true) (hr : fd.regions = [ρ])
    {inTys outTys : List LLBCSharp.DataTy}
    (hin : fd.retTy.mutBorrowDataTysAt ρ = inTys)
    (hout : fd.backOutDataTysAt ρ = outTys) :
    LLBCSharp.EraseReturn E fd =
      (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackClosure E inTys outTys) := by
  simp [LLBCSharp.EraseReturn, hm, hr, LLBCSharp.EraseBackTuple, hin, hout]

private theorem prod_heq_fst_snd_aux {A B A' B' : Type} (hA : A = A') (hB : B = B')
    {p : A × B} {q : A' × B'} (h : HEq p q) : HEq p.1 q.1 ∧ HEq p.2 q.2 := by
  subst hA hB
  cases eq_of_heq h
  exact ⟨HEq.rfl, HEq.rfl⟩

private theorem wrapBackTuple_singleton_aux {E : LeanDev.ITree.Effect}
    (fd : LLBCSharp.FunDecl) {ρ : LLBC.RegionVar}
    (hr : fd.regions = [ρ]) (b : LLBCSharp.EraseBackTuple E fd fd.regions)
    (b' : LLBCSharp.EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ)
      (fd.backOutDataTysAt ρ))
    (hb : HEq b b') :
    LLBCSharp.wrapBackTuple fd fd.regions b = [LLBCSharp.wrapBackClosure _ _ b'] := by
  revert b hb
  rw [hr]
  intro b hb
  cases hb
  rfl

theorem wrapReturnData_eq_of_noRegions {E : LeanDev.ITree.Effect} (fd : LLBCSharp.FunDecl)
    (h : fd.regions = []) (x : LLBCSharp.eraseTy fd.retTy) :
    LLBCSharp.wrapReturnData (E := E) fd (cast (eraseReturn_noRegions (E := E) h).symm x) =
      (LLBCSharp.toDataVal fd.retTy x, []) := by
  have hcond : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.false := by simp [h]
  unfold LLBCSharp.wrapReturnData
  simp only [hcond, Bool.false_eq_true, ↓reduceDIte]
  congr 1; congr 1
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

theorem wrapReturnData_eq_of_noNonStaticMut {E : LeanDev.ITree.Effect} (fd : LLBCSharp.FunDecl)
    (h : fd.hasNonStaticMutSignature = Bool.false) (x : LLBCSharp.eraseTy fd.retTy) :
    LLBCSharp.wrapReturnData (E := E) fd
      (cast (show LLBCSharp.EraseReturn E fd = LLBCSharp.eraseTy fd.retTy from by
        simp [LLBCSharp.EraseReturn, h]).symm x) =
      (LLBCSharp.toDataVal fd.retTy x, []) := by
  have hcond : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.false := by simp [h]
  unfold LLBCSharp.wrapReturnData
  simp only [hcond, Bool.false_eq_true, ↓reduceDIte]
  congr 1; congr 1
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

theorem wrapReturnData_eq_of_noMut {E : LeanDev.ITree.Effect} (fd : LLBCSharp.FunDecl)
    (h : fd.hasMutSignature = Bool.false) (x : LLBCSharp.eraseTy fd.retTy) :
    LLBCSharp.wrapReturnData (E := E) fd
      (cast (show LLBCSharp.EraseReturn E fd = LLBCSharp.eraseTy fd.retTy from by
        simp [LLBCSharp.EraseReturn, hasNonStaticMutSignature_false_of_hasMutSignature_false h]).symm x) =
      (LLBCSharp.toDataVal fd.retTy x, []) :=
  wrapReturnData_eq_of_noNonStaticMut fd (hasNonStaticMutSignature_false_of_hasMutSignature_false h) x

theorem wrapReturnData_mut_single_eq {E : LeanDev.ITree.Effect} (fd : LLBCSharp.FunDecl)
    {ρ : LLBC.RegionVar} (hm : fd.hasNonStaticMutSignature = Bool.true) (hr : fd.regions = [ρ])
    {inTys outTys : List LLBCSharp.DataTy}
    (hin : fd.retTy.mutBorrowDataTysAt ρ = inTys)
    (hout : fd.backOutDataTysAt ρ = outTys)
    (x : LLBCSharp.eraseTy fd.retTy) (b : LLBCSharp.EraseBackClosure E inTys outTys) :
    LLBCSharp.wrapReturnData (E := E) fd
      (cast (eraseReturn_oneRegion (E := E) hm hr hin hout).symm (x, b)) =
      (LLBCSharp.toDataVal fd.retTy x, [LLBCSharp.wrapBackClosure inTys outTys b]) := by
  subst hin; subst hout
  have hcond : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.true := by simp [hm, hr]
  unfold LLBCSharp.wrapReturnData
  simp only [hcond, ↓reduceDIte]
  have hpair :
      cast (show LLBCSharp.EraseReturn E fd =
          (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTuple E fd fd.regions) from
          by simp [LLBCSharp.EraseReturn, hcond])
        (cast (eraseReturn_oneRegion (E := E) hm hr rfl rfl).symm (x, b)) ≍ (x, b) :=
    (cast_heq _ _).trans (cast_heq _ _)
  have hfst :
      (cast (show LLBCSharp.EraseReturn E fd =
          (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTuple E fd fd.regions) from
          by simp [LLBCSharp.EraseReturn, hcond])
        (cast (eraseReturn_oneRegion (E := E) hm hr rfl rfl).symm (x, b))).1 = x :=
    eq_of_heq (prod_heq_fst_snd_aux rfl (by rw [hr]) hpair).1
  have hsnd :
      HEq
        (cast (show LLBCSharp.EraseReturn E fd =
            (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTuple E fd fd.regions) from
            by simp [LLBCSharp.EraseReturn, hcond])
          (cast (eraseReturn_oneRegion (E := E) hm hr rfl rfl).symm (x, b))).2 b :=
    (prod_heq_fst_snd_aux rfl (by rw [hr]) hpair).2
  rw [hfst]
  congr 1
  exact wrapBackTuple_singleton_aux fd hr _ b hsnd

/-! ### Fractional Half Split & Combine Helpers -/

theorem fractional_half_split {GF : BundledGFunctors} (Φ : Qp → IProp GF)
    [_root_.Iris.Fractional Φ] (q : Qp) :
    Φ q ⊣⊢ Φ q.half ∗ Φ q.half := by
  have h := _root_.Iris.Fractional.fractional (Φ := Φ) q.half q.half
  rwa [_root_.Iris.Qp.half_add_half] at h

theorem fractional_half_combine {GF : BundledGFunctors} (Φ : Qp → IProp GF)
    [_root_.Iris.Fractional Φ] (q : Qp) :
    Φ q.half ∗ Φ q.half ⊢ Φ q :=
  (fractional_half_split Φ q).2

theorem cinv_own_half {GF : BundledGFunctors} [_root_.Iris.CInvG GF] (γ : GName) (q : Qp) :
    _root_.Iris.CancelableInvariant.own (GF := GF) γ q ⊣⊢
      _root_.Iris.CancelableInvariant.own (GF := GF) γ q.half ∗
      _root_.Iris.CancelableInvariant.own (GF := GF) γ q.half :=
  fractional_half_split (fun p => _root_.Iris.CancelableInvariant.own (GF := GF) γ p) q

theorem naCInv_own_half {GF : BundledGFunctors} [LLBC.Iris.NaCInv.NaCInvG GF]
    (γ : GName) (q : Qp) :
    LLBC.Iris.NaCInv.own (GF := GF) γ q ⊣⊢
      LLBC.Iris.NaCInv.own (GF := GF) γ q.half ∗
      LLBC.Iris.NaCInv.own (GF := GF) γ q.half :=
  fractional_half_split (fun p => LLBC.Iris.NaCInv.own (GF := GF) γ p) q

/-- Split a fractional hypothesis `H : Φ q` into two halves `H1 : Φ q.half` and `H2 : Φ q.half`. -/
elab "isplit_half " h:ident " with " h1:ident h2:ident : tactic => do
  let hTerm ← liftMacroM `(pmTerm| $h:ident)
  let p1 ← liftMacroM `(Iris.ProofMode.icasesPatAlts| $h1:ident)
  let p2 ← liftMacroM `(Iris.ProofMode.icasesPatAlts| $h2:ident)
  evalTactic (← `(tactic| icases $hTerm with ⟨$p1, $p2⟩))

/-- Combine two fractional half hypotheses `H1 : Φ q.half` and `H2 : Φ q.half` into `H : Φ q`. -/
elab "icombine_half " h1:ident h2:ident " as " h:ident : tactic => do
  let s1 ← liftMacroM (mkSelPat h1.getId)
  let s2 ← liftMacroM (mkSelPat h2.getId)
  let p ← liftMacroM `(icasesPat| $h:ident)
  let sh ← liftMacroM (mkSelPat h.getId)
  let ih ← liftMacroM (mkIntroPat h.getId)
  evalTactic (← `(tactic|
    (icombine $s1 $s2 as $p;
     try (irevert $sh; simp only [_root_.Iris.Qp.half_add_half]; iintro $ih))))

/-! ### High-Level `ExternFnBodySound` Entry Combinators -/

section EntryCombinators

private theorem shrTokMatch_nil_eq
    {xs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)}
    (hsm : LLBCSharp.IrisWP.ShrTokMatch xs []) :
    xs = [] :=
  LLBCSharp.IrisWP.ShrTokMatch.nil_iff.mp hsm

private theorem shrTokMatch_of_hasBorrows_false
    {xs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)}
    {τ : LLBCSharp.Ty} (hnb : τ.hasBorrows = Bool.false) {v_llbc : LLBC.Val} {hv : LLBCSharp.DataVal}
    (hsm : LLBCSharp.IrisWP.ShrTokMatch xs (LLBCSharp.IrisWP.llbcShrLeaves τ v_llbc hv)) :
    xs = [] := by
  rw [LLBCSharp.IrisWP.llbcShrLeaves_eq_nil_of_hasBorrows_false hnb] at hsm
  exact LLBCSharp.IrisWP.ShrTokMatch.nil_iff.mp hsm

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
              LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) ()))
                (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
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
              LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) ()))
                (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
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
                LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) x))
                  (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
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
                  LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                    (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) x))
                    (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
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
                LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) x))
                  (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
                (retBlock ↦sz ef.plDecl.retSz) -∗
                (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                (b_p ↦sz 1) -∗
                (⟨b_p, 0⟩ ↦slice [.ptr a]) -∗
                PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (b_p :: localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i))
    (hnb_in : (LLBCSharp.toSymbolicTy τ_in).hasBorrows = Bool.false := by
      simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]) :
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
    obtain ⟨ℓ_pl, v_in, rfl, hplain_in⟩ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_mut_plain hnb_in htm₀
    have href_in := LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hnb_in
    simp only [LLBCSharp.IrisWP.llbcShrLeaves, href_in, Bool.false_eq_true, ↓reduceIte] at hshr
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
                  LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                    (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) x))
                    (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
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
                LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) x))
                  (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
                (retBlock ↦sz ef.plDecl.retSz) -∗
                (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                (b_p ↦sz 1) -∗
                (⟨b_p, 0⟩ ↦slice [.ptr a]) -∗
                PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (b_p :: localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i))
    (hnb_in : (LLBCSharp.toSymbolicTy τ_in).hasBorrows = Bool.false := by
      simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]) :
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
    obtain ⟨ℓ_pl, rfl⟩ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_shr_plain hnb_in htm₀
    simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hshr
    obtain ⟨⟨ρ_s, ℓ_s, F_in, v_in⟩, hx_shr, hr_eq, hℓ_eq, hshr_plain, hv_sz⟩ :=
      shrTokMatch_singleton_inv hshr hnb_in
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
                  LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                    (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) x))
                    (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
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
                LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) (x₀, x₁)))
                  (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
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
                    LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                      (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) (x₀, x₁)))
                      (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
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
                LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) (x₀, x₁)))
                  (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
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
                    lp.toSymbolicProg i))
    (hnb₀ : (LLBCSharp.toSymbolicTy τ₀).hasBorrows = Bool.false := by
      simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]) :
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
      obtain ⟨ℓ_pl, v₀_in, rfl, hplain₀⟩ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_mut_plain hnb₀ htm₀
      have hplain₁ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_plain hnb₁ htm₁
      have href₀ := LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hnb₀
      simp only [LLBCSharp.IrisWP.llbcShrLeaves, href₀, Bool.false_eq_true, ↓reduceIte,
        List.nil_append] at hshr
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
                    LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                      (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) (x₀, x₁)))
                      (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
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
                LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) (x₀, x₁)))
                  (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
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
                    lp.toSymbolicProg i))
    (hnb₀ : (LLBCSharp.toSymbolicTy τ₀).hasBorrows = Bool.false := by
      simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]) :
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
      obtain ⟨ℓ_pl, rfl⟩ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_shr_plain hnb₀ htm₀
      have hplain₁ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_plain hnb₁ htm₁
      simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hshr
      rw [LLBCSharp.IrisWP.llbcShrLeaves_eq_nil_of_hasBorrows_false hnb₁, List.append_nil] at hshr
      obtain ⟨⟨ρ_s, ℓ_s, F_in, v₀_in⟩, hx_shr, hr_eq, hℓ_eq, hshr_plain, hv₀_sz⟩ :=
        shrTokMatch_singleton_inv hshr hnb₀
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
                    LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                      (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) (x₀, x₁)))
                      (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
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

/-! ### Instance-Clean v2 `ExternFnBodySound` Entry Combinators (`'` and `_fSem_`) -/

/-- Instance-clean nullary `ExternFnBodySound` entry combinator (uses `@[reducible] linkedProgGS`). -/
theorem externFnBodySound_nullary' {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [base : LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [] := by rfl)
    (hpl_params : ef.plDecl.params = [] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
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
              LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) ()))
                (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
              (retBlock ↦sz ef.plDecl.retSz) -∗
              (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
              PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
              LLBC.Iris.LWP γt
                (PL.Iris.Expr.callWrap localBlocks' retBlock ef.plDecl.retSz
                  (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                  lp.toSymbolicProg i)) :
    ExternFnBodySound st MSpecs lp ef :=
  externFnBodySound_nullary hfind_sem hsem hparam hpl_params hbody

/-- Instance-clean unary plain-argument `ExternFnBodySound` entry combinator. -/
theorem externFnBodySound_unary_plain' {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [base : LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    {p_name : LLBC.Var} {τ_in : LLBC.Ty} {pl_p : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [(p_name, τ_in)] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy τ_in).hasBorrows = Bool.false := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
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
                LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) x))
                  (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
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
    ExternFnBodySound st MSpecs lp ef :=
  externFnBodySound_unary_plain hfind_sem hsem hparam hnb hpl_params hbody

/-- Instance-clean unary `&'ρ mut τ_in` `ExternFnBodySound` entry combinator. -/
theorem externFnBodySound_unary_mut' {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [base : LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    {p_name : LLBC.Var} {ρ : LLBC.RegionVar} {τ_in : LLBC.Ty} {pl_p : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [(p_name, .refMut ρ τ_in)] := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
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
                LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) x))
                  (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
                (retBlock ↦sz ef.plDecl.retSz) -∗
                (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                (b_p ↦sz 1) -∗
                (⟨b_p, 0⟩ ↦slice [.ptr a]) -∗
                PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (b_p :: localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i))
    (hnb_in : (LLBCSharp.toSymbolicTy τ_in).hasBorrows = Bool.false := by
      simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]) :
    ExternFnBodySound st MSpecs lp ef :=
  externFnBodySound_unary_mut hfind_sem hsem hparam hpl_params hbody hnb_in

/-- Instance-clean unary `&'ρ τ_in` `ExternFnBodySound` entry combinator. -/
theorem externFnBodySound_unary_shr' {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [base : LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    {p_name : LLBC.Var} {ρ : LLBC.RegionVar} {τ_in : LLBC.Ty} {pl_p : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [(p_name, .ref ρ τ_in)] := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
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
                LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) x))
                  (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
                (retBlock ↦sz ef.plDecl.retSz) -∗
                (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                (b_p ↦sz 1) -∗
                (⟨b_p, 0⟩ ↦slice [.ptr a]) -∗
                PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (b_p :: localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i))
    (hnb_in : (LLBCSharp.toSymbolicTy τ_in).hasBorrows = Bool.false := by
      simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]) :
    ExternFnBodySound st MSpecs lp ef :=
  externFnBodySound_unary_shr hfind_sem hsem hparam hpl_params hbody hnb_in

/-- Instance-clean binary plain × plain `ExternFnBodySound` entry combinator. -/
theorem externFnBodySound_binary_plain_plain' {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [base : LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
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
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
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
                LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) (x₀, x₁)))
                  (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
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
    ExternFnBodySound st MSpecs lp ef :=
  externFnBodySound_binary_plain_plain hfind_sem hsem hparam hnb₀ hnb₁ hpl_params hbody

/-- Instance-clean binary `(&'ρ mut τ₀) × τ₁` `ExternFnBodySound` entry combinator. -/
theorem externFnBodySound_binary_mut_plain' {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [base : LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    {p₀ p₁ : LLBC.Var} {ρ : LLBC.RegionVar} {τ₀ τ₁ : LLBC.Ty} {pl_p₀ pl_p₁ : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [(p₀, .refMut ρ τ₀), (p₁, τ₁)] := by rfl)
    (hnb₁ : (LLBCSharp.toSymbolicTy τ₁).hasBorrows = Bool.false := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p₀, pl_p₁] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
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
                LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) (x₀, x₁)))
                  (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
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
                    lp.toSymbolicProg i))
    (hnb₀ : (LLBCSharp.toSymbolicTy τ₀).hasBorrows = Bool.false := by
      simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]) :
    ExternFnBodySound st MSpecs lp ef :=
  externFnBodySound_binary_mut_plain hfind_sem hsem hparam hnb₁ hpl_params hbody hnb₀

/-- Instance-clean binary `(&'ρ τ₀) × τ₁` `ExternFnBodySound` entry combinator. -/
theorem externFnBodySound_binary_shr_plain' {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [base : LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    {p₀ p₁ : LLBC.Var} {ρ : LLBC.RegionVar} {τ₀ τ₁ : LLBC.Ty} {pl_p₀ pl_p₁ : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [(p₀, .ref ρ τ₀), (p₁, τ₁)] := by rfl)
    (hnb₁ : (LLBCSharp.toSymbolicTy τ₁).hasBorrows = Bool.false := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p₀, pl_p₁] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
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
                LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) (x₀, x₁)))
                  (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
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
                    lp.toSymbolicProg i))
    (hnb₀ : (LLBCSharp.toSymbolicTy τ₀).hasBorrows = Bool.false := by
      simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]) :
    ExternFnBodySound st MSpecs lp ef :=
  externFnBodySound_binary_shr_plain hfind_sem hsem hparam hnb₁ hpl_params hbody hnb₀

/-! ### Cast-Free `fSem`-Based Entry Combinators (`externFnBodySound_fSem_*`) -/

/-- Nullary `fSem`-based `ExternFnBodySound` entry combinator (no `cast` on arguments). -/
theorem externFnBodySound_fSem_nullary {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [base : LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hparam : ef.sig.params = [] := by rfl)
    (hpl_params : ef.plDecl.params = [] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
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
              LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E i.Φ_fail (ef.fSem []) i.Ψ_itree -∗
              (retBlock ↦sz ef.plDecl.retSz) -∗
              (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
              PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
              LLBC.Iris.LWP γt
                (PL.Iris.Expr.callWrap localBlocks' retBlock ef.plDecl.retSz
                  (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                  lp.toSymbolicProg i)) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fSem (ef := ef) hfind_sem ?_
  intro instGS γt E hsub i hi_fn hi_fd hl_llbc hl_hvs _ hshr
  letI : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp
  have hlen_pls : i.arg_pls.length = 0 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  have hpls_nil : i.arg_pls = [] := List.eq_nil_of_length_eq_zero hlen_pls
  have hllbc_nil : i.arg_llbcs = [] := List.eq_nil_of_length_eq_zero (by simpa [hparam] using hl_llbc)
  have hhvs_nil : i.arg_hvs = [] := List.eq_nil_of_length_eq_zero (by simpa [hparam] using hl_hvs)
  have hshr_nil : i.shrArgs = [] := by
    rw [hllbc_nil, hhvs_nil] at hshr
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using hshr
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
  rw [hhvs_nil]
  iintro Hwp
  iapply (hbody γt E hsub i hi_fn hi_fd hpls_nil hllbc_nil hhvs_nil hshr_nil
    calleeEnv localBlocks' retBlock hlen_lb henv') $$
    Hprog Hall Hwp Hret_sz Hret_sl Hblocks

/-- Unary plain-argument `fSem`-based `ExternFnBodySound` entry combinator. -/
theorem externFnBodySound_fSem_unary_plain {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [base : LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {p_name : LLBC.Var} {τ_in : LLBC.Ty} {pl_p : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hparam : ef.sig.params = [(p_name, τ_in)] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy τ_in).hasBorrows = Bool.false := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (hv_in : LLBCSharp.DataVal) (vs_in : PL.PLVal) (v_in_llbc : LLBC.Val),
            i.arg_pls = [vs_in] →
            i.arg_llbcs = [v_in_llbc] →
            i.arg_hvs = [hv_in] →
            i.shrArgs = [] →
            LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ_in) v_in_llbc hv_in →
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
                LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E i.Φ_fail (ef.fSem [hv_in]) i.Ψ_itree -∗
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
  refine externFnBodySound_of_fSem (ef := ef) hfind_sem ?_
  intro instGS γt E hsub i hi_fn hi_fd hl_llbc hl_hvs htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  obtain ⟨vs_in, hvs_in⟩ := list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_in_llbc, hv_in_llbc⟩ := list_exists_1_of_len_eq (by simpa [hparam] using hl_llbc)
  obtain ⟨hv_in, hhvs_eq⟩ := list_exists_1_of_len_eq (by simpa [hparam] using hl_hvs)
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, hparam, List.map, List.zip_cons_cons,
    List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    have hplain := LLBCSharp.IrisWP.TyMatchesLLBC.inv_plain hnb htm₀
    have hshr_nil : i.shrArgs = [] := shrTokMatch_of_hasBorrows_false hnb hshr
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
    icases _root_.Iris.BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown0⟩, _⟩
    irevert Hblocks
    simp only [List.cons_append, List.nil_append]
    rw [PL.Iris.ownBlocks_cons]
    iintro ⟨Hbp_sz, Hbp_sl, Hloc⟩
    irevert Hwp; rw [hhvs_eq]; iintro Hwp
    iapply (hbody γt E hsub i hi_fn hi_fd hv_in vs_in v_in_llbc hvs_in hv_in_llbc hhvs_eq hshr_nil
      hplain calleeEnv b_p localBlocks' retBlock hlen_lb henv') $$
      Hprog Hall Hown0 Hwp Hret_sz Hret_sl Hbp_sz Hbp_sl Hloc

/-- Unary `&'ρ mut τ_in` `fSem`-based `ExternFnBodySound` entry combinator. -/
theorem externFnBodySound_fSem_unary_mut {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [base : LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {p_name : LLBC.Var} {ρ : LLBC.RegionVar} {τ_in : LLBC.Ty} {pl_p : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hparam : ef.sig.params = [(p_name, .refMut ρ τ_in)] := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (hv_in : LLBCSharp.DataVal) (ℓ_pl : LLBC.Loan) (v_in : LLBC.Val) (a : PL.Addr),
            i.arg_pls = [[.ptr a]] →
            i.arg_llbcs = [.borrowMut ℓ_pl v_in] →
            i.arg_hvs = [hv_in] →
            i.shrArgs = [] →
            LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ_in) v_in hv_in →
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
                LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E i.Φ_fail (ef.fSem [hv_in]) i.Ψ_itree -∗
                (retBlock ↦sz ef.plDecl.retSz) -∗
                (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                (b_p ↦sz 1) -∗
                (⟨b_p, 0⟩ ↦slice [.ptr a]) -∗
                PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (b_p :: localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i))
    (hnb_in : (LLBCSharp.toSymbolicTy τ_in).hasBorrows = Bool.false := by
      simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fSem (ef := ef) hfind_sem ?_
  intro instGS γt E hsub i hi_fn hi_fd hl_llbc hl_hvs htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  obtain ⟨vs_in, hvs_in⟩ := list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_in_llbc, hv_in_llbc⟩ := list_exists_1_of_len_eq (by simpa [hparam] using hl_llbc)
  obtain ⟨hv_in, hhvs_eq⟩ := list_exists_1_of_len_eq (by simpa [hparam] using hl_hvs)
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy, List.map,
    List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    obtain ⟨ℓ_pl, v_in, rfl, hplain_in⟩ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_mut_plain hnb_in htm₀
    have href_in := LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hnb_in
    simp only [LLBCSharp.IrisWP.llbcShrLeaves, href_in, Bool.false_eq_true, ↓reduceIte] at hshr
    have hshr_nil : i.shrArgs = [] := shrTokMatch_nil_eq hshr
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
    icases _root_.Iris.BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown0⟩, _⟩
    icases (ownVal_borrowMut_elim γt ℓ_pl v_in vs_in) $$ Hown0 with ⟨%a, #Haddr, %hvs_eq, Hcells⟩
    subst hvs_eq
    irevert Hblocks
    simp only [List.cons_append, List.nil_append]
    rw [PL.Iris.ownBlocks_cons]
    iintro ⟨Hbp_sz, Hbp_sl, Hloc⟩
    irevert Hwp; rw [hhvs_eq]; iintro Hwp
    iapply (hbody γt E hsub i hi_fn hi_fd hv_in ℓ_pl v_in a hvs_in hv_in_llbc hhvs_eq hshr_nil
      hplain_in calleeEnv b_p localBlocks' retBlock hlen_lb henv') $$
      Hprog Hall Haddr Hcells Hwp Hret_sz Hret_sl Hbp_sz Hbp_sl Hloc

/-- Unary `&'ρ τ_in` `fSem`-based `ExternFnBodySound` entry combinator. -/
theorem externFnBodySound_fSem_unary_shr {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [base : LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {p_name : LLBC.Var} {ρ : LLBC.RegionVar} {τ_in : LLBC.Ty} {pl_p : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hparam : ef.sig.params = [(p_name, .ref ρ τ_in)] := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (hv_in : LLBCSharp.DataVal) (ℓ_pl : LLBC.Loan) (F_in : LLBCSharp.IrisWP.PosFrac)
            (q : Qp) (v_in : LLBC.Val) (a : PL.Addr),
            i.arg_pls = [[.ptr a]] →
            i.arg_llbcs = [.borrowShr ℓ_pl] →
            i.arg_hvs = [hv_in] →
            i.shrArgs = [(ρ, ℓ_pl, F_in, v_in)] →
            LLBCSharp.IrisWP.ShrPlainValTy (LLBCSharp.toSymbolicTy τ_in) v_in hv_in →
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
                LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E i.Φ_fail (ef.fSem [hv_in]) i.Ψ_itree -∗
                (retBlock ↦sz ef.plDecl.retSz) -∗
                (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                (b_p ↦sz 1) -∗
                (⟨b_p, 0⟩ ↦slice [.ptr a]) -∗
                PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (b_p :: localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i))
    (hnb_in : (LLBCSharp.toSymbolicTy τ_in).hasBorrows = Bool.false := by
      simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fSem (ef := ef) hfind_sem ?_
  intro instGS γt E hsub i hi_fn hi_fd hl_llbc hl_hvs htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  obtain ⟨vs_in, hvs_in⟩ := list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_in_llbc, hv_in_llbc⟩ := list_exists_1_of_len_eq (by simpa [hparam] using hl_llbc)
  obtain ⟨hv_in, hhvs_eq⟩ := list_exists_1_of_len_eq (by simpa [hparam] using hl_hvs)
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy, List.map,
    List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    obtain ⟨ℓ_pl, rfl⟩ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_shr_plain hnb_in htm₀
    simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hshr
    obtain ⟨⟨ρ_s, ℓ_s, F_in, v_in⟩, hx_shr, hr_eq, hℓ_eq, hshr_plain, hv_sz⟩ :=
      shrTokMatch_singleton_inv hshr hnb_in
    dsimp only at hr_eq hℓ_eq hshr_plain hv_sz
    subst ρ_s; subst ℓ_s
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
    icases _root_.Iris.BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown0⟩, _⟩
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
    irevert Hwp; rw [hhvs_eq]; iintro Hwp
    iapply (hbody γt E hsub i hi_fn hi_fd hv_in ℓ_pl F_in q v_in a hvs_in hv_in_llbc hhvs_eq hx_shr
      hshr_plain hv_sz calleeEnv b_p localBlocks' retBlock hlen_lb henv') $$
      Hprog Hall Haddr Hshr_cells [Hrem] Hwp Hret_sz Hret_sl Hbp_sz Hbp_sl Hloc
    iintro Htok; iapply Hrem; unfold LLBC.Iris.shrLoanTok; iexact Htok

/-- Binary `(&'ρ mut τ₀) × τ₁` `fSem`-based `ExternFnBodySound` entry combinator. -/
theorem externFnBodySound_fSem_binary_mut_plain {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [base : LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {p₀ p₁ : LLBC.Var} {ρ : LLBC.RegionVar} {τ₀ τ₁ : LLBC.Ty} {pl_p₀ pl_p₁ : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hparam : ef.sig.params = [(p₀, .refMut ρ τ₀), (p₁, τ₁)] := by rfl)
    (hnb₁ : (LLBCSharp.toSymbolicTy τ₁).hasBorrows = Bool.false := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p₀, pl_p₁] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (hv₀ hv₁ : LLBCSharp.DataVal)
            (ℓ_pl : LLBC.Loan) (v₀_in : LLBC.Val) (a : PL.Addr)
            (vs₁ : PL.PLVal) (v₁_llbc : LLBC.Val),
            i.arg_pls = [[.ptr a], vs₁] →
            i.arg_llbcs = [.borrowMut ℓ_pl v₀_in, v₁_llbc] →
            i.arg_hvs = [hv₀, hv₁] →
            i.shrArgs = [] →
            LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ₀) v₀_in hv₀ →
            LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ₁) v₁_llbc hv₁ →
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
                LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E i.Φ_fail (ef.fSem [hv₀, hv₁]) i.Ψ_itree -∗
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
                    lp.toSymbolicProg i))
    (hnb₀ : (LLBCSharp.toSymbolicTy τ₀).hasBorrows = Bool.false := by
      simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fSem (ef := ef) hfind_sem ?_
  intro instGS γt E hsub i hi_fn hi_fd hl_llbc hl_hvs htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp
  have hlen_pls : i.arg_pls.length = 2 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  obtain ⟨vs₀, vs₁, hvs_in⟩ := list_exists_2_of_len_eq hlen_pls
  obtain ⟨v₀_llbc, v₁_llbc, hv_in_llbc⟩ :=
    list_exists_2_of_len_eq (by simpa [hparam] using hl_llbc)
  obtain ⟨hv₀, hv₁, hhvs_eq⟩ :=
    list_exists_2_of_len_eq (by simpa [hparam] using hl_hvs)
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy, List.map,
    List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ htm_rest =>
    cases htm_rest with
    | cons htm₁ _ =>
      obtain ⟨ℓ_pl, v₀_in, rfl, hplain₀⟩ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_mut_plain hnb₀ htm₀
      have hplain₁ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_plain hnb₁ htm₁
      have href₀ := LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hnb₀
      simp only [LLBCSharp.IrisWP.llbcShrLeaves, href₀, Bool.false_eq_true, ↓reduceIte,
        List.nil_append] at hshr
      have hshr_nil : i.shrArgs = [] := shrTokMatch_of_hasBorrows_false hnb₁ hshr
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
      icases _root_.Iris.BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown0⟩, Hargs⟩
      icases _root_.Iris.BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown1⟩, _⟩
      icases (ownVal_borrowMut_elim γt ℓ_pl v₀_in vs₀) $$ Hown0 with ⟨%a, #Haddr, %hvs_eq, Hcells⟩
      subst hvs_eq
      irevert Hblocks
      simp only [List.cons_append, List.nil_append]
      rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons]
      iintro ⟨Hb₀_sz, Hb₀_sl, Hb₁_sz, Hb₁_sl, Hloc⟩
      irevert Hwp; rw [hhvs_eq]; iintro Hwp
      iapply (hbody γt E hsub i hi_fn hi_fd hv₀ hv₁ ℓ_pl v₀_in a vs₁ v₁_llbc
        hvs_in hv_in_llbc hhvs_eq hshr_nil hplain₀ hplain₁
        calleeEnv b₀ b₁ localBlocks' retBlock hlen_lb henv') $$
        Hprog Hall Haddr Hcells Hown1 Hwp Hret_sz Hret_sl Hb₀_sz Hb₀_sl Hb₁_sz Hb₁_sl Hloc

/-- Binary `(&'ρ τ₀) × τ₁` `fSem`-based `ExternFnBodySound` entry combinator. -/
theorem externFnBodySound_fSem_binary_shr_plain {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [base : LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {p₀ p₁ : LLBC.Var} {ρ : LLBC.RegionVar} {τ₀ τ₁ : LLBC.Ty} {pl_p₀ pl_p₁ : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hparam : ef.sig.params = [(p₀, .ref ρ τ₀), (p₁, τ₁)] := by rfl)
    (hnb₁ : (LLBCSharp.toSymbolicTy τ₁).hasBorrows = Bool.false := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p₀, pl_p₁] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (hv₀ hv₁ : LLBCSharp.DataVal)
            (ℓ_pl : LLBC.Loan) (F_in : LLBCSharp.IrisWP.PosFrac)
            (q : Qp) (v₀_in : LLBC.Val) (a : PL.Addr)
            (vs₁ : PL.PLVal) (v₁_llbc : LLBC.Val),
            i.arg_pls = [[.ptr a], vs₁] →
            i.arg_llbcs = [.borrowShr ℓ_pl, v₁_llbc] →
            i.arg_hvs = [hv₀, hv₁] →
            i.shrArgs = [(ρ, ℓ_pl, F_in, v₀_in)] →
            LLBCSharp.IrisWP.ShrPlainValTy (LLBCSharp.toSymbolicTy τ₀) v₀_in hv₀ →
            v₀_in.sizeof = (LLBCSharp.toSymbolicTy τ₀).sizeof →
            LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ₁) v₁_llbc hv₁ →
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
                LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E i.Φ_fail (ef.fSem [hv₀, hv₁]) i.Ψ_itree -∗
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
                    lp.toSymbolicProg i))
    (hnb₀ : (LLBCSharp.toSymbolicTy τ₀).hasBorrows = Bool.false := by
      simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fSem (ef := ef) hfind_sem ?_
  intro instGS γt E hsub i hi_fn hi_fd hl_llbc hl_hvs htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp
  have hlen_pls : i.arg_pls.length = 2 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  obtain ⟨vs₀, vs₁, hvs_in⟩ := list_exists_2_of_len_eq hlen_pls
  obtain ⟨v₀_llbc, v₁_llbc, hv_in_llbc⟩ :=
    list_exists_2_of_len_eq (by simpa [hparam] using hl_llbc)
  obtain ⟨hv₀, hv₁, hhvs_eq⟩ :=
    list_exists_2_of_len_eq (by simpa [hparam] using hl_hvs)
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy, List.map,
    List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ htm_rest =>
    cases htm_rest with
    | cons htm₁ _ =>
      obtain ⟨ℓ_pl, rfl⟩ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_shr_plain hnb₀ htm₀
      have hplain₁ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_plain hnb₁ htm₁
      simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hshr
      rw [LLBCSharp.IrisWP.llbcShrLeaves_eq_nil_of_hasBorrows_false hnb₁, List.append_nil] at hshr
      obtain ⟨⟨ρ_s, ℓ_s, F_in, v₀_in⟩, hx_shr, hr_eq, hℓ_eq, hshr_plain, hv₀_sz⟩ :=
        shrTokMatch_singleton_inv hshr hnb₀
      dsimp only at hr_eq hℓ_eq hshr_plain hv₀_sz
      subst ρ_s; subst ℓ_s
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
      icases _root_.Iris.BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown0⟩, Hargs⟩
      icases _root_.Iris.BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown1⟩, _⟩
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
      irevert Hwp; rw [hhvs_eq]; iintro Hwp
      iapply (hbody γt E hsub i hi_fn hi_fd hv₀ hv₁ ℓ_pl F_in q v₀_in a vs₁ v₁_llbc
        hvs_in hv_in_llbc hhvs_eq hx_shr hshr_plain hv₀_sz hplain₁
        calleeEnv b₀ b₁ localBlocks' retBlock hlen_lb henv') $$
        Hprog Hall Haddr Hshr_cells [Hrem] Hown1 Hwp Hret_sz Hret_sl Hb₀_sz Hb₀_sl Hb₁_sz Hb₁_sl Hloc
      iintro Htok; iapply Hrem; unfold LLBC.Iris.shrLoanTok; iexact Htok

/-! ### Callee Frame Unpacking (`unpack_callee_frame` / `extern_vars`) -/

private def sanitizeVarIdent (s : String) : Name :=
  let cleaned := s.map fun c => if c.isAlphanum || c == '_' then c else '_'
  Name.mkSimple ("h_" ++ cleaned)

private partial def collectLookupPairs (e : Expr) : MetaM (List (Expr × Expr)) := do
  let e ← whnf e
  let e := e.consumeMData
  if e.isAppOfArity ``List.nil 1 then
    return []
  else if e.isAppOfArity ``List.cons 3 then
    let hd ← whnf (e.getArg! 1)
    let tl ← collectLookupPairs (e.getArg! 2)
    let hd := hd.consumeMData
    if hd.isAppOfArity ``Prod.mk 4 then
      return (hd.getArg! 2, hd.getArg! 3) :: tl
    else
      return tl
  else if e.isAppOfArity ``List.append 3 then
    let l1 ← collectLookupPairs (e.getArg! 1)
    let l2 ← collectLookupPairs (e.getArg! 2)
    return l1 ++ l2
  else
    return []

private def extractCalleeEnvLookups : TacticM Unit := do
  let g ← getMainGoal
  let lctx ← g.withContext getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← g.withContext do instantiateMVars decl.type
    let ty := ty.consumeMData
    if !ty.isForall then continue
    let body := ty.bindingBody!.consumeMData
    let some (_, _, rhs) := body.eq? | continue
    let rhs := rhs.consumeMData
    if rhs.isAppOfArity ``LeanDev.PL.lookupVarBlock 2 then
      let entriesExpr := rhs.getArg! 0
      let pairs ← g.withContext (collectLookupPairs entriesExpr)
      let henvId := mkIdent decl.userName
      for (vExpr, _bExpr) in pairs do
        let vWhnf ← g.withContext do whnf vExpr
        let hName ← match vWhnf.consumeMData with
          | .lit (.strVal s) => pure (sanitizeVarIdent s)
          | _ => pure (Name.mkSimple "h_var")
        let curG ← getMainGoal
        let alreadyExists := (← curG.withContext getLCtx).findFromUserName? hName |>.isSome
        if !alreadyExists then
          let hId := mkIdent hName
          let vStx ← curG.withContext (Term.exprToSyntax vWhnf)
          evalTactic (← `(tactic|
            try have $hId := by simpa [LeanDev.PL.lookupVarBlock] using $henvId $vStx))

private partial def collectExternDefHeads (e : Expr) (acc : Array Name := #[]) : Array Name :=
  let e := e.consumeMData
  if e.isAppOfArity ``LeanDev.ExternFun.plDecl 2 || e.isAppOfArity ``LeanDev.ExternFun.sig 2 then
    let ef := e.appArg!.consumeMData
    let acc := match ef.getAppFn with
      | .const nm _ => if acc.contains nm then acc else acc.push nm
      | _ => acc
    collectExternDefHeads ef acc
  else if e.isAppOfArity ``LeanDev.PL.FunDecl.retSz 1 ||
      e.isAppOfArity ``LeanDev.PL.FunDecl.locals 1 ||
      e.isAppOfArity ``LeanDev.PL.FunDecl.params 1 ||
      e.isAppOfArity ``LeanDev.PL.FunDecl.retVar 1 then
    let arg := e.appArg!.consumeMData
    let acc := match arg.getAppFn with
      | .const nm _ => if acc.contains nm then acc else acc.push nm
      | _ => acc
    collectExternDefHeads arg acc
  else
    match e with
    | .proj structName _ s =>
      let acc :=
        if structName == ``LeanDev.ExternFun || structName == ``LeanDev.PL.FunDecl then
          match s.consumeMData.getAppFn with
          | .const nm _ => if acc.contains nm then acc else acc.push nm
          | _ => acc
        else acc
      collectExternDefHeads s acc
    | .app f a => collectExternDefHeads a (collectExternDefHeads f acc)
    | .lam _ t b _ => collectExternDefHeads b (collectExternDefHeads t acc)
    | .forallE _ t b _ => collectExternDefHeads b (collectExternDefHeads t acc)
    | .letE _ t v b _ =>
      collectExternDefHeads b (collectExternDefHeads v (collectExternDefHeads t acc))
    | _ => acc

private def dsimpUnfoldNamesEverywhere (names : Array Name) : TacticM Unit := do
  if names.isEmpty then return
  try
    let g ← getMainGoal
    let g' ← g.withContext do
      let mut thms : Meta.SimpTheorems := {}
      for nm in names do
        try
          thms ← thms.addDeclToUnfold nm
        catch _ => pure ()
      let defaultCtx ← Meta.Simp.Context.mkDefault
      let ctx := defaultCtx.setSimpTheorems #[thms]
      let fvars := (← getLCtx).getFVarIds
      let (res?, _) ← Meta.dsimpGoal g ctx (simplifyTarget := true) (fvarIdsToSimp := fvars)
      pure res?
    match g' with
    | some gNew => replaceMainGoal [gNew]
    | none => replaceMainGoal []
  catch _ => pure ()

private def unpackCalleeFrameCore : TacticM Unit := do
  -- Unfold user-defined `ExternFun` / `PL.FunDecl` defs appearing in `ef.plDecl.*`
  for _ in [:3] do
    let gCur ← getMainGoal
    let heads ← gCur.withContext do
      let mut hs := collectExternDefHeads (← instantiateMVars (← gCur.getType))
      for decl in (← getLCtx) do
        if !decl.isImplementationDetail then
          hs := collectExternDefHeads (← instantiateMVars decl.type) hs
      pure hs
    let unfoldNames := heads.push ``LeanDev.ExternFun.ofFnLean
      |>.push ``LeanDev.ExternFun.ofFnLeanPanic
      |>.push ``LeanDev.ExternFun.plDecl
      |>.push ``LeanDev.ExternFun.sig
      |>.push ``LeanDev.PL.FunDecl.retSz
      |>.push ``LeanDev.PL.FunDecl.locals
      |>.push ``LeanDev.PL.FunDecl.params
      |>.push ``LeanDev.PL.FunDecl.retVar
    dsimpUnfoldNamesEverywhere unfoldNames
  evalTactic (← `(tactic| unpack_len_lists))
  evalTactic (← `(tactic|
    try simp only [List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right,
      List.cons_append, List.nil_append, List.append_nil,
      List.map_cons, List.map_nil,
      List.replicate_succ, List.replicate_zero] at *))
  extractCalleeEnvLookups
  for _ in [:8] do
    let g ← getMainGoal
    if (parseIrisGoal? (← g.withContext do instantiateMVars (← g.getType))).isNone then break
    let split ← splitAllOwnBlocks
    if !split then break

/-- Destruct `localBlocks'`, split any `PL.Iris.ownBlocks` in the Iris ProofMode context into
    individual `b_i ↦sz ...` and `⟨b_i, 0⟩ ↦slice ...`, and materialize `h_<v> : calleeEnv "<v>" = some b_<v>`
    for every parameter, local, and `retVar`. -/
elab "unpack_callee_frame" : tactic => unpackCalleeFrameCore

/-- Alias for `unpack_callee_frame`. -/
elab "extern_vars" : tactic => unpackCalleeFrameCore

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
    (|={E}=> i.Ψ_itree (.inl (hv_ret, []))) -∗
    ([∗list] p ∈ i.fd.regions.zip (i.fd.regions.map fun _ => (LLBCSharp.IrisWP.unitBackITree : LLBCSharp.BackClosure Eff)),
      if i.fd.hasProjSig = Bool.true then
        LLBCSharp.IrisWP.ConcreteAbsInterpProjG γt E p.1
          (LLBCSharp.IrisWP.llbcLoansAt p.1 i.fd.retTy v_ret_llbc)
          (LLBCSharp.IrisWP.llbcMutProjSlotsAt p.1 i.fd.retTy v_ret_llbc)
          (LLBCSharp.IrisWP.adtShrSlotsAt p.1 i.fd.retTy v_ret_llbc)
          (LLBCSharp.IrisWP.llbcBorrowsOutListAt p.1 i.fd.params i.arg_llbcs)
          ((i.fd.params.zip i.arg_llbcs).flatMap fun q => LLBCSharp.IrisWP.llbcMutProjSlotsAt p.1 q.1.2 q.2)
          ((i.fd.params.zip i.arg_llbcs).flatMap fun q => LLBCSharp.IrisWP.adtShrSlotsAt p.1 q.1.2 q.2)
          (LLBCSharp.IrisWP.shrTokAt p.1 []) (LLBCSharp.IrisWP.shrTokAt p.1 i.shrArgs) p.2 (!i.fd.emitBack)
      else
        LLBCSharp.IrisWP.ConcreteAbsInterpG γt E
          (LLBCSharp.IrisWP.llbcLoansAt p.1 i.fd.retTy v_ret_llbc)
          ((i.fd.params.zip i.arg_llbcs).flatMap fun q => LLBCSharp.IrisWP.llbcLoansAt p.1 q.1.2 q.2)
          (LLBCSharp.IrisWP.shrTokAt p.1 []) (LLBCSharp.IrisWP.shrTokAt p.1 i.shrArgs) p.2 (!i.fd.emitBack)) -∗
    LLBCSharp.IrisWP.funSpecPost γt E i (.val vs_ret) := by
  iintro Hown HΨ Habs
  have hno_ns : i.fd.hasNonStaticMutSignature = Bool.false :=
    hasNonStaticMutSignature_false_of_hasMutSignature_false hno_mut
  unfold LLBCSharp.IrisWP.funSpecPost
  simp only [hno_ns, Bool.false_eq_true, ↓reduceIte]
  iexists v_ret_llbc, hv_ret, [], []
  isplitl []
  · ipureintro
    refine ⟨hlen_vs, his_llbc, hno_loan, hlen_v, htm, rfl, ?_⟩
    rw [hshr_empty]; exact .nil
  iframe Hown HΨ Habs
  dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]
  ipureintro; trivial

/-- Discharge `funSpecPost γt E i (.val vs_ret)` for single-region (`regions = [ρ]`,
    `hasNonStaticMutSignature = Bool.true`) mutable or pointer-converting functions (`shrRets = []`). -/
theorem extern_post_mut_0 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {prog : LLBCSharp.Prog}
    {i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    {vs_ret : PL.PLVal} {ρ : LLBCSharp.RegionVar}
    (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal) (v_back : LLBCSharp.BackClosure Eff)
    (hregs : i.fd.regions = [ρ])
    (hmut : i.fd.hasNonStaticMutSignature = Bool.true)
    (hlen_vs : vs_ret.length = i.fd.retTy.sizeof)
    (his_llbc : v_ret_llbc.isLLBC = Bool.true)
    (hno_loan : v_ret_llbc.hasOuterLoan = Bool.false)
    (hlen_v : v_ret_llbc.sizeof = i.fd.retTy.sizeof)
    (htm : LLBCSharp.IrisWP.TyMatchesLLBC i.fd.retTy v_ret_llbc hv_ret)
    (hshr_empty : LLBCSharp.IrisWP.llbcShrLeaves i.fd.retTy v_ret_llbc hv_ret = [] := by rfl)
    (hno_proj : i.fd.hasProjSig = Bool.false := by
      simp_all [LLBC.FunSig.toSymbolicStub, ExternFun.ofFnLean, ExternFun.ofFnLeanPanic,
        LLBCSharp.FunDecl.hasProjSig,
        LLBCSharp.Ty.hasProjTy, LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false,
        LLBCSharp.Ty.hasBorrows, LLBCSharp.toSymbolicTy]) :
    LLBC.Iris.ownVal γt v_ret_llbc vs_ret -∗
    (|={E}=> i.Ψ_itree (.inl (hv_ret, [v_back]))) -∗
    LLBCSharp.IrisWP.ConcreteAbsInterpG γt E
      (LLBCSharp.IrisWP.llbcLoansAt ρ i.fd.retTy v_ret_llbc)
      ((i.fd.params.zip i.arg_llbcs).flatMap fun q => LLBCSharp.IrisWP.llbcLoansAt ρ q.1.2 q.2)
      [] (LLBCSharp.IrisWP.shrTokAt ρ i.shrArgs) v_back (!i.fd.emitBack) -∗
    LLBCSharp.IrisWP.funSpecPost γt E i (.val vs_ret) := by
  iintro Hown HΨ Habs
  unfold LLBCSharp.IrisWP.funSpecPost
  simp only [hmut, hregs, hno_proj, Bool.false_eq_true, ↓reduceIte]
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
    `hasNonStaticMutSignature = Bool.true`) functions returning a shared borrow `&'ρ T` (`shrRets = [(ρ, ℓ_ret, F_ret, u_shr)]`). -/
theorem extern_post_shr_0 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {prog : LLBCSharp.Prog}
    {i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    {vs_ret : PL.PLVal} {ρ : LLBCSharp.RegionVar}
    (ℓ_ret : LLBC.Loan) (F_ret : LLBCSharp.IrisWP.PosFrac) (u_shr : LLBC.Val)
    (hv_ret : LLBCSharp.DataVal) (v_back : LLBCSharp.BackClosure Eff)
    (hregs : i.fd.regions = [ρ])
    (hmut : i.fd.hasNonStaticMutSignature = Bool.true)
    (hlen_vs : vs_ret.length = i.fd.retTy.sizeof)
    (htm : LLBCSharp.IrisWP.TyMatchesLLBC i.fd.retTy (.borrowShr ℓ_ret) hv_ret)
    (hshr_match : LLBCSharp.IrisWP.ShrTokMatch [(ρ, ℓ_ret, F_ret, u_shr)]
      (LLBCSharp.IrisWP.llbcShrLeaves i.fd.retTy (.borrowShr ℓ_ret) hv_ret))
    (hno_proj : i.fd.hasProjSig = Bool.false := by
      simp_all [LLBC.FunSig.toSymbolicStub, ExternFun.ofFnLean, ExternFun.ofFnLeanPanic,
        LLBCSharp.FunDecl.hasProjSig,
        LLBCSharp.Ty.hasProjTy, LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false,
        LLBCSharp.Ty.hasBorrows, LLBCSharp.toSymbolicTy]) :
    LLBC.Iris.ownVal γt (.borrowShr ℓ_ret) vs_ret -∗
    LLBCSharp.IrisWP.rawShrTokBag γt [(ℓ_ret, F_ret.toShrFrac, u_shr)] -∗
    (|={E}=> i.Ψ_itree (.inl (hv_ret, [v_back]))) -∗
    LLBCSharp.IrisWP.ConcreteAbsInterpG γt E
      (LLBCSharp.IrisWP.llbcLoansAt ρ i.fd.retTy (.borrowShr ℓ_ret))
      ((i.fd.params.zip i.arg_llbcs).flatMap fun q => LLBCSharp.IrisWP.llbcLoansAt ρ q.1.2 q.2)
      [(ℓ_ret, F_ret.toShrFrac, u_shr)] (LLBCSharp.IrisWP.shrTokAt ρ i.shrArgs) v_back (!i.fd.emitBack) -∗
    LLBCSharp.IrisWP.funSpecPost γt E i (.val vs_ret) := by
  iintro Hown Htok HΨ Habs
  unfold LLBCSharp.IrisWP.funSpecPost
  simp only [hmut, hregs, hno_proj, Bool.false_eq_true, ↓reduceIte]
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

/-- Smart-default wrapper for `extern_post_plain` automatically discharging `hno_mut`, `hlen_vs`,
    `his_llbc`, `hno_loan`, `hlen_v`, and `hshr_empty`. -/
theorem extern_post_plain' {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {prog : LLBCSharp.Prog}
    {i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    {vs_ret : PL.PLVal} (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal)
    (htm : LLBCSharp.IrisWP.TyMatchesLLBC i.fd.retTy v_ret_llbc hv_ret)
    (hno_mut : i.fd.hasMutSignature = Bool.false := by
      simp_all [LLBC.FunSig.toSymbolicStub, ExternFun.ofFnLean, ExternFun.ofFnLeanPanic,
        LLBCSharp.toSymbolicTy,
        LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows])
    (hlen_vs : vs_ret.length = i.fd.retTy.sizeof := by
      simp_all [LLBC.FunSig.toSymbolicStub, ExternFun.ofFnLean, ExternFun.ofFnLeanPanic,
        LLBCSharp.toSymbolicTy,
        LLBCSharp.Ty.sizeof]; try omega)
    (his_llbc : v_ret_llbc.isLLBC = Bool.true := by rfl)
    (hno_loan : v_ret_llbc.hasOuterLoan = Bool.false := by rfl)
    (hlen_v : v_ret_llbc.sizeof = i.fd.retTy.sizeof := by
      simp_all [LLBC.FunSig.toSymbolicStub, ExternFun.ofFnLean, ExternFun.ofFnLeanPanic,
        LLBCSharp.toSymbolicTy,
        LLBC.Val.sizeof, LLBCSharp.Ty.sizeof]; try omega)
    (hshr_empty : LLBCSharp.IrisWP.llbcShrLeaves i.fd.retTy v_ret_llbc hv_ret = [] := by
      simp_all [LLBC.FunSig.toSymbolicStub, ExternFun.ofFnLean, ExternFun.ofFnLeanPanic,
        LLBCSharp.toSymbolicTy,
        LLBCSharp.IrisWP.llbcShrLeaves]) :
    LLBC.Iris.ownVal γt v_ret_llbc vs_ret -∗
    (|={E}=> i.Ψ_itree (.inl (hv_ret, []))) -∗
    ([∗list] p ∈ i.fd.regions.zip (i.fd.regions.map fun _ => (LLBCSharp.IrisWP.unitBackITree : LLBCSharp.BackClosure Eff)),
      if i.fd.hasProjSig = Bool.true then
        LLBCSharp.IrisWP.ConcreteAbsInterpProjG γt E p.1
          (LLBCSharp.IrisWP.llbcLoansAt p.1 i.fd.retTy v_ret_llbc)
          (LLBCSharp.IrisWP.llbcMutProjSlotsAt p.1 i.fd.retTy v_ret_llbc)
          (LLBCSharp.IrisWP.adtShrSlotsAt p.1 i.fd.retTy v_ret_llbc)
          (LLBCSharp.IrisWP.llbcBorrowsOutListAt p.1 i.fd.params i.arg_llbcs)
          ((i.fd.params.zip i.arg_llbcs).flatMap fun q => LLBCSharp.IrisWP.llbcMutProjSlotsAt p.1 q.1.2 q.2)
          ((i.fd.params.zip i.arg_llbcs).flatMap fun q => LLBCSharp.IrisWP.adtShrSlotsAt p.1 q.1.2 q.2)
          (LLBCSharp.IrisWP.shrTokAt p.1 []) (LLBCSharp.IrisWP.shrTokAt p.1 i.shrArgs) p.2 (!i.fd.emitBack)
      else
        LLBCSharp.IrisWP.ConcreteAbsInterpG γt E
          (LLBCSharp.IrisWP.llbcLoansAt p.1 i.fd.retTy v_ret_llbc)
          ((i.fd.params.zip i.arg_llbcs).flatMap fun q => LLBCSharp.IrisWP.llbcLoansAt p.1 q.1.2 q.2)
          (LLBCSharp.IrisWP.shrTokAt p.1 []) (LLBCSharp.IrisWP.shrTokAt p.1 i.shrArgs) p.2 (!i.fd.emitBack)) -∗
    LLBCSharp.IrisWP.funSpecPost γt E i (.val vs_ret) :=
  extern_post_plain v_ret_llbc hv_ret hno_mut hlen_vs his_llbc hno_loan hlen_v htm hshr_empty

/-- Smart-default wrapper for `extern_post_mut_0` automatically discharging `hregs`, `hmut`,
    `hlen_vs`, `his_llbc`, `hno_loan`, `hlen_v`, and `hshr_empty`. -/
theorem extern_post_mut_0' {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {prog : LLBCSharp.Prog}
    {i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    {vs_ret : PL.PLVal} {ρ : LLBCSharp.RegionVar}
    (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal) (v_back : LLBCSharp.BackClosure Eff)
    (htm : LLBCSharp.IrisWP.TyMatchesLLBC i.fd.retTy v_ret_llbc hv_ret)
    (hregs : i.fd.regions = [ρ] := by
      simp_all [LLBC.FunSig.toSymbolicStub, ExternFun.ofFnLean, ExternFun.ofFnLeanPanic])
    (hmut : i.fd.hasNonStaticMutSignature = Bool.true := by
      simp_all [LLBC.FunSig.toSymbolicStub, ExternFun.ofFnLean, ExternFun.ofFnLeanPanic,
        LLBCSharp.toSymbolicTy,
        LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.Ty.hasNonStaticMutBorrows];
      try decide)
    (hlen_vs : vs_ret.length = i.fd.retTy.sizeof := by
      simp_all [LLBC.FunSig.toSymbolicStub, ExternFun.ofFnLean, ExternFun.ofFnLeanPanic,
        LLBCSharp.toSymbolicTy,
        LLBCSharp.Ty.sizeof]; try omega)
    (his_llbc : v_ret_llbc.isLLBC = Bool.true := by rfl)
    (hno_loan : v_ret_llbc.hasOuterLoan = Bool.false := by rfl)
    (hlen_v : v_ret_llbc.sizeof = i.fd.retTy.sizeof := by
      simp_all [LLBC.FunSig.toSymbolicStub, ExternFun.ofFnLean, ExternFun.ofFnLeanPanic,
        LLBCSharp.toSymbolicTy,
        LLBC.Val.sizeof, LLBCSharp.Ty.sizeof]; try omega)
    (hshr_empty : LLBCSharp.IrisWP.llbcShrLeaves i.fd.retTy v_ret_llbc hv_ret = [] := by
      simp_all [LLBC.FunSig.toSymbolicStub, ExternFun.ofFnLean, ExternFun.ofFnLeanPanic,
        LLBCSharp.toSymbolicTy,
        LLBCSharp.IrisWP.llbcShrLeaves])
    (hno_proj : i.fd.hasProjSig = Bool.false := by
      simp_all [LLBC.FunSig.toSymbolicStub, ExternFun.ofFnLean, ExternFun.ofFnLeanPanic,
        LLBCSharp.FunDecl.hasProjSig,
        LLBCSharp.Ty.hasProjTy, LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false,
        LLBCSharp.Ty.hasBorrows, LLBCSharp.toSymbolicTy]) :
    LLBC.Iris.ownVal γt v_ret_llbc vs_ret -∗
    (|={E}=> i.Ψ_itree (.inl (hv_ret, [v_back]))) -∗
    LLBCSharp.IrisWP.ConcreteAbsInterpG γt E
      (LLBCSharp.IrisWP.llbcLoansAt ρ i.fd.retTy v_ret_llbc)
      ((i.fd.params.zip i.arg_llbcs).flatMap fun q => LLBCSharp.IrisWP.llbcLoansAt ρ q.1.2 q.2)
      [] (LLBCSharp.IrisWP.shrTokAt ρ i.shrArgs) v_back (!i.fd.emitBack) -∗
    LLBCSharp.IrisWP.funSpecPost γt E i (.val vs_ret) :=
  extern_post_mut_0 v_ret_llbc hv_ret v_back hregs hmut hlen_vs his_llbc hno_loan hlen_v htm hshr_empty hno_proj

/-- Smart-default wrapper for `extern_post_shr_0` automatically discharging `hregs`, `hmut`,
    and `hlen_vs`. -/
theorem extern_post_shr_0' {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {prog : LLBCSharp.Prog}
    {i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    {vs_ret : PL.PLVal} {ρ : LLBCSharp.RegionVar}
    (ℓ_ret : LLBC.Loan) (F_ret : LLBCSharp.IrisWP.PosFrac) (u_shr : LLBC.Val)
    (hv_ret : LLBCSharp.DataVal) (v_back : LLBCSharp.BackClosure Eff)
    (htm : LLBCSharp.IrisWP.TyMatchesLLBC i.fd.retTy (.borrowShr ℓ_ret) hv_ret)
    (hshr_match : LLBCSharp.IrisWP.ShrTokMatch [(ρ, ℓ_ret, F_ret, u_shr)]
      (LLBCSharp.IrisWP.llbcShrLeaves i.fd.retTy (.borrowShr ℓ_ret) hv_ret))
    (hregs : i.fd.regions = [ρ] := by
      simp_all [LLBC.FunSig.toSymbolicStub, ExternFun.ofFnLean, ExternFun.ofFnLeanPanic])
    (hmut : i.fd.hasNonStaticMutSignature = Bool.true := by
      simp_all [LLBC.FunSig.toSymbolicStub, ExternFun.ofFnLean, ExternFun.ofFnLeanPanic,
        LLBCSharp.toSymbolicTy,
        LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.Ty.hasNonStaticMutBorrows];
      try decide)
    (hlen_vs : vs_ret.length = i.fd.retTy.sizeof := by
      simp_all [LLBC.FunSig.toSymbolicStub, ExternFun.ofFnLean, ExternFun.ofFnLeanPanic,
        LLBCSharp.toSymbolicTy,
        LLBCSharp.Ty.sizeof]; try omega)
    (hno_proj : i.fd.hasProjSig = Bool.false := by
      simp_all [LLBC.FunSig.toSymbolicStub, ExternFun.ofFnLean, ExternFun.ofFnLeanPanic,
        LLBCSharp.FunDecl.hasProjSig,
        LLBCSharp.Ty.hasProjTy, LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false,
        LLBCSharp.Ty.hasBorrows, LLBCSharp.toSymbolicTy]) :
    LLBC.Iris.ownVal γt (.borrowShr ℓ_ret) vs_ret -∗
    LLBCSharp.IrisWP.rawShrTokBag γt [(ℓ_ret, F_ret.toShrFrac, u_shr)] -∗
    (|={E}=> i.Ψ_itree (.inl (hv_ret, [v_back]))) -∗
    LLBCSharp.IrisWP.ConcreteAbsInterpG γt E
      (LLBCSharp.IrisWP.llbcLoansAt ρ i.fd.retTy (.borrowShr ℓ_ret))
      ((i.fd.params.zip i.arg_llbcs).flatMap fun q => LLBCSharp.IrisWP.llbcLoansAt ρ q.1.2 q.2)
      [(ℓ_ret, F_ret.toShrFrac, u_shr)] (LLBCSharp.IrisWP.shrTokAt ρ i.shrArgs) v_back (!i.fd.emitBack) -∗
    LLBCSharp.IrisWP.funSpecPost γt E i (.val vs_ret) :=
  extern_post_shr_0 ℓ_ret F_ret u_shr hv_ret v_back hregs hmut hlen_vs htm hshr_match hno_proj

private def isFunSpecIdxEq (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  match ty.eq? with
  | some (_, lhs, _) =>
    let lhs := lhs.consumeMData
    lhs.isAppOf ``LeanDev.LLBCSharp.IrisWP.FunSpecIdx.fd ||
    lhs.isAppOf ``LeanDev.LLBCSharp.IrisWP.FunSpecIdx.arg_llbcs ||
    lhs.isAppOf ``LeanDev.LLBCSharp.IrisWP.FunSpecIdx.shrArgs ||
    lhs.isAppOf ``LeanDev.LLBCSharp.IrisWP.FunSpecIdx.arg_hvs ||
    lhs.isAppOf ``LeanDev.LLBCSharp.IrisWP.FunSpecIdx.arg_pls ||
    lhs.isAppOf ``LeanDev.LLBCSharp.IrisWP.FunSpecIdx.fnName ||
    match lhs with
    | .proj structName _ _ => structName == ``LeanDev.LLBCSharp.IrisWP.FunSpecIdx
    | _ => false
  | none => false

private def isHasBorrowsFalseEq (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  match ty.eq? with
  | some (_, lhs, rhs) =>
    let lhs := lhs.consumeMData
    let rhs := rhs.consumeMData
    lhs.isAppOf ``LeanDev.LLBCSharp.Ty.hasBorrows && rhs.isConstOf ``Bool.false
  | none => false

private def simpAbsInterpCore : TacticM Unit := do
  let g ← getMainGoal
  let eqLems ← g.withContext do
    let mut arr : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[]
    for decl in (← getLCtx) do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      if isFunSpecIdxEq ty || isHasBorrowsFalseEq ty then
        let stx ← Term.exprToSyntax (mkFVar decl.fvarId)
        arr := arr.push (← `(Lean.Parser.Tactic.simpLemma| $stx:term))
    pure arr
  evalTactic (← `(tactic|
    try simp only [$eqLems,*, ExternFun.ofFnLean, ExternFun.ofFnLeanPanic,
      LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBCSharp.FunDecl.hasProjSig, LLBCSharp.Ty.hasProjTy,
      LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false, LLBCSharp.Ty.hasBorrows,
      LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      List.isEmpty_cons, List.isEmpty_nil, List.any_cons, List.any_nil,
      List.map_cons, List.map_nil, List.zip, List.zipWith_cons_cons, List.zipWith_nil_left,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.filter_cons, List.filter_nil, beq_self_eq_true, Bool.not_false, Bool.not_true,
      Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte]))
  evalTactic (← `(tactic|
    try dsimp only [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      List.map, List.zip, List.zipWith, List.flatMap, List.flatten, List.filter]))
  evalTactic (← `(tactic|
    try simp only [beq_self_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
      List.append_nil, List.nil_append]))

/-- Simplify `llbcLoansAt`, `shrTokAt`, and `fd`/`arg_llbcs`/`shrArgs` projections inside a
    `ConcreteAbsInterpG` goal. -/
elab "simp_abs_interp" : tactic => simpAbsInterpCore

private def containsConst (e : Expr) (nm : Name) : Bool :=
  (e.find? fun sub => sub.isConstOf nm).isSome

private def simpConcreteAbsInterpGoals : TacticM Unit := do
  let gs ← getGoals
  let mut newGoals : Array MVarId := #[]
  for g in gs do
    let isAbs ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      pure (containsConst ty ``LeanDev.LLBCSharp.IrisWP.ConcreteAbsInterpG ||
        containsConst ty ``LeanDev.LLBCSharp.IrisWP.ConcreteAbsInterpProjG)
    if isAbs then
      setGoals [g]
      try simpAbsInterpCore catch _ => pure ()
      newGoals := newGoals ++ (← getGoals).toArray
    else
      newGoals := newGoals.push g
  setGoals newGoals.toList

/-- Discharge `TyMatchesLLBC` / `OwnPlainValTy` goals without `constructor` ambiguity warnings. -/
macro "prove_ty_matches" : tactic =>
  `(tactic|
    repeat (first
      | rfl
      | assumption
      | (apply LeanDev.LLBCSharp.IrisWP.TyMatchesLLBC.pair)
      | (apply LeanDev.LLBCSharp.IrisWP.TyMatchesLLBC.mut; rfl)
      | (apply LeanDev.LLBCSharp.IrisWP.TyMatchesLLBC.shr; rfl)
      | (apply LeanDev.LLBCSharp.IrisWP.TyMatchesLLBC.plain; rfl)
      | (apply LeanDev.LLBCSharp.IrisWP.OwnPlainValTy.pair)
      | exact LeanDev.LLBCSharp.IrisWP.OwnPlainValTy.unit
      | (exact LeanDev.LLBCSharp.IrisWP.OwnPlainValTy.int _)
      | (exact LeanDev.LLBCSharp.IrisWP.OwnPlainValTy.bool _)
      | (exact LeanDev.LLBCSharp.IrisWP.OwnPlainValTy.rawPtr _ _ _)
      | (apply LeanDev.LLBCSharp.IrisWP.OwnPlainValTy.unsafeCell; try (simp; omega))))

private partial def collectSigAndTyDefs (e : Expr) (acc : Array Name := #[]) : MetaM (Array Name) := do
  match e.consumeMData with
  | .const nm _ =>
    if acc.contains nm then return acc
    let env ← getEnv
    if let some info := env.find? nm then
      if info.isDefinition then
        let ty := info.type.consumeMData
        if ty.isConstOf ``LeanDev.LLBC.FunSig ||
            ty.isConstOf ``LeanDev.LLBC.Ty ||
            ty.isConstOf ``LeanDev.LLBCSharp.FunDecl ||
            ty.isConstOf ``LeanDev.LLBCSharp.Ty then
          return acc.push nm
    return acc
  | .app f a => collectSigAndTyDefs a (← collectSigAndTyDefs f acc)
  | .lam _ t b _ => collectSigAndTyDefs b (← collectSigAndTyDefs t acc)
  | .forallE _ t b _ => collectSigAndTyDefs b (← collectSigAndTyDefs t acc)
  | .letE _ t v b _ =>
    collectSigAndTyDefs b (← collectSigAndTyDefs v (← collectSigAndTyDefs t acc))
  | .proj _ _ s => collectSigAndTyDefs s acc
  | _ => return acc

private def unfoldSigAndTyDefsEverywhere : TacticM Unit := do
  for _ in [:2] do
    let g ← getMainGoal
    let names ← g.withContext do
      let mut hs ← collectSigAndTyDefs (← instantiateMVars (← g.getType))
      for decl in (← getLCtx) do
        if !decl.isImplementationDetail then
          hs ← collectSigAndTyDefs (← instantiateMVars decl.type) hs
      pure hs
    if names.isEmpty then break
    dsimpUnfoldNamesEverywhere names

private def autoDischargePurePostGoals (n : Nat) : TacticM Unit := do
  for _ in [:n] do
    let gs ← getGoals
    match gs with
    | [] => break
    | g :: rest =>
      let isProp ← g.withContext do
        let ty ← instantiateMVars (← g.getType)
        pure ((parseIrisGoal? ty).isNone && !(ty.isAppOf ``_root_.Iris.BI.BIBase.EmpValid) && (← Meta.isProp ty))
      if isProp then
        setGoals [g]
        evalTactic (← `(tactic|
          try (simp_all [LLBC.FunSig.toSymbolicStub, ExternFun.ofFnLean, ExternFun.ofFnLeanPanic,
                 LLBCSharp.toSymbolicTy,
                 LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
                 LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.Ty.hasNonStaticMutBorrows,
                 LLBCSharp.FunDecl.hasProjSig, LLBCSharp.Ty.hasProjTy,
                 LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false, LLBCSharp.Ty.hasBorrows,
                 LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof, LLBC.Val.sizeof, LLBCSharp.IrisWP.llbcShrLeaves];
               try rfl;
               try decide;
               try omega;
               try prove_ty_matches)))
        let rem ← getGoals
        setGoals (rem ++ rest)
        if !rem.isEmpty then break
      else
        break

private def ensureFunSpecPostMagicSpecsInst : TacticM Unit := do
  let g ← getMainGoal
  let ty ← g.withContext do instantiateMVars (← g.getType)
  if let some irisGoal := parseIrisGoal? ty then
    let concl := irisGoal.goal.consumeMData
    if concl.isAppOfArity ``LeanDev.LLBCSharp.IrisWP.funSpecPost 10 then
      let gfExpr := concl.getArg! 3
      let effExpr := concl.getArg! 5
      let instExpr := concl.getArg! 6
      let gfStx ← g.withContext (Term.exprToSyntax gfExpr)
      let effStx ← g.withContext (Term.exprToSyntax effExpr)
      let instStx ← g.withContext (Term.exprToSyntax instExpr)
      let msId := mkIdent (← mkFreshUserName `instMSpecs)
      evalTactic (← `(tactic|
        letI $msId : LeanDev.ITree.Iris.HasMagicSpecs $gfStx $effStx := $instStx))

/-- Apply `extern_post_plain`, automatically discharging pure side conditions and simplifying
    `llbcLoansAt` / `shrTokAt` in the `ConcreteAbsInterpG` subgoal. -/
syntax "extern_post_plain_auto " term:arg ppSpace term:arg (" $$" (colGt ppSpace specPat)*)? : tactic

elab_rules : tactic
  | `(tactic| extern_post_plain_auto $v_ret $hv_ret) => do
    unfoldSigAndTyDefsEverywhere
    ensureFunSpecPostMagicSpecsInst
    evalTactic (← `(tactic|
      iapply (LeanDev.UnsafeAutomation.extern_post_plain $v_ret $hv_ret ?_ ?_ ?_ ?_ ?_ ?_ ?_)))
    autoDischargePurePostGoals 7
    simpConcreteAbsInterpGoals
  | `(tactic| extern_post_plain_auto $v_ret $hv_ret $$ $specs*) => do
    unfoldSigAndTyDefsEverywhere
    ensureFunSpecPostMagicSpecsInst
    evalTactic (← `(tactic|
      iapply (LeanDev.UnsafeAutomation.extern_post_plain $v_ret $hv_ret ?_ ?_ ?_ ?_ ?_ ?_ ?_) $$ $specs*))
    autoDischargePurePostGoals 7
    simpConcreteAbsInterpGoals

/-- Apply `extern_post_mut_0`, automatically discharging pure side conditions (`hregs`, `hmut`,
    `hlen_vs`, `his_llbc`, `hno_loan`, `hlen_v`, `htm`, `hshr_empty`) and simplifying `llbcLoansAt` /
    `shrTokAt` in the `ConcreteAbsInterpG` subgoal. -/
syntax "extern_post_mut_0_auto " term:arg ppSpace term:arg ppSpace term:arg (" $$" (colGt ppSpace specPat)*)? : tactic

elab_rules : tactic
  | `(tactic| extern_post_mut_0_auto $v_ret $hv_ret $v_back) => do
    unfoldSigAndTyDefsEverywhere
    ensureFunSpecPostMagicSpecsInst
    evalTactic (← `(tactic|
      iapply (LeanDev.UnsafeAutomation.extern_post_mut_0 $v_ret $hv_ret $v_back ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)))
    autoDischargePurePostGoals 9
    simpConcreteAbsInterpGoals
  | `(tactic| extern_post_mut_0_auto $v_ret $hv_ret $v_back $$ $specs*) => do
    unfoldSigAndTyDefsEverywhere
    ensureFunSpecPostMagicSpecsInst
    evalTactic (← `(tactic|
      iapply (LeanDev.UnsafeAutomation.extern_post_mut_0 $v_ret $hv_ret $v_back ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) $$ $specs*))
    autoDischargePurePostGoals 9
    simpConcreteAbsInterpGoals

/-- Apply `extern_post_shr_0`, automatically discharging pure side conditions and simplifying
    `llbcLoansAt` / `shrTokAt` in the `ConcreteAbsInterpG` subgoal. -/
syntax "extern_post_shr_0_auto " term:arg ppSpace term:arg ppSpace term:arg ppSpace term:arg ppSpace term:arg (" $$" (colGt ppSpace specPat)*)? : tactic

elab_rules : tactic
  | `(tactic| extern_post_shr_0_auto $ell $f_ret $u_shr $hv_ret $v_back) => do
    unfoldSigAndTyDefsEverywhere
    ensureFunSpecPostMagicSpecsInst
    evalTactic (← `(tactic|
      iapply (LeanDev.UnsafeAutomation.extern_post_shr_0 $ell $f_ret $u_shr $hv_ret $v_back ?_ ?_ ?_ ?_ ?_ ?_)))
    autoDischargePurePostGoals 6
    simpConcreteAbsInterpGoals
  | `(tactic| extern_post_shr_0_auto $ell $f_ret $u_shr $hv_ret $v_back $$ $specs*) => do
    unfoldSigAndTyDefsEverywhere
    ensureFunSpecPostMagicSpecsInst
    evalTactic (← `(tactic|
      iapply (LeanDev.UnsafeAutomation.extern_post_shr_0 $ell $f_ret $u_shr $hv_ret $v_back ?_ ?_ ?_ ?_ ?_ ?_) $$ $specs*))
    autoDischargePurePostGoals 6
    simpConcreteAbsInterpGoals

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
     dsimp only [ExternFun.ofFnLean, ExternFun.ofFnLeanPanic,
       LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy] at *;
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
     dsimp only [ExternFun.ofFnLean, ExternFun.ofFnLeanPanic,
       LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
       LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.Ty.hasNonStaticMutBorrows,
       LLBCSharp.FunDecl.hasProjSig, LLBCSharp.Ty.hasProjTy, LLBCSharp.Ty.hasBorrows,
       LLBCSharp.wrapReturnData, LLBCSharp.wrapBackTuple,
       LLBCSharp.wrapPanicReturnData, LLBCSharp.wrapPanicBackTuple,
       List.isEmpty_cons, List.isEmpty_nil, List.map, List.length_singleton,
       List.any_cons, List.any_nil];
     simp only [Bool.or_false, Bool.or_true, Bool.true_or, Bool.false_or,
       Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]))

end EntryCombinators

end ExternCombinators

/-! ## 4. `ITree` `SpecE` Client Stepping Tactics (`wp_spec`, `itree_step`, `itree_steps`) -/

section ITreeSpecTactics

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

theorem wpWithAbort_hoareAll_bind_trigger_eq {E : Effect.{0}} {M : CoPset}
    {Φ_unwind Φ_abort : IProp GF} {R : Type}
    (tbl : ∀ i : E.I, HoareMagicSpec GF E i) (e : E.I)
    (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWithAbort (MagicSpecs.ofHoareAll tbl) M Φ_unwind Φ_abort
      (ITree.bind (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) k) Φ =
    iprop(|={M}=> ∃ idx : (tbl e).Idx, (tbl e).Pre idx ∗
      (∀ o, (tbl e).Post idx o ={M}=∗
        wpWithAbort (MagicSpecs.ofHoareAll tbl) M Φ_unwind Φ_abort (k o) Φ)) := by
  rw [wpWithAbort_bind_eq, wpWithAbort_trigger_inr]
  rfl

theorem wpWithFail_hoareAll_bind_trigger_eq {E : Effect.{0}} {M : CoPset}
    {Φ_fail : FailPost GF} {R : Type}
    (tbl : ∀ i : E.I, HoareMagicSpec GF E i) (e : E.I)
    (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWithFail (MagicSpecs.ofHoareAll tbl) M Φ_fail
      (ITree.bind (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) k) Φ =
    iprop(|={M}=> ∃ idx : (tbl e).Idx, (tbl e).Pre idx ∗
      (∀ o, (tbl e).Post idx o ={M}=∗
        wpWithFail (MagicSpecs.ofHoareAll tbl) M Φ_fail (k o) Φ)) :=
  wpWithAbort_hoareAll_bind_trigger_eq tbl e k Φ

theorem wpWith_hoareAll_bind_trigger_eq {E : Effect.{0}} {M : CoPset}
    {Φ_panic : IProp GF} {R : Type}
    (tbl : ∀ i : E.I, HoareMagicSpec GF E i) (e : E.I)
    (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWith (MagicSpecs.ofHoareAll tbl) M Φ_panic
      (ITree.bind (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) k) Φ =
    iprop(|={M}=> ∃ idx : (tbl e).Idx, (tbl e).Pre idx ∗
      (∀ o, (tbl e).Post idx o ={M}=∗ wpWith (MagicSpecs.ofHoareAll tbl) M Φ_panic (k o) Φ)) :=
  wpWithAbort_hoareAll_bind_trigger_eq tbl e k Φ

theorem wp_hoareAll_bind_trigger_eq {E : Effect.{0}} {M : CoPset} {R : Type}
    (tbl : ∀ i : E.I, HoareMagicSpec GF E i) (e : E.I)
    (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wp (MagicSpecs.ofHoareAll tbl) M
      (ITree.bind (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) k) Φ =
    iprop(|={M}=> ∃ idx : (tbl e).Idx, (tbl e).Pre idx ∗
      (∀ o, (tbl e).Post idx o ={M}=∗ wp (MagicSpecs.ofHoareAll tbl) M (k o) Φ)) :=
  wpWith_hoareAll_bind_trigger_eq tbl e k Φ

theorem wpWithAbort_hoareAll_bind_trigger {E : Effect.{0}} {M : CoPset}
    {Φ_unwind Φ_abort : IProp GF} {R : Type}
    (tbl : ∀ i : E.I, HoareMagicSpec GF E i) (e : E.I) (idx : (tbl e).Idx)
    (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    (tbl e).Pre idx ∗
      (∀ o, (tbl e).Post idx o ={M}=∗
        wpWithAbort (MagicSpecs.ofHoareAll tbl) M Φ_unwind Φ_abort (k o) Φ) ⊢
    wpWithAbort (MagicSpecs.ofHoareAll tbl) M Φ_unwind Φ_abort
      (ITree.bind (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) k) Φ := by
  rw [wpWithAbort_bind_eq]
  exact wpWithAbort_hoareAll_trigger tbl e idx _

theorem wpWithFail_hoareAll_bind_trigger {E : Effect.{0}} {M : CoPset}
    {Φ_fail : FailPost GF} {R : Type}
    (tbl : ∀ i : E.I, HoareMagicSpec GF E i) (e : E.I) (idx : (tbl e).Idx)
    (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    (tbl e).Pre idx ∗
      (∀ o, (tbl e).Post idx o ={M}=∗
        wpWithFail (MagicSpecs.ofHoareAll tbl) M Φ_fail (k o) Φ) ⊢
    wpWithFail (MagicSpecs.ofHoareAll tbl) M Φ_fail
      (ITree.bind (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) k) Φ :=
  wpWithAbort_hoareAll_bind_trigger tbl e idx k Φ

theorem wpWith_hoareAll_bind_trigger {E : Effect.{0}} {M : CoPset}
    {Φ_panic : IProp GF} {R : Type}
    (tbl : ∀ i : E.I, HoareMagicSpec GF E i) (e : E.I) (idx : (tbl e).Idx)
    (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    (tbl e).Pre idx ∗
      (∀ o, (tbl e).Post idx o ={M}=∗ wpWith (MagicSpecs.ofHoareAll tbl) M Φ_panic (k o) Φ) ⊢
    wpWith (MagicSpecs.ofHoareAll tbl) M Φ_panic
      (ITree.bind (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) k) Φ :=
  wpWithAbort_hoareAll_bind_trigger tbl e idx k Φ

theorem wp_hoareAll_bind_trigger {E : Effect.{0}} {M : CoPset} {R : Type}
    (tbl : ∀ i : E.I, HoareMagicSpec GF E i) (e : E.I) (idx : (tbl e).Idx)
    (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    (tbl e).Pre idx ∗
      (∀ o, (tbl e).Post idx o ={M}=∗ wp (MagicSpecs.ofHoareAll tbl) M (k o) Φ) ⊢
    wp (MagicSpecs.ofHoareAll tbl) M
      (ITree.bind (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) k) Φ :=
  wpWith_hoareAll_bind_trigger tbl e idx k Φ

theorem wpWithAbort_specE_call (MSpecs : MagicSpecs GF LLBCSharp.SpecE) (M : CoPset)
    (Φ_unwind Φ_abort : IProp GF) (domain op : String) (args : List LLBCSharp.DataVal)
    (ret : LLBCSharp.SpecRetShape) (extra : Option (Qp × LLBC.Val) := none)
    (Φ : ret.TypeOf → IProp GF) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort (LLBCSharp.SpecE.call domain op args ret extra) Φ =
      MSpecs.run ({ domain, op, args, extra, ret } : LLBCSharp.SpecCall) M Φ :=
  wpWithAbort_trigger_inr (E := LLBCSharp.SpecE) ({ domain, op, args, extra, ret } : LLBCSharp.SpecCall) Φ

theorem wpWithFail_specE_call (MSpecs : MagicSpecs GF LLBCSharp.SpecE) (M : CoPset)
    (Φ_fail : FailPost GF) (domain op : String) (args : List LLBCSharp.DataVal)
    (ret : LLBCSharp.SpecRetShape) (extra : Option (Qp × LLBC.Val) := none)
    (Φ : ret.TypeOf → IProp GF) :
    wpWithFail MSpecs M Φ_fail (LLBCSharp.SpecE.call domain op args ret extra) Φ =
      MSpecs.run ({ domain, op, args, extra, ret } : LLBCSharp.SpecCall) M Φ :=
  wpWithAbort_specE_call MSpecs M Φ_fail.onUnwind Φ_fail.onAbort domain op args ret extra Φ

theorem wpWithAbort_specE_call_bind (MSpecs : MagicSpecs GF LLBCSharp.SpecE) (M : CoPset)
    (Φ_unwind Φ_abort : IProp GF) (domain op : String) (args : List LLBCSharp.DataVal)
    (ret : LLBCSharp.SpecRetShape) (extra : Option (Qp × LLBC.Val) := none)
    {R : Type} (k : ret.TypeOf → ITree (BaseE ⊕ₑ LLBCSharp.SpecE) R) (Φ : R → IProp GF) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort
      (ITree.bind (LLBCSharp.SpecE.call domain op args ret extra) k) Φ =
    MSpecs.run { domain, op, args, extra, ret } M
      (fun o => wpWithAbort MSpecs M Φ_unwind Φ_abort (k o) Φ) := by
  rw [wpWithAbort_bind_eq, wpWithAbort_specE_call (extra := extra)]

theorem wpWithFail_specE_call_bind (MSpecs : MagicSpecs GF LLBCSharp.SpecE) (M : CoPset)
    (Φ_fail : FailPost GF) (domain op : String) (args : List LLBCSharp.DataVal)
    (ret : LLBCSharp.SpecRetShape) (extra : Option (Qp × LLBC.Val) := none)
    {R : Type} (k : ret.TypeOf → ITree (BaseE ⊕ₑ LLBCSharp.SpecE) R) (Φ : R → IProp GF) :
    wpWithFail MSpecs M Φ_fail
      (ITree.bind (LLBCSharp.SpecE.call domain op args ret extra) k) Φ =
    MSpecs.run { domain, op, args, extra, ret } M
      (fun o => wpWithFail MSpecs M Φ_fail (k o) Φ) :=
  wpWithAbort_specE_call_bind MSpecs M Φ_fail.onUnwind Φ_fail.onAbort domain op args ret extra k Φ

theorem wpWith_specE_call_bind (MSpecs : MagicSpecs GF LLBCSharp.SpecE) (M : CoPset)
    (Φ_panic : IProp GF) (domain op : String) (args : List LLBCSharp.DataVal)
    (ret : LLBCSharp.SpecRetShape) (extra : Option (Qp × LLBC.Val) := none)
    {R : Type} (k : ret.TypeOf → ITree (BaseE ⊕ₑ LLBCSharp.SpecE) R) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic
      (ITree.bind (LLBCSharp.SpecE.call domain op args ret extra) k) Φ =
    MSpecs.run { domain, op, args, extra, ret } M
      (fun o => wpWith MSpecs M Φ_panic (k o) Φ) :=
  wpWithAbort_specE_call_bind MSpecs M Φ_panic iprop(False) domain op args ret extra k Φ

theorem wp_specE_call_bind (MSpecs : MagicSpecs GF LLBCSharp.SpecE) (M : CoPset)
    (domain op : String) (args : List LLBCSharp.DataVal)
    (ret : LLBCSharp.SpecRetShape) (extra : Option (Qp × LLBC.Val) := none)
    {R : Type} (k : ret.TypeOf → ITree (BaseE ⊕ₑ LLBCSharp.SpecE) R) (Φ : R → IProp GF) :
    wp MSpecs M
      (ITree.bind (LLBCSharp.SpecE.call domain op args ret extra) k) Φ =
    MSpecs.run { domain, op, args, extra, ret } M
      (fun o => wp MSpecs M (k o) Φ) :=
  wpWith_specE_call_bind MSpecs M iprop(False) domain op args ret extra k Φ

theorem wpWithAbort_ofDomains_specE_call (specs : String → MagicSpecs GF LLBCSharp.SpecE)
    (M : CoPset) (Φ_unwind Φ_abort : IProp GF) (domain op : String) (args : List LLBCSharp.DataVal)
    (ret : LLBCSharp.SpecRetShape) (extra : Option (Qp × LLBC.Val) := none)
    (Φ : ret.TypeOf → IProp GF) :
    wpWithAbort (MagicSpecs.ofDomains specs) M Φ_unwind Φ_abort
      (LLBCSharp.SpecE.call domain op args ret extra) Φ =
    (specs domain).run { domain, op, args, extra, ret } M Φ := by
  rw [wpWithAbort_specE_call (extra := extra), MagicSpecs.ofDomains_run]

theorem wpWithFail_ofDomains_specE_call (specs : String → MagicSpecs GF LLBCSharp.SpecE)
    (M : CoPset) (Φ_fail : FailPost GF) (domain op : String) (args : List LLBCSharp.DataVal)
    (ret : LLBCSharp.SpecRetShape) (extra : Option (Qp × LLBC.Val) := none)
    (Φ : ret.TypeOf → IProp GF) :
    wpWithFail (MagicSpecs.ofDomains specs) M Φ_fail
      (LLBCSharp.SpecE.call domain op args ret extra) Φ =
    (specs domain).run { domain, op, args, extra, ret } M Φ :=
  wpWithAbort_ofDomains_specE_call specs M Φ_fail.onUnwind Φ_fail.onAbort domain op args ret extra Φ

theorem wpWith_ofDomains_specE_call (specs : String → MagicSpecs GF LLBCSharp.SpecE)
    (M : CoPset) (Φ_panic : IProp GF) (domain op : String) (args : List LLBCSharp.DataVal)
    (ret : LLBCSharp.SpecRetShape) (extra : Option (Qp × LLBC.Val) := none)
    (Φ : ret.TypeOf → IProp GF) :
    wpWith (MagicSpecs.ofDomains specs) M Φ_panic
      (LLBCSharp.SpecE.call domain op args ret extra) Φ =
    (specs domain).run { domain, op, args, extra, ret } M Φ :=
  wpWithAbort_ofDomains_specE_call specs M Φ_panic iprop(False) domain op args ret extra Φ

theorem wpWithAbort_ofDomains_specE_call_bind (specs : String → MagicSpecs GF LLBCSharp.SpecE)
    (M : CoPset) (Φ_unwind Φ_abort : IProp GF) (domain op : String) (args : List LLBCSharp.DataVal)
    (ret : LLBCSharp.SpecRetShape) (extra : Option (Qp × LLBC.Val) := none)
    {R : Type} (k : ret.TypeOf → ITree (BaseE ⊕ₑ LLBCSharp.SpecE) R) (Φ : R → IProp GF) :
    wpWithAbort (MagicSpecs.ofDomains specs) M Φ_unwind Φ_abort
      (ITree.bind (LLBCSharp.SpecE.call domain op args ret extra) k) Φ =
    (specs domain).run { domain, op, args, extra, ret } M
      (fun o => wpWithAbort (MagicSpecs.ofDomains specs) M Φ_unwind Φ_abort (k o) Φ) := by
  rw [wpWithAbort_specE_call_bind (extra := extra), MagicSpecs.ofDomains_run]

theorem wpWithFail_ofDomains_specE_call_bind (specs : String → MagicSpecs GF LLBCSharp.SpecE)
    (M : CoPset) (Φ_fail : FailPost GF) (domain op : String) (args : List LLBCSharp.DataVal)
    (ret : LLBCSharp.SpecRetShape) (extra : Option (Qp × LLBC.Val) := none)
    {R : Type} (k : ret.TypeOf → ITree (BaseE ⊕ₑ LLBCSharp.SpecE) R) (Φ : R → IProp GF) :
    wpWithFail (MagicSpecs.ofDomains specs) M Φ_fail
      (ITree.bind (LLBCSharp.SpecE.call domain op args ret extra) k) Φ =
    (specs domain).run { domain, op, args, extra, ret } M
      (fun o => wpWithFail (MagicSpecs.ofDomains specs) M Φ_fail (k o) Φ) :=
  wpWithAbort_ofDomains_specE_call_bind specs M Φ_fail.onUnwind Φ_fail.onAbort domain op args ret extra k Φ

theorem wpWith_ofDomains_specE_call_bind (specs : String → MagicSpecs GF LLBCSharp.SpecE)
    (M : CoPset) (Φ_panic : IProp GF) (domain op : String) (args : List LLBCSharp.DataVal)
    (ret : LLBCSharp.SpecRetShape) (extra : Option (Qp × LLBC.Val) := none)
    {R : Type} (k : ret.TypeOf → ITree (BaseE ⊕ₑ LLBCSharp.SpecE) R) (Φ : R → IProp GF) :
    wpWith (MagicSpecs.ofDomains specs) M Φ_panic
      (ITree.bind (LLBCSharp.SpecE.call domain op args ret extra) k) Φ =
    (specs domain).run { domain, op, args, extra, ret } M
      (fun o => wpWith (MagicSpecs.ofDomains specs) M Φ_panic (k o) Φ) :=
  wpWithAbort_ofDomains_specE_call_bind specs M Φ_panic iprop(False) domain op args ret extra k Φ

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

/-- Reduce a `SpecE.call` / `ITree.trigger` (optionally inside `ITree.bind`) in a
    `wpWithAbort` / `wpWithFail` / `wpWith` / `wp` goal over `ofHoareAll`, `ofDomains`,
    `ofDomainsFix`, or `ofAtomic`. -/
macro "wp_spec" : tactic =>
  `(tactic|
    (try simp only [LeanDev.ITree.bind_assoc, LeanDev.ITree.bind_ret, LeanDev.ITree.bind_ret_right];
     try simp only [
       wpWithAbort_specE_call_bind, wpWithFail_specE_call_bind,
       wpWith_specE_call_bind, wp_specE_call_bind,
       wpWithAbort_specE_call, wpWithFail_specE_call,
       MagicSpecs.wpWith_specE_call, MagicSpecs.wp_specE_call,
       wpWithAbort_ofDomains_specE_call_bind, wpWithFail_ofDomains_specE_call_bind,
       wpWith_ofDomains_specE_call_bind, wp_ofDomains_specE_call_bind,
       wpWithAbort_ofDomains_specE_call, wpWithFail_ofDomains_specE_call,
       wpWith_ofDomains_specE_call, wp_ofDomains_specE_call,
       wpWithAbort_hoareAll_bind_trigger_eq, wpWithFail_hoareAll_bind_trigger_eq,
       wpWith_hoareAll_bind_trigger_eq, wp_hoareAll_bind_trigger_eq,
       wpWithAbort_bind_trigger_inr, wpWithFail_bind_trigger_inr,
       wpWith_bind_trigger_inr, wp_bind_trigger_inr,
       wpWithAbort_trigger_inr, wpWithFail_trigger_inr,
       wpWith_trigger_inr, wp_trigger_inr];
     try erw [wpWithAbort_specE_call_bind];
     try erw [wpWithFail_specE_call_bind];
     try erw [wpWith_specE_call_bind];
     try erw [wp_specE_call_bind];
     try erw [wpWithAbort_specE_call];
     try erw [wpWithFail_specE_call];
     try erw [MagicSpecs.wpWith_specE_call];
     try erw [MagicSpecs.wp_specE_call];
     try dsimp only [LLBCSharp.SpecE.call];
     try erw [wpWithAbort_bind_trigger_inr];
     try erw [wpWithFail_bind_trigger_inr];
     try erw [wpWith_bind_trigger_inr];
     try erw [wp_bind_trigger_inr];
     try erw [wpWithAbort_trigger_inr];
     try erw [wpWithFail_trigger_inr];
     try erw [wpWith_trigger_inr];
     try erw [wp_trigger_inr];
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

/-- Discharge trailing `⊢ |={M}=> ⌜φ⌝` (or ProofMode `... ⊢ |={M}=> ⌜φ⌝`) without disturbing
    callback continuations such as `|={M}=> ⌜x = x⌝ ∗ wpPure ...`. -/
private def finishPureFupdGoal : TacticM Bool := do
  let gs ← getGoals
  if gs.isEmpty then return false
  let g := gs[0]!
  let (needsIStart, concl) ← g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    if let some ig := parseIrisGoal? tgt then
      return (false, ig.goal.consumeMData)
    else if tgt.isAppOfArity ``_root_.Iris.BI.BIBase.EmpValid 3 then
      return (true, tgt.appArg!.consumeMData)
    else if tgt.isAppOfArity ``_root_.Iris.BI.BIBase.Entails 4 then
      return (true, tgt.appArg!.consumeMData)
    else
      return (false, tgt)
  unless concl.isAppOfArity ``_root_.Iris.FUpd.fupd 5 do return false
  let inner := (concl.getArg! 4).consumeMData
  unless inner.isAppOfArity ``_root_.Iris.BI.BIBase.pure 3 do return false
  let s ← saveState
  try
    if needsIStart then
      evalTactic (← `(tactic| istart))
    evalTactic (← `(tactic|
      (imodintro; ipureintro; first | done | rfl | trivial | decide | omega)))
    if (← getGoals).length < gs.length then
      return true
    restoreState s
    return false
  catch _ =>
    restoreState s
    return false

private def itreeStepPureOrMod : TacticM Bool := do
  if ← finishPureFupdGoal then return true
  if ← runIfChanged (← `(tactic| wp_pures)) then return true
  if ← runIfChanged (← `(tactic| (dsimp only [LeanDev.ITree.Iris.wpPure, LeanDev.ITree.Iris.wpPureWithFail, LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpWithFail, LeanDev.ITree.Iris.wp]; wp_pures))) then return true
  if ← runIfChanged (← `(tactic| (wp_later; imodintro; first | iapply _root_.Iris.BI.later_intro | inext))) then return true
  if ← runIfChanged (← `(tactic| (dsimp only [LeanDev.ITree.Iris.wpPure, LeanDev.ITree.Iris.wpPureWithFail, LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpWithFail, LeanDev.ITree.Iris.wp]; wp_later; imodintro; first | iapply _root_.Iris.BI.later_intro | inext))) then return true
  if ← runIfChanged (← `(tactic| (wp_mrec; imodintro; first | iapply _root_.Iris.BI.later_intro | inext))) then return true
  if ← runIfChanged (← `(tactic|
      (try simp only [LeanDev.ITree.bind_assoc];
       (first
        | rw [LeanDev.ITree.Iris.wp_catchUnwind_eq]
        | rw [LeanDev.ITree.Iris.wpWith_catchUnwind_eq]
        | rw [LeanDev.ITree.Iris.wpWithFail_catchUnwind_eq]
        | rw [LeanDev.ITree.Iris.wpMWithFail_catchUnwind_eq]
        | rw [LeanDev.ITree.Iris.wpWithAbort_catchUnwind_eq]
        | (wp_bind;
           first
           | rw [LeanDev.ITree.Iris.wp_catchUnwind_eq]
           | rw [LeanDev.ITree.Iris.wpWith_catchUnwind_eq]
           | rw [LeanDev.ITree.Iris.wpWithFail_catchUnwind_eq]
           | rw [LeanDev.ITree.Iris.wpMWithFail_catchUnwind_eq]
           | rw [LeanDev.ITree.Iris.wpWithAbort_catchUnwind_eq]))))) then return true
  if ← runIfChanged (← `(tactic|
      ((first
        | erw [LeanDev.ITree.Iris.wpWithAbort_ret]
        | erw [LeanDev.ITree.Iris.wpWithFail_ret]
        | erw [LeanDev.ITree.Iris.wpMWithFail_ret]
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

/-! ## 5. Wave-3 Client `ITree` WP, Ghost-State (`extendLLBCS`), Adequacy & Ternary Extern Automation -/

section Wave3GhostState

/-- Generic `BundledGFunctors` extension mapping slots `0..12` to `LLBC.Iris.LLBCS`
    and `13 + i` to `(extras[i]?).getD ⟨_root_.Iris.constOF Unit⟩`. -/
def extendLLBCS (extras : List _root_.Iris.GFunctor) : BundledGFunctors
  | 0 => LLBC.Iris.LLBCS 0
  | 1 => LLBC.Iris.LLBCS 1
  | 2 => LLBC.Iris.LLBCS 2
  | 3 => LLBC.Iris.LLBCS 3
  | 4 => LLBC.Iris.LLBCS 4
  | 5 => LLBC.Iris.LLBCS 5
  | 6 => LLBC.Iris.LLBCS 6
  | 7 => LLBC.Iris.LLBCS 7
  | 8 => LLBC.Iris.LLBCS 8
  | 9 => LLBC.Iris.LLBCS 9
  | 10 => LLBC.Iris.LLBCS 10
  | 11 => LLBC.Iris.LLBCS 11
  | 12 => LLBC.Iris.LLBCS 12
  | k => (extras[k - 13]?).getD ⟨_root_.Iris.constOF Unit⟩

/-- Automatic `LLBCBaseGpreS .hasLC` instance for any `extendLLBCS extras`. -/
instance instLLBCBaseGpreS_extendLLBCS (extras : List _root_.Iris.GFunctor) :
    LLBC.Iris.LLBCBaseGpreS .hasLC (extendLLBCS extras) where
  toWsatGpreS := by
    constructor
    · exists 0
    · exists 1
    · exists 2
  toLcGpreS := by
    constructor
    · exists 3
  fn_pre := ⟨⟨4, rfl⟩⟩
  size_pre := ⟨⟨5, rfl⟩⟩
  cell_pre := ⟨6, rfl⟩
  loc_pre := ⟨⟨7, rfl⟩⟩
  loanAddrElem := ⟨8, rfl⟩
  pcellElem := ⟨9, rfl⟩
  naCInvG := { inv := ⟨10, rfl⟩, slot := ⟨11, rfl⟩ }
  cinvG := ⟨⟨12, rfl⟩⟩

end Wave3GhostState

section Wave3DataValHelpers

theorem toDataValD_eq_iff {τ : LLBCSharp.DataTy} {x y : LLBCSharp.eraseDataTy τ} :
    LLBCSharp.toDataValD τ x = LLBCSharp.toDataValD τ y ↔ x = y :=
  LLBCSharp.toDataValD_inj

theorem toDataVal_eq_iff {τ : LLBCSharp.Ty} {x y : LLBCSharp.eraseTy τ} :
    LLBCSharp.toDataVal τ x = LLBCSharp.toDataVal τ y ↔ x = y :=
  LLBCSharp.toDataVal_inj

theorem eq_of_toDataVal_eq {τ : LLBCSharp.Ty} {x y : LLBCSharp.eraseTy τ}
    (h : LLBCSharp.toDataVal τ x = LLBCSharp.toDataVal τ y) : x = y :=
  LLBCSharp.toDataVal_inj.mp h

theorem eq_of_toDataValD_eq {τ : LLBCSharp.DataTy} {x y : LLBCSharp.eraseDataTy τ}
    (h : LLBCSharp.toDataValD τ x = LLBCSharp.toDataValD τ y) : x = y :=
  LLBCSharp.toDataValD_inj.mp h

theorem fromDataValD_eq_of_toDataValD_eq {τ : LLBCSharp.DataTy}
    {x : LLBCSharp.eraseDataTy τ} {v : LLBCSharp.DataVal}
    (h : LLBCSharp.toDataValD τ x = v) :
    LLBCSharp.fromDataValD τ v = x := by
  subst h; simp

/-- Automatically discharge `DataValHasTy v τ` (and `ModelValHasTy mv m`) goals. -/
macro "prove_data_val_ty" : tactic =>
  `(tactic|
    (first
      | exact LLBCSharp.toDataVal_hasTy _ _
      | exact LLBCSharp.toDataValD_hasTy _ _
      | exact LLBC.toDataValD_hasTy _ _
      | exact LLBCSharp.defaultDataVal_hasTy _
      | exact LLBC.defaultValOfDataTy_hasTy _
      | (try dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.eraseTyData, LLBC.eraseTyDataLLBC,
           LLBCSharp.toDataVal, LLBCSharp.toDataValD, LLBC.toDataValD, LLBC.toModelVal] at *;
         repeat (first
           | exact LLBCSharp.toDataVal_hasTy _ _
           | exact LLBCSharp.toDataValD_hasTy _ _
           | assumption
           | apply LLBC.DataValHasTy.litBool
           | apply LLBC.DataValHasTy.litInt
           | exact LLBC.DataValHasTy.litUnit
           | apply LLBC.DataValHasTy.pair
           | apply LLBC.DataValHasTy.inl
           | apply LLBC.DataValHasTy.inr
           | apply LLBC.DataValHasTy.rawPtr
           | apply LLBC.DataValHasTy.cellId
           | (apply LLBC.DataValHasTy.adt; rfl)
           | apply LLBC.ModelValHasTy.nat
           | apply LLBC.ModelValHasTy.int
           | apply LLBC.ModelValHasTy.bool
           | exact LLBC.ModelValHasTy.unit
           | apply LLBC.ModelValHasTy.prod
           | apply LLBC.ModelValHasTy.inl
           | apply LLBC.ModelValHasTy.inr
           | exact LLBC.ModelValHasTy.listNil
           | apply LLBC.ModelValHasTy.listCons))))

end Wave3DataValHelpers

section Wave3WPApply

theorem wpWithAbort_apply_wand {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {MSpecs : MagicSpecs GF E} {M : CoPset}
    {Φ_unwind Φ_abort : IProp GF} {R : Type}
    {Φ₁ Φ₂ : R → IProp GF} {t : ITree (BaseE ⊕ₑ E) R} :
    ⊢ wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ₁ -∗
      (∀ r, Φ₁ r -∗ Φ₂ r) -∗
      wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ₂ := by
  iintro Hwp Hwand
  iapply (wpWithAbort_wand (MSpecs := MSpecs) (M := M)
    (Φ_unwind := Φ_unwind) (Φ_abort := Φ_abort)
    (Φ₁ := Φ₁) (Φ₂ := Φ₂)) $$ Hwand Hwp

theorem wpWithFail_apply_wand {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {MSpecs : MagicSpecs GF E} {M : CoPset} {Φ_fail : FailPost GF} {R : Type}
    {Φ₁ Φ₂ : R → IProp GF} {t : ITree (BaseE ⊕ₑ E) R} :
    ⊢ wpWithFail MSpecs M Φ_fail t Φ₁ -∗
      (∀ r, Φ₁ r -∗ Φ₂ r) -∗
      wpWithFail MSpecs M Φ_fail t Φ₂ :=
  wpWithAbort_apply_wand

theorem wpWith_apply_wand {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {MSpecs : MagicSpecs GF E} {M : CoPset} {Φ_panic : IProp GF} {R : Type}
    {Φ₁ Φ₂ : R → IProp GF} {t : ITree (BaseE ⊕ₑ E) R} :
    ⊢ wpWith MSpecs M Φ_panic t Φ₁ -∗
      (∀ r, Φ₁ r -∗ Φ₂ r) -∗
      wpWith MSpecs M Φ_panic t Φ₂ :=
  wpWithAbort_apply_wand

theorem wp_apply_wand {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {MSpecs : MagicSpecs GF E} {M : CoPset} {R : Type}
    {Φ₁ Φ₂ : R → IProp GF} {t : ITree (BaseE ⊕ₑ E) R} :
    ⊢ wp MSpecs M t Φ₁ -∗
      (∀ r, Φ₁ r -∗ Φ₂ r) -∗
      wp MSpecs M t Φ₂ :=
  wpWithAbort_apply_wand

theorem wpWithAbort_apply_wand_rule {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {MSpecs : MagicSpecs GF E} {M : CoPset}
    {Φ_unwind Φ_abort : IProp GF} {R : Type}
    {P Φ₂_ctx : IProp GF} {Φ₁ Φ₂ : R → IProp GF} {t : ITree (BaseE ⊕ₑ E) R}
    (h_wp : iprop(emp) ∗ P ⊢ wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ₁)
    (h_cont : Φ₂_ctx ⊢ ∀ r, Φ₁ r -∗ Φ₂ r) :
    Φ₂_ctx ∗ P ⊢ wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ₂ := by
  iintro ⟨Hctx, HP⟩
  iapply (wpWithAbort_wand (MSpecs := MSpecs) (M := M)
    (Φ_unwind := Φ_unwind) (Φ_abort := Φ_abort)
    (Φ₁ := Φ₁) (Φ₂ := Φ₂)) $$ [Hctx] [HP]
  · iapply h_cont $$ Hctx
  · iapply h_wp
    isplitl []
    · ipureintro; trivial
    · iexact HP

theorem wpWith_apply_wand_rule {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {MSpecs : MagicSpecs GF E} {M : CoPset} {Φ_panic : IProp GF} {R : Type}
    {P Φ₂_ctx : IProp GF} {Φ₁ Φ₂ : R → IProp GF} {t : ITree (BaseE ⊕ₑ E) R}
    (h_wp : iprop(emp) ∗ P ⊢ wpWith MSpecs M Φ_panic t Φ₁)
    (h_cont : Φ₂_ctx ⊢ ∀ r, Φ₁ r -∗ Φ₂ r) :
    Φ₂_ctx ∗ P ⊢ wpWith MSpecs M Φ_panic t Φ₂ :=
  wpWithAbort_apply_wand_rule h_wp h_cont

private structure ITreeWpParts where
  hlc : Expr
  gf : Expr
  instInv : Expr
  eff : Expr
  mspecs : Expr
  mask : Expr
  unwindPost : Expr
  abortPost : Expr
  retTy : Expr
  tree : Expr
  post : Expr

private partial def parseITreeWpGoal? (e : Expr) (fuel : Nat := 4) : MetaM (Option ITreeWpParts) := do
  let e := (← instantiateMVars e).consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``LeanDev.ITree.Iris.wpWithAbort && args.size == 11 then
    return some {
      hlc := args[0]!, gf := args[1]!, instInv := args[2]!,
      eff := args[3]!, retTy := args[4]!, mspecs := args[5]!, mask := args[6]!,
      unwindPost := args[7]!, abortPost := args[8]!, tree := args[9]!, post := args[10]! }
  else if fuel > 0 && (
      fn.isConstOf ``LeanDev.ITree.Iris.wpWithFail ||
      fn.isConstOf ``LeanDev.ITree.Iris.wpMWithFail ||
      fn.isConstOf ``LeanDev.ITree.Iris.wpMWithAbort ||
      fn.isConstOf ``LeanDev.ITree.Iris.wpPureWithFail ||
      fn.isConstOf ``LeanDev.ITree.Iris.wpPureWithAbort ||
      fn.isConstOf ``LeanDev.ITree.Iris.wpWith ||
      fn.isConstOf ``LeanDev.ITree.Iris.wp ||
      fn.isConstOf ``LeanDev.ITree.Iris.wpMWith ||
      fn.isConstOf ``LeanDev.ITree.Iris.wpM ||
      fn.isConstOf ``LeanDev.ITree.Iris.wpPureWith ||
      fn.isConstOf ``LeanDev.ITree.Iris.wpPure) then
    if let some e' ← unfoldDefinition? e then
      return ← parseITreeWpGoal? e' (fuel - 1)
    return none
  else
    return none

private def mkWpWithAbortExpr (p : ITreeWpParts)
    (newRetTy : Expr := p.retTy) (newTree : Expr := p.tree) (newPost : Expr := p.post) : Expr :=
  mkAppN (mkConst ``LeanDev.ITree.Iris.wpWithAbort)
    #[p.hlc, p.gf, p.instInv, p.eff, newRetTy, p.mspecs, p.mask, p.unwindPost, p.abortPost, newTree, newPost]

private partial def extractOuterWpTreeAndRetTy? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e := (← instantiateMVars e).consumeMData
  if let some p ← parseITreeWpGoal? e then
    return some (p.tree, p.retTy)
  if e.isAppOfArity ``_root_.Iris.BI.BIBase.wand 4 then
    return ← extractOuterWpTreeAndRetTy? (e.getArg! 3)
  if e.isAppOfArity ``_root_.Iris.BI.BIBase.forall 4 then
    let body := (e.getArg! 3).consumeMData
    match body with
    | .lam n t b bi =>
      return ← withLocalDecl n bi t fun x => do
        let some (tr, rTy) ← extractOuterWpTreeAndRetTy? (b.instantiate1 x) | return none
        if tr.containsFVar x.fvarId! || rTy.containsFVar x.fvarId! then return none
        return some (tr, rTy)
    | _ => return none
  return none

private def isTreeBind? (t : Expr) : MetaM Bool := do
  let t := (← instantiateMVars t).consumeMData
  if t.isAppOfArity ``LeanDev.ITree.ITree.bind 5 ||
      t.isAppOfArity ``Bind.bind 6 then
    return true
  let tW := (← whnf t).consumeMData
  return tW.isAppOfArity ``LeanDev.ITree.ITree.bind 5 ||
    tW.isAppOfArity ``Bind.bind 6

private def normalizeWpTargetToWpWith : TacticM (Option ITreeWpParts) := do
  let g ← getMainGoal
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let some ig := parseIrisGoal? ty | return none
  let some p ← g.withContext (parseITreeWpGoal? ig.goal) | return none
  let wpGoal := mkWpWithAbortExpr p
  let newTarget := IrisGoal.toExpr { ig with goal := wpGoal }
  let g' ← g.replaceTargetDefEq newTarget
  replaceMainGoal [g']
  return some p

private def tryDirectIApplyPM (pmt : PMTerm) : TacticM Bool := do
  let s ← saveState
  try
    ProofModeM.runTactic `wp_apply fun mvar { hyps, goal, .. } => do
      let ⟨_, hyps', p, out, pf⟩ ← iHave hyps goal pmt true
      let pf' ← iApply hyps' p out goal
      mvar.assign q($pf $pf')
    return true
  catch _ =>
    restoreState s
    return false

private def applyWpLemmaCore (pmt : PMTerm) (p : ITreeWpParts) (useWandFallback : Bool) : TacticM Unit := do
  ProofModeM.runTactic `wp_apply fun mvar { prop, bi, hyps, goal, .. } => do
    let ⟨_, hyps', pFlag, out, pf⟩ ← iHave hyps goal pmt true
    let some (tLem, lemRetTyRaw) ← extractOuterWpTreeAndRetTy? out
      | throwIPMError "wp_apply: lemma conclusion is not an ITree WP"
    unless ← isDefEq tLem p.tree do
      throwIPMError "wp_apply: ITree mismatch"
    let tLem' ← instantiateMVars tLem
    let lemRetTy ← instantiateMVars lemRetTyRaw
    let alignRetTy ← if lemRetTy == p.retTy then pure p.retTy
      else if ← isDefEq lemRetTy p.retTy then instantiateMVars lemRetTy
      else pure p.retTy
    let postAligned ← if alignRetTy == p.retTy then pure p.post
      else withLocalDeclD `r alignRetTy fun r => mkLambdaFVars #[r] (mkApp p.post r)
    let goal' := mkWpWithAbortExpr p (newRetTy := alignRetTy) (newTree := tLem') (newPost := postAligned)
    unless ← isDefEq goal goal' do
      throwIPMError "wp_apply: WP target mismatch"
    have goal'Q : Q($prop) := goal'
    if !useWandFallback then
      let pf' ← iApply hyps' pFlag out goal'Q
      let pf'Expr : Expr := pf'
      mvar.assign (mkApp pf pf'Expr)
    else
      let phi1 ← mkFreshExprMVar (← inferType postAligned)
      let wpGoal1 := mkWpWithAbortExpr p (newRetTy := alignRetTy) (newTree := tLem') (newPost := phi1)
      have wpGoal1Q : Q($prop) := wpGoal1
      let pfWp ← iApply (Hyps.mkEmp bi) pFlag out wpGoal1Q
      let contBody ← withLocalDeclD `r alignRetTy fun r => do
        let body ← mkAppM ``_root_.Iris.BI.BIBase.wand #[mkApp phi1 r, mkApp postAligned r]
        mkLambdaFVars #[r] body
      let contGoal ← mkAppM ``_root_.Iris.BI.BIBase.forall #[contBody]
      have contGoalQ : Q($prop) := contGoal
      let pfCont ← addBIGoal hyps' contGoalQ
      let pfRule ← mkAppM ``wpWithAbort_apply_wand_rule #[pfWp, pfCont]
      mvar.assign (mkApp pf pfRule)

private def tryApplyWithBindRet (pmt : PMTerm) (useWandFallback : Bool) : TacticM Bool := do
  let s ← saveState
  try
    let some p ← normalizeWpTargetToWpWith | restoreState s; return false
    let treeStx ← (← getMainGoal).withContext (Term.exprToSyntax p.tree)
    evalTactic (← `(tactic|
      conv => arg 2; rw [← LeanDev.ITree.bind_ret_right $treeStx]))
    let g ← getMainGoal
    let ty ← g.withContext do instantiateMVars (← g.getType)
    let some ig := parseIrisGoal? ty | restoreState s; return false
    let some p2 ← g.withContext (parseITreeWpGoal? ig.goal) | restoreState s; return false
    applyWpLemmaCore pmt p2 useWandFallback
    return true
  catch _ =>
    restoreState s
    return false

private def tryApplyDefEqOrWand (pmt : PMTerm) (useWandFallback : Bool) : TacticM (Except MessageData Unit) := do
  let s ← saveState
  try
    let some p ← normalizeWpTargetToWpWith
      | restoreState s; return .error m!"goal is not an ITree WP"
    applyWpLemmaCore pmt p useWandFallback
    return .ok ()
  catch e =>
    let err1 := e.toMessageData
    restoreState s
    if ← tryApplyWithBindRet pmt useWandFallback then
      return .ok ()
    return .error err1

private def tryDischargeNewDataValTyGoals : TacticM Unit := do
  let gs ← getGoals
  let mut rem : List MVarId := []
  for g in gs do
    let isDv ← g.withContext do
      let ty := (← instantiateMVars (← g.getType)).consumeMData
      pure (ty.isAppOfArity ``LLBC.DataValHasTy 2 || ty.isAppOfArity ``LLBCSharp.DataValHasTy 2)
    if isDv then
      let s ← saveState
      setGoals [g]
      try
        evalTactic (← `(tactic| prove_data_val_ty))
        rem := rem ++ (← getGoals)
      catch _ =>
        restoreState s
        rem := rem ++ [g]
    else
      rem := rem ++ [g]
  setGoals rem

/-- Apply a direct-style ITree WP lemma `lem ($$ specs)` using `wpWith_apply_wand`,
    leaving `∀ r, Q r -∗ Φ r` as the remaining continuation goal. -/
elab "wp_apply_wand " colGt pmtStx:pmTerm : tactic => do
  let pmt ← liftMacroM <| PMTerm.parse pmtStx
  let gs0 ← getGoals
  if gs0.isEmpty then return
  let g0Type ← gs0[0]!.withContext do instantiateMVars (← gs0[0]!.getType)
  if (parseIrisGoal? g0Type).isNone then
    evalTactic (← `(tactic| istart))
  if let .error err ← tryApplyDefEqOrWand pmt true then
    throwError "wp_apply_wand: could not apply {pmtStx}: {err}"
  tryDischargeNewDataValTyGoals

/-- Automated client `ITree` WP application:
    1. Runs `itree_steps` and normalizes `bind_assoc`/`bind_ret`/`bind_ret_right`.
    2. Tries direct `iapply`; if the goal's ITree is `ITree.bind`, applies `wp_bind`.
    3. Handles CPS specs, `← bind_ret_right` specs (`cell_get`/`rc_deref`/etc.),
       direct-style specs via `wpWith_apply_wand_rule` (leaving `∀ r, Q r -∗ ...` as
       a single continuation goal), and `wp` / `wpWith` / `wpPure` / `wpM` transparently. -/
elab "wp_apply " colGt pmtStx:pmTerm : tactic => do
  let pmt ← liftMacroM <| PMTerm.parse pmtStx
  if (← getGoals).isEmpty then return
  let g0Type ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
  if (parseIrisGoal? g0Type).isNone then
    evalTactic (← `(tactic| istart))
  evalTactic (← `(tactic| itree_steps))
  if (← getGoals).isEmpty then return
  evalTactic (← `(tactic|
    try simp only [LeanDev.ITree.bind_assoc, LeanDev.ITree.bind_ret, LeanDev.ITree.bind_ret_right]))
  -- Try direct match before `wp_bind` (handles tail calls cleanly)
  if ← tryDirectIApplyPM pmt then
    tryDischargeNewDataValTyGoals
    return
  -- If the goal's ITree is an `ITree.bind`, split with `wp_bind`
  let g ← getMainGoal
  let ty ← g.withContext do instantiateMVars (← g.getType)
  if let some ig := parseIrisGoal? ty then
    if let some p ← g.withContext (parseITreeWpGoal? ig.goal) then
      if ← g.withContext (isTreeBind? p.tree) then
        evalTactic (← `(tactic| wp_bind))
  -- Try CPS / reducible / defeq direct match first, then direct-style wand fallback
  if ← tryDirectIApplyPM pmt then
    tryDischargeNewDataValTyGoals
    return
  if let .ok () ← tryApplyDefEqOrWand pmt false then
    tryDischargeNewDataValTyGoals
    return
  match ← tryApplyDefEqOrWand pmt true with
  | .ok () =>
    tryDischargeNewDataValTyGoals
    return
  | .error err =>
    throwError "wp_apply: could not apply {pmtStx} ({err}) to goal:\n{← (← getMainGoal).withContext (ppGoal (← getMainGoal))}"

end Wave3WPApply

section Wave3AdequacyAndTactics

theorem wrapFnToSem_nil_int_eq {Eff : LeanDev.ITree.Effect} {fd : LLBC.FunDecl}
    {f_lean : LLBCSharp.FnLean Eff (LLBCSharp.toSymbolicFunDecl fd)}
    {f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) Int}
    (hp : fd.params = [] := by rfl) (hrt : fd.retTy = .int := by rfl)
    (hf : HEq f_lean f_main := by exact HEq.rfl) :
    LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl fd) f_lean [] =
      LeanDev.ITree.ITree.bind (f_main ()).catchUnwind (fun
        | .inl r => .ret (.inl (.lit (.int r), []))
        | .inr () => .ret (.inr [])) := by
  rcases fd with ⟨name, regions, params, locals, retVar, retTy, body, outlives⟩
  simp only at hp hrt
  subst hp hrt
  cases hf
  unfold LLBCSharp.wrapFnToSem LLBCSharp.toSymbolicFunDecl LLBCSharp.ofDataTuple
    LLBCSharp.wrapReturnData
  dsimp only [List.map, List.any, LLBCSharp.FunDecl.hasNonStaticMutSignature,
    LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows, LLBCSharp.toDataVal]
  simp only [Bool.or_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  congr 1
  funext s; cases s <;> rfl

theorem wrapFnToSem_nil_bool_eq {Eff : LeanDev.ITree.Effect} {fd : LLBC.FunDecl}
    {f_lean : LLBCSharp.FnLean Eff (LLBCSharp.toSymbolicFunDecl fd)}
    {f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) Bool}
    (hp : fd.params = [] := by rfl) (hrt : fd.retTy = .bool := by rfl)
    (hf : HEq f_lean f_main := by exact HEq.rfl) :
    LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl fd) f_lean [] =
      LeanDev.ITree.ITree.bind (f_main ()).catchUnwind (fun
        | .inl r => .ret (.inl (.lit (.bool r), []))
        | .inr () => .ret (.inr [])) := by
  rcases fd with ⟨name, regions, params, locals, retVar, retTy, body, outlives⟩
  simp only at hp hrt
  subst hp hrt
  cases hf
  unfold LLBCSharp.wrapFnToSem LLBCSharp.toSymbolicFunDecl LLBCSharp.ofDataTuple
    LLBCSharp.wrapReturnData
  dsimp only [List.map, List.any, LLBCSharp.FunDecl.hasNonStaticMutSignature,
    LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows, LLBCSharp.toDataVal]
  simp only [Bool.or_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  congr 1
  funext s; cases s <;> rfl

theorem wrapFnToSem_llbc_nil_unit_eq {Eff : LeanDev.ITree.Effect} {fd : LLBC.FunDecl}
    {f_lean : LLBCSharp.FnLean Eff (LLBCSharp.toSymbolicFunDecl fd)}
    {f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) Unit}
    (hp : fd.params = [] := by rfl) (hrt : fd.retTy = .unit := by rfl)
    (hf : HEq f_lean f_main := by exact HEq.rfl) :
    LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl fd) f_lean [] =
      LeanDev.ITree.ITree.bind (f_main ()).catchUnwind (fun
        | .inl () => .ret (.inl (.lit .unit, []))
        | .inr () => .ret (.inr [])) := by
  rcases fd with ⟨name, regions, params, locals, retVar, retTy, body, outlives⟩
  simp only at hp hrt
  subst hp hrt
  cases hf
  unfold LLBCSharp.wrapFnToSem LLBCSharp.toSymbolicFunDecl LLBCSharp.ofDataTuple
    LLBCSharp.wrapReturnData
  dsimp only [List.map, List.any, LLBCSharp.FunDecl.hasNonStaticMutSignature,
    LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows, LLBCSharp.toDataVal]
  simp only [Bool.or_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  congr 1
  funext s; cases s <;> rfl

/-- Lift `wp MSpecs E t (fun r => ⌜r = a⌝)` to
    `wp MSpecs E (ITree.bind t (fun r => .ret ((LLBC.DataVal.lit (toLit r), []) : LLBCSharp.FnRetData Eff))) (fun r => ⌜r.1 = LLBC.DataVal.lit (toLit a)⌝)`
    for any `Eff`, `MSpecs`, and `E`. -/
theorem wp_bind_ret_lit_of_wp {hlc : HasLC} {GF : BundledGFunctors}
    [_root_.Iris.InvGS_gen hlc GF] {Eff : LeanDev.ITree.Effect}
    {α : Type} (toLit : α → LLBC.Lit) (a : α)
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (E : CoPset)
    (t : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) α) :
    LeanDev.ITree.Iris.wp MSpecs E t (fun r => iprop(⌜r = a⌝)) ⊢
      LeanDev.ITree.Iris.wp MSpecs E
        (LeanDev.ITree.ITree.bind t (fun r => .ret ((LLBC.DataVal.lit (toLit r), []) : LLBCSharp.FnRetData Eff)))
        (fun r => iprop(⌜r.1 = LLBC.DataVal.lit (toLit a)⌝)) := by
  iintro Hwp
  iapply LeanDev.ITree.Iris.wp_bind
  iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MSpecs) (M := E)
    (Φ₁ := fun r => iprop(⌜r = a⌝))) $$ [] Hwp
  iintro %r %hr
  subst hr
  rw [LeanDev.ITree.Iris.wp_ret]
  imodintro
  ipureintro
  rfl

/-- Lift `wp MSpecs E t (fun r => ⌜r = a⌝)` across Tier-1 `ITree.bind t.catchUnwind k_ret` into
    `FnOutcome Eff` literal postcondition (`Sum.casesOn r ...`). -/
theorem wp_bind_catchUnwind_lit_of_wp {hlc : HasLC} {GF : BundledGFunctors}
    [_root_.Iris.InvGS_gen hlc GF] {Eff : LeanDev.ITree.Effect}
    {α : Type} (toLit : α → LLBC.Lit) (a : α)
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (E : CoPset)
    (t : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) α)
    {k_ret : α ⊕ PUnit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) (LLBCSharp.FnOutcome Eff)}
    (hk_inl : ∀ x, k_ret (.inl x) = .ret (.inl (.lit (toLit x), []))) :
    LeanDev.ITree.Iris.wp MSpecs E t (fun r => iprop(⌜r = a⌝)) ⊢
      LeanDev.ITree.Iris.wp MSpecs E
        (LeanDev.ITree.ITree.bind t.catchUnwind k_ret)
        (fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = .lit (toLit a)) (fun _ => False)⌝)) := by
  dsimp only [LeanDev.ITree.Iris.wp]
  rw [LeanDev.ITree.Iris.wpWithAbort_bind_eq, LeanDev.ITree.Iris.wpWithAbort_catchUnwind_eq]
  iintro Hwp
  iapply (LeanDev.ITree.Iris.wpWithAbort_wand_fupd (MSpecs := MSpecs) (M := E)) $$ [] [] [] Hwp
  · iintro Hfalse; iexfalso; iexact Hfalse
  · iintro Hfalse; iexfalso; iexact Hfalse
  · iintro %x %hx; subst hx
    rw [hk_inl x, LeanDev.ITree.Iris.wpWithAbort_ret]
    imodintro; imodintro; ipureintro; rfl

/-- Custom-`GF` Iris `.NotStuck` adequacy for an `int`-returning entry point (allocating `|={⊤}=>`). -/
theorem pl_adequate_int_of_linkedProg_wp_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    {sig : LLBC.FunSig} (n : Int) (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) Int)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    {k_ret : Int ⊕ PUnit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) (LLBCSharp.FnOutcome Eff)}
    (hsem_eq : f_sem [] = LeanDev.ITree.ITree.bind (f_main ()).catchUnwind k_ret)
    (Hinit : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := linkedProgGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySound .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wp (MSpecs γt) ⊤ (f_main ()) (fun r => iprop(⌜r = n⌝)))
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide)
    (hk_inl : ∀ m, k_ret (.inl m) = .ret (.inl (.lit (.int m), [])) := by intro _; rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int n)]) := by
  refine pl_adequate_lit_of_linkedProg_wp_gen (GF := GF) hnodup hext_wf hbc
    (.int n) hfind_sig hparams hnb hfind_sem (fun [LLBC.Iris.LLBCBaseGS .hasLC GF] γt => ?_)
    hext_flat
  imod (@Hinit inferInstance γt) with ⟨%MSpecs, %hext_sound, Hwp_i⟩
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro; exact hext_sound
  · rw [hsem_eq]
    iapply (wp_bind_catchUnwind_lit_of_wp .int n (MSpecs γt) ⊤ (f_main ()) hk_inl) $$ Hwp_i

/-- Custom-`GF` Iris `.NotStuck` adequacy for a `bool`-returning entry point (allocating `|={⊤}=>`). -/
theorem pl_adequate_bool_of_linkedProg_wp_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    {sig : LLBC.FunSig} (b : Bool) (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) Bool)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    {k_ret : Bool ⊕ PUnit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) (LLBCSharp.FnOutcome Eff)}
    (hsem_eq : f_sem [] = LeanDev.ITree.ITree.bind (f_main ()).catchUnwind k_ret)
    (Hinit : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := linkedProgGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySound .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wp (MSpecs γt) ⊤ (f_main ()) (fun r => iprop(⌜r = b⌝)))
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide)
    (hk_inl : ∀ c, k_ret (.inl c) = .ret (.inl (.lit (.bool c), [])) := by intro _; rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (PL.compileLit (.bool b))]) := by
  refine pl_adequate_lit_of_linkedProg_wp_gen (GF := GF) hnodup hext_wf hbc
    (.bool b) hfind_sig hparams hnb hfind_sem (fun [LLBC.Iris.LLBCBaseGS .hasLC GF] γt => ?_)
    hext_flat
  imod (@Hinit inferInstance γt) with ⟨%MSpecs, %hext_sound, Hwp_b⟩
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro; exact hext_sound
  · rw [hsem_eq]
    iapply (wp_bind_catchUnwind_lit_of_wp .bool b (MSpecs γt) ⊤ (f_main ()) hk_inl) $$ Hwp_b

/-- Non-allocating custom-`GF` Iris `.NotStuck` adequacy for any literal-returning entry point
    taking `MSpecs`, `hext_sound`, and `hwp` directly. -/
theorem pl_adequate_lit_of_linkedProg_wp_gen'
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (MSpecs : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF],
      LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (hext_sound : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC GF],
      ∀ ef ∈ lp.externFuns, ExternFnBodySound .NotStuck (@MSpecs inst) lp ef)
    {sig : LLBC.FunSig} (l : LLBC.Lit) (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (hwp : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := linkedProgGS lp;
      ⊢@{IProp GF}
        LeanDev.ITree.Iris.wp ((@MSpecs inst) γt) ⊤ (f_sem [])
          (fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = .lit l) (fun _ => False)⌝)))
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (PL.compileLit l)]) := by
  refine pl_adequate_lit_of_linkedProg_wp_gen (GF := GF) hnodup hext_wf hbc l
    hfind_sig hparams hnb hfind_sem (fun [inst : LLBC.Iris.LLBCBaseGS .hasLC GF] γt => ?_)
    hext_flat
  imodintro
  iexists (@MSpecs inst)
  isplitl []
  · ipureintro; exact @hext_sound inst
  · iapply (@hwp inst γt)

/-- Non-allocating custom-`GF` Iris `.NotStuck` adequacy for an `int`-returning entry point
    taking `MSpecs`, `hext_sound`, and `hwp` directly. -/
theorem pl_adequate_int_of_linkedProg_wp_gen'
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (MSpecs : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF],
      LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (hext_sound : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC GF],
      ∀ ef ∈ lp.externFuns, ExternFnBodySound .NotStuck (@MSpecs inst) lp ef)
    {sig : LLBC.FunSig} (n : Int) (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) Int)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    {k_ret : Int ⊕ PUnit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) (LLBCSharp.FnOutcome Eff)}
    (hsem_eq : f_sem [] = LeanDev.ITree.ITree.bind (f_main ()).catchUnwind k_ret)
    (hwp : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := linkedProgGS lp;
      ⊢@{IProp GF}
        LeanDev.ITree.Iris.wp ((@MSpecs inst) γt) ⊤ (f_main ()) (fun r => iprop(⌜r = n⌝)))
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide)
    (hk_inl : ∀ m, k_ret (.inl m) = .ret (.inl (.lit (.int m), [])) := by intro _; rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int n)]) := by
  refine pl_adequate_int_of_linkedProg_wp_gen (GF := GF) hnodup hext_wf hbc n
    hfind_sig hparams hnb f_main hfind_sem hsem_eq
    (fun [inst : LLBC.Iris.LLBCBaseGS .hasLC GF] γt => ?_)
    hext_flat hk_inl
  imodintro
  iexists (@MSpecs inst)
  isplitl []
  · ipureintro; exact @hext_sound inst
  · iapply (@hwp inst γt)

/-- Non-allocating custom-`GF` Iris `.NotStuck` adequacy for a `bool`-returning entry point
    taking `MSpecs`, `hext_sound`, and `hwp` directly. -/
theorem pl_adequate_bool_of_linkedProg_wp_gen'
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (MSpecs : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF],
      LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (hext_sound : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC GF],
      ∀ ef ∈ lp.externFuns, ExternFnBodySound .NotStuck (@MSpecs inst) lp ef)
    {sig : LLBC.FunSig} (b : Bool) (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) Bool)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    {k_ret : Bool ⊕ PUnit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) (LLBCSharp.FnOutcome Eff)}
    (hsem_eq : f_sem [] = LeanDev.ITree.ITree.bind (f_main ()).catchUnwind k_ret)
    (hwp : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := linkedProgGS lp;
      ⊢@{IProp GF}
        LeanDev.ITree.Iris.wp ((@MSpecs inst) γt) ⊤ (f_main ()) (fun r => iprop(⌜r = b⌝)))
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide)
    (hk_inl : ∀ c, k_ret (.inl c) = .ret (.inl (.lit (.bool c), [])) := by intro _; rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (PL.compileLit (.bool b))]) := by
  refine pl_adequate_bool_of_linkedProg_wp_gen (GF := GF) hnodup hext_wf hbc b
    hfind_sig hparams hnb f_main hfind_sem hsem_eq
    (fun [inst : LLBC.Iris.LLBCBaseGS .hasLC GF] γt => ?_)
    hext_flat hk_inl
  imodintro
  iexists (@MSpecs inst)
  isplitl []
  · ipureintro; exact @hext_sound inst
  · iapply (@hwp inst γt)

/-- Non-allocating custom-`GF` Iris `.NotStuck` adequacy for a `()`-returning entry point
    taking `MSpecs`, `hext_sound`, and `hwp` directly. -/
theorem pl_adequate_unit_of_linkedProg_wp_gen'
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProg Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv (LLBCSharp.toSymbolicFunDecl fd) f_sem)
    (MSpecs : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF],
      LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (hext_sound : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC GF],
      ∀ ef ∈ lp.externFuns, ExternFnBodySound .NotStuck (@MSpecs inst) lp ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) Unit)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    {k_ret : Unit ⊕ PUnit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) (LLBCSharp.FnOutcome Eff)}
    (hsem_eq : f_sem [] = LeanDev.ITree.ITree.bind (f_main ()).catchUnwind k_ret)
    (hwp : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := linkedProgGS lp;
      ⊢@{IProp GF}
        LeanDev.ITree.Iris.wp ((@MSpecs inst) γt) ⊤ (f_main ()) (fun r => iprop(⌜r = ()⌝)))
    (hext_flat : (lp.externFuns.all ExternFun.isFlatWF) = Bool.true := by decide)
    (hk_inl : ∀ u, k_ret (.inl u) = .ret (.inl (.lit .unit, [])) := by intro u; cases u; rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  refine pl_adequate_lit_of_linkedProg_wp_gen' (GF := GF) hnodup hext_wf hbc
    MSpecs hext_sound .unit hfind_sig hparams hnb hfind_sem
    (fun [inst : LLBC.Iris.LLBCBaseGS .hasLC GF] γt => ?_)
    hext_flat
  rw [hsem_eq]
  iapply (wp_bind_catchUnwind_lit_of_wp (fun _ => .unit) () ((@MSpecs inst) γt) ⊤ (f_main ()) hk_inl)
  iapply (@hwp inst γt)

private partial def collectListWhnfElems? (e : Expr) : MetaM (Option (Expr × List Expr)) := do
  let e' ← whnf e
  let e' := e'.consumeMData
  if e'.isAppOfArity ``List.nil 1 then
    return some (e'.appArg!, [])
  else if e'.isAppOfArity ``List.cons 3 then
    let elemTy := e'.getArg! 0
    let hd := e'.getArg! 1
    let some (_, tl) ← collectListWhnfElems? (e'.getArg! 2) | return none
    return some (elemTy, hd :: tl)
  else
    return none

private def externMemCasesCore (hMemIdent : Ident) : TacticM Unit := do
  let gs ← getGoals
  if gs.isEmpty then return
  let g := gs[0]!
  let (elemExpr, listExpr, hMemFVarId) ← g.withContext do
    let some decl := (← getLCtx).findFromUserName? hMemIdent.getId
      | throwError "extern_mem_cases: missing membership hypothesis {hMemIdent}"
    let ty ← instantiateMVars decl.type
    let ty := ty.consumeMData
    unless ty.isAppOfArity ``Membership.mem 5 do
      throwError "extern_mem_cases: expected Membership.mem, got {ty}"
    pure (ty.getArg! 4, ty.getArg! 3, decl.fvarId)
  let some (elemTy, elems) ← g.withContext (collectListWhnfElems? listExpr)
    | throwError "extern_mem_cases: could not reduce list {listExpr}"
  let listTy := mkApp (mkConst ``List [Level.zero]) elemTy
  let nilExpr := mkApp (mkConst ``List.nil [Level.zero]) elemTy
  let litListExpr := elems.foldr
    (fun hd tl => mkApp3 (mkConst ``List.cons [Level.zero]) elemTy hd tl) nilExpr
  let eqTy ← g.withContext (mkEq listExpr litListExpr)
  let heqPf ← g.withContext do
    let mvar ← mkFreshExprMVar eqTy
    let restGoals ← getGoals
    setGoals [mvar.mvarId!]
    evalTactic (← `(tactic| first | rfl | decide))
    let rem ← getGoals
    if !rem.isEmpty then
      throwError "extern_mem_cases: could not prove list equality {eqTy}"
    setGoals restGoals
    instantiateMVars mvar
  let g' ← g.withContext do
    let pred ← withLocalDeclD `xs listTy fun xs => do
      mkLambdaFVars #[xs] (← mkAppM ``Membership.mem #[xs, elemExpr])
    let hCongr ← mkAppM ``congrArg #[pred, heqPf]
    let newTy ← mkAppM ``Membership.mem #[litListExpr, elemExpr]
    let res ← g.replaceLocalDecl hMemFVarId newTy hCongr
    pure res.mvarId
  replaceMainGoal [g']
  let mut branchGoals : Array MVarId := #[]
  for _ in elems do
    let curGs ← getGoals
    if curGs.isEmpty then break
    let heqId := mkIdent (← mkFreshUserName `h_mem_eq)
    evalTactic (← `(tactic| rcases List.mem_cons.mp $hMemIdent with $heqId | $hMemIdent))
    let gsAfter ← getGoals
    match gsAfter with
    | [] => break
    | gHead :: rest =>
      setGoals [gHead]
      evalTactic (← `(tactic| try subst $heqId))
      branchGoals := branchGoals ++ (← getGoals).toArray
      setGoals rest
  let gsEnd ← getGoals
  if !gsEnd.isEmpty then
    let hMemElim ← liftMacroM `(Lean.Parser.Tactic.elimTarget| $hMemIdent:ident)
    evalTactic (← `(tactic| try cases $hMemElim))
  let tailGs ← getGoals
  setGoals (branchGoals.toList ++ tailGs)

/-- Split a `∀ x ∈ xs, P x` goal (or an existing `x ∈ xs` hypothesis when already introduced)
    into one substituted subgoal per element of `xs`, discharging the empty tail cleanly. -/
elab "extern_mem_cases" : tactic => do
  let gs ← getGoals
  if gs.isEmpty then return
  let g := gs[0]!
  let tgt ← g.withContext do instantiateMVars (← g.getType)
  let tgt := tgt.consumeMData
  if tgt.isForall then
    let xName ← mkFreshUserName `ef_mem
    let hName ← mkFreshUserName `hef_mem
    let xId := mkIdent xName
    let hId := mkIdent hName
    evalTactic (← `(tactic| intro $xId $hId))
    externMemCasesCore hId
  else
    let some hMemName ← g.withContext do
      let mut found : Option Name := none
      for decl in (← getLCtx) do
        if decl.isImplementationDetail then continue
        let ty := (← instantiateMVars decl.type).consumeMData
        if ty.isAppOfArity ``Membership.mem 5 then
          found := some decl.userName
          break
      pure found
      | throwError "extern_mem_cases: expected `∀ x ∈ xs, ...` goal or `x ∈ xs` hypothesis"
    externMemCasesCore (mkIdent hMemName)

/-- Split `∀ ef ∈ lp.externFuns, ef.WellFormed` via `extern_mem_cases` and attempt
    `prove_extern_wf` on each branch. -/
elab "prove_extern_wf_all" : tactic => do
  evalTactic (← `(tactic| extern_mem_cases))
  let gs ← getGoals
  let mut rem : List MVarId := []
  for g in gs do
    let s ← saveState
    setGoals [g]
    try
      evalTactic (← `(tactic| prove_extern_wf))
      rem := rem ++ (← getGoals)
    catch _ =>
      restoreState s
      rem := rem ++ [g]
  setGoals rem

end Wave3AdequacyAndTactics

section Wave3TernaryExtern

private theorem toDataTuple_eq_triple_of_eq {τs : List LLBCSharp.Ty} {τ₀ τ₁ τ₂ : LLBCSharp.Ty}
    (h : τs = [τ₀, τ₁, τ₂]) (args : LLBCSharp.EraseTuple τs) :
    LLBCSharp.toDataTuple τs args =
      [LLBCSharp.toDataVal τ₀ (cast (congrArg LLBCSharp.EraseTuple h) args).1,
       LLBCSharp.toDataVal τ₁ (cast (congrArg LLBCSharp.EraseTuple h) args).2.1,
       LLBCSharp.toDataVal τ₂ (cast (congrArg LLBCSharp.EraseTuple h) args).2.2] := by
  subst h; rfl

/-- Ternary `(&'ρ τ₀) × τ₁ × τ₂` `ExternFnBodySound` entry combinator (backing
    `externFnBodySound_ternary_shr_plain_plain'`). -/
theorem externFnBodySound_ternary_shr_plain_plain {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    {p₀ p₁ p₂ : LLBC.Var} {ρ : LLBC.RegionVar} {τ₀ τ₁ τ₂ : LLBC.Ty} {pl_p₀ pl_p₁ pl_p₂ : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [(p₀, .ref ρ τ₀), (p₁, τ₁), (p₂, τ₂)] := by rfl)
    (hnb₁ : (LLBCSharp.toSymbolicTy τ₁).hasBorrows = Bool.false := by rfl)
    (hnb₂ : (LLBCSharp.toSymbolicTy τ₂).hasBorrows = Bool.false := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p₀, pl_p₁, pl_p₂] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (x₀ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₀))
            (x₁ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₁))
            (x₂ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₂))
            (ℓ_pl : LLBC.Loan) (F_in : LLBCSharp.IrisWP.PosFrac)
            (q : Qp) (v₀_in : LLBC.Val) (a : PL.Addr)
            (vs₁ vs₂ : PL.PLVal) (v₁_llbc v₂_llbc : LLBC.Val),
            i.arg_pls = [[.ptr a], vs₁, vs₂] →
            i.arg_llbcs = [.borrowShr ℓ_pl, v₁_llbc, v₂_llbc] →
            i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀,
              LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁,
              LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₂) x₂] →
            i.shrArgs = [(ρ, ℓ_pl, F_in, v₀_in)] →
            LLBCSharp.IrisWP.ShrPlainValTy (LLBCSharp.toSymbolicTy τ₀) v₀_in
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀) →
            v₀_in.sizeof = (LLBCSharp.toSymbolicTy τ₀).sizeof →
            LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ₁) v₁_llbc
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁) →
            LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ₂) v₂_llbc
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₂) x₂) →
            ∀ (calleeEnv : PL.Iris.VarEnv) (b₀ b₁ b₂ : PL.BlockId)
              (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
              localBlocks'.length = ef.plDecl.locals.length →
              (∀ y, calleeEnv y = PL.lookupVarBlock
                ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (pl_p₂, b₂) :: (ef.plDecl.retVar, retBlock) ::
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
                LLBC.Iris.ownVal γt v₂_llbc vs₂ -∗
                LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) (x₀, x₁, x₂)))
                  (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
                (retBlock ↦sz ef.plDecl.retSz) -∗
                (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                (b₀ ↦sz 1) -∗
                (⟨b₀, 0⟩ ↦slice [.ptr a]) -∗
                (b₁ ↦sz vs₁.length) -∗
                (⟨b₁, 0⟩ ↦slice vs₁) -∗
                (b₂ ↦sz vs₂.length) -∗
                (⟨b₂, 0⟩ ↦slice vs₂) -∗
                PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (b₀ :: b₁ :: b₂ :: localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i))
    (hnb₀ : (LLBCSharp.toSymbolicTy τ₀).hasBorrows = Bool.false := by
      simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fnLean (ef := ef) (fLean := fLean) hfind_sem hsem ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  have hlen_pls : i.arg_pls.length = 3 := by
    have h := i.hlen_pls
    rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  obtain ⟨vs₀, vs₁, vs₂, hvs_in⟩ := list_exists_3_of_len_eq hlen_pls
  obtain ⟨v₀_llbc, v₁_llbc, v₂_llbc, hv_in_llbc⟩ :=
    list_exists_3_of_len_eq (by simpa [hparam] using hl_llbc)
  have h_tys : ef.sig.toSymbolicStub.params.map Prod.snd =
      [.ref ρ (LLBCSharp.toSymbolicTy τ₀), LLBCSharp.toSymbolicTy τ₁,
       LLBCSharp.toSymbolicTy τ₂] := by
    simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]
  let xs : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₀) ×
      LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₁) ×
      LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₂) :=
    cast (congrArg LLBCSharp.EraseTuple h_tys) args
  have hargs_cast : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm (xs.1, xs.2.1, xs.2.2) :=
    cast_symm_eq (congrArg LLBCSharp.EraseTuple h_tys) args
  have hhvs_eq : i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) xs.1,
      LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) xs.2.1,
      LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₂) xs.2.2] := by
    rw [hargs_eq]; exact toDataTuple_eq_triple_of_eq h_tys args
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy, List.map,
    List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ htm_rest1 =>
    cases htm_rest1 with
    | cons htm₁ htm_rest2 =>
      cases htm_rest2 with
      | cons htm₂ _ =>
        obtain ⟨ℓ_pl, rfl⟩ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_shr_plain hnb₀ htm₀
        have hplain₁ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_plain hnb₁ htm₁
        have hplain₂ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_plain hnb₂ htm₂
        simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hshr
        rw [LLBCSharp.IrisWP.llbcShrLeaves_eq_nil_of_hasBorrows_false hnb₁,
            LLBCSharp.IrisWP.llbcShrLeaves_eq_nil_of_hasBorrows_false hnb₂,
            List.append_nil, List.append_nil] at hshr
        obtain ⟨⟨ρ_s, ℓ_s, F_in, v₀_in⟩, hx_shr, hr_eq, hℓ_eq, hshr_plain, hv₀_sz⟩ :=
          shrTokMatch_singleton_inv hshr hnb₀
        dsimp only at hr_eq hℓ_eq hshr_plain hv₀_sz
        subst ρ_s; subst ℓ_s
        letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
        iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
          %hframe Hret_sz Hret_sl Hblocks
        rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
        rw [hvs_in] at hlen_pb
        obtain ⟨b₀, b₁, b₂, rfl⟩ := list_exists_3_of_len_eq hlen_pb
        have henv' : ∀ y, calleeEnv y = PL.lookupVarBlock
            ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (pl_p₂, b₂) :: (ef.plDecl.retVar, retBlock) ::
              (ef.plDecl.locals.map Prod.fst).zip localBlocks') y := by
          intro y; simpa [hpl_params] using henv y
        irevert Hargs
        rw [hvs_in, hv_in_llbc]
        simp only [List.zip_cons_cons, List.zip_nil_left]
        iintro Hargs
        icases BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown0⟩, Hargs⟩
        icases BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown1⟩, Hargs⟩
        icases BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown2⟩, _⟩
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
        rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons]
        iintro ⟨Hb₀_sz, Hb₀_sl, Hb₁_sz, Hb₁_sl, Hb₂_sz, Hb₂_sl, Hloc⟩
        irevert Hwp
        have hwp_rw : fLean args =
            fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy])
              (xs.1, xs.2.1, xs.2.2)) := by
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
                  (x₂ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₂))
                  (ℓ_pl : LLBC.Loan) (F_in : LLBCSharp.IrisWP.PosFrac)
                  (q : Qp) (v₀_in : LLBC.Val) (a : PL.Addr)
                  (vs₁ vs₂ : PL.PLVal) (v₁_llbc v₂_llbc : LLBC.Val),
                  i.arg_pls = [[.ptr a], vs₁, vs₂] →
                  i.arg_llbcs = [.borrowShr ℓ_pl, v₁_llbc, v₂_llbc] →
                  i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀,
                    LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁,
                    LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₂) x₂] →
                  i.shrArgs = [(ρ, ℓ_pl, F_in, v₀_in)] →
                  LLBCSharp.IrisWP.ShrPlainValTy (LLBCSharp.toSymbolicTy τ₀) v₀_in
                    (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀) →
                  v₀_in.sizeof = (LLBCSharp.toSymbolicTy τ₀).sizeof →
                  LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ₁) v₁_llbc
                    (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁) →
                  LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ₂) v₂_llbc
                    (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₂) x₂) →
                  ∀ (calleeEnv : PL.Iris.VarEnv) (b₀ b₁ b₂ : PL.BlockId)
                    (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
                    localBlocks'.length = ef.plDecl.locals.length →
                    (∀ y, calleeEnv y = PL.lookupVarBlock
                      ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (pl_p₂, b₂) :: (ef.plDecl.retVar, retBlock) ::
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
                      LLBC.Iris.ownVal γt v₂_llbc vs₂ -∗
                      LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                        (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) (x₀, x₁, x₂)))
                        (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
                      (retBlock ↦sz ef.plDecl.retSz) -∗
                      (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                      (b₀ ↦sz 1) -∗
                      (⟨b₀, 0⟩ ↦slice [.ptr a]) -∗
                      (b₁ ↦sz vs₁.length) -∗
                      (⟨b₁, 0⟩ ↦slice vs₁) -∗
                      (b₂ ↦sz vs₂.length) -∗
                      (⟨b₂, 0⟩ ↦slice vs₂) -∗
                      PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                      LLBC.Iris.LWP γt
                        (PL.Iris.Expr.callWrap (b₀ :: b₁ :: b₂ :: localBlocks') retBlock ef.plDecl.retSz
                          (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                        st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                          lp.toSymbolicProg i) := hbody
        iapply (hbody' γt E hsub i hi_fn hi_fd xs.1 xs.2.1 xs.2.2 ℓ_pl F_in q v₀_in a
          vs₁ vs₂ v₁_llbc v₂_llbc hvs_in hv_in_llbc hhvs_eq hx_shr hshr_plain hv₀_sz
          hplain₁ hplain₂ calleeEnv b₀ b₁ b₂ localBlocks' retBlock hlen_lb henv') $$
          Hprog Hall Haddr Hshr_cells [Hrem] Hown1 Hown2 Hwp
          Hret_sz Hret_sl Hb₀_sz Hb₀_sl Hb₁_sz Hb₁_sl Hb₂_sz Hb₂_sl Hloc
        iintro Htok; iapply Hrem; unfold LLBC.Iris.shrLoanTok; iexact Htok

/-- Instance-clean ternary `(&'ρ τ₀) × τ₁ × τ₂` `ExternFnBodySound` entry combinator. -/
theorem externFnBodySound_ternary_shr_plain_plain' {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [base : LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    {p₀ p₁ p₂ : LLBC.Var} {ρ : LLBC.RegionVar} {τ₀ τ₁ τ₂ : LLBC.Ty} {pl_p₀ pl_p₁ pl_p₂ : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [(p₀, .ref ρ τ₀), (p₁, τ₁), (p₂, τ₂)] := by rfl)
    (hnb₁ : (LLBCSharp.toSymbolicTy τ₁).hasBorrows = Bool.false := by rfl)
    (hnb₂ : (LLBCSharp.toSymbolicTy τ₂).hasBorrows = Bool.false := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p₀, pl_p₁, pl_p₂] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (x₀ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₀))
            (x₁ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₁))
            (x₂ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₂))
            (ℓ_pl : LLBC.Loan) (F_in : LLBCSharp.IrisWP.PosFrac)
            (q : Qp) (v₀_in : LLBC.Val) (a : PL.Addr)
            (vs₁ vs₂ : PL.PLVal) (v₁_llbc v₂_llbc : LLBC.Val),
            i.arg_pls = [[.ptr a], vs₁, vs₂] →
            i.arg_llbcs = [.borrowShr ℓ_pl, v₁_llbc, v₂_llbc] →
            i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀,
              LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁,
              LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₂) x₂] →
            i.shrArgs = [(ρ, ℓ_pl, F_in, v₀_in)] →
            LLBCSharp.IrisWP.ShrPlainValTy (LLBCSharp.toSymbolicTy τ₀) v₀_in
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀) →
            v₀_in.sizeof = (LLBCSharp.toSymbolicTy τ₀).sizeof →
            LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ₁) v₁_llbc
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁) →
            LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ₂) v₂_llbc
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₂) x₂) →
            ∀ (calleeEnv : PL.Iris.VarEnv) (b₀ b₁ b₂ : PL.BlockId)
              (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
              localBlocks'.length = ef.plDecl.locals.length →
              (∀ y, calleeEnv y = PL.lookupVarBlock
                ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (pl_p₂, b₂) :: (ef.plDecl.retVar, retBlock) ::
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
                LLBC.Iris.ownVal γt v₂_llbc vs₂ -∗
                LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) (x₀, x₁, x₂)))
                  (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
                (retBlock ↦sz ef.plDecl.retSz) -∗
                (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                (b₀ ↦sz 1) -∗
                (⟨b₀, 0⟩ ↦slice [.ptr a]) -∗
                (b₁ ↦sz vs₁.length) -∗
                (⟨b₁, 0⟩ ↦slice vs₁) -∗
                (b₂ ↦sz vs₂.length) -∗
                (⟨b₂, 0⟩ ↦slice vs₂) -∗
                PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (b₀ :: b₁ :: b₂ :: localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i))
    (hnb₀ : (LLBCSharp.toSymbolicTy τ₀).hasBorrows = Bool.false := by
      simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]) :
    ExternFnBodySound st MSpecs lp ef :=
  externFnBodySound_ternary_shr_plain_plain hfind_sem hsem hparam hnb₁ hnb₂ hpl_params hbody hnb₀

/-- Ternary `(&'ρ τ₀) × τ₁ × τ₂` `fSem`-based `ExternFnBodySound` entry combinator. -/
theorem externFnBodySound_fSem_ternary_shr_plain_plain {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [base : LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {p₀ p₁ p₂ : LLBC.Var} {ρ : LLBC.RegionVar} {τ₀ τ₁ τ₂ : LLBC.Ty}
    {pl_p₀ pl_p₁ pl_p₂ : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hparam : ef.sig.params = [(p₀, .ref ρ τ₀), (p₁, τ₁), (p₂, τ₂)] := by rfl)
    (hnb₁ : (LLBCSharp.toSymbolicTy τ₁).hasBorrows = Bool.false := by rfl)
    (hnb₂ : (LLBCSharp.toSymbolicTy τ₂).hasBorrows = Bool.false := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p₀, pl_p₁, pl_p₂] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (hv₀ hv₁ hv₂ : LLBCSharp.DataVal)
            (ℓ_pl : LLBC.Loan) (F_in : LLBCSharp.IrisWP.PosFrac)
            (q : Qp) (v₀_in : LLBC.Val) (a : PL.Addr)
            (vs₁ vs₂ : PL.PLVal) (v₁_llbc v₂_llbc : LLBC.Val),
            i.arg_pls = [[.ptr a], vs₁, vs₂] →
            i.arg_llbcs = [.borrowShr ℓ_pl, v₁_llbc, v₂_llbc] →
            i.arg_hvs = [hv₀, hv₁, hv₂] →
            i.shrArgs = [(ρ, ℓ_pl, F_in, v₀_in)] →
            LLBCSharp.IrisWP.ShrPlainValTy (LLBCSharp.toSymbolicTy τ₀) v₀_in hv₀ →
            v₀_in.sizeof = (LLBCSharp.toSymbolicTy τ₀).sizeof →
            LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ₁) v₁_llbc hv₁ →
            LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ₂) v₂_llbc hv₂ →
            ∀ (calleeEnv : PL.Iris.VarEnv) (b₀ b₁ b₂ : PL.BlockId)
              (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
              localBlocks'.length = ef.plDecl.locals.length →
              (∀ y, calleeEnv y = PL.lookupVarBlock
                ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (pl_p₂, b₂) :: (ef.plDecl.retVar, retBlock) ::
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
                LLBC.Iris.ownVal γt v₂_llbc vs₂ -∗
                LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E i.Φ_fail (ef.fSem [hv₀, hv₁, hv₂]) i.Ψ_itree -∗
                (retBlock ↦sz ef.plDecl.retSz) -∗
                (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                (b₀ ↦sz 1) -∗
                (⟨b₀, 0⟩ ↦slice [.ptr a]) -∗
                (b₁ ↦sz vs₁.length) -∗
                (⟨b₁, 0⟩ ↦slice vs₁) -∗
                (b₂ ↦sz vs₂.length) -∗
                (⟨b₂, 0⟩ ↦slice vs₂) -∗
                PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (b₀ :: b₁ :: b₂ :: localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i))
    (hnb₀ : (LLBCSharp.toSymbolicTy τ₀).hasBorrows = Bool.false := by
      simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fSem (ef := ef) hfind_sem ?_
  intro instGS γt E hsub i hi_fn hi_fd hl_llbc hl_hvs htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp
  have hlen_pls : i.arg_pls.length = 3 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  obtain ⟨vs₀, vs₁, vs₂, hvs_in⟩ := list_exists_3_of_len_eq hlen_pls
  obtain ⟨v₀_llbc, v₁_llbc, v₂_llbc, hv_in_llbc⟩ :=
    list_exists_3_of_len_eq (by simpa [hparam] using hl_llbc)
  obtain ⟨hv₀, hv₁, hv₂, hhvs_eq⟩ :=
    list_exists_3_of_len_eq (by simpa [hparam] using hl_hvs)
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy, List.map,
    List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ htm_rest1 =>
    cases htm_rest1 with
    | cons htm₁ htm_rest2 =>
      cases htm_rest2 with
      | cons htm₂ _ =>
        obtain ⟨ℓ_pl, rfl⟩ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_shr_plain hnb₀ htm₀
        have hplain₁ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_plain hnb₁ htm₁
        have hplain₂ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_plain hnb₂ htm₂
        simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hshr
        rw [LLBCSharp.IrisWP.llbcShrLeaves_eq_nil_of_hasBorrows_false hnb₁,
            LLBCSharp.IrisWP.llbcShrLeaves_eq_nil_of_hasBorrows_false hnb₂,
            List.append_nil, List.append_nil] at hshr
        obtain ⟨⟨ρ_s, ℓ_s, F_in, v₀_in⟩, hx_shr, hr_eq, hℓ_eq, hshr_plain, hv₀_sz⟩ :=
          shrTokMatch_singleton_inv hshr hnb₀
        dsimp only at hr_eq hℓ_eq hshr_plain hv₀_sz
        subst ρ_s; subst ℓ_s
        iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
          %hframe Hret_sz Hret_sl Hblocks
        rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
        rw [hvs_in] at hlen_pb
        obtain ⟨b₀, b₁, b₂, rfl⟩ := list_exists_3_of_len_eq hlen_pb
        have henv' : ∀ y, calleeEnv y = PL.lookupVarBlock
            ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (pl_p₂, b₂) :: (ef.plDecl.retVar, retBlock) ::
              (ef.plDecl.locals.map Prod.fst).zip localBlocks') y := by
          intro y; simpa [hpl_params] using henv y
        irevert Hargs
        rw [hvs_in, hv_in_llbc]
        simp only [List.zip_cons_cons, List.zip_nil_left]
        iintro Hargs
        icases _root_.Iris.BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown0⟩, Hargs⟩
        icases _root_.Iris.BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown1⟩, Hargs⟩
        icases _root_.Iris.BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown2⟩, _⟩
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
        rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons]
        iintro ⟨Hb₀_sz, Hb₀_sl, Hb₁_sz, Hb₁_sl, Hb₂_sz, Hb₂_sl, Hloc⟩
        irevert Hwp; rw [hhvs_eq]; iintro Hwp
        iapply (hbody γt E hsub i hi_fn hi_fd hv₀ hv₁ hv₂ ℓ_pl F_in q v₀_in a
          vs₁ vs₂ v₁_llbc v₂_llbc hvs_in hv_in_llbc hhvs_eq hx_shr hshr_plain hv₀_sz
          hplain₁ hplain₂ calleeEnv b₀ b₁ b₂ localBlocks' retBlock hlen_lb henv') $$
          Hprog Hall Haddr Hshr_cells [Hrem] Hown1 Hown2 Hwp
          Hret_sz Hret_sl Hb₀_sz Hb₀_sl Hb₁_sz Hb₁_sl Hb₂_sz Hb₂_sl Hloc
        iintro Htok; iapply Hrem; unfold LLBC.Iris.shrLoanTok; iexact Htok

end Wave3TernaryExtern

section SelfTests

private abbrev TestF0 : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF (_root_.Iris.Agree (_root_.Iris.DiscreteO Nat))

private abbrev TestF1 : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF (_root_.Iris.Agree (_root_.Iris.DiscreteO Int))

private def TestMyS : BundledGFunctors :=
  extendLLBCS [⟨TestF0⟩, ⟨TestF1⟩]

private example : _root_.Iris.ElemG TestMyS TestF0 := ⟨13, rfl⟩
private example : _root_.Iris.ElemG TestMyS TestF1 := ⟨14, rfl⟩
private example : LLBC.Iris.LLBCBaseGpreS .hasLC TestMyS := instLLBCBaseGpreS_extendLLBCS _

private example (x : Int) :
    LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy .int) x)
      (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy .int)) := by
  prove_data_val_ty

private example (x : Int) (y : Bool) :
    LLBCSharp.DataValHasTy (.pair (.lit (.int x)) (.lit (.bool y)))
      (.pair .int .bool) := by
  prove_data_val_ty

private example {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpecs : MagicSpecs GF LLBCSharp.SpecE) (P Q R : IProp GF)
    (t1 : ITree (BaseE ⊕ₑ LLBCSharp.SpecE) Int)
    (t2 : ITree (BaseE ⊕ₑ LLBCSharp.SpecE) Unit)
    (h1 : ⊢ P -∗ wp MSpecs ⊤ t1 (fun r => iprop(⌜r = 7⌝ ∗ Q)))
    (h2 : ⊢ Q -∗ (R ={⊤}=∗ R) -∗ wpWith MSpecs ⊤ iprop(False) (ITree.bind t2 (fun z => .ret z)) (fun _ => R)) :
    ⊢ P -∗ R -∗ wp MSpecs ⊤ (ITree.bind t1 (fun n => ITree.bind t2 (fun _ => .ret n)))
      (fun n => iprop(⌜n = 7⌝ ∗ R)) := by
  iintro HP HR
  wp_apply h1 $$ HP
  iintro %r ⟨%hr, HQ⟩
  subst hr
  wp_apply h2 $$ HQ
  · iintro HR'
    imodintro
    iexact HR'
  · iintro %_ HR'
    itree_steps
    isplitl []
    · ipureintro; trivial
    · iexact HR'

private example {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpecs : MagicSpecs GF LLBCSharp.SpecE) (P Q : IProp GF)
    (t : ITree (BaseE ⊕ₑ LLBCSharp.SpecE) Int)
    (hcps : ∀ (Φ : Int → IProp GF),
      ⊢ P -∗ (∀ r, iprop(⌜r = 5⌝ ∗ Q) -∗ Φ r) -∗ wp MSpecs ⊤ t Φ)
    (hdir : ⊢ Q -∗ wp MSpecs ⊤ t (fun r => iprop(⌜r = 5⌝))) :
    (⊢ P -∗ wp MSpecs ⊤ (ITree.bind t (fun r => .ret (r + 1))) (fun r => iprop(⌜r = 6⌝ ∗ Q))) ∧
    (⊢ Q -∗ wp MSpecs ⊤ t (fun r => iprop(⌜r = 5⌝ ∗ emp))) := by
  constructor
  · iintro HP
    wp_apply (hcps _) $$ HP
    iintro %r ⟨%hr, HQ⟩
    subst hr
    itree_steps
    isplitl []
    · ipureintro; trivial
    · iexact HQ
  · iintro HQ
    wp_apply_wand hdir $$ HQ
    iintro %r %hr
    subst hr
    isplitl []
    · ipureintro; trivial
    · ipureintro; trivial

private example {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpecs : MagicSpecs GF LLBCSharp.SpecE) (P : IProp GF)
    (t : ITree (BaseE ⊕ₑ LLBCSharp.SpecE) Int)
    (h : ⊢ P -∗ wp MSpecs ⊤ t (fun r => iprop(⌜r = 42⌝))) :
    ⊢ P -∗ wp MSpecs ⊤
      (ITree.bind t.catchUnwind (fun
        | .inl r => .ret ((.inl (LLBC.DataVal.lit (.int r), [])) : LLBCSharp.FnOutcome LLBCSharp.SpecE)
        | .inr () => .ret (.inr [])))
      (fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = LLBC.DataVal.lit (.int 42)) (fun _ => False)⌝)) := by
  iintro HP
  iapply (wp_bind_catchUnwind_lit_of_wp .int 42 MSpecs ⊤ t (by intro _; rfl))
  iapply h $$ HP

private example {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {st : Stuckness} (e_unwind : PL.Iris.Expr) (Φ : PL.Iris.RtVal → IProp GF) :
    (Φ (.val [.lit (.int 9)]) ⊢
      WP (PL.Iris.Expr.onUnwind (.val (.val [.lit (.int 9)])) e_unwind) @ st; ⊤ [{ Φ }]) ∧
    (WP e_unwind @ st; ⊤ [{ Φ }] ⊢
      WP (PL.Iris.Expr.onUnwind (.val (.eff .panic)) e_unwind) @ st; ⊤ [{ Φ }]) ∧
    (Φ (.eff .abort) ⊢
      WP (PL.Iris.Expr.onUnwind (.val (.eff .abort)) e_unwind) @ st; ⊤ [{ Φ }]) := by
  refine ⟨?_, ?_, ?_⟩
  · iintro H; pl_step; iexact H
  · iintro H; pl_step; iexact H
  · iintro H; pl_step; iexact H

private example {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (P : Nat → Prop) (h1 : P 1) (h2 : P 2) :
    ∀ x ∈ ([1, 2] : List Nat), P x := by
  extern_mem_cases
  · exact h1
  · exact h2

end SelfTests

end LeanDev.UnsafeAutomation
