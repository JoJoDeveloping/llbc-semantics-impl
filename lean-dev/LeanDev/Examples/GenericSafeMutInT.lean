import LeanDev.LLBCSharp.Generic.SubstNestedTvarTop
import LeanDev.LLBCSharp.Generic.GenDerivs
import LeanDev.LLBCSharp.Generic.PolyShowcaseGenDerivs
import LeanDev.Examples.GenericSafeMutPairSwap
import LeanDev.Examples.GenericSafeComposeMut
import LeanDev.Examples.NestedMutSwap
import LeanDev.Examples.NormITreeLhs
import LeanDev.Examples.NormITreeMulti
import LeanDev.LinkedProgNestedAdequacy

/-!
# Closed Stage 3 Adequacy for 2-Tier Nested `&mut` Inside `T` (`Examples/GenericSafeMutInT.lean`)

Sub-Wave B3 deliverable providing all 5 Stage 3 adequacy theorems for nested/repeated `&mut`
type-parameter instantiations (re-exporting #1–#3 from Lanes E-B1/E-B2 and proving #4–#5
directly from `Decls.idGenDeriv` and `PolyShowcase.pairSwapGenDeriv` via
`borrowChecksSafeNested_of_genDeriv_nested2_with` with zero monomorphic `#compile_llbc_prog`
re-borrow-checking on `id` or `pair_swap`):

1. `pair_swap_mut_pair_adequate` (`= 142`, re-exported from `GenericSafeMutPairSwap`)
2. `pair_swap_same_mut_pair_adequate` (`= 342`, re-exported from `GenericSafeMutPairSwap`)
3. `id_twice_mut_int_adequate` (`= 42`, re-exported from `GenericSafeComposeMut`)
4. **`id_nested_mut_int_adequate`**: `id<&'2 mut (&'3 mut Int)>`, inner borrow re-pointed (`*r = &mut b; **r = 30`), returns `a + b = 40`.
5. **`pair_swap_nested_mut_int_adequate`**: `pair_swap<&'2 mut (&'3 mut Int), Int>`, inner borrow re-pointed (`*r = &mut b; **r = 30`), returns `a + b + n = 52`.
-/

namespace LeanDev.LLBC.GenericSafeMutInT

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.Generic LeanDev.LLBCSharp.Generic.Decls
open LeanDev.LLBCSharp.Generic.PolyShowcase
open LeanDev.LLBC.NormITreeMulti
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

theorem pair_swap_mut_pair_adequate :
    let lp := multiCallerLinkedProg GenericSafeMutPairSwap.pairSwapMutPairSafeDecl
      GenericSafeMutPairSwap.mainPairSwapMutPairDecl
      GenericSafeMutPairSwap.f_sem_pair_swap_mut_pair
      (GenericSafeMutPairSwap.mainPairSwapMutPairSem (fun nm =>
        if nm == "pair_swap" then some GenericSafeMutPairSwap.f_sem_pair_swap_mut_pair else none))
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_pair_swap_mut_pair" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 142)]) :=
  GenericSafeMutPairSwap.pair_swap_mut_pair_adequate

theorem pair_swap_same_mut_pair_adequate :
    let lp := multiCallerLinkedProg GenericSafeMutPairSwap.pairSwapSameMutPairSafeDecl
      GenericSafeMutPairSwap.mainPairSwapSameMutPairDecl
      GenericSafeMutPairSwap.f_sem_pair_swap_same_mut_pair
      (GenericSafeMutPairSwap.mainPairSwapSameMutPairSem (fun nm =>
        if nm == "pair_swap" then some GenericSafeMutPairSwap.f_sem_pair_swap_same_mut_pair else none))
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_pair_swap_same_mut_pair" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 342)]) :=
  GenericSafeMutPairSwap.pair_swap_same_mut_pair_adequate

theorem id_twice_mut_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_twice_mut_int" [])
      (initPLProgRtState GenericSafeComposeMut.mainIdTwiceMutIntLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) :=
  GenericSafeComposeMut.id_twice_mut_int_adequate

/-! ## Section 1: Monomorphized Signatures, WF, Eval/Exit Validity, & `BorrowChecksSafeNested` -/

def θ_id_n2 : TySubst := fun _ => .refMut 2 (.refMut 3 .int)

def θ_swap_n2 : TySubst := fun i => if i == 0 then .refMut 2 (.refMut 3 .int) else .int

def idNestedMutSafeDecl : SafeFunDecl := substGFunDecl θ_id_n2 idGenDecl
def pairSwapNestedMutSafeDecl : SafeFunDecl := substGFunDecl θ_swap_n2 pairSwapGenDecl

theorem idNestedMutSafeDecl_wf :
    funDeclNestedSigWF idNestedMutSafeDecl.toSymbolicFunDecl = true := by decide

theorem pairSwapNestedMutSafeDecl_wf :
    funDeclNestedSigWF pairSwapNestedMutSafeDecl.toSymbolicFunDecl = true := by decide

private abbrev noReorgHint (tps : List TyParamDecl) : ReorgHint tps := fun _ _ => none
private abbrev noRelHint (tps : List TyParamDecl) : RelHint tps := fun _ _ => none

private def n2LoanOf : LLBCSharp.SymId → LLBC.Loan := fun σ => 1000 + σ

private theorem n2LoanOf_inj : Function.Injective n2LoanOf :=
  fun _ _ h => Nat.add_left_cancel (h : 1000 + _ = 1000 + _)

private theorem id_n2_wf : FunDeclNested2SubstWF idGenDecl θ_id_n2 :=
  funDeclNested2SubstWF_of_bool (by decide)

private theorem swap_n2_wf : FunDeclNested2SubstWF pairSwapGenDecl θ_swap_n2 :=
  funDeclNested2SubstWF_of_bool (by decide)

private theorem id_n2_eval_valid :
    idGenDeriv.hevalOf.validNested2 n2LoanOf
      (noReorgHint idGenDecl.tyParams) (noRelHint idGenDecl.tyParams) θ_id_n2 := by
  dsimp only [GenDeriv.hevalOf, idGenDeriv, SymEvalStmtGen.validNested2, SymEvalContGen.validNested2,
    EvalRvalGen.validNested2, EvalRvalGen.MoveTyEq, EvalOpGen.MoveTyEq]
  exact ⟨⟨rfl, rfl, rfl⟩, trivial, trivial⟩

private theorem swap_n2_eval_valid :
    pairSwapGenDeriv.hevalOf.validNested2 n2LoanOf
      (noReorgHint pairSwapGenDecl.tyParams) (noRelHint pairSwapGenDecl.tyParams) θ_swap_n2 := by
  dsimp only [GenDeriv.hevalOf, pairSwapGenDeriv, pairSwap_eval,
    SymEvalStmtGen.validNested2, SymEvalContGen.validNested2,
    EvalRvalGen.validNested2, EvalRvalGen.MoveTyEq, EvalOpGen.MoveTyEq]
  exact ⟨⟨rfl, ⟨rfl, rfl⟩, rfl⟩, trivial, trivial⟩

private theorem id_n2_exit_valid :
    GenDerivNested2ExitValid n2LoanOf idFinalHint θ_id_n2
      idGenDeriv.hinitOf idGenDeriv.hexitOf := by
  intro p hp hret
  dsimp only [GenDeriv.SOf, GenDeriv.hinitOf, idGenDeriv] at hp ⊢
  rw [List.mem_singleton] at hp; subst hp
  dsimp only [pickFinalRet]
  rw [pickFinal_some idFinalHint_exit]
  refine ⟨by decide, stateRelValidNested2Bool_sound (by decide), ?_⟩
  intro σ ℓ h
  rcases h with h | ⟨r, hr⟩
  · simp [GVal.containsLoan] at h
  · rcases hr with hr | hr | hr | hr
    · simp at hr
    · simp at hr
    · simp at hr
    · rw [List.any_eq_true] at hr
      rcases hr with ⟨x, hx, hcx⟩
      conv at hx => lhs; whnf
      have hx' : x = .projLoans 2 (.tvar 0) [10] :=
        (fun b (hp : b.Reflects ((r == 10) = true))
          (hm : x ∈ Bool.rec (motive := fun y => y.Reflects ((r == 10) = true) → List GAbsProj)
            (fun _ => []) (fun _ => [.projLoans 2 (.tvar 0) [10]]) b hp) => by
          cases b <;> simp at hm; exact hm)
          (decide ((r == 10) = true))
          (by cases h : decide ((r == 10) = true) with
              | true => exact of_decide_eq_true h
              | false => exact of_decide_eq_false h)
          hx
      subst hx'; cases hcx

private theorem swap_n2_exit_valid :
    GenDerivNested2ExitValid n2LoanOf pairSwapFinalHint θ_swap_n2
      pairSwapGenDeriv.hinitOf pairSwapGenDeriv.hexitOf := by
  intro p hp hret
  change p ∈ [(.ret, pairSwap_Ω_exit)] at hp
  simp only [List.mem_singleton] at hp; subst hp
  dsimp only [pickFinalRet, pairSwapGenDeriv, GenDeriv.absIdsOf, GenDeriv.A_extOf,
    GenDeriv.P_extOf, GenDeriv.M_extOf, GenDeriv.Ω₀Of, GenDeriv.hinitOf]
  rw [pickFinal_some pairSwapFinalHint_exit]
  refine ⟨by decide, stateRelValidNested2Bool_sound (by decide), ?_⟩
  intro σ ℓ h
  rcases h with h | ⟨r, hr⟩
  · simp [GVal.containsLoan] at h
  · rcases hr with hr | hr | hr | hr
    · simp at hr
    · simp at hr
    · simp at hr
    · by_cases h11 : r = 11 <;> by_cases h10 : r = 10 <;>
        simp [pairSwap_M_out_f, h11, h10, GAbsProj.containsLoan] at hr

noncomputable def fSemIdNestedMut (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  synthGenFnSemNested2 n2LoanOf (noReorgHint idGenDecl.tyParams) (noRelHint idGenDecl.tyParams)
    prog fnEnv θ_id_n2 idGenDeriv idFinalHint

noncomputable def fSemPairSwapNestedMut (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  synthGenFnSemNested2 n2LoanOf (noReorgHint pairSwapGenDecl.tyParams)
    (noRelHint pairSwapGenDecl.tyParams) prog fnEnv θ_swap_n2 pairSwapGenDeriv pairSwapFinalHint

private theorem idNestedMut_hbc (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv idNestedMutSafeDecl.toSymbolicFunDecl
      (fSemIdNestedMut prog fnEnv) := by
  refine borrowChecksSafeNested_of_genDeriv_nested2_with n2LoanOf
    (noReorgHint idGenDecl.tyParams) (noRelHint idGenDecl.tyParams)
    prog fnEnv θ_id_n2 n2LoanOf_inj id_n2_wf idGenDeriv idFinalHint ?_
    id_n2_eval_valid id_n2_exit_valid
    (hexit_panic_v := fun p hp hpan => by
      simp only [idGenDeriv, GenDeriv.SOf, List.mem_singleton] at hp; subst hp; cases hpan)
  intro σ ℓ hc
  dsimp only [GenDeriv.Ω₀Of, idGenDeriv] at hc
  cases hc

private theorem pairSwapNestedMut_hbc (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv pairSwapNestedMutSafeDecl.toSymbolicFunDecl
      (fSemPairSwapNestedMut prog fnEnv) := by
  refine borrowChecksSafeNested_of_genDeriv_nested2_with n2LoanOf
    (noReorgHint pairSwapGenDecl.tyParams) (noRelHint pairSwapGenDecl.tyParams)
    prog fnEnv θ_swap_n2 n2LoanOf_inj swap_n2_wf pairSwapGenDeriv pairSwapFinalHint ?_
    swap_n2_eval_valid swap_n2_exit_valid
    (hexit_panic_v := fun p hp hpan => by
      change p ∈ [(.ret, pairSwap_Ω_exit)] at hp
      simp only [List.mem_singleton] at hp; subst hp; cases hpan)
  intro σ ℓ hc; cases hc

/-! ## Section 2: Concrete Callers (`main_id_nested_mut_int`, `main_pair_swap_nested_mut_int`) -/

def mainIdNestedMutIntDecl : LLBC.FunDecl :=
  let n2Ty : LLBC.Ty := .refMut 2 (.refMut 3 .int)
  let r3Ty : LLBC.Ty := .refMut 3 .int
  let (a, b) := (Var.of "a" .int, Var.of "b" .int)
  let (pa, pb) := (Var.of "pa" r3Ty, Var.of "pb" r3Ty)
  let (px, r) := (Var.of "px" n2Ty, Var.of "r" n2Ty)
  let (c1, c2, ret) := (Var.of "c1" .bool, Var.of "c2" .bool, Var.of "ret" .int)
  { name := "main_id_nested_mut_int"
    regions := [2, 3]
    params := []
    locals := [a.decl, b.decl, pa.decl, pb.decl, px.decl, r.decl, c1.decl, c2.decl]
    retVar := ret
    retTy := .int
    body := seq [
      a.assign_to (i 10),
      b.assign_to (i 20),
      pa.assign_to (a.borrowed Mut),
      pb.assign_to (b.borrowed Mut),
      px.assign_to (pa.borrowed Mut),
      call r "id" [px.moved],
      r.deref.assign_to pb.moved,
      r.deref.deref.assign_to (i 30),
      c1.assign_to (a.copied.eq (i 10)),
      assert_ c1.copied,
      c2.assign_to (b.copied.eq (i 30)),
      assert_ c2.copied,
      ret.assign_to (a.copied.add b.copied),
      .ret
    ] }

def mainIdNestedMutIntProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [idNestedMutSafeDecl, SafeFunDecl.ofDecl mainIdNestedMutIntDecl]

def mainIdNestedMutIntSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainIdNestedMutIntProg fnEnv
    (SafeFunDecl.ofDecl mainIdNestedMutIntDecl).toSymbolicFunDecl 200).get rfl

theorem mainIdNestedMutInt_hbc {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainIdNestedMutIntProg fnEnv
      (SafeFunDecl.ofDecl mainIdNestedMutIntDecl).toSymbolicFunDecl (mainIdNestedMutIntSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

def mainPairSwapNestedMutIntDecl : LLBC.FunDecl :=
  let n2Ty : LLBC.Ty := .refMut 2 (.refMut 3 .int)
  let r3Ty : LLBC.Ty := .refMut 3 .int
  let inTy : LLBC.Ty := .pair n2Ty .int
  let outTy : LLBC.Ty := .pair .int n2Ty
  let (a, b) := (Var.of "a" .int, Var.of "b" .int)
  let (pa, pb) := (Var.of "pa" r3Ty, Var.of "pb" r3Ty)
  let (px, pIn, res) := (Var.of "px" n2Ty, Var.of "p" inTy, Var.of "res" outTy)
  let (c1, c2, c3) := (Var.of "c1" .bool, Var.of "c2" .bool, Var.of "c3" .bool)
  let (t1, ret) := (Var.of "t1" .int, Var.of "ret" .int)
  { name := "main_pair_swap_nested_mut_int"
    regions := [2, 3]
    params := []
    locals := [a.decl, b.decl, pa.decl, pb.decl, px.decl, pIn.decl, res.decl,
      c1.decl, c2.decl, c3.decl, t1.decl]
    retVar := ret
    retTy := .int
    body := seq [
      a.assign_to (i 10),
      b.assign_to (i 20),
      pa.assign_to (a.borrowed Mut),
      pb.assign_to (b.borrowed Mut),
      px.assign_to (pa.borrowed Mut),
      pIn.assign_to (p px.moved (i 12)),
      call res "pair_swap" [pIn.moved],
      (res.toPlace.proj .snd).deref.assign_to pb.moved,
      (res.toPlace.proj .snd).deref.deref.assign_to (i 30),
      c1.assign_to ((res.toPlace.proj .fst).copied.eq (i 12)),
      assert_ c1.copied,
      c2.assign_to (a.copied.eq (i 10)),
      assert_ c2.copied,
      c3.assign_to (b.copied.eq (i 30)),
      assert_ c3.copied,
      t1.assign_to (a.copied.add b.copied),
      ret.assign_to (t1.copied.add (res.toPlace.proj .fst).copied),
      .ret
    ] }

def mainPairSwapNestedMutIntProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [pairSwapNestedMutSafeDecl, SafeFunDecl.ofDecl mainPairSwapNestedMutIntDecl]

def mainPairSwapNestedMutIntSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainPairSwapNestedMutIntProg fnEnv
    (SafeFunDecl.ofDecl mainPairSwapNestedMutIntDecl).toSymbolicFunDecl 200).get rfl

theorem mainPairSwapNestedMutInt_hbc {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainPairSwapNestedMutIntProg fnEnv
      (SafeFunDecl.ofDecl mainPairSwapNestedMutIntDecl).toSymbolicFunDecl
      (mainPairSwapNestedMutIntSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

/-! ## Section 3: `wpPure` Specs, Caller WPs, & Closed `.NotStuck` Adequacy (`#4` & `#5`) -/

local macro "step_wp_itree_wp" : tactic =>
  `(tactic| ((conv => arg 2; arg 3; norm_itree_lhs); try wp_pures))

noncomputable def f_sem_id_nested_mut : FnSem EmptyE :=
  fSemIdNestedMut [] (fun _ => none)

noncomputable def f_sem_pair_swap_nested_mut : FnSem EmptyE :=
  fSemPairSwapNestedMut [] (fun _ => none)

private theorem idNestedMut_wp_spec [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (x : Int) :
    ⊢@{IProp LLBC.Iris.LLBCS}
      wpPure ⊤ (f_sem_id_nested_mut [.lit (.int x)])
        (fun res => Sum.casesOn res (fun res => iprop(⌜res.1 = .lit (.int x)⌝ ∗
          ∃ b₂ b_p b₃, ⌜res.2 = [b₂, b_p, b₃]⌝ ∗
          □ (∀ y : Int, wpPure ⊤ (b₂ [.lit (.int y)])
            (fun r => iprop(⌜r = [.lit (.int y), .lit (.int y)]⌝))) ∗
          □ (∀ (a b : Int), wpPure ⊤ (b_p [.lit (.int a), .lit (.int b)])
            (fun r => iprop(⌜r = [.lit (.int a)]⌝))) ∗
          □ (∀ y : Int, wpPure ⊤ (b₃ [.lit (.int y)])
            (fun r => iprop(⌜r = [.lit (.int y)]⌝)))))
          (fun _ => iprop(False))) := by
  have hΩ₀_abs : (substGStateNested2 n2LoanOf idGenDecl.tyParams θ_id_n2 id_Ω₀).abs =
      [{ absId := 3, regions := [2],
         vals := [.borrowMut 1001 (.ignored (.refMut 3 .int)), .loanMut 1000 (.refMut 3 .int)],
         projs := [], waitsOn := [], edgeOutTys := [(4, [])], noPureShr := false },
       { absId := 4, regions := [3], vals := [],
         projs := [.pendingProjLoans 1001 (.refMut 3 .int) [3], .pendingProjBorrows 1000 (.refMut 3 .int) [3]],
         waitsOn := [3], edgeOutTys := [(5, [])], noPureShr := false },
       { absId := 5, regions := [3], vals := [],
         projs := [.projBorrows 1 (.refMut 3 .int) [3], .projLoans 0 (.refMut 3 .int) [3]],
         waitsOn := [4], edgeOutTys := [], noPureShr := false }] := by decide
  have hΩ₁_find5 : (substGStateNested2 n2LoanOf idGenDecl.tyParams θ_id_n2 idFinalState).findAbs? 5 =
      some { absId := 5, regions := [3], vals := [],
             projs := [.projLoans 2 (.refMut 3 .int) [3], .projBorrows 1 (.refMut 3 .int) [3]],
             waitsOn := [4], edgeOutTys := [], noPureShr := false } := by decide
  have hfd_ni : (substGFunDecl θ_id_n2 idGenDecl).toSymbolicFunDecl.nestedInnerRegions = [3] := by decide
  have hfd_reg : (substGFunDecl θ_id_n2 idGenDecl).toSymbolicFunDecl.regions = [2, 3] := by decide
  have hfd_is3 : LLBCSharp.isNestedInnerRegion
      (substGFunDecl θ_id_n2 idGenDecl).toSymbolicFunDecl.params
      (substGFunDecl θ_id_n2 idGenDecl).toSymbolicFunDecl.retTy 3 = true := by decide
  have hfd_is2 : LLBCSharp.isNestedInnerRegion
      (substGFunDecl θ_id_n2 idGenDecl).toSymbolicFunDecl.params
      (substGFunDecl θ_id_n2 idGenDecl).toSymbolicFunDecl.retTy 2 = false := by decide
  have hfd_n : (substGFunDecl θ_id_n2 idGenDecl).toSymbolicFunDecl.nestedBackInDataTysList =
      [[DataTy.int], [DataTy.int, DataTy.int], [DataTy.int]] := by decide
  istart
  unfold wpPure f_sem_id_nested_mut fSemIdNestedMut synthGenFnSemNested2
  dsimp only [synthExitContsNested2, pickFinalRet, idGenDeriv, GenDeriv.Ω₀Of,
    GenDeriv.paramValsOf, GenDeriv.hevalOf, GenDeriv.hexitOf, GenDeriv.SOf,
    GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf, GenDeriv.M_extOf,
    List.attach, List.attachWith, List.pmap, List.map]
  rw [pickFinal_some idFinalHint_exit, hΩ₀_abs]
  conv => arg 2; arg 3; norm_itree_lhs
  dsimp only [PSigma.fst]
  simp only [adaptFinalBacksNested, hfd_ni, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    hfd_reg, adaptFinalBacksNestedAux, hfd_is2, hfd_is3, permMainNestedIn, hΩ₁_find5,
    normalizeFinalBacksNested, hfd_n, List.length_cons, List.length_nil, Nat.reduceAdd,
    ↓reduceIte]
  try wp_val
  imodintro
  isplitl []
  · ipureintro; trivial
  iexists _, _, _
  isplitl []
  · ipureintro; rfl
  isplitl []
  · imodintro; iintro %y
    conv => arg 2; arg 3; norm_itree_lhs
    try wp_val
  isplitl []
  · imodintro; iintro %a %b
    conv => arg 2; arg 3; norm_itree_lhs
    try wp_val
  · imodintro; iintro %y
    conv => arg 2; arg 3; norm_itree_lhs
    try wp_val

private def mainIdNestedMutIntBody (f_sem_id : FnSem EmptyE) :
    ITree (BaseE ⊕ₑ EmptyE) (FnOutcome EmptyE) := by
  mk_multi_caller_body (mainIdNestedMutIntSem (fun nm => if nm == "id" then some f_sem_id else none) [])

private theorem mainIdNestedMutIntBody_eq (f_sem_id : FnSem EmptyE) :
    mainIdNestedMutIntSem (fun nm => if nm == "id" then some f_sem_id else none) [] =
      mainIdNestedMutIntBody f_sem_id := rfl

private theorem mainIdNestedMutInt_wp (f_sem_id : FnSem EmptyE)
    (hwp_id : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (x : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_id [.lit (.int x)])
          (fun res => Sum.casesOn res (fun res => iprop(⌜res.1 = .lit (.int x)⌝ ∗
            ∃ b₂ b_p b₃, ⌜res.2 = [b₂, b_p, b₃]⌝ ∗
            □ (∀ y : Int, wpPure ⊤ (b₂ [.lit (.int y)])
              (fun r => iprop(⌜r = [.lit (.int y), .lit (.int y)]⌝))) ∗
            □ (∀ (a b : Int), wpPure ⊤ (b_p [.lit (.int a), .lit (.int b)])
              (fun r => iprop(⌜r = [.lit (.int a)]⌝))) ∗
            □ (∀ y : Int, wpPure ⊤ (b₃ [.lit (.int y)])
              (fun r => iprop(⌜r = [.lit (.int y)]⌝)))))
            (fun _ => iprop(False))))
    [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] :
    ⊢@{IProp LLBC.Iris.LLBCS}
      ITree.Iris.wp MagicSpecs.empty ⊤
        (mainIdNestedMutIntSem (fun nm => if nm == "id" then some f_sem_id else none) [])
        (fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = .lit (.int 40)) (fun _ => False)⌝)) := by
  istart
  rw [mainIdNestedMutIntBody_eq f_sem_id]
  dsimp only [mainIdNestedMutIntBody]
  step_wp_itree_wp
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun res => Sum.casesOn res (fun res => iprop(⌜res.1 = .lit (.int 10)⌝ ∗
      ∃ b₂ b_p b₃, ⌜res.2 = [b₂, b_p, b₃]⌝ ∗
      □ (∀ y : Int, wpPure ⊤ (b₂ [.lit (.int y)])
        (fun r => iprop(⌜r = [.lit (.int y), .lit (.int y)]⌝))) ∗
      □ (∀ (a b : Int), wpPure ⊤ (b_p [.lit (.int a), .lit (.int b)])
        (fun r => iprop(⌜r = [.lit (.int a)]⌝))) ∗
      □ (∀ y : Int, wpPure ⊤ (b₃ [.lit (.int y)])
        (fun r => iprop(⌜r = [.lit (.int y)]⌝)))))
      (fun _ => iprop(False))))
  · iintro %res Hres
    rcases res with ⟨rv, bs⟩ | pbs; rotate_left 1; · iexfalso; iexact Hres
    icases Hres with ⟨%hres, %b₂, %b_p, %b₃, %hbacks, #Hb₂, #Hb_p, #Hb₃⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks
    step_wp_itree_wp
    wp_bind
    ispecialize Hb₂ $$ %(30 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 30), .lit (.int 30)]⌝))) $$ [] Hb₂
    iintro %outs₂ %houts₂; subst houts₂
    step_wp_itree_wp
    wp_bind
    ispecialize Hb_p $$ %(30 : Int) %(30 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 30)]⌝))) $$ [] Hb_p
    iintro %outs_p %houts_p; subst houts_p
    step_wp_itree_wp
    wp_bind
    ispecialize Hb₃ $$ %(10 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 10)]⌝))) $$ [] Hb₃
    iintro %outs₃ %houts₃; subst houts₃
    step_wp_itree_wp
  · iapply (hwp_id 10)

theorem id_nested_mut_int_adequate :
    let lp := multiCallerLinkedProg idNestedMutSafeDecl mainIdNestedMutIntDecl
      f_sem_id_nested_mut
      (mainIdNestedMutIntSem (fun nm => if nm == "id" then some f_sem_id_nested_mut else none))
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_nested_mut_int" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 40)]) :=
  multiCaller_adequate_of_wp idNestedMutSafeDecl mainIdNestedMutIntDecl
    f_sem_id_nested_mut mainIdNestedMutIntSem 40
    idNestedMutSafeDecl_wf (by decide) (by decide) (by decide)
    (idNestedMut_hbc _ _)
    (mainIdNestedMutInt_hbc _)
    (hwp := fun [_] => mainIdNestedMutInt_wp f_sem_id_nested_mut
      (fun [_] x => idNestedMut_wp_spec x))

private theorem pairSwapNestedMut_wp_spec [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (x n : Int) :
    ⊢@{IProp LLBC.Iris.LLBCS}
      wpPure ⊤ (f_sem_pair_swap_nested_mut [.pair (.lit (.int x)) (.lit (.int n))])
        (fun res => Sum.casesOn res (fun res => iprop(⌜res.1 = .pair (.lit (.int n)) (.lit (.int x))⌝ ∗
          ∃ b₂ b_p b₃, ⌜res.2 = [b₂, b_p, b₃]⌝ ∗
          □ (∀ y : Int, wpPure ⊤ (b₂ [.lit (.int y)])
            (fun r => iprop(⌜r = [.lit (.int y), .lit (.int y)]⌝))) ∗
          □ (∀ (a b : Int), wpPure ⊤ (b_p [.lit (.int a), .lit (.int b)])
            (fun r => iprop(⌜r = [.lit (.int a)]⌝))) ∗
          □ (∀ y : Int, wpPure ⊤ (b₃ [.lit (.int y)])
            (fun r => iprop(⌜r = [.lit (.int y)]⌝)))))
          (fun _ => iprop(False))) := by
  have hΩ₀_abs : (substGStateNested2 n2LoanOf pairSwapGenDecl.tyParams θ_swap_n2 pairSwap_Ω₀).abs =
      [{ absId := 6, regions := [2],
         vals := [.borrowMut 1000 (.ignored (.refMut 3 .int)), .loanMut 1002 (.refMut 3 .int)],
         projs := [], waitsOn := [], edgeOutTys := [(7, [])], noPureShr := false },
       { absId := 7, regions := [3], vals := [],
         projs := [.pendingProjLoans 1000 (.refMut 3 .int) [3], .pendingProjBorrows 1002 (.refMut 3 .int) [3]],
         waitsOn := [6], edgeOutTys := [(8, [])], noPureShr := false },
       { absId := 8, regions := [3], vals := [],
         projs := [.projBorrows 0 (.refMut 3 .int) [3], .projLoans 2 (.refMut 3 .int) [3]],
         waitsOn := [7], edgeOutTys := [], noPureShr := false }] := by decide
  have hΩ₁_find8 : (substGStateNested2 n2LoanOf pairSwapGenDecl.tyParams θ_swap_n2 pairSwapFinalState).findAbs? 8 =
      some { absId := 8, regions := [3], vals := [],
             projs := [.projLoans 5 (.refMut 3 .int) [3], .projBorrows 0 (.refMut 3 .int) [3]],
             waitsOn := [7], edgeOutTys := [], noPureShr := false } := by decide
  have hfd_ni : (substGFunDecl θ_swap_n2 pairSwapGenDecl).toSymbolicFunDecl.nestedInnerRegions = [3] := by decide
  have hfd_reg : (substGFunDecl θ_swap_n2 pairSwapGenDecl).toSymbolicFunDecl.regions = [2, 3] := by decide
  have hfd_is3 : LLBCSharp.isNestedInnerRegion
      (substGFunDecl θ_swap_n2 pairSwapGenDecl).toSymbolicFunDecl.params
      (substGFunDecl θ_swap_n2 pairSwapGenDecl).toSymbolicFunDecl.retTy 3 = true := by decide
  have hfd_is2 : LLBCSharp.isNestedInnerRegion
      (substGFunDecl θ_swap_n2 pairSwapGenDecl).toSymbolicFunDecl.params
      (substGFunDecl θ_swap_n2 pairSwapGenDecl).toSymbolicFunDecl.retTy 2 = false := by decide
  have hfd_n : (substGFunDecl θ_swap_n2 pairSwapGenDecl).toSymbolicFunDecl.nestedBackInDataTysList =
      [[DataTy.int], [DataTy.int, DataTy.int], [DataTy.int]] := by decide
  istart
  unfold wpPure f_sem_pair_swap_nested_mut fSemPairSwapNestedMut synthGenFnSemNested2
  dsimp only [synthExitContsNested2, pickFinalRet, pairSwapGenDeriv, GenDeriv.Ω₀Of,
    GenDeriv.paramValsOf, GenDeriv.hevalOf, GenDeriv.hexitOf, GenDeriv.SOf,
    GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf, GenDeriv.M_extOf,
    pairSwap_eval, List.attach, List.attachWith, List.pmap, List.map]
  rw [pickFinal_some pairSwapFinalHint_exit, hΩ₀_abs]
  conv => arg 2; arg 3; norm_itree_lhs
  dsimp only [PSigma.fst]
  simp only [adaptFinalBacksNested, hfd_ni, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    hfd_reg, adaptFinalBacksNestedAux, hfd_is2, hfd_is3, permMainNestedIn, hΩ₁_find8,
    normalizeFinalBacksNested, hfd_n, List.length_cons, List.length_nil, Nat.reduceAdd,
    ↓reduceIte]
  try wp_val
  imodintro
  isplitl []
  · ipureintro; trivial
  iexists _, _, _
  isplitl []
  · ipureintro; rfl
  isplitl []
  · imodintro; iintro %y
    conv => arg 2; arg 3; norm_itree_lhs
    try wp_val
  isplitl []
  · imodintro; iintro %a %b
    conv => arg 2; arg 3; norm_itree_lhs
    try wp_val
  · imodintro; iintro %y
    conv => arg 2; arg 3; norm_itree_lhs
    try wp_val

private def mainPairSwapNestedMutIntBody (f_sem_ps : FnSem EmptyE) :
    ITree (BaseE ⊕ₑ EmptyE) (FnOutcome EmptyE) := by
  mk_multi_caller_body (mainPairSwapNestedMutIntSem (fun nm => if nm == "pair_swap" then some f_sem_ps else none) [])

private theorem mainPairSwapNestedMutIntBody_eq (f_sem_ps : FnSem EmptyE) :
    mainPairSwapNestedMutIntSem (fun nm => if nm == "pair_swap" then some f_sem_ps else none) [] =
      mainPairSwapNestedMutIntBody f_sem_ps := rfl

private theorem mainPairSwapNestedMutInt_wp (f_sem_ps : FnSem EmptyE)
    (hwp_ps : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (x n : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_ps [.pair (.lit (.int x)) (.lit (.int n))])
          (fun res => Sum.casesOn res (fun res => iprop(⌜res.1 = .pair (.lit (.int n)) (.lit (.int x))⌝ ∗
            ∃ b₂ b_p b₃, ⌜res.2 = [b₂, b_p, b₃]⌝ ∗
            □ (∀ y : Int, wpPure ⊤ (b₂ [.lit (.int y)])
              (fun r => iprop(⌜r = [.lit (.int y), .lit (.int y)]⌝))) ∗
            □ (∀ (a b : Int), wpPure ⊤ (b_p [.lit (.int a), .lit (.int b)])
              (fun r => iprop(⌜r = [.lit (.int a)]⌝))) ∗
            □ (∀ y : Int, wpPure ⊤ (b₃ [.lit (.int y)])
              (fun r => iprop(⌜r = [.lit (.int y)]⌝)))))
            (fun _ => iprop(False))))
    [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] :
    ⊢@{IProp LLBC.Iris.LLBCS}
      ITree.Iris.wp MagicSpecs.empty ⊤
        (mainPairSwapNestedMutIntSem (fun nm => if nm == "pair_swap" then some f_sem_ps else none) [])
        (fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = .lit (.int 52)) (fun _ => False)⌝)) := by
  istart
  rw [mainPairSwapNestedMutIntBody_eq f_sem_ps]
  dsimp only [mainPairSwapNestedMutIntBody]
  step_wp_itree_wp
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun res => Sum.casesOn res (fun res => iprop(⌜res.1 = .pair (.lit (.int 12)) (.lit (.int 10))⌝ ∗
      ∃ b₂ b_p b₃, ⌜res.2 = [b₂, b_p, b₃]⌝ ∗
      □ (∀ y : Int, wpPure ⊤ (b₂ [.lit (.int y)])
        (fun r => iprop(⌜r = [.lit (.int y), .lit (.int y)]⌝))) ∗
      □ (∀ (a b : Int), wpPure ⊤ (b_p [.lit (.int a), .lit (.int b)])
        (fun r => iprop(⌜r = [.lit (.int a)]⌝))) ∗
      □ (∀ y : Int, wpPure ⊤ (b₃ [.lit (.int y)])
        (fun r => iprop(⌜r = [.lit (.int y)]⌝)))))
      (fun _ => iprop(False))))
  · iintro %res Hres
    rcases res with ⟨rv, bs⟩ | pbs; rotate_left 1; · iexfalso; iexact Hres
    icases Hres with ⟨%hres, %b₂, %b_p, %b₃, %hbacks, #Hb₂, #Hb_p, #Hb₃⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks
    step_wp_itree_wp
    wp_bind
    ispecialize Hb₂ $$ %(30 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 30), .lit (.int 30)]⌝))) $$ [] Hb₂
    iintro %outs₂ %houts₂; subst houts₂
    step_wp_itree_wp
    wp_bind
    ispecialize Hb_p $$ %(30 : Int) %(30 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 30)]⌝))) $$ [] Hb_p
    iintro %outs_p %houts_p; subst houts_p
    step_wp_itree_wp
    wp_bind
    ispecialize Hb₃ $$ %(10 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 10)]⌝))) $$ [] Hb₃
    iintro %outs₃ %houts₃; subst houts₃
    step_wp_itree_wp
  · iapply (hwp_ps 10 12)

theorem pair_swap_nested_mut_int_adequate :
    let lp := multiCallerLinkedProg pairSwapNestedMutSafeDecl mainPairSwapNestedMutIntDecl
      f_sem_pair_swap_nested_mut
      (mainPairSwapNestedMutIntSem (fun nm => if nm == "pair_swap" then some f_sem_pair_swap_nested_mut else none))
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_pair_swap_nested_mut_int" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 52)]) :=
  multiCaller_adequate_of_wp pairSwapNestedMutSafeDecl mainPairSwapNestedMutIntDecl
    f_sem_pair_swap_nested_mut mainPairSwapNestedMutIntSem 52
    pairSwapNestedMutSafeDecl_wf (by decide) (by decide) (by decide)
    (pairSwapNestedMut_hbc _ _)
    (mainPairSwapNestedMutInt_hbc _)
    (hwp := fun [_] => mainPairSwapNestedMutInt_wp f_sem_pair_swap_nested_mut
      (fun [_] x n => pairSwapNestedMut_wp_spec x n))

end LeanDev.LLBC.GenericSafeMutInT
