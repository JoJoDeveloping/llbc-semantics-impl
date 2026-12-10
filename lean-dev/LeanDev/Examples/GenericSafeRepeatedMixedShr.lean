import LeanDev.LLBCSharp.Generic.SubstTopFanout
import LeanDev.LLBCSharp.Generic.GenDerivs
import LeanDev.LLBCSharp.Generic.InferRemSlots
import LeanDev.Examples.GenericSafeInstMulti
import LeanDev.Examples.NormITreeLhs
import LeanDev.Examples.NormITreeMulti
import LeanDev.Examples.Utils.BorrowCheckDag
import LeanDev.Examples.Utils.Ergonomics

/-!
# Wave A Repeated-Lifetime Mixed & Shared-Pair Generic Adequacy (`Examples/GenericSafeRepeatedMixedShr.lean`)

Proves two closed, unconditional `_root_.Iris.ProgramLogic.adequate .NotStuck` theorems
instantiating `Decls.chooseGenDeriv` directly via `SubstTopFanout.borrowChecksSafeNested_of_genDeriv_dag_fanout_with`
(with zero monomorphic `#compile_llbc_prog` re-borrow-checking on `choose`):
1. `choose_mixed_same_reg_adequate`: `choose<'0, (&'2 mut Int, &'2 Int)>` (mixed mutable + shared
   pair sharing lifetime `'2`, exercising `combinePairBackTy` and mixed `noPureShr` tainting).
2. `choose_same_shr_pair_adequate`: `choose<'0, (&'2 Int, &'2 Int)>` (shared pair sharing
   lifetime `'2`, exercising 0-`DataVal` `.symProj` links under `hasMutSignature = true` +
   `noPureShr` tainting).
-/

namespace LeanDev.LLBC.GenericSafeRepeatedMixedShr

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBC.Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.Generic
open LeanDev.LLBC.GenericSafeMultiInst
open LeanDev.LLBC.NormITreeLhs
open LeanDev.LLBC.NormITreeMulti
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Substitutions, Concrete Callers, & `chooseGenDeriv` Fan-Out Instantiations -/

def mixedSameRegTy : LLBC.Ty := .pair (.refMut 2 .int) (.ref 2 .int)
def sameShrPairTy : LLBC.Ty := .pair (.ref 2 .int) (.ref 2 .int)

def θ_mixedSameReg : TySubst := fun _ => mixedSameRegTy
def θ_sameShrPair : TySubst := fun _ => sameShrPairTy

def chooseMixedSameRegSafeDecl : LLBCSharp.SafeFunDecl :=
  substGFunDeclAuto θ_mixedSameReg Decls.chooseGenDecl

def chooseSameShrPairSafeDecl : LLBCSharp.SafeFunDecl :=
  substGFunDeclAuto θ_sameShrPair Decls.chooseGenDecl

private theorem mem_of_list_lookup {α β : Type _} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)} {k : α} {v : β}, List.lookup k xs = some v → (k, v) ∈ xs
  | [], _, _, h => by cases h
  | (k', v') :: xs, k, v, h => by
    dsimp only [List.lookup] at h
    cases heq : (k == k') <;> rw [heq] at h
    · exact .tail _ (mem_of_list_lookup h)
    · cases h
      have hkk' : k = k' := beq_iff_eq.mp heq
      subst hkk'
      exact .head _

private theorem substGStateFanout_validSubstLoan (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (ℓ : LLBC.Loan)
    (habs : ∀ A ∈ (substGStateFanout tps θ Ω).abs,
      A.containsLoanShr ℓ = false ∧ A.containsBorrowShrRes ℓ = false)
    (hlm : (∃ id gv, Ω.lookupIdent? id = some gv ∧
        (substGVal θ gv).containsLoanMut ℓ = true) ∨
      (substGStateFanout tps θ Ω).abs.any (fun A => A.containsLoanMut ℓ) = true)
    (habs_bm : (substGStateFanout tps θ Ω).absCountBorrowMut ℓ = 0)
    (henv_bm : ∀ kv ∈ Ω.env,
      (substGVal θ kv.2).countBorrowMut ℓ ≤ 1 ∧
      (substGVal θ kv.2).containsLoanShr ℓ = false ∧
      (substGVal θ kv.2).containsBorrowShrRes ℓ = false)
    (henv_one : ∀ id₁ id₂ gv₁ gv₂, id₁ ≠ id₂ →
      Ω.lookupIdent? id₁ = some gv₁ →
      Ω.lookupIdent? id₂ = some gv₂ →
      (substGVal θ gv₁).containsBorrowMut ℓ = true →
      (substGVal θ gv₂).containsBorrowMut ℓ = false) :
    (substGStateFanout tps θ Ω).ValidSubstLoan ℓ := by
  refine .inl ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rcases hlm with ⟨id, gv, hlk, hv⟩ | hlm
    · refine .inl ⟨id, substGVal θ gv, ?_, by simpa using hv⟩
      change (substGStateFanoutWith false (fun _ => 0) tps θ Ω) id = some (substGVal θ gv)
      rw [substGStateFanoutWith_lookupIdent?, hlk]; rfl
    · rcases List.any_eq_true.mp hlm with ⟨A, hA, hAm⟩
      exact .inr ⟨A, hA, by simpa using hAm⟩
  · intro id v hid
    dsimp only [substGStateFanout, LLBCSharp.State.get?] at hid
    change (substGStateFanoutWith false (fun _ => 0) tps θ Ω) id = some v at hid
    rw [substGStateFanoutWith_lookupIdent?] at hid
    rcases Option.map_eq_some_iff.mp hid with ⟨gv, hlk, rfl⟩
    dsimp only [GState.lookupIdent?] at hlk
    exact (henv_bm (id, gv) (mem_of_list_lookup hlk)).1
  · intro id₁ id₂ v₁ v₂ hne hid₁ hid₂ hb₁
    change (substGStateFanoutWith false (fun _ => 0) tps θ Ω) id₁ = some v₁ at hid₁
    change (substGStateFanoutWith false (fun _ => 0) tps θ Ω) id₂ = some v₂ at hid₂
    rw [substGStateFanoutWith_lookupIdent?] at hid₁ hid₂
    rcases Option.map_eq_some_iff.mp hid₁ with ⟨gv₁, hlk₁, rfl⟩
    rcases Option.map_eq_some_iff.mp hid₂ with ⟨gv₂, hlk₂, rfl⟩
    exact henv_one id₁ id₂ gv₁ gv₂ hne hlk₁ hlk₂ hb₁
  · rw [habs_bm]; exact Nat.zero_le _
  · rintro ⟨_, hge⟩
    rw [habs_bm] at hge
    omega
  · rintro (⟨id, v, hid, hv⟩ | ⟨A, hA, hAv⟩)
    · change (substGStateFanoutWith false (fun _ => 0) tps θ Ω) id = some v at hid
      rw [substGStateFanoutWith_lookupIdent?] at hid
      rcases Option.map_eq_some_iff.mp hid with ⟨gv, hlk, rfl⟩
      dsimp only [GState.lookupIdent?] at hlk
      have hff := (henv_bm (id, gv) (mem_of_list_lookup hlk)).2.1
      have htr : (substGVal θ gv).containsLoanShr ℓ = true := hv
      exact absurd (htr.symm.trans hff) (by decide)
    · have hff := (habs A hA).1
      have htr : A.containsLoanShr ℓ = true := by simpa using hAv
      exact absurd (htr.symm.trans hff) (by decide)
  · rintro (⟨id, v, hid, hv⟩ | ⟨A, hA, hAv⟩)
    · change (substGStateFanoutWith false (fun _ => 0) tps θ Ω) id = some v at hid
      rw [substGStateFanoutWith_lookupIdent?] at hid
      rcases Option.map_eq_some_iff.mp hid with ⟨gv, hlk, rfl⟩
      dsimp only [GState.lookupIdent?] at hlk
      have hff := (henv_bm (id, gv) (mem_of_list_lookup hlk)).2.2
      have htr : (substGVal θ gv).containsBorrowShrRes ℓ = true := hv
      exact absurd (htr.symm.trans hff) (by decide)
    · have hff := (habs A hA).2
      have htr : A.containsBorrowShrRes ℓ = true := by simpa using hAv
      exact absurd (htr.symm.trans hff) (by decide)

private theorem validFanout_eq_rec {tps : List TyParamDecl} {θ : TySubst}
    {Ω₀ Ω₁ Ω₂ : GState} (h : Ω₁ = Ω₂) (hr : StateRelGen tps Ω₀ Ω₁) :
    StateRelGen.validFanout tps θ (h ▸ hr) = StateRelGen.validFanout tps θ hr := by
  subst h; rfl

private theorem validTySubstMulti_choose_r2 (θ : TySubst)
    (h0 : ∀ ρ ∈ (LLBCSharp.toSymbolicTy (θ 0)).allRegions, ρ = 2)
    (h1 : (LLBCSharp.toSymbolicTy (θ 0)).noRefInRef = true)
    (h2 : (LLBCSharp.toSymbolicTy (θ 0)).flatMut = true)
    (h3 : (LLBCSharp.toSymbolicTy (θ 0)).isFlatSymForget = true)
    (h4 : (LLBCSharp.toSymbolicTy (θ 0)).noRawPtrRegions = true) :
    ValidTySubstMulti Decls.chooseGenDecl.tyParams Decls.chooseGenDecl.regions θ := by
  intro tp htp
  simp only [Decls.chooseGenDecl, List.mem_singleton] at htp
  subst htp
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro ρ hρ
    rw [h0 ρ hρ]
    decide
  · intro tp' htp' hne
    simp only [Decls.chooseGenDecl, List.mem_singleton] at htp'
    subst htp'
    exact absurd rfl hne

private theorem choose_dagSubstWF_common (θ : TySubst)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (hm : ValidTySubstMulti Decls.chooseGenDecl.tyParams Decls.chooseGenDecl.regions θ)
    (htvar : ∀ p ∈ Decls.chooseGenDecl.params,
      SubstInitFinalDagFanout.tvarSymProjOk Decls.chooseGenDecl.tyParams θ p.2 = true)
    (htvarRet : SubstInitFinalDagFanout.tvarSymProjOk Decls.chooseGenDecl.tyParams θ
      Decls.chooseGenDecl.retTy = true)
    (hsig1 : ¬ ((substGFunDecl θ Decls.chooseGenDecl rem []).toSymbolicFunDecl.nestedInnerRegionsDag = [] ∧
      (substGFunDecl θ Decls.chooseGenDecl rem []).toSymbolicFunDecl.outlives = []))
    (hsig2 : let fd := (substGFunDecl θ Decls.chooseGenDecl rem []).toSymbolicFunDecl
      LLBCSharp.wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = true)
    (hsig3 : let fd := (substGFunDecl θ Decls.chooseGenDecl rem []).toSymbolicFunDecl
      fd.hasMutSignature = false → fd.remSlotTys = [] ∧ fd.remEdgeSlotTys = [])
    (hsig4 : (substGFunDecl θ Decls.chooseGenDecl rem []).toSymbolicFunDecl.isStage1bNested2Sig = false) :
    FunDeclDagSubstWFFanout Decls.chooseGenDecl θ rem [] := by
  refine ⟨hm, by decide, ?_, ?_, ?_, ?_, ?_,
    by simp [Decls.chooseGenDecl, SubstInitFinalDagFanout.tvarIn], ?_,
    by simp [Decls.chooseGenDecl, SubstInitFinalDagFanout.explicitRegsIn], ?_,
    by decide, ?_,
    by simp [Decls.chooseGenDecl, SubstInitFinalDagFanout.adtTyArgsNoBorrows],
    by decide, htvar, htvarRet, rfl, ?_, hsig1, hsig2, hsig3, hsig4⟩
  · intro tp htp _; simp only [Decls.chooseGenDecl, List.mem_singleton] at htp; subst htp; exact ⟨10, rfl⟩
  · intro tp htp hnb; simp only [Decls.chooseGenDecl, List.mem_singleton] at htp; subst htp; cases hnb
  · intro tp htp r_tp hr; simp only [Decls.chooseGenDecl, List.mem_singleton] at htp; subst htp;
    cases hr; decide
  · intro tp htp tp' htp' hne _
    simp only [Decls.chooseGenDecl, List.mem_singleton] at htp htp'
    subst htp; subst htp'; exact absurd rfl hne
  · intro p hp; simp only [Decls.chooseGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [Decls.chooseGenDecl, SubstInitFinalDagFanout.tvarIn]
  · intro p hp; simp only [Decls.chooseGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [Decls.chooseGenDecl, SubstInitFinalDagFanout.explicitRegsIn]
  · intro p hp; simp only [Decls.chooseGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · intro p hp; simp only [Decls.chooseGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [SubstInitFinalDagFanout.adtTyArgsNoBorrows]
  · intro tp htp _ r_tp hr _ rs hrs
    simp only [Decls.chooseGenDecl, List.mem_singleton] at htp; subst htp
    cases hr
    simp only [List.mem_singleton] at hrs; subst hrs
    decide

private theorem chooseMixedSameReg_dagSubstWF :
    FunDeclDagSubstWFFanout Decls.chooseGenDecl θ_mixedSameReg
      (inferSubstRemSlotTys θ_mixedSameReg Decls.chooseGenDecl) [] := by
  apply choose_dagSubstWF_common θ_mixedSameReg
    (inferSubstRemSlotTys θ_mixedSameReg Decls.chooseGenDecl)
  · exact validTySubstMulti_choose_r2 θ_mixedSameReg (by decide) rfl rfl rfl rfl
  · intro p hp; simp only [Decls.chooseGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide
  · decide
  · decide
  · decide
  · decide

private theorem chooseSameShrPair_dagSubstWF :
    FunDeclDagSubstWFFanout Decls.chooseGenDecl θ_sameShrPair
      (inferSubstRemSlotTys θ_sameShrPair Decls.chooseGenDecl) [] := by
  apply choose_dagSubstWF_common θ_sameShrPair
    (inferSubstRemSlotTys θ_sameShrPair Decls.chooseGenDecl)
  · exact validTySubstMulti_choose_r2 θ_sameShrPair (by decide) rfl rfl rfl rfl
  · intro p hp; simp only [Decls.chooseGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide
  · decide
  · decide
  · decide
  · decide

local macro "solve_valid_subst_loan" : tactic => `(tactic|
  (with_reducible apply substGStateFanout_validSubstLoan
   · (intro A hA
      repeat' (first
        | exact False.elim hA
        | subst hA
        | (change _ ∈ [] at hA; cases hA)
        | ((conv at hA => lhs; whnf)
           simp only [List.mem_cons] at hA
           rcases hA with h | hA
           subst h))
      all_goals (first | decide | (dsimp only [substGRegionAbsOne, LLBCSharp.RegionAbs.containsLoanShr, LLBCSharp.RegionAbs.containsBorrowShrRes]; decide)))
   · (first | exact .inr (by decide) | exact .inl ⟨_, _, rfl, rfl⟩)
   · decide
   · (intro kv hkv
      repeat' (first
        | exact False.elim hkv
        | subst hkv
        | (change _ ∈ [] at hkv; cases hkv)
        | ((conv at hkv => lhs; whnf)
           simp only [List.mem_cons] at hkv
           rcases hkv with h | hkv
           subst h))
      all_goals decide)
   · (intro id₁ id₂ gv₁ gv₂ hne hl₁ hl₂ hb₁
      try dsimp only [GState.lookupIdent?] at hl₁ hl₂
      have hm₁ := mem_of_list_lookup hl₁
      have hm₂ := mem_of_list_lookup hl₂
      repeat' (first
        | exact False.elim hm₁
        | (change _ ∈ [] at hm₁; cases hm₁)
        | ((conv at hm₁ => lhs; whnf)
           simp only [List.mem_cons] at hm₁
           rcases hm₁ with h | hm₁
           cases h))
      all_goals (
        repeat' (first
          | exact False.elim hm₂
          | (change _ ∈ [] at hm₂; cases hm₂)
          | ((conv at hm₂ => lhs; whnf)
             simp only [List.mem_cons] at hm₂
             rcases hm₂ with h | hm₂
             cases h))
        all_goals first | exact False.elim (hne rfl) | (exfalso; revert hb₁; decide +revert) | decide +revert))))

local macro "solve_state_rel_valid" : tactic => `(tactic|
  (try dsimp only [StateRelGen.validFanout]
   repeat' apply And.intro
   all_goals (try dsimp only [StateRelGen.validFanout])
   repeat' apply And.intro
   all_goals (first
     | exact True.intro
     | solve_valid_subst_loan
     | (intro idx A' hfind
        dsimp only [LLBCSharp.State.findAbs?] at hfind
        have hA' := List.mem_of_find?_eq_some hfind
        clear idx hfind
        revert A' hA'
        decide)
     | (intro A hA; (conv at hA => lhs; whnf); cases hA)
     | (decide; done)
     | (intro id v hl;
        try dsimp only [GState.lookupIdent?] at hl
        have hmem := mem_of_list_lookup hl
        repeat' (first
          | exact False.elim hmem
          | cases hmem
          | ((conv at hmem => lhs; whnf)
             simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hmem
             cases hmem with
             | inl h => cases h
             | inr hmem => skip))
        all_goals decide)
     | (intro A hA;
        repeat' (first
          | exact False.elim hA
          | subst hA
          | ((conv at hA => lhs; whnf)
             simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hA
             cases hA with
             | inl h => subst h
             | inr hA => skip))
        all_goals first
          | (decide; done)
          | (intro v hv;
             repeat' (first
               | exact False.elim hv
               | subst hv
               | ((conv at hv => lhs; whnf)
                  simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hv
                  cases hv with
                  | inl h => subst h
                  | inr hv => skip))
             all_goals decide))
     | rfl)))

private theorem pickRelBranch_valid_cons_hit {tps : List TyParamDecl} {θ : TySubst}
    {relHint : RelHint tps} {p q : LLBCSharp.Outcome × GState} {p_s : GState}
    {qs : List (LLBCSharp.Outcome × GState)} {h : StateRelGen tps p_s q.2}
    (hopt : relHint p_s q.2 = some h) (hp : p = (q.1, p_s))
    (hex : ∃ q' ∈ q :: qs, p.1 = q'.1 ∧ Nonempty (StateRelGen tps p.2 q'.2))
    (hv : StateRelGen.validFanout tps θ h) :
    StateRelGen.validFanout tps θ (pickRelBranch relHint hex).2.2 := by
  cases hp
  rw [pickRelBranch_of_find_some (findRelIdx?_cons_hit (p := (q.1, p_s)) (q := q) (rfl : (q.1, p_s).1 = q.1) hopt) hex]
  exact hv

private theorem pickRelBranch_taint_cons_hit {tps : List TyParamDecl}
    {ids : List LLBCSharp.AbsId} {b : Bool}
    {relHint : RelHint tps} {p q : LLBCSharp.Outcome × GState} {p_s : GState}
    {qs : List (LLBCSharp.Outcome × GState)} {h : StateRelGen tps p_s q.2}
    (hopt : relHint p_s q.2 = some h) (hp : p = (q.1, p_s))
    (hex : ∃ q' ∈ q :: qs, p.1 = q'.1 ∧ Nonempty (StateRelGen tps p.2 q'.2))
    (ht : StateRelGenTaintOk_fan ids b h) :
    StateRelGenTaintOk_fan ids b (pickRelBranch relHint hex).2.2 := by
  cases hp
  rw [pickRelBranch_of_find_some (findRelIdx?_cons_hit (p := (q.1, p_s)) (q := q) (rfl : (q.1, p_s).1 = q.1) hopt) hex]
  exact ht

local macro "solve_choose_eval_valid" : tactic => `(tactic|
  (try dsimp only [GenDeriv.hevalOf, GenDeriv.Ω₀Of, GenDeriv.SOf, Decls.chooseGenDeriv,
     symEvalStmtGen_validFanout, symEvalContGen_validFanout,
     EvalRvalGen.MoveTyEqFanout, EvalOpGen.MoveTyEqFanout]
   repeat' apply And.intro
   all_goals (first
     | exact True.intro
     | rfl
     | (dsimp only [symEvalStmtGen_validFanout, EvalRvalGen.MoveTyEqFanout, EvalOpGen.MoveTyEqFanout]; trivial)
     | (intro id v hl;
        try dsimp only [GState.lookupIdent?, Decls.choose_Ω₀] at hl
        have hmem := mem_of_list_lookup hl
        repeat' (first
          | exact False.elim hmem
          | ((conv at hmem => lhs; whnf)
             simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hmem
             first | (rcases hmem with ⟨rfl, rfl⟩ | hmem) | rcases hmem with ⟨rfl, rfl⟩))
        all_goals decide +revert)
     | (intro A hA v hv;
        repeat' (first
          | exact False.elim hA
          | subst hA
          | ((conv at hA => lhs; whnf)
             simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hA
             try rcases hA with rfl | hA))
        all_goals (
          repeat' (first
            | exact False.elim hv
            | subst hv
            | ((conv at hv => lhs; whnf)
               simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hv
               try rcases hv with rfl | hv))
          all_goals decide +revert))
     | (intro i hi
        simp only [List.length_cons, List.length_append, List.length_nil] at hi
        first
          | (have h0 : i = 0 := by omega
             subst h0
             first
               | (refine pickRelBranch_valid_cons_hit Decls.chooseRelHint_t_sub ?_ _ ?_; rfl; solve_state_rel_valid)
               | (refine pickRelBranch_valid_cons_hit Decls.chooseRelHint_f_sub ?_ _ ?_; rfl; solve_state_rel_valid)
               | (refine pickRelBranch_valid_cons_hit Decls.chooseRelHint_t ?_ _ ?_; rfl; solve_state_rel_valid))
          | (cases (by omega : i = 0 ∨ i = 1) with
             | inl h0 =>
               subst h0
               refine pickRelBranch_valid_cons_hit Decls.chooseRelHint_t ?_ _ ?_
               rfl
               solve_state_rel_valid
             | inr h1 =>
               subst h1
               refine pickRelBranch_valid_cons_hit Decls.chooseRelHint_f ?_ _ ?_
               rfl
               solve_state_rel_valid))
     | (intro q hq
        first
          | ((conv at hq => arg 1; whnf)
             try simp only [List.mem_singleton] at hq
             subst hq)
          | (have hq_mem : q ∈ [(Outcome.ret, Decls.choose_Ω_j)] := hq
             simp only [List.mem_singleton] at hq_mem
             subst hq_mem)
        try dsimp only [pickRelBack]
        split
        · next res hfind =>
          try dsimp only [findRelBack?] at hfind
          (conv at hfind => lhs; whnf)
          injection hfind with hres; cases hres
          solve_state_rel_valid
        · next hfind =>
          exfalso; revert hfind; try dsimp only [findRelBack?]
          (conv => arg 1; lhs; whnf); intro h; cases h)
     | (intro _
        try dsimp only [ReorgGen.splitPendingValidFanout]
        repeat' apply And.intro
        all_goals first
          | rfl
          | decide +revert
          | ((conv => rhs; whnf); exact List.pairwise_singleton _ _)
          | (intro t ht
             try (conv at ht => rhs; whnf)
             simp only [List.mem_singleton] at ht
             subst ht
             first
               | decide +revert
               | exact ⟨_, rfl, rfl⟩
               | exact ⟨_, rfl, (by intro a ha; revert ha; decide), rfl, rfl⟩)
          | (intro B hB p hp ⟨hpb, hcon⟩
             rcases hcon with hc | ⟨t, ht, ℓ', τ', R', hmem, hloan⟩
             · exfalso; revert B hB p hp hpb hc; decide
             · (conv at ht => lhs; cbv)
               simp only [List.mem_singleton] at ht; subst ht
               (conv at hmem => lhs; cbv)
               try simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hmem
               first
                 | cases hmem
                 | (repeat' (first | cases hmem | (rcases hmem with h | hmem; cases h))
                    all_goals (exfalso; revert B hB p hp hpb hloan; decide)))
          | (intro ℓ_m hℓ B hB p hp
             (conv at hℓ => rhs; cbv)
             simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hℓ
             first
               | cases hℓ
               | (repeat' (first | subst hℓ | (rcases hℓ with h | hℓ; subst h))
                  all_goals (
                    (conv at hB => rhs; cbv)
                    try simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hB
                    first
                      | cases hB
                      | (repeat' (first | subst hB | (rcases hB with h | hB; subst h))
                         all_goals (
                           (conv at hp => rhs; cbv)
                           try simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hp
                           cases hp)))))))))

private theorem chooseMixedSameReg_eval_valid :
    symEvalStmtGen_validFanout (fun _ _ => none) Decls.chooseRelHint θ_mixedSameReg
      Decls.chooseGenDeriv.hevalOf := by
  solve_choose_eval_valid

private theorem chooseSameShrPair_eval_valid :
    symEvalStmtGen_validFanout (fun _ _ => none) Decls.chooseRelHint θ_sameShrPair
      Decls.chooseGenDeriv.hevalOf := by
  solve_choose_eval_valid

local macro "solve_choose_exit_valid" : tactic => `(tactic|
  (dsimp only [GenDerivDagExitValidFanout, GenDeriv.hinitOf, GenDeriv.hexitOf]
   intro p hp hret
   have hp_mem : p ∈ [(Outcome.ret, Decls.choose_Ω_j)] := hp
   simp only [List.mem_singleton] at hp_mem; subst hp_mem
   dsimp only [pickFinalRet, pickFinal]
   rw [Decls.chooseFinalHint_exit]
   dsimp only
   clear hp hret
   refine ⟨rfl, ?_, ?_, ?_, ?_⟩
   · dsimp only [finalSymRelOf, Decls.chooseFinal]
     apply And.intro
     · dsimp only [StateRelGen.validFanout]
       apply substGStateFanout_validSubstLoan
       · decide +revert
       · exact .inr (by decide)
       · decide
       · decide +revert
       · intro id₁ id₂ gv₁ gv₂ hne hl₁ hl₂ hb₁
         try dsimp only [GState.lookupIdent?] at hl₁ hl₂
         have hm₁ := mem_of_list_lookup hl₁
         have hm₂ := mem_of_list_lookup hl₂
         repeat' (first
           | exact False.elim hm₁
           | ((conv at hm₁ => lhs; whnf)
              simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hm₁
              first | (rcases hm₁ with ⟨rfl, rfl⟩ | hm₁) | rcases hm₁ with ⟨rfl, rfl⟩))
         all_goals (
           repeat' (first
             | exact False.elim hm₂
             | ((conv at hm₂ => lhs; whnf)
                simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hm₂
                first | (rcases hm₂ with ⟨rfl, rfl⟩ | hm₂) | rcases hm₂ with ⟨rfl, rfl⟩))
           all_goals first | exact absurd rfl hne | (exfalso; revert hb₁; decide) | decide)
     · (conv => arg 3; whnf)
       solve_state_rel_valid
   · intro q hq c hc _ l hl
     have hq_mem : q ∈ [({ id := 0, implicitRegion := some 10, outlivesRegions := [0] }, 10)] := by
       rw [show Decls.chooseGenDecl.implicitRegions =
         [({ id := 0, implicitRegion := some 10, outlivesRegions := [0] }, 10)] from rfl] at hq
       exact hq
     have hq' : q = ({ id := 0, implicitRegion := some 10, outlivesRegions := [0] }, 10) :=
       List.mem_singleton.mp hq_mem
     subst hq'
     have hc2 : c = 2 := by revert c hc; decide
     subst hc2
     dsimp only [SubstInitFinalDagFanout.finalImpLinksOf, Decls.chooseFinal] at hl
     (conv at hl => rhs; whnf)
     cases hl with
     | head => exact of_decide_eq_true rfl
     | tail _ hnil => cases hnil
   · intro q hq hlen
     have hq_mem : q ∈ [({ id := 0, implicitRegion := some 10, outlivesRegions := [0] }, 10)] := by
       rw [show Decls.chooseGenDecl.implicitRegions =
         [({ id := 0, implicitRegion := some 10, outlivesRegions := [0] }, 10)] from rfl] at hq
       exact hq
     have hq' : q = ({ id := 0, implicitRegion := some 10, outlivesRegions := [0] }, 10) :=
       List.mem_singleton.mp hq_mem
     subst hq'
     exfalso; revert hlen; exact of_decide_eq_false rfl
   · intro c hc
     have hc2 : c = 2 := by revert c hc; decide
     subst hc2
     exact of_decide_eq_true rfl))

private theorem chooseMixedSameReg_exit_valid :
    GenDerivDagExitValidFanout Decls.chooseFinalHint θ_mixedSameReg
      (inferSubstRemSlotTys θ_mixedSameReg Decls.chooseGenDecl) []
      Decls.chooseGenDeriv.hinitOf Decls.chooseGenDeriv.hexitOf := by
  solve_choose_exit_valid

private theorem chooseSameShrPair_exit_valid :
    GenDerivDagExitValidFanout Decls.chooseFinalHint θ_sameShrPair
      (inferSubstRemSlotTys θ_sameShrPair Decls.chooseGenDecl) []
      Decls.chooseGenDeriv.hinitOf Decls.chooseGenDeriv.hexitOf := by
  solve_choose_exit_valid

local macro "solve_state_rel_taint" : tactic => `(tactic|
  (try dsimp only [StateRelGenTaintOk_fan]
   repeat' (first
     | exact True.intro
     | apply And.intro
     | ((conv => arg 3; whnf); dsimp only [StateRelGenTaintOk_fan])
     | (intro _; first
         | decide
         | (intro A hA
            repeat' (first
              | exact False.elim hA
              | subst hA
              | ((conv at hA => lhs; whnf)
                 simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hA
                 try rcases hA with rfl | hA))
            all_goals decide)))
   done))

local macro "solve_choose_eval_taint" : tactic => `(tactic|
  (dsimp only [GenDeriv.hevalOf, GenDeriv.Ω₀Of, GenDeriv.SOf, Decls.chooseGenDeriv,
     SymEvalStmtGenTaintOk_fan, SymEvalContGenTaintOk_fan]
   rw [show List.map GRegionAbs.absId Decls.choose_Ω₀.abs = [0, 1, 2] by decide]
   repeat' apply And.intro
   all_goals (first
     | exact True.intro
     | (intro q hq
        first
          | ((conv at hq => arg 1; whnf)
             simp only [List.mem_singleton] at hq
             subst hq)
          | (have hq_mem : q ∈ [(Outcome.ret, Decls.choose_Ω_j)] := hq
             simp only [List.mem_singleton] at hq_mem
             subst hq_mem)
        try dsimp only [pickRelBack]
        split
        · next res hfind =>
          try dsimp only [findRelBack?] at hfind
          (conv at hfind => lhs; whnf)
          injection hfind with hres; cases hres; try dsimp only
          solve_state_rel_taint
        · next hfind =>
          exfalso; revert hfind; try dsimp only [findRelBack?]
          (conv => arg 1; lhs; whnf); intro h; cases h)
     | (intro i hi
        simp only [List.length_cons, List.length_append, List.length_nil] at hi
        first
          | (have h0 : i = 0 := by omega
             subst h0
             first
               | (refine pickRelBranch_taint_cons_hit Decls.chooseRelHint_t_sub ?_ _ ?_; rfl; solve_state_rel_taint)
               | (refine pickRelBranch_taint_cons_hit Decls.chooseRelHint_f_sub ?_ _ ?_; rfl; solve_state_rel_taint)
               | (refine pickRelBranch_taint_cons_hit Decls.chooseRelHint_t ?_ _ ?_; rfl; solve_state_rel_taint))
          | (cases (by omega : i = 0 ∨ i = 1) with
             | inl h0 =>
               subst h0
               refine pickRelBranch_taint_cons_hit Decls.chooseRelHint_t ?_ _ ?_
               rfl
               solve_state_rel_taint
             | inr h1 =>
               subst h1
               refine pickRelBranch_taint_cons_hit Decls.chooseRelHint_f ?_ _ ?_
               rfl
               solve_state_rel_taint)))))

local macro "solve_choose_exit_taint" : tactic => `(tactic|
  (intro p hp hret
   have hp_mem : p ∈ [(Outcome.ret, Decls.choose_Ω_j)] := hp
   simp only [List.mem_singleton] at hp_mem; subst hp_mem
   try dsimp only [GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf, GenDeriv.M_extOf,
     GenDeriv.Ω₀Of, GenDeriv.SOf, GenDeriv.hexitOf, pickFinalRet, pickFinal]
   rw [Decls.chooseFinalHint_exit]
   try dsimp only [finalSymRelOf]
   solve_state_rel_taint))

local macro "solve_choose_split_taint" : tactic => `(tactic|
  (dsimp only [GenDeriv.hevalOf, GenDeriv.Ω₀Of, Decls.chooseGenDeriv,
     SymEvalStmtGenSplitTaintOk_fan, SymEvalContGenSplitTaintOk_fan]
   repeat' apply And.intro
   all_goals first
     | exact True.intro
     | (intro h; (conv at h => lhs; whnf); cases h; done)
     | (intro _
        constructor
        · intro _ t ht
          simp only [List.mem_singleton] at ht; subst ht
          exact of_decide_eq_true rfl
        · intro hf
          (conv at hf => lhs; whnf)
          cases hf)))

private theorem choose_eval_taint_common :
    SymEvalStmtGenTaintOk_fan Decls.chooseRelHint
      (List.map GRegionAbs.absId Decls.chooseGenDeriv.Ω₀Of.abs) true
      Decls.chooseGenDeriv.hevalOf := by
  solve_choose_eval_taint

theorem chooseMixedSameReg_borrowChecksSafeNested
    (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv chooseMixedSameRegSafeDecl.toSymbolicFunDecl
      (chooseSemDagFanout θ_mixedSameReg
        (inferSubstRemSlotTys θ_mixedSameReg Decls.chooseGenDecl) prog fnEnv) :=
  borrowChecksSafeNested_of_genDeriv_dag_fanout_with (fun _ _ => none) Decls.chooseRelHint
    prog fnEnv θ_mixedSameReg (inferSubstRemSlotTys θ_mixedSameReg Decls.chooseGenDecl) []
    chooseMixedSameReg_dagSubstWF Decls.chooseGenDeriv Decls.chooseFinalHint
    chooseMixedSameReg_eval_valid chooseMixedSameReg_exit_valid
    (by exact choose_eval_taint_common) (by solve_choose_exit_taint) (by solve_choose_split_taint)

theorem chooseSameShrPair_borrowChecksSafeNested
    (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv chooseSameShrPairSafeDecl.toSymbolicFunDecl
      (chooseSemDagFanout θ_sameShrPair
        (inferSubstRemSlotTys θ_sameShrPair Decls.chooseGenDecl) prog fnEnv) :=
  borrowChecksSafeNested_of_genDeriv_dag_fanout_with (fun _ _ => none) Decls.chooseRelHint
    prog fnEnv θ_sameShrPair (inferSubstRemSlotTys θ_sameShrPair Decls.chooseGenDecl) []
    chooseSameShrPair_dagSubstWF Decls.chooseGenDeriv Decls.chooseFinalHint
    chooseSameShrPair_eval_valid chooseSameShrPair_exit_valid
    (by exact choose_eval_taint_common) (by solve_choose_exit_taint) (by solve_choose_split_taint)

private abbrev noPol : LLBCSharp.State → LLBCSharp.Stmt → Option (List ReorgStep) := fun _ _ => none

private theorem borrowChecksSafeNested_of_synthSome {E : Effect}
    {prog : LLBCSharp.Prog} {fnEnv : FnEnv E} {fd : LLBCSharp.FunDecl} {fuel : Nat}
    (hsome : (synthesizeFunSemITree? noPol prog fnEnv fd fuel).isSome = true) :
    BorrowChecksSafeNested prog fnEnv fd
      ((synthesizeFunSemITree? noPol prog fnEnv fd fuel).get hsome) :=
  borrowChecksSafeNested_of_flat_compiled
    (borrowChecksSem_of_synthesizeFunSemITree? (Option.some_get hsome).symm)

/-! ## Concrete Caller Programs (`main_choose_mixed_same_reg`, `main_choose_same_shr_pair`) -/

local elab "cbv_norm_val " stx:term : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let tm ← Lean.Elab.Term.elabTerm stx none
  Lean.withOptions (fun o => Lean.Meta.Tactic.Cbv.cbv.maxSteps.set o 1000000) do
    match ← Lean.Meta.Tactic.Cbv.cbvEntry tm with
    | .step e' _ _ _ => g.assign e'
    | .rfl _ _ => g.assign tm

private def rseq : List LLBC.Stmt → LLBC.Stmt
  | [] => .skip
  | [s] => s
  | s :: rest => .seq s (rseq rest)

private abbrev BRes := List (Outcome × LLBCSharp.State) × BranchContI EmptyE (FnRetData EmptyE)
private abbrev KCont := ContITree EmptyE (FnRetData EmptyE)

private def mainMixedB0 : LLBC.Stmt :=
  let (m1, s1, m2, s2) := (Var.of "m1" .int, Var.of "s1" .int, Var.of "m2" .int, Var.of "s2" .int)
  let (rm1, rm2, rs1, rs2) :=
    (Var.of "rm1" (.refMut 2 .int), Var.of "rm2" (.refMut 2 .int),
     Var.of "rs1" (.ref 2 .int), Var.of "rs2" (.ref 2 .int))
  let (p1, p2) := (Var.of "p1" mixedSameRegTy, Var.of "p2" mixedSameRegTy)
  let (rp1, rp2) := (Var.of "rp1" (.refMut 0 mixedSameRegTy), Var.of "rp2" (.refMut 0 mixedSameRegTy))
  let r := Var.of "r" (.refMut 0 mixedSameRegTy)
  rseq [m1.assign_to (i 10), s1.assign_to (i 42), m2.assign_to (i 20), s2.assign_to (i 99),
    rm1.assign_to (m1.borrowed Mut), rs1.assign_to (s1.borrowed Shr),
    rm2.assign_to (m2.borrowed Mut), rs2.assign_to (s2.borrowed Shr),
    p1.assign_to (Ergonomics.p rm1.moved rs1.moved), p2.assign_to (Ergonomics.p rm2.moved rs2.moved),
    rp1.assign_to (p1.borrowed Mut), rp2.assign_to (p2.borrowed Mut),
    call r "choose" [Ergonomics.b true, rp1.moved, rp2.moved]]

private def mainMixedB1 : LLBC.Stmt :=
  let (r, v) := (Var.of "r" (.refMut 0 mixedSameRegTy), Var.of "v" .int)
  rseq [v.assign_to ((r.toPlace.deref.proj .snd).deref.copied),
    (r.toPlace.deref.proj .fst).deref.assign_to (i 100)]

private def mainMixedB2 : LLBC.Stmt :=
  let (m1, s1, m2, s2, v) := (Var.of "m1" .int, Var.of "s1" .int, Var.of "m2" .int, Var.of "s2" .int, Var.of "v" .int)
  let (c1, c2, c3, c4, c5, ret) := (Var.of "c1" .bool, Var.of "c2" .bool, Var.of "c3" .bool, Var.of "c4" .bool, Var.of "c5" .bool, Var.of "ret" .int)
  rseq [c1.assign_to (m1.copied.eq (i 100)), c2.assign_to (v.copied.eq (i 42)),
    c3.assign_to (m2.copied.eq (i 20)), c4.assign_to (s1.copied.eq (i 42)),
    c5.assign_to (s2.copied.eq (i 99)), ret.assign_to (m1.copied.add v.copied)]

private def mainMixedBLast : LLBC.Stmt :=
  let (c1, c2, c3, c4, c5) := (Var.of "c1" .bool, Var.of "c2" .bool, Var.of "c3" .bool, Var.of "c4" .bool, Var.of "c5" .bool)
  rseq [assert_ c1.copied, assert_ c2.copied, assert_ c3.copied, assert_ c4.copied, assert_ c5.copied, .ret]

def mainChooseMixedSameRegDecl : LLBC.FunDecl :=
  let (m1, s1, m2, s2) := (Var.of "m1" .int, Var.of "s1" .int, Var.of "m2" .int, Var.of "s2" .int)
  let (rm1, rm2, rs1, rs2) := (Var.of "rm1" (.refMut 2 .int), Var.of "rm2" (.refMut 2 .int), Var.of "rs1" (.ref 2 .int), Var.of "rs2" (.ref 2 .int))
  let (p1, p2) := (Var.of "p1" mixedSameRegTy, Var.of "p2" mixedSameRegTy)
  let (rp1, rp2) := (Var.of "rp1" (.refMut 0 mixedSameRegTy), Var.of "rp2" (.refMut 0 mixedSameRegTy))
  let (r, v, ret) := (Var.of "r" (.refMut 0 mixedSameRegTy), Var.of "v" .int, Var.of "ret" .int)
  let (c1, c2, c3, c4, c5) := (Var.of "c1" .bool, Var.of "c2" .bool, Var.of "c3" .bool, Var.of "c4" .bool, Var.of "c5" .bool)
  { name := "main_choose_mixed_same_reg", regions := [0, 2], params := []
    locals := [m1.decl, s1.decl, m2.decl, s2.decl, rm1.decl, rm2.decl, rs1.decl, rs2.decl,
      p1.decl, p2.decl, rp1.decl, rp2.decl, r.decl, v.decl, c1.decl, c2.decl, c3.decl, c4.decl, c5.decl]
    retVar := ret, retTy := .int, body := [mainMixedB0, mainMixedB1, mainMixedB2].foldr .seq mainMixedBLast }

def mainChooseMixedSameRegProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [chooseMixedSameRegSafeDecl, SafeFunDecl.ofDecl mainChooseMixedSameRegDecl]

private def mainMixedΩ₀ : LLBCSharp.State :=
  ((SafeFunDecl.ofDecl mainChooseMixedSameRegDecl).toSymbolicFunDecl.initStateAuto?.get rfl).2
private def mainMixedB0Res (fnEnv : FnEnv EmptyE) : BRes := by
  cbv_norm_val (evalStmtWithPolicyITree? noPol [0, 2] 50 mainChooseMixedSameRegProg fnEnv (R := FnRetData EmptyE) mainMixedΩ₀ (toSymbolicStmt mainMixedB0) "ret").getD ([], fun _ => none)
private def mainMixedΩ₁ : LLBCSharp.State := by cbv_norm_val ((mainMixedB0Res (fun _ => none)).1.head?.getD (.unit, LLBCSharp.State.empty)).2
private theorem mainMixedB0_eq (fnEnv : FnEnv EmptyE) : evalStmtWithPolicyITree? noPol [0, 2] 50 mainChooseMixedSameRegProg fnEnv (R := FnRetData EmptyE) mainMixedΩ₀ (toSymbolicStmt mainMixedB0) "ret" = some ([(.unit, mainMixedΩ₁)], (mainMixedB0Res fnEnv).2) := by rfl
private def mainMixedB1Res : BRes := by cbv_norm_val (evalStmtWithPolicyITree? (E := EmptyE) noPol [0, 2] 50 mainChooseMixedSameRegProg (fun _ => none) (R := FnRetData EmptyE) mainMixedΩ₁ (toSymbolicStmt mainMixedB1) "ret").getD ([], fun _ => none)
private def mainMixedΩ₂ : LLBCSharp.State := by cbv_norm_val (mainMixedB1Res.1.head?.getD (.unit, LLBCSharp.State.empty)).2
private theorem mainMixedB1_eq (fnEnv : FnEnv EmptyE) : evalStmtWithPolicyITree? noPol [0, 2] 50 mainChooseMixedSameRegProg fnEnv (R := FnRetData EmptyE) mainMixedΩ₁ (toSymbolicStmt mainMixedB1) "ret" = some ([(.unit, mainMixedΩ₂)], mainMixedB1Res.2) := by rfl
private def mainMixedB2Res : BRes := by cbv_norm_val (evalStmtWithPolicyITree? (E := EmptyE) noPol [0, 2] 50 mainChooseMixedSameRegProg (fun _ => none) (R := FnRetData EmptyE) mainMixedΩ₂ (toSymbolicStmt mainMixedB2) "ret").getD ([], fun _ => none)
private def mainMixedΩ₃ : LLBCSharp.State := by cbv_norm_val (mainMixedB2Res.1.head?.getD (.unit, LLBCSharp.State.empty)).2
private theorem mainMixedB2_eq (fnEnv : FnEnv EmptyE) : evalStmtWithPolicyITree? noPol [0, 2] 50 mainChooseMixedSameRegProg fnEnv (R := FnRetData EmptyE) mainMixedΩ₂ (toSymbolicStmt mainMixedB2) "ret" = some ([(.unit, mainMixedΩ₃)], mainMixedB2Res.2) := by rfl
private def mainMixedBLastRes : BRes := by cbv_norm_val (evalStmtWithPolicyITree? (E := EmptyE) noPol [0, 2] 50 mainChooseMixedSameRegProg (fun _ => none) (R := FnRetData EmptyE) mainMixedΩ₃ (toSymbolicStmt mainMixedBLast) "ret").getD ([], fun _ => none)
private theorem mainMixedBLast_eq (fnEnv : FnEnv EmptyE) : evalStmtWithPolicyITree? noPol [0, 2] 50 mainChooseMixedSameRegProg fnEnv (R := FnRetData EmptyE) mainMixedΩ₃ (toSymbolicStmt mainMixedBLast) "ret" = some (mainMixedBLastRes.1, mainMixedBLastRes.2) := by rfl
private def mainMixedK : List KCont := by cbv_norm_val (finalContsITree? (E := EmptyE) (SafeFunDecl.ofDecl mainChooseMixedSameRegDecl).toSymbolicFunDecl mainMixedΩ₀ mainMixedBLastRes.1).getD []
private theorem mainMixedK_eq : finalContsITree? (E := EmptyE) (SafeFunDecl.ofDecl mainChooseMixedSameRegDecl).toSymbolicFunDecl mainMixedΩ₀ mainMixedBLastRes.1 = some mainMixedK := by rfl
private def mainMixedKLast : KCont := by cbv_norm_val (mainMixedBLastRes.2 mainMixedK).getD (fun _ => ITree.panic)
private def mainMixedK2 (k : KCont) : KCont := by cbv_norm_val (mainMixedB2Res.2 [k]).getD (fun _ => ITree.panic)
private def mainMixedK1 (k : KCont) : KCont := by cbv_norm_val (mainMixedB1Res.2 [k]).getD (fun _ => ITree.panic)

def mainChooseMixedSameRegSem (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  initSymWrapITree (SafeFunDecl.ofDecl mainChooseMixedSameRegDecl).toSymbolicFunDecl [0, 2] [] mainMixedΩ₀.abs
    (((mainMixedB0Res fnEnv).2 [mainMixedK1 (mainMixedK2 mainMixedKLast)]).getD (fun _ => ITree.panic))

private theorem mainMixedB0_app (fnEnv : FnEnv EmptyE) (k : KCont) :
    (mainMixedB0Res fnEnv).2 [k] = some (((mainMixedB0Res fnEnv).2 [k]).getD (fun _ => ITree.panic)) := by
  dsimp only [mainMixedB0Res]; cases fnEnv "choose" <;> rfl

theorem mainChooseMixedSameReg_borrowChecksSafeNested (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested mainChooseMixedSameRegProg fnEnv
      (SafeFunDecl.ofDecl mainChooseMixedSameRegDecl).toSymbolicFunDecl (mainChooseMixedSameRegSem fnEnv) := by
  have hinit : (SafeFunDecl.ofDecl mainChooseMixedSameRegDecl).toSymbolicFunDecl.initStateAuto? = some ([], mainMixedΩ₀) := rfl
  obtain ⟨hlen, hbranches⟩ := finalContsITree?_spec mainMixedK_eq rfl
  have hkLast : mainMixedBLastRes.2 mainMixedK = some mainMixedKLast := by rfl
  have hk2 : mainMixedB2Res.2 [mainMixedKLast] = some (mainMixedK2 mainMixedKLast) := by rfl
  have hk1 : mainMixedB1Res.2 [mainMixedK2 mainMixedKLast] = some (mainMixedK1 (mainMixedK2 mainMixedKLast)) := by rfl
  have he_last := symEvalStmtITree_of_evalStmtWithPolicyITree? (mainMixedBLast_eq fnEnv) hkLast
  have he_2 := SymEvalStmtITree.seq (symEvalStmtITree_of_evalStmtWithPolicyITree? (mainMixedB2_eq fnEnv) hk2) (by simpa using SymEvalContITree.consUnit he_last (.nil _))
  have he_1 := SymEvalStmtITree.seq (symEvalStmtITree_of_evalStmtWithPolicyITree? (mainMixedB1_eq fnEnv) hk1) (by simpa using SymEvalContITree.consUnit he_2 (.nil _))
  have he_0 := SymEvalStmtITree.seq (symEvalStmtITree_of_evalStmtWithPolicyITree? (mainMixedB0_eq fnEnv) (mainMixedB0_app fnEnv _)) (by simpa using SymEvalContITree.consUnit he_1 (.nil _))
  exact borrowChecksSafeNested_of_flat_compiled ⟨_, _, [], mainMixedΩ₀, mainMixedBLastRes.1, mainMixedK, _,
    initSym_of_initStateAuto? hinit, he_0, hlen, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ => rfl), hbranches, rfl⟩

private def mainShrB0 : LLBC.Stmt :=
  let (a, b, c, d) := (Var.of "a" .int, Var.of "b" .int, Var.of "c" .int, Var.of "d" .int)
  let (ra, rb, rc, rd) := (Var.of "ra" (.ref 2 .int), Var.of "rb" (.ref 2 .int), Var.of "rc" (.ref 2 .int), Var.of "rd" (.ref 2 .int))
  let (p1, p2) := (Var.of "p1" sameShrPairTy, Var.of "p2" sameShrPairTy)
  let (rp1, rp2) := (Var.of "rp1" (.refMut 0 sameShrPairTy), Var.of "rp2" (.refMut 0 sameShrPairTy))
  let r := Var.of "r" (.refMut 0 sameShrPairTy)
  rseq [a.assign_to (i 40), b.assign_to (i 59), c.assign_to (i 1), d.assign_to (i 2),
    ra.assign_to (a.borrowed Shr), rb.assign_to (b.borrowed Shr), rc.assign_to (c.borrowed Shr), rd.assign_to (d.borrowed Shr),
    p1.assign_to (Ergonomics.p ra.moved rb.moved), p2.assign_to (Ergonomics.p rc.moved rd.moved),
    rp1.assign_to (p1.borrowed Mut), rp2.assign_to (p2.borrowed Mut),
    call r "choose" [Ergonomics.b true, rp1.moved, rp2.moved]]

private def mainShrB1 : LLBC.Stmt :=
  let r := Var.of "r" (.refMut 0 sameShrPairTy)
  let (v0, v1, c1, c2, ret) := (Var.of "v0" .int, Var.of "v1" .int, Var.of "c1" .bool, Var.of "c2" .bool, Var.of "ret" .int)
  rseq [v0.assign_to ((r.toPlace.deref.proj .fst).deref.copied), v1.assign_to ((r.toPlace.deref.proj .snd).deref.copied),
    c1.assign_to (v0.copied.eq (i 40)), c2.assign_to (v1.copied.eq (i 59)), ret.assign_to (v0.copied.add v1.copied)]

private def mainShrBLast : LLBC.Stmt :=
  let (c1, c2) := (Var.of "c1" .bool, Var.of "c2" .bool)
  rseq [assert_ c1.copied, assert_ c2.copied, .ret]

def mainChooseSameShrPairDecl : LLBC.FunDecl :=
  let (a, b, c, d) := (Var.of "a" .int, Var.of "b" .int, Var.of "c" .int, Var.of "d" .int)
  let (ra, rb, rc, rd) := (Var.of "ra" (.ref 2 .int), Var.of "rb" (.ref 2 .int), Var.of "rc" (.ref 2 .int), Var.of "rd" (.ref 2 .int))
  let (p1, p2) := (Var.of "p1" sameShrPairTy, Var.of "p2" sameShrPairTy)
  let (rp1, rp2) := (Var.of "rp1" (.refMut 0 sameShrPairTy), Var.of "rp2" (.refMut 0 sameShrPairTy))
  let (r, v0, v1, c1, c2, ret) := (Var.of "r" (.refMut 0 sameShrPairTy), Var.of "v0" .int, Var.of "v1" .int, Var.of "c1" .bool, Var.of "c2" .bool, Var.of "ret" .int)
  { name := "main_choose_same_shr_pair", regions := [0, 2], params := []
    locals := [a.decl, b.decl, c.decl, d.decl, ra.decl, rb.decl, rc.decl, rd.decl, p1.decl, p2.decl, rp1.decl, rp2.decl, r.decl, v0.decl, v1.decl, c1.decl, c2.decl]
    retVar := ret, retTy := .int, body := [mainShrB0, mainShrB1].foldr .seq mainShrBLast }

def mainChooseSameShrPairProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [chooseSameShrPairSafeDecl, SafeFunDecl.ofDecl mainChooseSameShrPairDecl]

private def mainShrΩ₀ : LLBCSharp.State :=
  ((SafeFunDecl.ofDecl mainChooseSameShrPairDecl).toSymbolicFunDecl.initStateAuto?.get rfl).2
private def mainShrB0Res (fnEnv : FnEnv EmptyE) : BRes := by
  cbv_norm_val (evalStmtWithPolicyITree? noPol [0, 2] 50 mainChooseSameShrPairProg fnEnv (R := FnRetData EmptyE) mainShrΩ₀ (toSymbolicStmt mainShrB0) "ret").getD ([], fun _ => none)
private def mainShrΩ₁ : LLBCSharp.State := by cbv_norm_val ((mainShrB0Res (fun _ => none)).1.head?.getD (.unit, LLBCSharp.State.empty)).2
private theorem mainShrB0_eq (fnEnv : FnEnv EmptyE) : evalStmtWithPolicyITree? noPol [0, 2] 50 mainChooseSameShrPairProg fnEnv (R := FnRetData EmptyE) mainShrΩ₀ (toSymbolicStmt mainShrB0) "ret" = some ([(.unit, mainShrΩ₁)], (mainShrB0Res fnEnv).2) := by rfl
private def mainShrB1Res : BRes := by cbv_norm_val (evalStmtWithPolicyITree? (E := EmptyE) noPol [0, 2] 50 mainChooseSameShrPairProg (fun _ => none) (R := FnRetData EmptyE) mainShrΩ₁ (toSymbolicStmt mainShrB1) "ret").getD ([], fun _ => none)
private def mainShrΩ₂ : LLBCSharp.State := by cbv_norm_val (mainShrB1Res.1.head?.getD (.unit, LLBCSharp.State.empty)).2
private theorem mainShrB1_eq (fnEnv : FnEnv EmptyE) : evalStmtWithPolicyITree? noPol [0, 2] 50 mainChooseSameShrPairProg fnEnv (R := FnRetData EmptyE) mainShrΩ₁ (toSymbolicStmt mainShrB1) "ret" = some ([(.unit, mainShrΩ₂)], mainShrB1Res.2) := by rfl
private def mainShrBLastRes : BRes := by cbv_norm_val (evalStmtWithPolicyITree? (E := EmptyE) noPol [0, 2] 50 mainChooseSameShrPairProg (fun _ => none) (R := FnRetData EmptyE) mainShrΩ₂ (toSymbolicStmt mainShrBLast) "ret").getD ([], fun _ => none)
private theorem mainShrBLast_eq (fnEnv : FnEnv EmptyE) : evalStmtWithPolicyITree? noPol [0, 2] 50 mainChooseSameShrPairProg fnEnv (R := FnRetData EmptyE) mainShrΩ₂ (toSymbolicStmt mainShrBLast) "ret" = some (mainShrBLastRes.1, mainShrBLastRes.2) := by rfl
private def mainShrK : List KCont := by cbv_norm_val (finalContsITree? (E := EmptyE) (SafeFunDecl.ofDecl mainChooseSameShrPairDecl).toSymbolicFunDecl mainShrΩ₀ mainShrBLastRes.1).getD []
private theorem mainShrK_eq : finalContsITree? (E := EmptyE) (SafeFunDecl.ofDecl mainChooseSameShrPairDecl).toSymbolicFunDecl mainShrΩ₀ mainShrBLastRes.1 = some mainShrK := by rfl
private def mainShrKLast : KCont := by cbv_norm_val (mainShrBLastRes.2 mainShrK).getD (fun _ => ITree.panic)
private def mainShrK1 (k : KCont) : KCont := by cbv_norm_val (mainShrB1Res.2 [k]).getD (fun _ => ITree.panic)

def mainChooseSameShrPairSem (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  initSymWrapITree (SafeFunDecl.ofDecl mainChooseSameShrPairDecl).toSymbolicFunDecl [0, 2] [] mainShrΩ₀.abs
    (((mainShrB0Res fnEnv).2 [mainShrK1 mainShrKLast]).getD (fun _ => ITree.panic))

private theorem mainShrB0_app (fnEnv : FnEnv EmptyE) (k : KCont) :
    (mainShrB0Res fnEnv).2 [k] = some (((mainShrB0Res fnEnv).2 [k]).getD (fun _ => ITree.panic)) := by
  dsimp only [mainShrB0Res]; cases fnEnv "choose" <;> rfl

theorem mainChooseSameShrPair_borrowChecksSafeNested (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested mainChooseSameShrPairProg fnEnv
      (SafeFunDecl.ofDecl mainChooseSameShrPairDecl).toSymbolicFunDecl (mainChooseSameShrPairSem fnEnv) := by
  have hinit : (SafeFunDecl.ofDecl mainChooseSameShrPairDecl).toSymbolicFunDecl.initStateAuto? = some ([], mainShrΩ₀) := rfl
  obtain ⟨hlen, hbranches⟩ := finalContsITree?_spec mainShrK_eq rfl
  have hkLast : mainShrBLastRes.2 mainShrK = some mainShrKLast := by rfl
  have hk1 : mainShrB1Res.2 [mainShrKLast] = some (mainShrK1 mainShrKLast) := by rfl
  have he_last := symEvalStmtITree_of_evalStmtWithPolicyITree? (mainShrBLast_eq fnEnv) hkLast
  have he_1 := SymEvalStmtITree.seq (symEvalStmtITree_of_evalStmtWithPolicyITree? (mainShrB1_eq fnEnv) hk1) (by simpa using SymEvalContITree.consUnit he_last (.nil _))
  have he_0 := SymEvalStmtITree.seq (symEvalStmtITree_of_evalStmtWithPolicyITree? (mainShrB0_eq fnEnv) (mainShrB0_app fnEnv _)) (by simpa using SymEvalContITree.consUnit he_1 (.nil _))
  exact borrowChecksSafeNested_of_flat_compiled ⟨_, _, [], mainShrΩ₀, mainShrBLastRes.1, mainShrK, _,
    initSym_of_initStateAuto? hinit, he_0, hlen, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ => rfl), hbranches, rfl⟩

private theorem chooseSemDagFanout_indep (θ : TySubst) (rem : List (RegionVar × List Ty))
    (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    chooseSemDagFanout θ rem prog fnEnv = chooseSemDagFanout θ rem [] (fun _ => none) := rfl

noncomputable def f_sem_choose_mixed_same_reg : FnSem EmptyE :=
  chooseSemDagFanout θ_mixedSameReg (inferSubstRemSlotTys θ_mixedSameReg Decls.chooseGenDecl) []
    (fun _ => none)

private abbrev chooseMixedSameRegSpec [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS]
    (m₁ s₁ m₂ s₂ : Int) :
    LLBC.DataVal × List (LLBCSharp.BackClosure EmptyE) → IProp LLBC.Iris.LLBCS :=
  fun r => iprop(
    ⌜r.1 = .pair (.lit (.int m₁)) (.lit (.int s₁))⌝ ∗
    ∃ b₀ b_pipe₂ b_main₂, ⌜r.2 = [b₀, b_pipe₂, b_main₂]⌝ ∗
      (∀ (w₀ w₁ : Int), wpPure ⊤ (b₀ [.pair (.lit (.int w₀)) (.lit (.int w₁))])
        (fun outs => iprop(⌜outs = [.pair (.lit (.int w₀)) (.lit (.int w₁)),
          .pair (.lit (.int m₂)) (.lit (.int s₂)), .lit (.int w₀)]⌝))) ∗
      (∀ (p₀ p₁ c₀ : Int), wpPure ⊤
        (b_pipe₂ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀)])
        (fun outs => iprop(⌜outs = [.lit (.int p₀), .lit (.int p₁)]⌝))) ∗
      (∀ (wx wy : Int), wpPure ⊤ (b_main₂ [.lit (.int wx), .lit (.int wy)])
        (fun outs => iprop(⌜outs = [.lit (.int wx), .lit (.int wy)]⌝))))

theorem chooseMixedSameReg_wp_spec [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS]
    (m₁ s₁ m₂ s₂ : Int) :
    ⊢@{IProp LLBC.Iris.LLBCS}
      wpPure ⊤ (f_sem_choose_mixed_same_reg
        [.lit (.bool true), .pair (.lit (.int m₁)) (.lit (.int s₁)),
         .pair (.lit (.int m₂)) (.lit (.int s₂))]) (chooseMixedSameRegSpec m₁ s₁ m₂ s₂) := by
  istart
  unfold wpPure f_sem_choose_mixed_same_reg chooseSemDagFanout synthGenFnSemDagFanout
  conv => arg 2; arg 3; norm_itree_lhs
  try wp_val
  imodintro
  isplitl []
  · ipureintro; trivial
  · iexists _, _, _
    isplitl []
    · ipureintro; rfl
    · isplitl []
      · iintro %w₀ %w₁
        unfold wpPure
        simp only [pickFinalRet, pickFinal, Decls.chooseFinalHint_exit]
        conv => arg 2; arg 3; norm_itree_lhs
        try wp_val
      · isplitl []
        · iintro %p₀ %p₁ %c₀
          unfold wpPure
          conv => arg 2; arg 3; norm_itree_lhs
          try wp_val
        · iintro %wx %wy
          unfold wpPure
          simp only [pickFinalRet, pickFinal, Decls.chooseFinalHint_exit]
          conv => arg 2; arg 3; norm_itree_lhs
          try wp_val

private def chooseMixedBody (f_sem_choose : FnSem EmptyE) :
    ITree (BaseE ⊕ₑ EmptyE) (LLBC.DataVal × List (LLBCSharp.BackClosure EmptyE)) := by
  cbv_norm_val (initSymWrapITree
    (SafeFunDecl.ofDecl mainChooseMixedSameRegDecl).toSymbolicFunDecl [0, 2] [] mainMixedΩ₀.abs
    (((mainMixedB0Res (fun nm => if nm == "choose" then some f_sem_choose else none)).2
      [mainMixedK1 (mainMixedK2 mainMixedKLast)]).getD
      (fun _ => ITree.panic)) [])

private theorem chooseMixedBody_eq (f_sem_choose : FnSem EmptyE) :
    mainChooseMixedSameRegSem (fun nm => if nm == "choose" then some f_sem_choose else none) [] =
      chooseMixedBody f_sem_choose := rfl

private theorem mainChooseMixedSameReg_wp [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS]
    (f_sem_choose : FnSem EmptyE)
    (hwp_choose : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (m₁ s₁ m₂ s₂ : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_choose [.lit (.bool true),
            .pair (.lit (.int m₁)) (.lit (.int s₁)),
            .pair (.lit (.int m₂)) (.lit (.int s₂))]) (chooseMixedSameRegSpec m₁ s₁ m₂ s₂)) :
    ⊢@{IProp LLBC.Iris.LLBCS}
      ITree.Iris.wp MagicSpecs.empty ⊤
        (mainChooseMixedSameRegSem (fun nm => if nm == "choose" then some f_sem_choose else none) [])
        (fun r => iprop(⌜r.1 = .lit (.int 142)⌝)) := by
  istart
  rw [chooseMixedBody_eq f_sem_choose]
  dsimp only [chooseMixedBody]
  step_wp_itree_dag
  wp_step_later
  wp_bind
  gen_wp_cont
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := chooseMixedSameRegSpec 10 42 20 99))
  · iintro %res ⟨%hres, %b₀, %b_pipe₂, %b_main₂, %hbacks, Hb₀, Hb_pipe₂, Hb_main₂⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres hbacks; subst hres hbacks hk_wp; dsimp only
    step_wp_itree_dag; wp_bind; gen_wp_cont
    ispecialize Hb₀ $$ %(100 : Int) %(42 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun (outs : List LLBC.DataVal) => iprop(⌜outs = [
        .pair (.lit (.int 100)) (.lit (.int 42)),
        .pair (.lit (.int 20)) (.lit (.int 99)),
        .lit (.int 100)]⌝))) $$ [Hb_pipe₂ Hb_main₂] Hb₀
    iintro %outs₀ %houts₀; subst houts₀ hk_wp; dsimp only
    step_wp_itree_dag; wp_bind; gen_wp_cont
    ispecialize Hb_pipe₂ $$ %(100 : Int) %(20 : Int) %(100 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun (outs : List LLBC.DataVal) => iprop(⌜outs = [.lit (.int 100), .lit (.int 20)]⌝))) $$ [Hb_main₂] Hb_pipe₂
    iintro %outs_p2 %houts_p2; subst houts_p2 hk_wp; dsimp only
    step_wp_itree_dag; wp_bind; gen_wp_cont
    ispecialize Hb_main₂ $$ %(100 : Int) %(20 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun (outs : List LLBC.DataVal) => iprop(⌜outs = [.lit (.int 100), .lit (.int 20)]⌝))) $$ [] Hb_main₂
    iintro %outs_m2 %houts_m2; subst houts_m2 hk_wp; dsimp only
    step_wp_itree_dag
  · iapply (hwp_choose 10 42 20 99)

theorem choose_mixed_same_reg_adequate :
    let lp := multiCallerLinkedProg chooseMixedSameRegSafeDecl mainChooseMixedSameRegDecl
      f_sem_choose_mixed_same_reg
      (mainChooseMixedSameRegSem (fun nm => if nm == "choose" then some f_sem_choose_mixed_same_reg else none))
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_mixed_same_reg" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 142)]) :=
  multiCallerDag_adequate_of_wp chooseMixedSameRegSafeDecl mainChooseMixedSameRegDecl
    f_sem_choose_mixed_same_reg mainChooseMixedSameRegSem 142
    (by decide) (by decide) (by decide) (by decide)
    (by
      let lp := multiCallerLinkedProg chooseMixedSameRegSafeDecl mainChooseMixedSameRegDecl
        f_sem_choose_mixed_same_reg
        (mainChooseMixedSameRegSem fun nm =>
          if nm == chooseMixedSameRegSafeDecl.decl.name then some f_sem_choose_mixed_same_reg else none)
      have h := chooseMixedSameReg_borrowChecksSafeNested lp.toSymbolicProg lp.fnEnv
      rw [chooseSemDagFanout_indep] at h; exact h)
    (mainChooseMixedSameReg_borrowChecksSafeNested _)
    (hwp := fun [_] => mainChooseMixedSameReg_wp f_sem_choose_mixed_same_reg
      (fun [_] m₁ s₁ m₂ s₂ => chooseMixedSameReg_wp_spec m₁ s₁ m₂ s₂))

/-! ## Section 3: `choose_same_shr_pair_adequate` (`choose<'0, (&'2 Int, &'2 Int)>`, `99`) -/

noncomputable def f_sem_choose_same_shr_pair : FnSem EmptyE :=
  chooseSemDagFanout θ_sameShrPair (inferSubstRemSlotTys θ_sameShrPair Decls.chooseGenDecl) []
    (fun _ => none)

private abbrev chooseSameShrPairSpec [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS]
    (a b c d : Int) :
    LLBC.DataVal × List (LLBCSharp.BackClosure EmptyE) → IProp LLBC.Iris.LLBCS :=
  fun r => iprop(
    ⌜r.1 = .pair (.lit (.int a)) (.lit (.int b))⌝ ∗
    ∃ b₀ b_pipe₂ b_main₂, ⌜r.2 = [b₀, b_pipe₂, b_main₂]⌝ ∗
      (∀ (w₀ w₁ : Int), wpPure ⊤ (b₀ [.pair (.lit (.int w₀)) (.lit (.int w₁))])
        (fun outs => iprop(⌜outs = [.pair (.lit (.int w₀)) (.lit (.int w₁)),
          .pair (.lit (.int c)) (.lit (.int d))]⌝))) ∗
      wpPure ⊤ (b_pipe₂ []) (fun outs => iprop(⌜outs = []⌝)) ∗
      wpPure ⊤ (b_main₂ []) (fun outs => iprop(⌜outs = []⌝)))

theorem chooseSameShrPair_wp_spec [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS]
    (a b c d : Int) :
    ⊢@{IProp LLBC.Iris.LLBCS}
      wpPure ⊤ (f_sem_choose_same_shr_pair
        [.lit (.bool true), .pair (.lit (.int a)) (.lit (.int b)),
         .pair (.lit (.int c)) (.lit (.int d))]) (chooseSameShrPairSpec a b c d) := by
  istart
  unfold wpPure f_sem_choose_same_shr_pair chooseSemDagFanout synthGenFnSemDagFanout
  conv => arg 2; arg 3; norm_itree_lhs
  try wp_val
  imodintro
  isplitl []
  · ipureintro; trivial
  · iexists _, _, _
    isplitl []
    · ipureintro; rfl
    · isplitl []
      · iintro %w₀ %w₁
        unfold wpPure
        simp only [pickFinalRet, pickFinal, Decls.chooseFinalHint_exit]
        conv => arg 2; arg 3; norm_itree_lhs
        try wp_val
      · isplitl []
        · unfold wpPure
          conv => arg 2; arg 3; norm_itree_lhs
          try wp_val
        · unfold wpPure
          simp only [pickFinalRet, pickFinal, Decls.chooseFinalHint_exit]
          conv => arg 2; arg 3; norm_itree_lhs
          try wp_val

private def chooseShrBody (f_sem_choose : FnSem EmptyE) :
    ITree (BaseE ⊕ₑ EmptyE) (LLBC.DataVal × List (LLBCSharp.BackClosure EmptyE)) := by
  cbv_norm_val (initSymWrapITree
    (SafeFunDecl.ofDecl mainChooseSameShrPairDecl).toSymbolicFunDecl [0, 2] [] mainShrΩ₀.abs
    (((mainShrB0Res (fun nm => if nm == "choose" then some f_sem_choose else none)).2
      [mainShrK1 mainShrKLast]).getD (fun _ => ITree.panic)) [])

private theorem chooseShrBody_eq (f_sem_choose : FnSem EmptyE) :
    mainChooseSameShrPairSem (fun nm => if nm == "choose" then some f_sem_choose else none) [] =
      chooseShrBody f_sem_choose := rfl

private theorem mainChooseSameShrPair_wp [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS]
    (f_sem_choose : FnSem EmptyE)
    (hwp_choose : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (a b c d : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_choose [.lit (.bool true),
            .pair (.lit (.int a)) (.lit (.int b)),
            .pair (.lit (.int c)) (.lit (.int d))]) (chooseSameShrPairSpec a b c d)) :
    ⊢@{IProp LLBC.Iris.LLBCS}
      ITree.Iris.wp MagicSpecs.empty ⊤
        (mainChooseSameShrPairSem (fun nm => if nm == "choose" then some f_sem_choose else none) [])
        (fun r => iprop(⌜r.1 = .lit (.int 99)⌝)) := by
  istart
  rw [chooseShrBody_eq f_sem_choose]
  dsimp only [chooseShrBody]
  step_wp_itree_dag
  wp_step_later
  wp_bind
  gen_wp_cont
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := chooseSameShrPairSpec 40 59 1 2))
  · iintro %res ⟨%hres, %b₀, %b_pipe₂, %b_main₂, %hbacks, Hb₀, Hb_pipe₂, Hb_main₂⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres hbacks; subst hres hbacks hk_wp; dsimp only
    step_wp_itree_dag; wp_bind; gen_wp_cont
    ispecialize Hb₀ $$ %(40 : Int) %(59 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun (outs : List LLBC.DataVal) => iprop(⌜outs = [
        .pair (.lit (.int 40)) (.lit (.int 59)),
        .pair (.lit (.int 1)) (.lit (.int 2))]⌝))) $$ [Hb_pipe₂ Hb_main₂] Hb₀
    iintro %outs₀ %houts₀; subst houts₀ hk_wp; dsimp only
    step_wp_itree_dag; wp_bind; gen_wp_cont
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun (outs : List LLBC.DataVal) => iprop(⌜outs = []⌝))) $$ [Hb_main₂] Hb_pipe₂
    iintro %outs_p2 %houts_p2; subst houts_p2 hk_wp; dsimp only
    step_wp_itree_dag; wp_bind; gen_wp_cont
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun (outs : List LLBC.DataVal) => iprop(⌜outs = []⌝))) $$ [] Hb_main₂
    iintro %outs_m2 %houts_m2; subst houts_m2 hk_wp; dsimp only
    step_wp_itree_dag
  · iapply (hwp_choose 40 59 1 2)

theorem choose_same_shr_pair_adequate :
    let lp := multiCallerLinkedProg chooseSameShrPairSafeDecl mainChooseSameShrPairDecl
      f_sem_choose_same_shr_pair
      (mainChooseSameShrPairSem (fun nm => if nm == "choose" then some f_sem_choose_same_shr_pair else none))
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_same_shr_pair" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) :=
  multiCallerDag_adequate_of_wp chooseSameShrPairSafeDecl mainChooseSameShrPairDecl
    f_sem_choose_same_shr_pair mainChooseSameShrPairSem 99
    (by decide) (by decide) (by decide) (by decide)
    (by
      let lp := multiCallerLinkedProg chooseSameShrPairSafeDecl mainChooseSameShrPairDecl
        f_sem_choose_same_shr_pair
        (mainChooseSameShrPairSem fun nm =>
          if nm == chooseSameShrPairSafeDecl.decl.name then some f_sem_choose_same_shr_pair else none)
      have h := chooseSameShrPair_borrowChecksSafeNested lp.toSymbolicProg lp.fnEnv
      rw [chooseSemDagFanout_indep] at h; exact h)
    (mainChooseSameShrPair_borrowChecksSafeNested _)
    (hwp := fun [_] => mainChooseSameShrPair_wp f_sem_choose_same_shr_pair
      (fun [_] a b c d => chooseSameShrPair_wp_spec a b c d))

end LeanDev.LLBC.GenericSafeRepeatedMixedShr
