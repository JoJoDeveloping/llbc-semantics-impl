import LeanDev.LLBCSharp.Generic.SubstTopExpandFanoutDeriv
import LeanDev.LLBCSharp.Generic.PolyShowcaseGenDerivs
import LeanDev.Elab.TranslateITree
import LeanDev.Examples.NormITreeLhs
import LeanDev.Examples.NormITreeMulti
import LeanDev.Examples.Utils.BorrowCheckDag
import LeanDev.Examples.Utils.Ergonomics
import LeanDev.LinkedProgNestedAdequacy

/-!
# Closed Multi-Parameter Mutable `pair_swap` Adequacy (`Examples/GenericSafeMutPairSwap.lean`)

Sub-Wave B1 deliverable proving two closed, unconditional
`_root_.Iris.ProgramLogic.adequate .NotStuck` theorems by instantiating the single-pass
generic `pairSwapGenDeriv` (`pair_swap<T, U>`) via `borrowChecksSafeNested_of_genDeriv_flat_expand_fanout_with`
(**with zero monomorphic `#compile_llbc_prog` re-borrow-checking on `pair_swap`**):
1. `pair_swap_mut_pair_adequate` (`pair_swap<&'2 mut Int, &'3 mut Int>`, returns `142`)
2. `pair_swap_same_mut_pair_adequate` (`pair_swap<(&'2 mut Int, &'2 mut Int), &'3 mut Int>`, returns `342`)
-/

namespace LeanDev.LLBC.GenericSafeMutPairSwap

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.Generic
open LeanDev.LLBCSharp.Generic.PolyShowcase
open LeanDev.LLBC.NormITreeMulti
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 0: Substitutions, Path/Loan/Sym Maps, & Shared Helpers -/

def θ_mutPair_pairSwap : TySubst :=
  fun id => if id == 0 then .refMut 2 .int else .refMut 3 .int

def θ_sameMutPair_pairSwap : TySubst :=
  fun id => if id == 0 then .pair (.refMut 2 .int) (.refMut 2 .int) else .refMut 3 .int

private abbrev noReorgHintEF (tps : List TyParamDecl) : ReorgHintEF tps := fun _ _ => none
private abbrev noRelHintEF (tps : List TyParamDecl) : RelHintEF tps := fun _ _ => none

private def encodePath : List Bool → Nat
  | [] => 1
  | b :: bs => 2 * encodePath bs + if b then 1 else 0

private theorem encodePath_pos : ∀ p : List Bool, 1 ≤ encodePath p
  | [] => Nat.le_refl 1
  | b :: bs => by
    have h := encodePath_pos bs
    cases b <;> simp only [encodePath, ↓reduceIte, Bool.false_eq_true] <;> omega

private theorem encodePath_inj : ∀ {p₁ p₂ : List Bool}, encodePath p₁ = encodePath p₂ → p₁ = p₂
  | [], [], _ => rfl
  | [], b :: bs, h => by
    have hp := encodePath_pos bs
    cases b <;> simp only [encodePath, ↓reduceIte, Bool.false_eq_true] at h <;> omega
  | b :: bs, [], h => by
    have hp := encodePath_pos bs
    cases b <;> simp only [encodePath, ↓reduceIte, Bool.false_eq_true] at h <;> omega
  | b₁ :: bs₁, b₂ :: bs₂, h => by
    cases b₁ <;> cases b₂ <;> simp only [encodePath, ↓reduceIte, Bool.false_eq_true] at h
    · exact congrArg (false :: ·) (encodePath_inj (by omega))
    · omega
    · omega
    · exact congrArg (true :: ·) (encodePath_inj (by omega))

private def pairNat (a b : Nat) : Nat := (a + b) * (a + b + 1) / 2 + b

private theorem mul_succ_even (n : Nat) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hexp : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
      simp [Nat.mul_add, Nat.add_mul]; omega
    rw [hexp, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    omega

private theorem pairNat_inj {a₁ b₁ a₂ b₂ : Nat}
    (h : pairNat a₁ b₁ = pairNat a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  unfold pairNat at h
  have he₁ := mul_succ_even (a₁ + b₁)
  have he₂ := mul_succ_even (a₂ + b₂)
  have hs : a₁ + b₁ = a₂ + b₂ :=
    match Nat.lt_trichotomy (a₁ + b₁) (a₂ + b₂) with
    | .inl hlt => by
      have hle : (a₁ + b₁ + 1) * (a₁ + b₁ + 2) ≤ (a₂ + b₂) * (a₂ + b₂ + 1) :=
        Nat.mul_le_mul hlt (by omega)
      have hexp : (a₁ + b₁ + 1) * (a₁ + b₁ + 2) =
          (a₁ + b₁) * (a₁ + b₁ + 1) + 2 * (a₁ + b₁ + 1) := by
        simp [Nat.mul_add, Nat.add_mul]; omega
      omega
    | .inr (.inl heq) => heq
    | .inr (.inr hgt) => by
      have hle : (a₂ + b₂ + 1) * (a₂ + b₂ + 2) ≤ (a₁ + b₁) * (a₁ + b₁ + 1) :=
        Nat.mul_le_mul hgt (by omega)
      have hexp : (a₂ + b₂ + 1) * (a₂ + b₂ + 2) =
          (a₂ + b₂) * (a₂ + b₂ + 1) + 2 * (a₂ + b₂ + 1) := by
        simp [Nat.mul_add, Nat.add_mul]; omega
      omega
  rw [hs] at h
  omega

private def efLoanOf : PathLoanFn :=
  fun σ p => 100 + pairNat σ (encodePath p)

private def efSymOf : PathSymFn :=
  fun σ p => 100 + pairNat σ (encodePath p)

private theorem efSymOf_ge (σ : LLBCSharp.SymId) (p : List Bool) :
    100 ≤ (efSymOf σ p : Nat) :=
  Nat.le_add_right 100 _

private theorem efLoanOf_inj : PathFnInjective efLoanOf := by
  intro σ₁ p₁ σ₂ p₂ h
  unfold efLoanOf at h
  have hp := pairNat_inj (Nat.add_left_cancel h)
  exact ⟨hp.1, encodePath_inj hp.2⟩

private theorem efSymOf_inj : PathFnInjective efSymOf := by
  intro σ₁ p₁ σ₂ p₂ h
  unfold efSymOf at h
  have hp := pairNat_inj (Nat.add_left_cancel h)
  exact ⟨hp.1, encodePath_inj hp.2⟩

private theorem freshLoan_of_2vars {Ω : LLBCSharp.State} {v_ret v_p : LLBCSharp.Val}
    {absL : List LLBCSharp.RegionAbs} {ℓ : LLBC.Loan}
    (hget : ∀ id v, Ω.get? id = some v → (id = .var "ret" ∧ v = v_ret) ∨ (id = .var "p" ∧ v = v_p))
    (habs : Ω.abs = absL)
    (hret : v_ret.containsLoan ℓ = false := by decide)
    (hp : v_p.containsLoan ℓ = false := by decide)
    (ha : absL.all (fun A => !A.containsLoan ℓ) = true := by decide) :
    Ω.FreshLoan ℓ := by
  rintro (⟨id, v, hv, hcl⟩ | ⟨A, hA, hcl⟩)
  · rcases hget id v hv with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp [hret] at hcl
    · simp [hp] at hcl
  · rw [habs] at hA
    rw [List.all_eq_true] at ha
    have := ha A hA
    simp [hcl] at this

private theorem validSubstLoan_mut_of_2vars {Ω : LLBCSharp.State} {v_ret v_p : LLBCSharp.Val}
    {absL : List LLBCSharp.RegionAbs} {ℓ : LLBC.Loan}
    (hget : ∀ id v, Ω.get? id = some v → (id = .var "ret" ∧ v = v_ret) ∨ (id = .var "p" ∧ v = v_p))
    (habs : Ω.abs = absL)
    (hloanA : absL.any (fun A => A.containsLoanMut ℓ) = true := by decide)
    (hret_cnt : v_ret.countBorrowMut ℓ ≤ 1 := by decide)
    (hp_bm : v_p.containsBorrowMut ℓ = false := by decide)
    (hp_cnt : v_p.countBorrowMut ℓ ≤ 1 := by decide)
    (habs_bm : (absL.map (fun A => A.countBorrowMut ℓ)).sum = 0 := by decide)
    (hret_ls : v_ret.containsLoanShr ℓ = false := by decide)
    (hp_ls : v_p.containsLoanShr ℓ = false := by decide)
    (habs_ls : absL.all (fun A => !A.containsLoanShr ℓ) = true := by decide)
    (hret_bs : v_ret.containsBorrowShrRes ℓ = false := by decide)
    (hp_bs : v_p.containsBorrowShrRes ℓ = false := by decide)
    (habs_bs : absL.all (fun A => !A.containsBorrowShrRes ℓ) = true := by decide) :
    Ω.ValidSubstLoan ℓ := by
  left
  have hclm : Ω.containsLoanMut ℓ := by
    rw [List.any_eq_true] at hloanA
    obtain ⟨A, hA, hlm⟩ := hloanA
    exact Or.inr ⟨A, habs ▸ hA, hlm⟩
  have habs0 : Ω.absCountBorrowMut ℓ = 0 := by
    dsimp only [LLBCSharp.State.absCountBorrowMut]
    rw [habs]; exact habs_bm
  refine ⟨hclm, ⟨?_, ?_, by omega, by rintro ⟨_, hlt⟩; omega⟩, ?_, ?_⟩
  · intro id v hv
    rcases hget id v hv with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hret_cnt
    · exact hp_cnt
  · intro id₁ id₂ v₁ v₂ hne hv₁ hv₂ hb₁
    rcases hget id₁ v₁ hv₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hget id₂ v₂ hv₂ with ⟨h2, _⟩ | ⟨_, rfl⟩
      · exact absurd h2.symm hne
      · exact hp_bm
    · simp [hp_bm] at hb₁
  · rintro (⟨id, v, hv, hls⟩ | ⟨A, hA, hls⟩)
    · rcases hget id v hv with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · simp [hret_ls] at hls
      · simp [hp_ls] at hls
    · rw [habs] at hA; rw [List.all_eq_true] at habs_ls
      have := habs_ls A hA; simp [hls] at this
  · rintro (⟨id, v, hv, hbs⟩ | ⟨A, hA, hbs⟩)
    · rcases hget id v hv with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · simp [hret_bs] at hbs
      · simp [hp_bs] at hbs
    · rw [habs] at hA; rw [List.all_eq_true] at habs_bs
      have := habs_bs A hA; simp [hbs] at this

private theorem pairSwapWF_of_bool (θ : TySubst)
    (hval : validTySubstMultiBool pairSwapGenDecl.tyParams pairSwapGenDecl.regions θ = true)
    (hflat0 : flatTvarShapeOkExpandFanout (LLBCSharp.toSymbolicTy (θ 0)) = true)
    (hflat1 : flatTvarShapeOkExpandFanout (LLBCSharp.toSymbolicTy (θ 1)) = true)
    (hnoMutIn : noMutAroundBorrowsEF pairSwapGenDecl.tyParams θ pairSwap_inTy = true)
    (hnoMutOut : noMutAroundBorrowsEF pairSwapGenDecl.tyParams θ pairSwap_outTy = true) :
    FunDeclFlatSubstWFExpandFanout pairSwapGenDecl θ := by
  refine ⟨validTySubstMultiBool_sound hval, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro tp htp _; simp only [pairSwapGenDecl, List.mem_cons, List.not_mem_nil, or_false] at htp
    rcases htp with rfl | rfl <;> rfl
  · intro tp htp hnb; simp only [pairSwapGenDecl, List.mem_cons, List.not_mem_nil, or_false] at htp
    rcases htp with rfl | rfl <;> cases hnb
  · intro tp htp r_tp hr; simp only [pairSwapGenDecl, List.mem_cons, List.not_mem_nil, or_false] at htp
    rcases htp with rfl | rfl <;> cases hr <;> decide
  · intro tp htp tp' htp' hne _
    simp only [pairSwapGenDecl, List.mem_cons, List.not_mem_nil, or_false] at htp htp'
    rcases htp with rfl | rfl <;> rcases htp' with rfl | rfl <;>
      first | exact absurd rfl hne | decide
  · intro tp htp _; simp only [pairSwapGenDecl, List.mem_cons, List.not_mem_nil, or_false] at htp
    rcases htp with rfl | rfl <;> assumption
  · intro p hp; simp only [pairSwapGenDecl, List.mem_singleton] at hp; subst hp
    simp [pairSwapGenDecl, tvarInEF]
  · simp [pairSwapGenDecl, tvarInEF]
  · intro p hp; simp only [pairSwapGenDecl, List.mem_singleton] at hp; subst hp
    simp [pairSwapGenDecl, explicitRegsInEF]
  · simp [pairSwapGenDecl, explicitRegsInEF]
  · intro p hp; simp only [pairSwapGenDecl, List.mem_singleton] at hp; subst hp; exact hnoMutIn
  · exact hnoMutOut
  · intro p hp; simp only [pairSwapGenDecl, List.mem_singleton] at hp; subst hp
    simp [pairSwapGenDecl, adtTyArgsNoBorrowsEF]
  · simp [pairSwapGenDecl, adtTyArgsNoBorrowsEF]
  · intro tp htp _ _
    simp only [pairSwapGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at htp
    rcases htp with rfl | rfl <;> rfl

private theorem pairSwap_eval_valid_ef (θ : TySubst) :
    symEvalStmtGen_validExpandFanout efLoanOf efSymOf
      (noReorgHintEF pairSwapGenDecl.tyParams) (noRelHintEF pairSwapGenDecl.tyParams)
      pairSwapGenDecl.regions θ pairSwapGenDeriv.hevalOfEF := by
  dsimp only [GenDeriv.hevalOfEF, pairSwapGenDeriv]
  repeat' constructor
  all_goals first | rfl | trivial

private theorem pairSwap_Ω₀_freshLoan (ℓ : LLBC.Loan) : pairSwap_Ω₀.FreshLoan ℓ := by
  dsimp only [GState.FreshLoan, GState.containsLoan, pairSwap_Ω₀]
  conv => lhs; whnf

private theorem symId_bne {σ : LLBCSharp.SymId} (k : Nat) (hk : k < 100) (hge : 100 ≤ (σ : Nat)) :
    (σ == k) = false :=
  _root_.beq_false_of_ne (by dsimp only [LLBCSharp.SymId] at hge ⊢; omega)

private theorem pairSwap_Ω₀_freshSym {σ : LLBCSharp.SymId} (hge : 100 ≤ (σ : Nat)) :
    pairSwap_Ω₀.FreshSym σ := by
  have henv : pairSwap_Ω₀.env = [(.var "p", pairSwap_paramVal), (.var "ret", .bot pairSwap_outTy)] := by
    decide
  have habs : pairSwap_Ω₀.abs = pairSwap_abs_in := by decide
  simp [GState.FreshSym, GState.containsSym, henv, habs, pairSwap_paramVal, pairSwap_abs_in,
    buildGenAbsList, pairSwapGenDecl, pairSwap_A_ext, pairSwap_M_ext,
    pairSwap_A_out0, pairSwap_M_out0,
    GVal.containsSym, GRegionAbs.containsSym, GAbsProj.containsSym,
    symId_bne 0 (by decide) hge, symId_bne 1 (by decide) hge,
    symId_bne 2 (by decide) hge, symId_bne 3 (by decide) hge]

private theorem pairSwap_Ω_exit_freshLoan (ℓ : LLBC.Loan) : pairSwap_Ω_exit.FreshLoan ℓ := by
  dsimp only [GState.FreshLoan, GState.containsLoan, pairSwap_Ω_exit]
  conv => lhs; whnf

private theorem pairSwap_Ω_exit_freshSym {σ : LLBCSharp.SymId} (hge : 100 ≤ (σ : Nat)) :
    pairSwap_Ω_exit.FreshSym σ := by
  have henv : pairSwap_Ω_exit.env =
      [(.var "p", .pair (.bot (.tvar 0)) (.bot (.tvar 1))),
       (.var "ret", pairSwap_vret),
       (.unnamed 0, .bot pairSwap_outTy)] := by
    decide
  have habs : pairSwap_Ω_exit.abs = pairSwap_abs_in := by decide
  simp [GState.FreshSym, GState.containsSym, henv, habs, pairSwap_vret, pairSwap_abs_in,
    buildGenAbsList, pairSwapGenDecl, pairSwap_A_ext, pairSwap_M_ext,
    pairSwap_A_out0, pairSwap_M_out0,
    GVal.containsSym, GRegionAbs.containsSym, GAbsProj.containsSym,
    symId_bne 0 (by decide) hge, symId_bne 1 (by decide) hge,
    symId_bne 2 (by decide) hge, symId_bne 3 (by decide) hge]

private theorem pairSwapFinalState_freshLoan (ℓ : LLBC.Loan) : pairSwapFinalState.FreshLoan ℓ := by
  dsimp only [GState.FreshLoan, GState.containsLoan, pairSwapFinalState]
  conv => lhs; whnf

private theorem pairSwapFinalState_freshSym {σ : LLBCSharp.SymId} (hge : 100 ≤ (σ : Nat)) :
    pairSwapFinalState.FreshSym σ := by
  have henv : pairSwapFinalState.env =
      [(.var "p", .bot pairSwap_inTy),
       (.var "ret", .pair (.symB 4 (.tvar 1)) (.symB 5 (.tvar 0)))] := by
    decide
  have habs : pairSwapFinalState.abs = pairSwap_A_sig := by decide
  simp [GState.FreshSym, GState.containsSym, henv, habs, pairSwap_A_sig,
    buildGenAbsList, pairSwapGenDecl, pairSwap_A_ext, pairSwap_M_ext,
    pairSwap_M_out_f,
    GVal.containsSym, GRegionAbs.containsSym, GAbsProj.containsSym,
    symId_bne 0 (by decide) hge, symId_bne 1 (by decide) hge,
    symId_bne 4 (by decide) hge, symId_bne 5 (by decide) hge]

private abbrev pairSwap_Ω_cp : GState :=
  let Ω_er := pairSwap_Ω_exit.eraseIdent (.unnamed 0)
  let Ω_mp := (Ω_er.updateHole? (.inVar (.var "p") .hole) (.bot pairSwap_inTy)).getD Ω_er
  (Ω_mp.setIdent (.unnamed 0) (.pair (.bot (.tvar 0)) (.bot (.tvar 1)))).eraseIdent (.unnamed 0)

private abbrev pairSwap_Ω_s1 : GState :=
  pairSwap_Ω_cp.substSymB 4 3

private theorem pairSwap_Ω_cp_env_eq :
    pairSwap_Ω_cp.env =
      [(.var "p", .bot pairSwap_inTy),
       (.var "ret", .pair (.symB 3 (.tvar 1)) (.symB 2 (.tvar 0)))] := by
  decide

private theorem pairSwap_Ω_cp_abs_eq :
    pairSwap_Ω_cp.abs = pairSwap_abs_in := by
  decide

private theorem pairSwap_Ω_s1_env_eq :
    pairSwap_Ω_s1.env =
      [(.var "p", .bot pairSwap_inTy),
       (.var "ret", .pair (.symB 4 (.tvar 1)) (.symB 2 (.tvar 0)))] := by
  decide

private theorem pairSwap_Ω_s1_abs_eq :
    pairSwap_Ω_s1.abs =
      [{ absId := 2, regions := [10], vals := [],
         projs := [.projBorrows 0 (.tvar 0) [10], .projLoans 2 (.tvar 0) [10]],
         waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false, noPureShr := false },
       { absId := 3, regions := [11], vals := [],
         projs := [.projBorrows 1 (.tvar 1) [11], .projLoans 4 (.tvar 1) [11]],
         waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false, noPureShr := false }] := by
  decide

private theorem pairSwap_Ω_cp_freshLoan (ℓ : LLBC.Loan) : pairSwap_Ω_cp.FreshLoan ℓ := by
  dsimp only [GState.FreshLoan, GState.containsLoan, pairSwap_Ω_cp, GState.eraseIdent,
    pairSwap_Ω_exit, pairSwap_Ω₃, pairSwap_Ω₂, pairSwap_Ω₁, pairSwap_Ω₀]
  conv => lhs; whnf

private theorem pairSwap_Ω_cp_freshSym {σ : LLBCSharp.SymId} (hge : 100 ≤ (σ : Nat)) :
    pairSwap_Ω_cp.FreshSym σ := by
  simp [GState.FreshSym, GState.containsSym, pairSwap_Ω_cp_env_eq, pairSwap_Ω_cp_abs_eq,
    pairSwap_abs_in, buildGenAbsList, pairSwapGenDecl, pairSwap_A_ext,
    pairSwap_M_ext, pairSwap_A_out0, pairSwap_M_out0,
    GVal.containsSym, GRegionAbs.containsSym, GAbsProj.containsSym,
    symId_bne 0 (by decide) hge, symId_bne 1 (by decide) hge,
    symId_bne 2 (by decide) hge, symId_bne 3 (by decide) hge]

private theorem pairSwap_Ω_s1_freshLoan (ℓ : LLBC.Loan) : pairSwap_Ω_s1.FreshLoan ℓ := by
  dsimp only [GState.FreshLoan, GState.containsLoan, pairSwap_Ω_s1, GState.substSymB,
    pairSwap_Ω_cp, GState.eraseIdent, pairSwap_Ω_exit, pairSwap_Ω₃, pairSwap_Ω₂,
    pairSwap_Ω₁, pairSwap_Ω₀]
  conv => lhs; whnf

private theorem pairSwap_Ω_s1_freshSym {σ : LLBCSharp.SymId} (hge : 100 ≤ (σ : Nat)) :
    pairSwap_Ω_s1.FreshSym σ := by
  simp [GState.FreshSym, GState.containsSym, pairSwap_Ω_s1_env_eq, pairSwap_Ω_s1_abs_eq,
    GVal.containsSym, GRegionAbs.containsSym, GAbsProj.containsSym,
    symId_bne 0 (by decide) hge, symId_bne 1 (by decide) hge,
    symId_bne 2 (by decide) hge, symId_bne 4 (by decide) hge]

private theorem pairSwap_2vars_lookup?_cases {Ω : GState} {v_p v_ret : GVal}
    (henv : Ω.env = [(.var "p", v_p), (.var "ret", v_ret)])
    {id : LLBCSharp.Ident} {v : GVal} (h : Ω.lookupIdent? id = some v) :
    (id = .var "ret" ∧ v = v_ret) ∨ (id = .var "p" ∧ v = v_p) := by
  rw [GState.lookupIdent?, henv] at h
  cases id with
  | var x =>
    dsimp only [List.lookup] at h
    split at h
    · rename_i hp; simp only [Option.some.injEq] at h
      rw [beq_iff_eq.mp hp, ← h]; exact Or.inr ⟨rfl, rfl⟩
    · split at h
      · rename_i hr; simp only [Option.some.injEq] at h
        rw [beq_iff_eq.mp hr, ← h]; exact Or.inl ⟨rfl, rfl⟩
      · cases h
  | unnamed _ => cases h

private theorem pairSwap_2vars_c_get?_cases (θ : TySubst) {Ω : GState} {v_p v_ret : GVal}
    (henv : Ω.env = [(.var "p", v_p), (.var "ret", v_ret)])
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (h : (substGStateExpandFanout efLoanOf efSymOf pairSwapGenDecl.tyParams θ Ω).get? id = some v) :
    (id = .var "ret" ∧ v = substGValExpandPath efLoanOf efSymOf θ v_ret) ∨
    (id = .var "p" ∧ v = substGValExpandPath efLoanOf efSymOf θ v_p) := by
  rw [substGStateExpandFanout_lookupIdent?] at h
  cases hlk : Ω.lookupIdent? id with
  | none => rw [hlk] at h; cases h
  | some gv =>
    rw [hlk] at h; cases h
    rcases pairSwap_2vars_lookup?_cases henv hlk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

private theorem pairSwap_c_substLoan_get?_cases (Ω_base : LLBCSharp.State)
    {v_ret v_p : LLBCSharp.Val} (ℓ_new ℓ_old : LLBC.Loan)
    (hbase : ∀ id v, Ω_base.get? id = some v → (id = .var "ret" ∧ v = v_ret) ∨ (id = .var "p" ∧ v = v_p))
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (h : (Ω_base.substLoan ℓ_new ℓ_old).get? id = some v) :
    (id = .var "ret" ∧ v = v_ret.substLoan ℓ_new ℓ_old) ∨
    (id = .var "p" ∧ v = v_p.substLoan ℓ_new ℓ_old) := by
  change (Ω_base.substLoan ℓ_new ℓ_old) id = some v at h
  rw [LLBCSharp.State.substLoan_apply] at h
  cases hlk : Ω_base.get? id with
  | none => change _ = none at hlk; rw [hlk] at h; cases h
  | some cv =>
    change _ = some cv at hlk; rw [hlk] at h; cases h
    rcases hbase id cv hlk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

private theorem pairSwap_exit_valid_gen (θ : TySubst)
    (hflat1 : flatTvarShapeOkExpandFanout (substGTySym θ (.tvar 1)) = true)
    (hflat0 : flatTvarShapeOkExpandFanout (substGTySym θ (.tvar 0)) = true)
    (hfold1 : validSubstSymBLoanFoldEF efLoanOf 4 3
      (substGStateExpandFanout efLoanOf efSymOf pairSwapGenDecl.tyParams θ pairSwap_Ω_cp)
      (refMutPathsEF [] (substGTySym θ (.tvar 1))))
    (hfold2 : validSubstSymBLoanFoldEF efLoanOf 5 2
      (substGStateExpandFanout efLoanOf efSymOf pairSwapGenDecl.tyParams θ pairSwap_Ω_s1)
      (refMutPathsEF [] (substGTySym θ (.tvar 0))))
    (hnodup_abs2 : ∀ (B : LLBCSharp.RegionAbs),
      B ∈ (substGStateExpandFanout efLoanOf efSymOf pairSwapGenDecl.tyParams θ
        (pairSwap_Ω_s1.substSymB 5 2)).abs →
      B.pendingProjLoansData.Nodup ∧ B.pendingProjBorrowsData.Nodup)
    (hnodup_abs3 : ∀ (B : LLBCSharp.RegionAbs),
      B ∈ (substGStateExpandFanout efLoanOf efSymOf pairSwapGenDecl.tyParams θ
        ((pairSwap_Ω_s1.substSymB 5 2).updateAbsProjs 2
          [.projLoans 5 (.tvar 0) [10], .projBorrows 0 (.tvar 0) [10]])).abs →
      B.pendingProjLoansData.Nodup ∧ B.pendingProjBorrowsData.Nodup) :
    GenDerivFlatExitValidExpandFanout efLoanOf efSymOf pairSwapFinalHint θ
      pairSwapGenDeriv.hinitOfEF pairSwapGenDeriv.hexitOfEF := by
  intro p hp _
  simp only [GenDeriv.SOfEF, GenDeriv.hinitOfEF, pairSwapGenDeriv] at hp ⊢
  simp only [List.mem_singleton] at hp; subst hp
  dsimp only [pickFinalRetEF, pickFinalEF]
  rw [pairSwapFinalHint_exit]
  refine ⟨rfl, ?_,
    fun σ pt => pairSwap_Ω_exit_freshLoan _,
    fun σ pt => pairSwap_Ω_exit_freshSym (efSymOf_ge σ pt),
    fun σ pt => pairSwapFinalState_freshLoan _,
    fun σ pt => pairSwapFinalState_freshSym (efSymOf_ge σ pt)⟩
  dsimp only [finalSymRelOfEF, pairSwapFinal, StateRelGen.validTopExpandFanout,
    StateRelGen.validForConcreteExpandFanout, StateRelGen.validToAbsNonNestedExpandFanout]
  refine ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
    ⟨⟨trivial, trivial, fun _ h => by cases h⟩, trivial, ⟨trivial, trivial, fun _ h => by cases h⟩,
      ?_, ?_,
      fun _ _ hA => hnodup_abs2 _ (List.mem_of_find?_eq_some hA),
      fun _ _ hA => hnodup_abs3 _ (List.mem_of_find?_eq_some hA)⟩,
    ⟨by (conv => whnf); trivial, trivial, by (conv => whnf); trivial, trivial, trivial, trivial, trivial⟩⟩
  · right
    refine ⟨hflat1, efLoanOf_inj, efSymOf_inj,
      fun pt => pairSwap_Ω_cp_freshLoan _,
      fun pt => pairSwap_Ω_cp_freshLoan _,
      fun pt => pairSwap_Ω_cp_freshSym (efSymOf_ge 3 pt),
      fun pt => pairSwap_Ω_cp_freshSym (efSymOf_ge 4 pt),
      fun σ₀ pt _ => by
        have hge := efSymOf_ge σ₀ pt
        dsimp only [LLBCSharp.SymId] at hge ⊢; omega, hfold1⟩
  · right
    refine ⟨hflat0, efLoanOf_inj, efSymOf_inj,
      fun pt => pairSwap_Ω_s1_freshLoan _,
      fun pt => pairSwap_Ω_s1_freshLoan _,
      fun pt => pairSwap_Ω_s1_freshSym (efSymOf_ge 2 pt),
      fun pt => pairSwap_Ω_s1_freshSym (efSymOf_ge 5 pt),
      fun σ₀ pt _ => by
        have hge := efSymOf_ge σ₀ pt
        dsimp only [LLBCSharp.SymId] at hge ⊢; omega, hfold2⟩

private abbrev noPol : LLBCSharp.State → LLBCSharp.Stmt → Option (List ReorgStep) := fun _ _ => none

private theorem borrowChecksSafeNested_of_synthSome {E : Effect}
    {prog : LLBCSharp.Prog} {fnEnv : FnEnv E} {fd : LLBCSharp.FunDecl} {fuel : Nat}
    (hsome : (synthesizeFunSemITree? noPol prog fnEnv fd fuel).isSome = true) :
    BorrowChecksSafeNested prog fnEnv fd
      ((synthesizeFunSemITree? noPol prog fnEnv fd fuel).get hsome) :=
  borrowChecksSafeNested_of_flat_compiled
    (borrowChecksSem_of_synthesizeFunSemITree? (Option.some_get hsome).symm)

local macro "step_wp_itree_wp" : tactic =>
  `(tactic| ((conv => arg 2; arg 3; norm_itree_lhs); try wp_pures))

/-! ## Section 1: `pair_swap_mut_pair_adequate` (`pair_swap<&'2 mut Int, &'3 mut Int>`, `142`) -/

def pairSwapMutPairSafeDecl : SafeFunDecl :=
  let inTy : LLBC.Ty := .pair (.refMut 2 .int) (.refMut 3 .int)
  let outTy : LLBC.Ty := .pair (.refMut 3 .int) (.refMut 2 .int)
  { decl :=
      { name := "pair_swap"
        regions := [2, 3]
        params := [("p", inTy)]
        locals := []
        retVar := "ret"
        retTy := outTy
        body :=
          .seq
            (.assign (.var "ret" outTy)
              (.op (.pair (.move (.proj (.var "p" inTy) .snd))
                          (.move (.proj (.var "p" inTy) .fst)))))
            .ret }
    remSlotTys := []
    remEdgeSlotTys := [] }

theorem pairSwapMutPairSafeDecl_wf :
    funDeclNestedSigWF pairSwapMutPairSafeDecl.toSymbolicFunDecl = true := by decide

private theorem pairSwapMutPair_exit_valid :
    GenDerivFlatExitValidExpandFanout efLoanOf efSymOf pairSwapFinalHint θ_mutPair_pairSwap
      pairSwapGenDeriv.hinitOfEF pairSwapGenDeriv.hexitOfEF := by
  refine pairSwap_exit_valid_gen θ_mutPair_pairSwap (by decide) (by decide) ?_ ?_
    (by decide) (by decide)
  · dsimp only [refMutPathsEF, validSubstSymBLoanFoldEF, substGTySym, θ_mutPair_pairSwap]
    exact ⟨freshLoan_of_2vars (fun _ _ => pairSwap_2vars_c_get?_cases θ_mutPair_pairSwap pairSwap_Ω_cp_env_eq) rfl,
      validSubstLoan_mut_of_2vars (fun _ _ => pairSwap_2vars_c_get?_cases θ_mutPair_pairSwap pairSwap_Ω_cp_env_eq) rfl,
      trivial⟩
  · dsimp only [refMutPathsEF, validSubstSymBLoanFoldEF, substGTySym, θ_mutPair_pairSwap]
    exact ⟨freshLoan_of_2vars (fun _ _ => pairSwap_2vars_c_get?_cases θ_mutPair_pairSwap pairSwap_Ω_s1_env_eq) rfl,
      validSubstLoan_mut_of_2vars (fun _ _ => pairSwap_2vars_c_get?_cases θ_mutPair_pairSwap pairSwap_Ω_s1_env_eq) rfl,
      trivial⟩

noncomputable def pairSwapMutPairSem (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  synthGenFnSemFlatExpandFanout efLoanOf efSymOf
    (noReorgHintEF pairSwapGenDecl.tyParams) (noRelHintEF pairSwapGenDecl.tyParams)
    prog fnEnv θ_mutPair_pairSwap [] [] pairSwapGenDeriv pairSwapFinalHint

noncomputable def f_sem_pair_swap_mut_pair : FnSem EmptyE :=
  pairSwapMutPairSem [] (fun _ => none)

theorem pairSwapMutPair_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv pairSwapMutPairSafeDecl.toSymbolicFunDecl
      f_sem_pair_swap_mut_pair := by
  change BorrowChecksSafeNested prog fnEnv
    (substGFunDecl θ_mutPair_pairSwap pairSwapGenDecl [] []).toSymbolicFunDecl
    (synthGenFnSemFlatExpandFanout efLoanOf efSymOf
      (noReorgHintEF pairSwapGenDecl.tyParams) (noRelHintEF pairSwapGenDecl.tyParams)
      prog fnEnv θ_mutPair_pairSwap [] [] pairSwapGenDeriv pairSwapFinalHint)
  exact borrowChecksSafeNested_of_genDeriv_flat_expand_fanout_with
    efLoanOf efSymOf _ _ prog fnEnv θ_mutPair_pairSwap [] []
    efLoanOf_inj efSymOf_inj
    (pairSwapWF_of_bool θ_mutPair_pairSwap (by decide) (by decide) (by decide) (by decide) (by decide))
    pairSwapGenDeriv pairSwapFinalHint
    (fun σ pt => pairSwap_Ω₀_freshLoan _)
    (fun σ pt => pairSwap_Ω₀_freshSym (efSymOf_ge σ pt))
    (pairSwap_eval_valid_ef θ_mutPair_pairSwap) pairSwapMutPair_exit_valid

private theorem pairSwap_mut_ret_get_eq₁ :
    Std.DTreeMap.Internal.Impl.Const.get?
      (@Std.DTreeMap.filterMap LLBCSharp.Ident (fun _ => LLBCSharp.Val) (fun _ => LLBCSharp.Val) compare
        (fun _ v => some (LLBCSharp.Val.substLoan (efLoanOf 4 []) (efLoanOf 3 []) v))
        (@Std.DTreeMap.Const.alter LLBCSharp.Ident compare LLBCSharp.Val
          (@Std.DTreeMap.Const.alter LLBCSharp.Ident compare LLBCSharp.Val
            (@Std.DTreeMap.empty LLBCSharp.Ident (fun _ => LLBCSharp.Val) compare)
            (LLBCSharp.Ident.var "ret") fun _ =>
            some (substGValExpandPath efLoanOf efSymOf θ_mutPair_pairSwap pairSwap_vret))
          (LLBCSharp.Ident.var "p") fun _ =>
          some (substGValExpandPath efLoanOf efSymOf θ_mutPair_pairSwap (GVal.bot pairSwap_inTy)))).inner
      (LLBCSharp.Ident.var "ret") =
      some (.pair (.borrowMut (efLoanOf 4 []) (.sym (efSymOf 3 []) .int))
                  (.borrowMut (efLoanOf 2 []) (.sym (efSymOf 2 []) .int))) := by
  change Std.DTreeMap.Const.get? _ _ = _
  simp only [Std.DTreeMap.Const.get?_filterMap, Std.DTreeMap.Const.get?_alter]
  decide

private theorem pairSwap_mut_ret_get_eq₂ :
    Std.DTreeMap.Internal.Impl.Const.get?
      (@Std.DTreeMap.filterMap LLBCSharp.Ident (fun _ => LLBCSharp.Val) (fun _ => LLBCSharp.Val) compare
        (fun _ v => some (LLBCSharp.Val.substLoan (efLoanOf 5 []) (efLoanOf 2 []) v))
        (@Std.DTreeMap.Const.alter LLBCSharp.Ident compare LLBCSharp.Val
          (@Std.DTreeMap.Const.alter LLBCSharp.Ident compare LLBCSharp.Val
            (@Std.DTreeMap.empty LLBCSharp.Ident (fun _ => LLBCSharp.Val) compare)
            (LLBCSharp.Ident.var "ret") fun _ =>
            some (substGValExpandPath efLoanOf efSymOf θ_mutPair_pairSwap
              (GVal.substSymB 4 3 pairSwap_vret)))
          (LLBCSharp.Ident.var "p") fun _ =>
          some (substGValExpandPath efLoanOf efSymOf θ_mutPair_pairSwap
            (GVal.substSymB 4 3 (GVal.bot pairSwap_inTy))))).inner
      (LLBCSharp.Ident.var "ret") =
      some (.pair (.borrowMut (efLoanOf 4 []) (.sym (efSymOf 4 []) .int))
                  (.borrowMut (efLoanOf 5 []) (.sym (efSymOf 2 []) .int))) := by
  change Std.DTreeMap.Const.get? _ _ = _
  simp only [Std.DTreeMap.Const.get?_filterMap, Std.DTreeMap.Const.get?_alter]
  decide

theorem pairSwapMutPair_wp_spec [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (v₀ v₁ : Int) :
    ⊢@{IProp LLBC.Iris.LLBCS}
      wpPure ⊤ (f_sem_pair_swap_mut_pair [.pair (.lit (.int v₀)) (.lit (.int v₁))]) (fun r => iprop(
        ⌜r.1 = .pair (.lit (.int v₁)) (.lit (.int v₀))⌝ ∗
        ∃ b₂ b₃, ⌜r.2 = [b₂, b₃]⌝ ∗
          (∀ (z₀ : Int), wpPure ⊤ (b₂ [.lit (.int z₀)])
            (fun outs => iprop(⌜outs = [.lit (.int z₀)]⌝))) ∗
          (∀ (z₁ : Int), wpPure ⊤ (b₃ [.lit (.int z₁)])
            (fun outs => iprop(⌜outs = [.lit (.int z₁)]⌝))))) := by
  istart
  unfold wpPure f_sem_pair_swap_mut_pair pairSwapMutPairSem synthGenFnSemFlatExpandFanout
  conv => arg 2; arg 3; norm_itree_lhs
  rw [pairSwap_mut_ret_get_eq₁]
  conv => arg 2; arg 3; norm_itree_lhs
  rw [pairSwap_mut_ret_get_eq₂]
  conv => arg 2; arg 3; norm_itree_lhs
  try wp_val
  imodintro
  isplitl []
  · ipureintro; trivial
  iexists _, _
  isplitl []
  · ipureintro; rfl
  isplitl []
  · iintro %z₀
    conv => arg 2; arg 3; norm_itree_lhs
    try wp_val
  · iintro %z₁
    conv => arg 2; arg 3; norm_itree_lhs
    try wp_val

def mainPairSwapMutPairDecl : LLBC.FunDecl :=
  let inTy : LLBC.Ty := .pair (.refMut 2 .int) (.refMut 3 .int)
  let outTy : LLBC.Ty := .pair (.refMut 3 .int) (.refMut 2 .int)
  let (a, b) := (Var.of "a" .int, Var.of "b" .int)
  let (ra, rb) := (Var.of "ra" (.refMut 2 .int), Var.of "rb" (.refMut 3 .int))
  let (pIn, res) := (Var.of "p" inTy, Var.of "res" outTy)
  let (c1, c2, s, ret) :=
    (Var.of "c1" .bool, Var.of "c2" .bool, Var.of "s" .int, Var.of "ret" .int)
  { name := "main_pair_swap_mut_pair"
    regions := [2, 3]
    params := []
    locals := [a.decl, b.decl, ra.decl, rb.decl, pIn.decl, res.decl, c1.decl, c2.decl, s.decl]
    retVar := ret
    retTy := .int
    body := seq [
      a.assign_to (i 10), b.assign_to (i 20),
      ra.assign_to (a.borrowed Mut), rb.assign_to (b.borrowed Mut),
      pIn.assign_to (p ra.moved rb.moved),
      call res "pair_swap" [pIn.moved],
      (res.toPlace.proj .fst).deref.assign_to (i 100),
      (res.toPlace.proj .snd).deref.assign_to (i 42),
      c1.assign_to (b.copied.eq (i 100)), assert_ c1.copied,
      c2.assign_to (a.copied.eq (i 42)), assert_ c2.copied,
      s.assign_to (a.copied.add b.copied),
      ret.assign_to s.moved,
      .ret
    ] }

def mainPairSwapMutPairProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [pairSwapMutPairSafeDecl, SafeFunDecl.ofDecl mainPairSwapMutPairDecl]

def mainPairSwapMutPairSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainPairSwapMutPairProg fnEnv
    (SafeFunDecl.ofDecl mainPairSwapMutPairDecl).toSymbolicFunDecl 200).get rfl

theorem mainPairSwapMutPair_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainPairSwapMutPairProg fnEnv
      (SafeFunDecl.ofDecl mainPairSwapMutPairDecl).toSymbolicFunDecl (mainPairSwapMutPairSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

private def mainPairSwapMutPairBody (f_sem_ps : FnSem EmptyE) :
    ITree (BaseE ⊕ₑ EmptyE) (LLBC.DataVal × List (LLBCSharp.BackClosure EmptyE)) := by
  mk_multi_caller_body (mainPairSwapMutPairSem (fun nm => if nm == "pair_swap" then some f_sem_ps else none) [])

private theorem mainPairSwapMutPairBody_eq (f_sem_ps : FnSem EmptyE) :
    mainPairSwapMutPairSem (fun nm => if nm == "pair_swap" then some f_sem_ps else none) [] =
      mainPairSwapMutPairBody f_sem_ps := rfl

private theorem mainPairSwapMutPair_wp (f_sem_ps : FnSem EmptyE)
    (hwp_ps : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (v₀ v₁ : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_ps [.pair (.lit (.int v₀)) (.lit (.int v₁))]) (fun r => iprop(
          ⌜r.1 = .pair (.lit (.int v₁)) (.lit (.int v₀))⌝ ∗
          ∃ b₂ b₃, ⌜r.2 = [b₂, b₃]⌝ ∗
            (∀ (z₀ : Int), wpPure ⊤ (b₂ [.lit (.int z₀)])
              (fun outs => iprop(⌜outs = [.lit (.int z₀)]⌝))) ∗
            (∀ (z₁ : Int), wpPure ⊤ (b₃ [.lit (.int z₁)])
              (fun outs => iprop(⌜outs = [.lit (.int z₁)]⌝))))))
    [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] :
    ⊢@{IProp LLBC.Iris.LLBCS}
      ITree.Iris.wp MagicSpecs.empty ⊤
        (mainPairSwapMutPairSem (fun nm => if nm == "pair_swap" then some f_sem_ps else none) [])
        (fun r => iprop(⌜r.1 = .lit (.int 142)⌝)) := by
  istart
  rw [mainPairSwapMutPairBody_eq f_sem_ps]
  dsimp only [mainPairSwapMutPairBody]
  step_wp_itree_wp
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(⌜r.1 = .pair (.lit (.int 20)) (.lit (.int 10))⌝ ∗
      ∃ b₂ b₃, ⌜r.2 = [b₂, b₃]⌝ ∗
        (∀ (z₀ : Int), wpPure ⊤ (b₂ [.lit (.int z₀)])
          (fun outs => iprop(⌜outs = [.lit (.int z₀)]⌝))) ∗
        (∀ (z₁ : Int), wpPure ⊤ (b₃ [.lit (.int z₁)])
          (fun outs => iprop(⌜outs = [.lit (.int z₁)]⌝))))))
  · iintro %res ⟨%hres, %b₂, %b₃, %hbacks, Hb₂, Hb₃⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks
    step_wp_itree_wp
    wp_bind
    ispecialize Hb₃ $$ %(100 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 100)]⌝))) $$ [Hb₂] Hb₃
    iintro %outs₃ %houts₃
    subst houts₃
    step_wp_itree_wp
    wp_bind
    ispecialize Hb₂ $$ %(42 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 42)]⌝))) $$ [] Hb₂
    iintro %outs₂ %houts₂
    subst houts₂
    step_wp_itree_wp
  · iapply (hwp_ps 10 20)

theorem pair_swap_mut_pair_adequate :
    let lp := multiCallerLinkedProg pairSwapMutPairSafeDecl mainPairSwapMutPairDecl
      f_sem_pair_swap_mut_pair
      (mainPairSwapMutPairSem (fun nm => if nm == "pair_swap" then some f_sem_pair_swap_mut_pair else none))
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_pair_swap_mut_pair" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 142)]) :=
  multiCaller_adequate_of_wp pairSwapMutPairSafeDecl mainPairSwapMutPairDecl
    f_sem_pair_swap_mut_pair mainPairSwapMutPairSem 142
    pairSwapMutPairSafeDecl_wf (by decide) (by decide) (by decide)
    (pairSwapMutPair_borrowChecksSafeNested _ _)
    (mainPairSwapMutPair_borrowChecksSafeNested _)
    (hwp := fun [_] => mainPairSwapMutPair_wp f_sem_pair_swap_mut_pair
      (fun [_] v₀ v₁ => pairSwapMutPair_wp_spec v₀ v₁))

/-! ## Section 2: `pair_swap_same_mut_pair_adequate` (`pair_swap<(&'2 mut Int, &'2 mut Int), &'3 mut Int>`, `342`) -/

def pairSwapSameMutPairSafeDecl : SafeFunDecl :=
  let tTy : LLBC.Ty := .pair (.refMut 2 .int) (.refMut 2 .int)
  let inTy : LLBC.Ty := .pair tTy (.refMut 3 .int)
  let outTy : LLBC.Ty := .pair (.refMut 3 .int) tTy
  { decl :=
      { name := "pair_swap"
        regions := [2, 3]
        params := [("p", inTy)]
        locals := []
        retVar := "ret"
        retTy := outTy
        body :=
          .seq
            (.assign (.var "ret" outTy)
              (.op (.pair (.move (.proj (.var "p" inTy) .snd))
                          (.move (.proj (.var "p" inTy) .fst)))))
            .ret }
    remSlotTys := []
    remEdgeSlotTys := [] }

theorem pairSwapSameMutPairSafeDecl_wf :
    funDeclNestedSigWF pairSwapSameMutPairSafeDecl.toSymbolicFunDecl = true := by decide

private theorem pairSwapSameMutPair_exit_valid :
    GenDerivFlatExitValidExpandFanout efLoanOf efSymOf pairSwapFinalHint θ_sameMutPair_pairSwap
      pairSwapGenDeriv.hinitOfEF pairSwapGenDeriv.hexitOfEF := by
  refine pairSwap_exit_valid_gen θ_sameMutPair_pairSwap (by decide) (by decide) ?_ ?_
    (by decide) (by decide)
  · dsimp only [refMutPathsEF, validSubstSymBLoanFoldEF, substGTySym, θ_sameMutPair_pairSwap]
    exact ⟨freshLoan_of_2vars (fun _ _ => pairSwap_2vars_c_get?_cases θ_sameMutPair_pairSwap pairSwap_Ω_cp_env_eq) rfl,
      validSubstLoan_mut_of_2vars (fun _ _ => pairSwap_2vars_c_get?_cases θ_sameMutPair_pairSwap pairSwap_Ω_cp_env_eq) rfl,
      trivial⟩
  · dsimp only [refMutPathsEF, validSubstSymBLoanFoldEF, substGTySym, θ_sameMutPair_pairSwap]
    exact ⟨freshLoan_of_2vars (fun _ _ => pairSwap_2vars_c_get?_cases θ_sameMutPair_pairSwap pairSwap_Ω_s1_env_eq) rfl,
      validSubstLoan_mut_of_2vars (fun _ _ => pairSwap_2vars_c_get?_cases θ_sameMutPair_pairSwap pairSwap_Ω_s1_env_eq) rfl,
      freshLoan_of_2vars (fun _ _ => pairSwap_c_substLoan_get?_cases _ _ _
        (fun _ _ => pairSwap_2vars_c_get?_cases θ_sameMutPair_pairSwap pairSwap_Ω_s1_env_eq)) rfl,
      validSubstLoan_mut_of_2vars (fun _ _ => pairSwap_c_substLoan_get?_cases _ _ _
        (fun _ _ => pairSwap_2vars_c_get?_cases θ_sameMutPair_pairSwap pairSwap_Ω_s1_env_eq)) rfl,
      trivial⟩

noncomputable def pairSwapSameMutPairSem (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  synthGenFnSemFlatExpandFanout efLoanOf efSymOf
    (noReorgHintEF pairSwapGenDecl.tyParams) (noRelHintEF pairSwapGenDecl.tyParams)
    prog fnEnv θ_sameMutPair_pairSwap [] [] pairSwapGenDeriv pairSwapFinalHint

noncomputable def f_sem_pair_swap_same_mut_pair : FnSem EmptyE :=
  pairSwapSameMutPairSem [] (fun _ => none)

theorem pairSwapSameMutPair_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv pairSwapSameMutPairSafeDecl.toSymbolicFunDecl
      f_sem_pair_swap_same_mut_pair := by
  change BorrowChecksSafeNested prog fnEnv
    (substGFunDecl θ_sameMutPair_pairSwap pairSwapGenDecl [] []).toSymbolicFunDecl
    (synthGenFnSemFlatExpandFanout efLoanOf efSymOf
      (noReorgHintEF pairSwapGenDecl.tyParams) (noRelHintEF pairSwapGenDecl.tyParams)
      prog fnEnv θ_sameMutPair_pairSwap [] [] pairSwapGenDeriv pairSwapFinalHint)
  exact borrowChecksSafeNested_of_genDeriv_flat_expand_fanout_with
    efLoanOf efSymOf _ _ prog fnEnv θ_sameMutPair_pairSwap [] []
    efLoanOf_inj efSymOf_inj
    (pairSwapWF_of_bool θ_sameMutPair_pairSwap (by decide) (by decide) (by decide) (by decide) (by decide))
    pairSwapGenDeriv pairSwapFinalHint
    (fun σ pt => pairSwap_Ω₀_freshLoan _)
    (fun σ pt => pairSwap_Ω₀_freshSym (efSymOf_ge σ pt))
    (pairSwap_eval_valid_ef θ_sameMutPair_pairSwap) pairSwapSameMutPair_exit_valid

private abbrev pairSwap_same_Ω_s1_mid : LLBCSharp.State :=
  applySubstSymBLoanFoldEF efLoanOf 5 2
    (substGStateExpandFanout efLoanOf efSymOf pairSwapGenDecl.tyParams
      θ_sameMutPair_pairSwap pairSwap_Ω_s1)
    [[false], [true]]

private theorem pairSwap_same_ret_get_eq₁ :
    Std.DTreeMap.Internal.Impl.Const.get?
      (@Std.DTreeMap.filterMap LLBCSharp.Ident (fun _ => LLBCSharp.Val) (fun _ => LLBCSharp.Val) compare
        (fun _ v => some (LLBCSharp.Val.substLoan (efLoanOf 4 []) (efLoanOf 3 []) v))
        (@Std.DTreeMap.Const.alter LLBCSharp.Ident compare LLBCSharp.Val
          (@Std.DTreeMap.Const.alter LLBCSharp.Ident compare LLBCSharp.Val
            (@Std.DTreeMap.empty LLBCSharp.Ident (fun _ => LLBCSharp.Val) compare)
            (LLBCSharp.Ident.var "ret") fun _ =>
            some (substGValExpandPath efLoanOf efSymOf θ_sameMutPair_pairSwap pairSwap_vret))
          (LLBCSharp.Ident.var "p") fun _ =>
          some (substGValExpandPath efLoanOf efSymOf θ_sameMutPair_pairSwap (GVal.bot pairSwap_inTy)))).inner
      (LLBCSharp.Ident.var "ret") =
      some (.pair (.borrowMut (efLoanOf 4 []) (.sym (efSymOf 3 []) .int))
                  (.pair (.borrowMut (efLoanOf 2 [false]) (.sym (efSymOf 2 [false]) .int))
                         (.borrowMut (efLoanOf 2 [true]) (.sym (efSymOf 2 [true]) .int)))) := by
  change Std.DTreeMap.Const.get? _ _ = _
  simp only [Std.DTreeMap.Const.get?_filterMap, Std.DTreeMap.Const.get?_alter]
  decide

private theorem pairSwap_same_ret_get_eq₂ :
    Std.DTreeMap.Internal.Impl.Const.get?
      (@Std.DTreeMap.filterMap LLBCSharp.Ident (fun _ => LLBCSharp.Val) (fun _ => LLBCSharp.Val) compare
        (fun _ v => some (LLBCSharp.Val.substLoan (efLoanOf 5 [true]) (efLoanOf 2 [true]) v))
        (@Std.DTreeMap.filterMap LLBCSharp.Ident (fun _ => LLBCSharp.Val) (fun _ => LLBCSharp.Val) compare
          (fun _ v => some (LLBCSharp.Val.substLoan (efLoanOf 5 [false]) (efLoanOf 2 [false]) v))
          (@Std.DTreeMap.Const.alter LLBCSharp.Ident compare LLBCSharp.Val
            (@Std.DTreeMap.Const.alter LLBCSharp.Ident compare LLBCSharp.Val
              (@Std.DTreeMap.empty LLBCSharp.Ident (fun _ => LLBCSharp.Val) compare)
              (LLBCSharp.Ident.var "ret") fun _ =>
              some (substGValExpandPath efLoanOf efSymOf θ_sameMutPair_pairSwap
                (GVal.substSymB 4 3 pairSwap_vret)))
            (LLBCSharp.Ident.var "p") fun _ =>
            some (substGValExpandPath efLoanOf efSymOf θ_sameMutPair_pairSwap
              (GVal.substSymB 4 3 (GVal.bot pairSwap_inTy)))))).inner
      (LLBCSharp.Ident.var "ret") =
      some (.pair (.borrowMut (efLoanOf 4 []) (.sym (efSymOf 4 []) .int))
                  (.pair (.borrowMut (efLoanOf 5 [false]) (.sym (efSymOf 2 [false]) .int))
                         (.borrowMut (efLoanOf 5 [true]) (.sym (efSymOf 2 [true]) .int)))) := by
  change Std.DTreeMap.Const.get? _ _ = _
  simp only [Std.DTreeMap.Const.get?_filterMap, Std.DTreeMap.Const.get?_alter]
  decide

private theorem pairSwap_same_ret_get_eq₃ :
    ((pairSwap_same_Ω_s1_mid.update
      ((substGHoleFanout (GHole.inVar (LLBCSharp.Ident.var "ret")
        (GHole.pairR (GVal.symB 4 (.tvar 1)) GHole.hole))).step LLBCSharp.ValStep.fst)
      (expandSymBVal efLoanOf efSymOf 5 [false]
        (toSymbolicTy (LLBC.Ty.refMut 2 LLBC.Ty.int)))).getD pairSwap_same_Ω_s1_mid).get?
      (LLBCSharp.Ident.var "ret") =
      some (.pair (.borrowMut (efLoanOf 4 []) (.sym (efSymOf 4 []) .int))
                  (.pair (.borrowMut (efLoanOf 5 [false]) (.sym (efSymOf 5 [false]) .int))
                         (.borrowMut (efLoanOf 5 [true]) (.sym (efSymOf 2 [true]) .int)))) := by
  have h1 : pairSwap_same_Ω_s1_mid.get? (LLBCSharp.Ident.var "ret") =
      some (.pair (.borrowMut (efLoanOf 4 []) (.sym (efSymOf 4 []) .int))
                  (.pair (.borrowMut (efLoanOf 5 [false]) (.sym (efSymOf 2 [false]) .int))
                         (.borrowMut (efLoanOf 5 [true]) (.sym (efSymOf 2 [true]) .int)))) :=
    pairSwap_same_ret_get_eq₂
  have hupd : pairSwap_same_Ω_s1_mid.update
      ((substGHoleFanout (GHole.inVar (LLBCSharp.Ident.var "ret")
        (GHole.pairR (GVal.symB 4 (.tvar 1)) GHole.hole))).step LLBCSharp.ValStep.fst)
      (expandSymBVal efLoanOf efSymOf 5 [false]
        (toSymbolicTy (LLBC.Ty.refMut 2 LLBC.Ty.int))) =
      some (pairSwap_same_Ω_s1_mid.set (LLBCSharp.Ident.var "ret")
        (.pair (.borrowMut (efLoanOf 4 []) (.sym (efSymOf 4 []) .int))
               (.pair (.borrowMut (efLoanOf 5 [false]) (.sym (efSymOf 5 [false]) .int))
                      (.borrowMut (efLoanOf 5 [true]) (.sym (efSymOf 2 [true]) .int))))) := by
    have hlook : pairSwap_same_Ω_s1_mid.lookup (LLBCSharp.Hole.id (LLBCSharp.Ident.var "ret")) =
        some (.pair (.borrowMut (efLoanOf 4 []) (.sym (efSymOf 4 []) .int))
                    (.pair (.borrowMut (efLoanOf 5 [false]) (.sym (efSymOf 2 [false]) .int))
                           (.borrowMut (efLoanOf 5 [true]) (.sym (efSymOf 2 [true]) .int)))) := h1
    have hlook_snd : pairSwap_same_Ω_s1_mid.lookup ((LLBCSharp.Hole.id (LLBCSharp.Ident.var "ret")).step LLBCSharp.ValStep.snd) =
        some (.pair (.borrowMut (efLoanOf 5 [false]) (.sym (efSymOf 2 [false]) .int))
                    (.borrowMut (efLoanOf 5 [true]) (.sym (efSymOf 2 [true]) .int))) := by
      change (match pairSwap_same_Ω_s1_mid.lookup (LLBCSharp.Hole.id (LLBCSharp.Ident.var "ret")) with
        | some (.pair _ v₁) => some v₁ | _ => none) = _
      rw [hlook]
    dsimp only [substGHoleFanout, substGValHole, LLBCSharp.State.update]
    rw [hlook_snd, hlook]
    dsimp only [LLBCSharp.State.update, expandSymBVal, toSymbolicTy, LLBCSharp.Ty.refMut]
    rfl
  rw [hupd, Option.getD_some]
  change (pairSwap_same_Ω_s1_mid.set (LLBCSharp.Ident.var "ret")
    (.pair (.borrowMut (efLoanOf 4 []) (.sym (efSymOf 4 []) .int))
           (.pair (.borrowMut (efLoanOf 5 [false]) (.sym (efSymOf 5 [false]) .int))
                  (.borrowMut (efLoanOf 5 [true]) (.sym (efSymOf 2 [true]) .int)))))
    (LLBCSharp.Ident.var "ret") = _
  simp [LLBCSharp.State.set_apply]

theorem pairSwapSameMutPair_wp_spec [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (vx vy vz : Int) :
    ⊢@{IProp LLBC.Iris.LLBCS}
      wpPure ⊤ (f_sem_pair_swap_same_mut_pair [.pair (.pair (.lit (.int vx)) (.lit (.int vy))) (.lit (.int vz))]) (fun r => iprop(
        ⌜r.1 = .pair (.lit (.int vz)) (.pair (.lit (.int vx)) (.lit (.int vy)))⌝ ∗
        ∃ b₂ b₃, ⌜r.2 = [b₂, b₃]⌝ ∗
          (∀ (wx wy : Int), wpPure ⊤ (b₂ [.lit (.int wx), .lit (.int wy)])
            (fun outs => iprop(⌜outs = [.lit (.int wx), .lit (.int wy)]⌝))) ∗
          (∀ (wz : Int), wpPure ⊤ (b₃ [.lit (.int wz)])
            (fun outs => iprop(⌜outs = [.lit (.int wz)]⌝))))) := by
  istart
  unfold wpPure f_sem_pair_swap_same_mut_pair pairSwapSameMutPairSem synthGenFnSemFlatExpandFanout
  conv => arg 2; arg 3; norm_itree_lhs
  rw [pairSwap_same_ret_get_eq₁]
  conv => arg 2; arg 3; norm_itree_lhs
  rw [pairSwap_same_ret_get_eq₂]
  conv => arg 2; arg 3; norm_itree_lhs
  have h3 := pairSwap_same_ret_get_eq₃
  change Quot.lift (fun m => Std.DTreeMap.Const.get? m (LLBCSharp.Ident.var "ret")) _
      ((pairSwap_same_Ω_s1_mid.update
        ((substGHoleFanout (GHole.inVar (LLBCSharp.Ident.var "ret")
          (GHole.pairR (GVal.symB 4 (.tvar 1)) GHole.hole))).step LLBCSharp.ValStep.fst)
        (expandSymBVal efLoanOf efSymOf 5 [false]
          (toSymbolicTy (LLBC.Ty.refMut 2 LLBC.Ty.int)))).getD pairSwap_same_Ω_s1_mid).env.inner.inner = _ at h3
  rw [h3]
  conv => arg 2; arg 3; norm_itree_lhs
  try wp_val
  imodintro
  isplitl []
  · ipureintro; trivial
  iexists _, _
  isplitl []
  · ipureintro; rfl
  isplitl []
  · iintro %wx %wy
    conv => arg 2; arg 3; norm_itree_lhs
    try wp_val
  · iintro %wz
    conv => arg 2; arg 3; norm_itree_lhs
    try wp_val

def mainPairSwapSameMutPairDecl : LLBC.FunDecl :=
  let tTy : LLBC.Ty := .pair (.refMut 2 .int) (.refMut 2 .int)
  let inTy : LLBC.Ty := .pair tTy (.refMut 3 .int)
  let outTy : LLBC.Ty := .pair (.refMut 3 .int) tTy
  let (x, y, z) := (Var.of "x" .int, Var.of "y" .int, Var.of "z" .int)
  let (rx, ry, rz) :=
    (Var.of "rx" (.refMut 2 .int), Var.of "ry" (.refMut 2 .int), Var.of "rz" (.refMut 3 .int))
  let (rxy, pIn, res) := (Var.of "rxy" tTy, Var.of "p" inTy, Var.of "res" outTy)
  let (chk, acc, ret) := (Var.of "chk" .bool, Var.of "acc" .int, Var.of "ret" .int)
  { name := "main_pair_swap_same_mut_pair"
    regions := [2, 3]
    params := []
    locals := [x.decl, y.decl, z.decl, rx.decl, ry.decl, rz.decl, rxy.decl, pIn.decl, res.decl,
      chk.decl, acc.decl]
    retVar := ret
    retTy := .int
    body := seq [
      x.assign_to (i 1), y.assign_to (i 2), z.assign_to (i 3),
      rx.assign_to (x.borrowed Mut), ry.assign_to (y.borrowed Mut), rz.assign_to (z.borrowed Mut),
      rxy.assign_to (p rx.moved ry.moved),
      pIn.assign_to (p rxy.moved rz.moved),
      call res "pair_swap" [pIn.moved],
      (res.toPlace.proj .fst).deref.assign_to (i 42),
      ((res.toPlace.proj .snd).proj .fst).deref.assign_to (i 100),
      ((res.toPlace.proj .snd).proj .snd).deref.assign_to (i 200),
      chk.assign_to (z.copied.eq (i 42)), assert_ chk.copied,
      chk.assign_to (x.copied.eq (i 100)), assert_ chk.copied,
      chk.assign_to (y.copied.eq (i 200)), assert_ chk.copied,
      acc.assign_to (x.copied.add y.copied),
      ret.assign_to (acc.copied.add z.copied),
      .ret
    ] }

def mainPairSwapSameMutPairProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [pairSwapSameMutPairSafeDecl, SafeFunDecl.ofDecl mainPairSwapSameMutPairDecl]

def mainPairSwapSameMutPairSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainPairSwapSameMutPairProg fnEnv
    (SafeFunDecl.ofDecl mainPairSwapSameMutPairDecl).toSymbolicFunDecl 200).get rfl

theorem mainPairSwapSameMutPair_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainPairSwapSameMutPairProg fnEnv
      (SafeFunDecl.ofDecl mainPairSwapSameMutPairDecl).toSymbolicFunDecl (mainPairSwapSameMutPairSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

private def mainPairSwapSameMutPairBody (f_sem_ps : FnSem EmptyE) :
    ITree (BaseE ⊕ₑ EmptyE) (LLBC.DataVal × List (LLBCSharp.BackClosure EmptyE)) := by
  mk_multi_caller_body (mainPairSwapSameMutPairSem (fun nm => if nm == "pair_swap" then some f_sem_ps else none) [])

private theorem mainPairSwapSameMutPairBody_eq (f_sem_ps : FnSem EmptyE) :
    mainPairSwapSameMutPairSem (fun nm => if nm == "pair_swap" then some f_sem_ps else none) [] =
      mainPairSwapSameMutPairBody f_sem_ps := rfl

private theorem mainPairSwapSameMutPair_wp (f_sem_ps : FnSem EmptyE)
    (hwp_ps : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (vx vy vz : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_ps [.pair (.pair (.lit (.int vx)) (.lit (.int vy))) (.lit (.int vz))]) (fun r => iprop(
          ⌜r.1 = .pair (.lit (.int vz)) (.pair (.lit (.int vx)) (.lit (.int vy)))⌝ ∗
          ∃ b₂ b₃, ⌜r.2 = [b₂, b₃]⌝ ∗
            (∀ (wx wy : Int), wpPure ⊤ (b₂ [.lit (.int wx), .lit (.int wy)])
              (fun outs => iprop(⌜outs = [.lit (.int wx), .lit (.int wy)]⌝))) ∗
            (∀ (wz : Int), wpPure ⊤ (b₃ [.lit (.int wz)])
              (fun outs => iprop(⌜outs = [.lit (.int wz)]⌝))))))
    [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] :
    ⊢@{IProp LLBC.Iris.LLBCS}
      ITree.Iris.wp MagicSpecs.empty ⊤
        (mainPairSwapSameMutPairSem (fun nm => if nm == "pair_swap" then some f_sem_ps else none) [])
        (fun r => iprop(⌜r.1 = .lit (.int 342)⌝)) := by
  istart
  rw [mainPairSwapSameMutPairBody_eq f_sem_ps]
  dsimp only [mainPairSwapSameMutPairBody]
  step_wp_itree_wp
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(⌜r.1 = .pair (.lit (.int 3)) (.pair (.lit (.int 1)) (.lit (.int 2)))⌝ ∗
      ∃ b₂ b₃, ⌜r.2 = [b₂, b₃]⌝ ∗
        (∀ (wx wy : Int), wpPure ⊤ (b₂ [.lit (.int wx), .lit (.int wy)])
          (fun outs => iprop(⌜outs = [.lit (.int wx), .lit (.int wy)]⌝))) ∗
        (∀ (wz : Int), wpPure ⊤ (b₃ [.lit (.int wz)])
          (fun outs => iprop(⌜outs = [.lit (.int wz)]⌝))))))
  · iintro %res ⟨%hres, %b₂, %b₃, %hbacks, Hb₂, Hb₃⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks
    step_wp_itree_wp
    wp_bind
    ispecialize Hb₃ $$ %(42 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 42)]⌝))) $$ [Hb₂] Hb₃
    iintro %outs₃ %houts₃
    subst houts₃
    step_wp_itree_wp
    wp_bind
    ispecialize Hb₂ $$ %(100 : Int) %(200 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 100), .lit (.int 200)]⌝))) $$ [] Hb₂
    iintro %outs₂ %houts₂
    subst houts₂
    step_wp_itree_wp
  · iapply (hwp_ps 1 2 3)

theorem pair_swap_same_mut_pair_adequate :
    let lp := multiCallerLinkedProg pairSwapSameMutPairSafeDecl mainPairSwapSameMutPairDecl
      f_sem_pair_swap_same_mut_pair
      (mainPairSwapSameMutPairSem (fun nm => if nm == "pair_swap" then some f_sem_pair_swap_same_mut_pair else none))
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_pair_swap_same_mut_pair" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 342)]) :=
  multiCaller_adequate_of_wp pairSwapSameMutPairSafeDecl mainPairSwapSameMutPairDecl
    f_sem_pair_swap_same_mut_pair mainPairSwapSameMutPairSem 342
    pairSwapSameMutPairSafeDecl_wf (by decide) (by decide) (by decide)
    (pairSwapSameMutPair_borrowChecksSafeNested _ _)
    (mainPairSwapSameMutPair_borrowChecksSafeNested _)
    (hwp := fun [_] => mainPairSwapSameMutPair_wp f_sem_pair_swap_same_mut_pair
      (fun [_] vx vy vz => pairSwapSameMutPair_wp_spec vx vy vz))

end LeanDev.LLBC.GenericSafeMutPairSwap
