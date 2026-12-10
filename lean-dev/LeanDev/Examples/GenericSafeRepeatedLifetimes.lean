import LeanDev.LLBCSharp.Generic.SubstTopFanout
import LeanDev.LLBCSharp.Generic.SubstTopExpandFanoutDeriv
import LeanDev.LLBCSharp.Generic.GenDerivs
import LeanDev.Examples.NormITreeLhs
import LeanDev.Examples.NormITreeMulti
import LeanDev.Examples.Utils.BorrowCheckDag
import LeanDev.Examples.Utils.Ergonomics

/-!
# Closed `.NotStuck` Adequacy for Repeated & Mixed Lifetimes (`Examples/GenericSafeRepeatedLifetimes.lean`)

Stage 3 — Lane E-A deliverables proving 7 closed, unconditional
`_root_.Iris.ProgramLogic.adequate .NotStuck` theorems instantiating single-pass polymorphic
`GenDeriv`s (`Decls.idGenDeriv`, `Decls.swapGenDeriv`, `Decls.chooseGenDeriv`) with **zero**
monomorphic `#compile_llbc_prog` re-borrow-checking on any generic callee:
1. `id_same_mut_pair_adequate` (`id<(&'2 mut Int, &'2 mut Int)>`, returns `300`)
2. `id_rep_mut_triple_adequate` (`id<((&'2 mut Int, &'3 mut Int), &'2 mut Int)>`, returns `600`)
3. `swap_same_mut_pair_adequate` (`swap<'0, (&'2 mut Int, &'2 mut Int)>`, returns `1000`)
4. `choose_same_mut_pair_adequate` (`choose<'0, (&'2 mut Int, &'2 mut Int)>`, returns `330`)
5. `swap_mixed_same_reg_adequate` (`swap<'0, (&'2 mut Int, &'2 Int)>`, returns `142`)
6. `choose_mixed_same_reg_adequate` (`choose<'0, (&'2 mut Int, &'2 Int)>`, returns `142`)
7. `choose_same_shr_pair_adequate` (`choose<'0, (&'2 Int, &'2 Int)>`, returns `99`)
-/

namespace LeanDev.LLBC.GenericSafeRepeatedLifetimes

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.Generic LeanDev.LLBCSharp.Generic.Decls
open LeanDev.LLBC.NormITreeMulti
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 0: Substitutions, Path/Loan/Sym Maps, & Shared Helpers -/

def θ_sameMutPair : TySubst :=
  fun _ => .pair (.refMut 2 .int) (.refMut 2 .int)

def θ_repMutTriple : TySubst :=
  fun _ => .pair (.pair (.refMut 2 .int) (.refMut 3 .int)) (.refMut 2 .int)

def θ_mixedSameReg : TySubst :=
  fun _ => .pair (.refMut 2 .int) (.ref 2 .int)

def θ_sameShrPair : TySubst :=
  fun _ => .pair (.ref 2 .int) (.ref 2 .int)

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

private theorem freshLoan_of_2vars {Ω : LLBCSharp.State} {v_ret v_x : LLBCSharp.Val}
    {absL : List LLBCSharp.RegionAbs} {ℓ : LLBC.Loan}
    (hget : ∀ id v, Ω.get? id = some v → (id = .var "ret" ∧ v = v_ret) ∨ (id = .var "x" ∧ v = v_x))
    (habs : Ω.abs = absL)
    (hret : v_ret.containsLoan ℓ = false := by decide)
    (hx : v_x.containsLoan ℓ = false := by decide)
    (ha : absL.all (fun A => !A.containsLoan ℓ) = true := by decide) :
    Ω.FreshLoan ℓ := by
  rintro (⟨id, v, hv, hcl⟩ | ⟨A, hA, hcl⟩)
  · rcases hget id v hv with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp [hret] at hcl
    · simp [hx] at hcl
  · rw [habs] at hA
    rw [List.all_eq_true] at ha
    have := ha A hA
    simp [hcl] at this

private theorem validSubstLoan_mut_of_2vars {Ω : LLBCSharp.State} {v_ret v_x : LLBCSharp.Val}
    {absL : List LLBCSharp.RegionAbs} {ℓ : LLBC.Loan}
    (hget : ∀ id v, Ω.get? id = some v → (id = .var "ret" ∧ v = v_ret) ∨ (id = .var "x" ∧ v = v_x))
    (habs : Ω.abs = absL)
    (hloanA : absL.any (fun A => A.containsLoanMut ℓ) = true := by decide)
    (hret_cnt : v_ret.countBorrowMut ℓ ≤ 1 := by decide)
    (hx_bm : v_x.containsBorrowMut ℓ = false := by decide)
    (hx_cnt : v_x.countBorrowMut ℓ ≤ 1 := by decide)
    (habs_bm : (absL.map (fun A => A.countBorrowMut ℓ)).sum = 0 := by decide)
    (hret_ls : v_ret.containsLoanShr ℓ = false := by decide)
    (hx_ls : v_x.containsLoanShr ℓ = false := by decide)
    (habs_ls : absL.all (fun A => !A.containsLoanShr ℓ) = true := by decide)
    (hret_bs : v_ret.containsBorrowShrRes ℓ = false := by decide)
    (hx_bs : v_x.containsBorrowShrRes ℓ = false := by decide)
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
    · exact hx_cnt
  · intro id₁ id₂ v₁ v₂ hne hv₁ hv₂ hb₁
    rcases hget id₁ v₁ hv₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hget id₂ v₂ hv₂ with ⟨h2, _⟩ | ⟨_, rfl⟩
      · exact absurd h2.symm hne
      · exact hx_bm
    · simp [hx_bm] at hb₁
  · rintro (⟨id, v, hv, hls⟩ | ⟨A, hA, hls⟩)
    · rcases hget id v hv with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · simp [hret_ls] at hls
      · simp [hx_ls] at hls
    · rw [habs] at hA; rw [List.all_eq_true] at habs_ls
      have := habs_ls A hA; simp [hls] at this
  · rintro (⟨id, v, hv, hbs⟩ | ⟨A, hA, hbs⟩)
    · rcases hget id v hv with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · simp [hret_bs] at hbs
      · simp [hx_bs] at hbs
    · rw [habs] at hA; rw [List.all_eq_true] at habs_bs
      have := habs_bs A hA; simp [hbs] at this

private theorem idWF_of_bool (θ : TySubst)
    (hval : validTySubstMultiBool idGenDecl.tyParams idGenDecl.regions θ = true)
    (hflat : flatTvarShapeOkExpandFanout (LLBCSharp.toSymbolicTy (θ 0)) = true)
    (hnoMut : noMutAroundBorrowsEF idGenDecl.tyParams θ (.tvar 0) = true) :
    FunDeclFlatSubstWFExpandFanout idGenDecl θ := by
  refine ⟨validTySubstMultiBool_sound hval, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro tp htp _; simp only [idGenDecl, List.mem_singleton] at htp; subst htp; rfl
  · intro tp htp hnb; simp only [idGenDecl, List.mem_singleton] at htp; subst htp; cases hnb
  · intro tp htp r_tp hr; simp only [idGenDecl, List.mem_singleton] at htp; subst htp; cases hr; decide
  · intro tp htp tp' htp' hne _
    simp only [idGenDecl, List.mem_singleton] at htp htp'; subst htp htp'; exact absurd rfl hne
  · intro tp htp _; simp only [idGenDecl, List.mem_singleton] at htp; subst htp; exact hflat
  · intro p hp; simp only [idGenDecl, List.mem_singleton] at hp; subst hp
    simp [idGenDecl, tvarInEF]
  · simp [idGenDecl, tvarInEF]
  · intro p hp; simp only [idGenDecl, List.mem_singleton] at hp; subst hp
    simp [idGenDecl, explicitRegsInEF]
  · simp [idGenDecl, explicitRegsInEF]
  · intro p hp; simp only [idGenDecl, List.mem_singleton] at hp; subst hp; exact hnoMut
  · exact hnoMut
  · intro p hp; simp only [idGenDecl, List.mem_singleton] at hp; subst hp
    simp [idGenDecl, adtTyArgsNoBorrowsEF]
  · simp [idGenDecl, adtTyArgsNoBorrowsEF]
  · intro tp htp _ _
    simp only [idGenDecl, List.mem_singleton] at htp; subst htp; rfl

private theorem id_eval_valid_ef (θ : TySubst) :
    symEvalStmtGen_validExpandFanout efLoanOf efSymOf
      (noReorgHintEF idGenDecl.tyParams) (noRelHintEF idGenDecl.tyParams)
      idGenDecl.regions θ idGenDeriv.hevalOfEF := by
  dsimp only [GenDeriv.hevalOfEF, idGenDeriv]
  repeat' constructor
  all_goals first | rfl | trivial

private theorem id_Ω₀_env_eq :
    id_Ω₀.env = [(.var "x", .symB 0 (.tvar 0)), (.var "ret", .bot (.tvar 0))] := by
  decide

private theorem id_Ω₀_abs_eq :
    id_Ω₀.abs =
      [{ absId := 1, regions := [10], vals := [],
         projs := [.projBorrows 1 (.tvar 0) [10], .projLoans 0 (.tvar 0) [10]],
         waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false, noPureShr := false }] := by
  decide

private theorem id_Ω_exit_env_eq :
    id_Ω_exit.env =
      [(.var "x", .bot (.tvar 0)), (.var "ret", .symB 0 (.tvar 0)), (.unnamed 0, .bot (.tvar 0))] := by
  decide

private theorem id_Ω_exit_abs_eq :
    id_Ω_exit.abs =
      [{ absId := 1, regions := [10], vals := [],
         projs := [.projBorrows 1 (.tvar 0) [10], .projLoans 0 (.tvar 0) [10]],
         waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false, noPureShr := false }] := by
  decide

private theorem id_Ω_er_env_eq :
    (id_Ω_exit.eraseIdent (.unnamed 0)).env =
      [(.var "x", .bot (.tvar 0)), (.var "ret", .symB 0 (.tvar 0))] := by
  decide

private theorem id_Ω_er_abs_eq :
    (id_Ω_exit.eraseIdent (.unnamed 0)).abs =
      [{ absId := 1, regions := [10], vals := [],
         projs := [.projBorrows 1 (.tvar 0) [10], .projLoans 0 (.tvar 0) [10]],
         waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false, noPureShr := false }] := by
  decide

private theorem idFinalState_env_eq :
    idFinalState.env = [(.var "x", .bot (.tvar 0)), (.var "ret", .symB 2 (.tvar 0))] := by
  decide

private theorem idFinalState_abs_eq :
    idFinalState.abs =
      [{ absId := 1, regions := [10], vals := [],
         projs := [.projLoans 2 (.tvar 0) [10], .projBorrows 1 (.tvar 0) [10]],
         waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false, noPureShr := false }] := by
  decide

private theorem id_Ω₀_freshLoan (ℓ : LLBC.Loan) : id_Ω₀.FreshLoan ℓ := by
  dsimp only [GState.FreshLoan, GState.containsLoan, id_Ω₀]
  conv => lhs; whnf

private theorem id_Ω₀_freshSym {σ : LLBCSharp.SymId} (hge : 100 ≤ (σ : Nat)) :
    id_Ω₀.FreshSym σ := by
  have hne0 : (σ == 0) = false := _root_.beq_false_of_ne (by dsimp only [LLBCSharp.SymId] at hge ⊢; omega)
  have hne1 : (σ == 1) = false := _root_.beq_false_of_ne (by dsimp only [LLBCSharp.SymId] at hge ⊢; omega)
  simp [GState.FreshSym, GState.containsSym, id_Ω₀_env_eq, id_Ω₀_abs_eq,
    GVal.containsSym, GRegionAbs.containsSym, GAbsProj.containsSym, hne0, hne1]

private theorem id_Ω_exit_freshLoan (ℓ : LLBC.Loan) : id_Ω_exit.FreshLoan ℓ := by
  dsimp only [GState.FreshLoan, GState.containsLoan, id_Ω_exit]
  conv => lhs; whnf

private theorem id_Ω_exit_freshSym {σ : LLBCSharp.SymId} (hge : 100 ≤ (σ : Nat)) :
    id_Ω_exit.FreshSym σ := by
  have hne0 : (σ == 0) = false := _root_.beq_false_of_ne (by dsimp only [LLBCSharp.SymId] at hge ⊢; omega)
  have hne1 : (σ == 1) = false := _root_.beq_false_of_ne (by dsimp only [LLBCSharp.SymId] at hge ⊢; omega)
  simp [GState.FreshSym, GState.containsSym, id_Ω_exit_env_eq, id_Ω_exit_abs_eq,
    GVal.containsSym, GRegionAbs.containsSym, GAbsProj.containsSym, hne0, hne1]

private theorem id_Ω_er_freshLoan (ℓ : LLBC.Loan) :
    (id_Ω_exit.eraseIdent (.unnamed 0)).FreshLoan ℓ := by
  dsimp only [GState.FreshLoan, GState.containsLoan, GState.eraseIdent, id_Ω_exit]
  conv => lhs; whnf

private theorem id_Ω_er_freshSym {σ : LLBCSharp.SymId} (hge : 100 ≤ (σ : Nat)) :
    (id_Ω_exit.eraseIdent (.unnamed 0)).FreshSym σ := by
  have hne0 : (σ == 0) = false := _root_.beq_false_of_ne (by dsimp only [LLBCSharp.SymId] at hge ⊢; omega)
  have hne1 : (σ == 1) = false := _root_.beq_false_of_ne (by dsimp only [LLBCSharp.SymId] at hge ⊢; omega)
  simp [GState.FreshSym, GState.containsSym, id_Ω_er_env_eq, id_Ω_er_abs_eq,
    GVal.containsSym, GRegionAbs.containsSym, GAbsProj.containsSym, hne0, hne1]

private theorem idFinalState_freshLoan (ℓ : LLBC.Loan) : idFinalState.FreshLoan ℓ := by
  dsimp only [GState.FreshLoan, GState.containsLoan, idFinalState]
  conv => lhs; whnf

private theorem idFinalState_freshSym {σ : LLBCSharp.SymId} (hge : 100 ≤ (σ : Nat)) :
    idFinalState.FreshSym σ := by
  have hne1 : (σ == 1) = false := _root_.beq_false_of_ne (by dsimp only [LLBCSharp.SymId] at hge ⊢; omega)
  have hne2 : (σ == 2) = false := _root_.beq_false_of_ne (by dsimp only [LLBCSharp.SymId] at hge ⊢; omega)
  simp [GState.FreshSym, GState.containsSym, idFinalState_env_eq, idFinalState_abs_eq,
    GVal.containsSym, GRegionAbs.containsSym, GAbsProj.containsSym, hne1, hne2]

private theorem id_Ω_er_lookupIdent?_cases {id : LLBCSharp.Ident} {v : GVal}
    (h : (id_Ω_exit.eraseIdent (.unnamed 0)).lookupIdent? id = some v) :
    (id = .var "ret" ∧ v = .symB 0 (.tvar 0)) ∨
    (id = .var "x" ∧ v = .bot (.tvar 0)) := by
  rw [GState.lookupIdent?, id_Ω_er_env_eq] at h
  cases id with
  | var x =>
    dsimp only [List.lookup] at h
    split at h
    · rename_i hx; simp only [Option.some.injEq] at h
      rw [beq_iff_eq.mp hx, ← h]; exact Or.inr ⟨rfl, rfl⟩
    · split at h
      · rename_i hr; simp only [Option.some.injEq] at h
        rw [beq_iff_eq.mp hr, ← h]; exact Or.inl ⟨rfl, rfl⟩
      · cases h
  | unnamed _ => cases h

private theorem id_Ω_er_c_get?_cases (θ : TySubst) {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (h : (substGStateExpandFanout efLoanOf efSymOf idGenDecl.tyParams θ
      (id_Ω_exit.eraseIdent (.unnamed 0))).get? id = some v) :
    (id = .var "ret" ∧ v = substGValExpandPath efLoanOf efSymOf θ (.symB 0 (.tvar 0))) ∨
    (id = .var "x" ∧ v = substGValExpandPath efLoanOf efSymOf θ (.bot (.tvar 0))) := by
  rw [substGStateExpandFanout_lookupIdent?] at h
  cases hlk : (id_Ω_exit.eraseIdent (.unnamed 0)).lookupIdent? id with
  | none => rw [hlk] at h; cases h
  | some gv =>
    rw [hlk] at h; cases h
    rcases id_Ω_er_lookupIdent?_cases hlk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

private theorem id_Ω_er_c_substLoan_get?_cases (Ω_base : LLBCSharp.State)
    {v_ret v_x : LLBCSharp.Val} (ℓ_new ℓ_old : LLBC.Loan)
    (hbase : ∀ id v, Ω_base.get? id = some v → (id = .var "ret" ∧ v = v_ret) ∨ (id = .var "x" ∧ v = v_x))
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (h : (Ω_base.substLoan ℓ_new ℓ_old).get? id = some v) :
    (id = .var "ret" ∧ v = v_ret.substLoan ℓ_new ℓ_old) ∨
    (id = .var "x" ∧ v = v_x.substLoan ℓ_new ℓ_old) := by
  change (Ω_base.substLoan ℓ_new ℓ_old) id = some v at h
  rw [LLBCSharp.State.substLoan_apply] at h
  cases hlk : Ω_base.get? id with
  | none => change _ = none at hlk; rw [hlk] at h; cases h
  | some cv =>
    change _ = some cv at hlk; rw [hlk] at h; cases h
    rcases hbase id cv hlk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

local macro "step_wp_itree_wp" : tactic =>
  `(tactic| ((conv => arg 2; arg 3; norm_itree_lhs); try wp_pures))

/-! ## Section 1: `id_same_mut_pair_adequate` (`id<(&'2 mut Int, &'2 mut Int)>`) -/

def idSameMutPairSafeDecl : SafeFunDecl :=
  let ty : LLBC.Ty := .pair (.refMut 2 .int) (.refMut 2 .int)
  { decl :=
      { name := "id"
        regions := [2]
        params := [("x", ty)]
        locals := []
        retVar := "ret"
        retTy := ty
        body := .seq (.assign (.var "ret" ty) (.op (.move (.var "x" ty)))) .ret }
    remSlotTys := []
    remEdgeSlotTys := [] }

theorem idSameMutPairSafeDecl_wf :
    funDeclNestedSigWF idSameMutPairSafeDecl.toSymbolicFunDecl = true := by decide

private theorem idSameMutPair_exit_valid :
    GenDerivFlatExitValidExpandFanout efLoanOf efSymOf idFinalHint θ_sameMutPair
      idGenDeriv.hinitOfEF idGenDeriv.hexitOfEF := by
  intro p hp hret
  simp only [GenDeriv.SOfEF, GenDeriv.hinitOfEF, idGenDeriv] at hp ⊢
  simp only [List.mem_singleton] at hp; subst hp
  dsimp only [pickFinalRetEF, pickFinalEF]
  rw [idFinalHint_exit]
  refine ⟨rfl, ?_,
    fun σ pt => id_Ω_exit_freshLoan _,
    fun σ pt => id_Ω_exit_freshSym (efSymOf_ge σ pt),
    fun σ pt => idFinalState_freshLoan _,
    fun σ pt => idFinalState_freshSym (efSymOf_ge σ pt)⟩
  dsimp only [finalSymRelOfEF, idFinal, StateRelGen.validTopExpandFanout,
    StateRelGen.validForConcreteExpandFanout, StateRelGen.validToAbsNonNestedExpandFanout]
  refine ⟨⟨trivial, trivial, trivial⟩, ⟨⟨trivial, trivial, fun _ h => by cases h⟩, ?_, ?_⟩,
    ⟨by (conv => whnf); trivial, trivial, trivial⟩⟩
  · right
    refine ⟨by decide, efLoanOf_inj, efSymOf_inj,
      fun pt => id_Ω_er_freshLoan _,
      fun pt => id_Ω_er_freshLoan _,
      fun pt => id_Ω_er_freshSym (efSymOf_ge 0 pt),
      fun pt => id_Ω_er_freshSym (efSymOf_ge 2 pt),
      fun σ₀ pt _ => by
        have hge := efSymOf_ge σ₀ pt
        dsimp only [LLBCSharp.SymId] at hge ⊢; omega, ?_⟩
    dsimp only [refMutPathsEF, validSubstSymBLoanFoldEF, substGTySym, θ_sameMutPair]
    refine ⟨freshLoan_of_2vars (fun _ _ => id_Ω_er_c_get?_cases θ_sameMutPair) rfl,
      validSubstLoan_mut_of_2vars (fun _ _ => id_Ω_er_c_get?_cases θ_sameMutPair) rfl,
      freshLoan_of_2vars (fun _ _ => id_Ω_er_c_substLoan_get?_cases _ _ _
        (fun _ _ => id_Ω_er_c_get?_cases θ_sameMutPair)) rfl,
      validSubstLoan_mut_of_2vars (fun _ _ => id_Ω_er_c_substLoan_get?_cases _ _ _
        (fun _ _ => id_Ω_er_c_get?_cases θ_sameMutPair)) rfl,
      trivial⟩
  · intro idx A_c hA
    exact (by decide : ∀ B ∈ _,
      B.pendingProjLoansData.Nodup ∧ B.pendingProjBorrowsData.Nodup)
      A_c (List.mem_of_find?_eq_some hA)

noncomputable def idSameMutPairSem (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  synthGenFnSemFlatExpandFanout efLoanOf efSymOf
    (noReorgHintEF idGenDecl.tyParams) (noRelHintEF idGenDecl.tyParams)
    prog fnEnv θ_sameMutPair [] [] idGenDeriv idFinalHint

noncomputable def f_sem_id_same_mut_pair : FnSem EmptyE :=
  idSameMutPairSem [] (fun _ => none)

theorem idSameMutPair_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv idSameMutPairSafeDecl.toSymbolicFunDecl
      f_sem_id_same_mut_pair := by
  change BorrowChecksSafeNested prog fnEnv
    (substGFunDecl θ_sameMutPair idGenDecl [] []).toSymbolicFunDecl
    (synthGenFnSemFlatExpandFanout efLoanOf efSymOf
      (noReorgHintEF idGenDecl.tyParams) (noRelHintEF idGenDecl.tyParams)
      prog fnEnv θ_sameMutPair [] [] idGenDeriv idFinalHint)
  exact borrowChecksSafeNested_of_genDeriv_flat_expand_fanout_with
    efLoanOf efSymOf _ _ prog fnEnv θ_sameMutPair [] []
    efLoanOf_inj efSymOf_inj (idWF_of_bool θ_sameMutPair (by decide) (by decide) (by decide))
    idGenDeriv idFinalHint
    (fun σ pt => id_Ω₀_freshLoan _)
    (fun σ pt => id_Ω₀_freshSym (efSymOf_ge σ pt))
    (id_eval_valid_ef θ_sameMutPair) idSameMutPair_exit_valid

private abbrev id_same_Ω_mid : LLBCSharp.State :=
  applySubstSymBLoanFoldEF efLoanOf 2 0
    (substGStateExpandFanout efLoanOf efSymOf idGenDecl.tyParams
      θ_sameMutPair (id_Ω_exit.eraseIdent (LLBCSharp.Ident.unnamed 0)))
    [[false], [true]]

private theorem id_same_ret_get_eq₁ :
    Std.DTreeMap.Internal.Impl.Const.get?
      (@Std.DTreeMap.filterMap LLBCSharp.Ident (fun _ => LLBCSharp.Val) (fun _ => LLBCSharp.Val) compare
        (fun _ v => some (LLBCSharp.Val.substLoan (efLoanOf 2 [true]) (efLoanOf 0 [true]) v))
        (@Std.DTreeMap.filterMap LLBCSharp.Ident (fun _ => LLBCSharp.Val) (fun _ => LLBCSharp.Val) compare
          (fun _ v => some (LLBCSharp.Val.substLoan (efLoanOf 2 [false]) (efLoanOf 0 [false]) v))
          (@Std.DTreeMap.Const.alter LLBCSharp.Ident compare LLBCSharp.Val
            (@Std.DTreeMap.Const.alter LLBCSharp.Ident compare LLBCSharp.Val
              (@Std.DTreeMap.empty LLBCSharp.Ident (fun _ => LLBCSharp.Val) compare)
              (LLBCSharp.Ident.var "ret") fun _ =>
              some (substGValExpandPath efLoanOf efSymOf θ_sameMutPair (GVal.symB 0 (GTy.tvar 0))))
            (LLBCSharp.Ident.var "x") fun _ =>
            some (substGValExpandPath efLoanOf efSymOf θ_sameMutPair (GVal.bot (GTy.tvar 0)))))).inner
      (LLBCSharp.Ident.var "ret") =
      some (.pair (.borrowMut 112 (.sym 105 .int)) (.borrowMut 118 (.sym 109 .int))) := by
  change Std.DTreeMap.Const.get? _ _ = _
  simp only [Std.DTreeMap.Const.get?_filterMap, Std.DTreeMap.Const.get?_alter]
  decide

private theorem id_same_ret_get_eq₂ :
    ((id_same_Ω_mid.update
      ((substGHoleFanout (GHole.inVar (LLBCSharp.Ident.var "ret") GHole.hole)).step
        LLBCSharp.ValStep.fst)
      (expandSymBVal efLoanOf efSymOf 2 [false]
        (toSymbolicTy (LLBC.Ty.refMut 2 LLBC.Ty.int)))).getD id_same_Ω_mid).get?
      (LLBCSharp.Ident.var "ret") =
      some (.pair (.borrowMut 112 (.sym 112 .int)) (.borrowMut 118 (.sym 109 .int))) := by
  have h1 : id_same_Ω_mid.get? (LLBCSharp.Ident.var "ret") =
      some (.pair (.borrowMut 112 (.sym 105 .int)) (.borrowMut 118 (.sym 109 .int))) :=
    id_same_ret_get_eq₁
  have hupd : id_same_Ω_mid.update
      ((substGHoleFanout (GHole.inVar (LLBCSharp.Ident.var "ret") GHole.hole)).step
        LLBCSharp.ValStep.fst)
      (expandSymBVal efLoanOf efSymOf 2 [false]
        (toSymbolicTy (LLBC.Ty.refMut 2 LLBC.Ty.int))) =
      some (id_same_Ω_mid.set (LLBCSharp.Ident.var "ret")
        (.pair (.borrowMut 112 (.sym 112 .int)) (.borrowMut 118 (.sym 109 .int)))) := by
    have hlook : id_same_Ω_mid.lookup (LLBCSharp.Hole.id (LLBCSharp.Ident.var "ret")) =
        some (.pair (.borrowMut 112 (.sym 105 .int)) (.borrowMut 118 (.sym 109 .int))) := h1
    dsimp only [substGHoleFanout, substGValHole, LLBCSharp.State.update]
    rw [hlook]
    dsimp only [LLBCSharp.State.update]
    rfl
  rw [hupd, Option.getD_some]
  change (id_same_Ω_mid.set (LLBCSharp.Ident.var "ret")
    (.pair (.borrowMut 112 (.sym 112 .int)) (.borrowMut 118 (.sym 109 .int))))
    (LLBCSharp.Ident.var "ret") = _
  simp [LLBCSharp.State.set_apply]

theorem idSameMutPair_wp_spec [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (v₀ v₁ : Int) :
    ⊢@{IProp LLBC.Iris.LLBCS}
      wpPure ⊤ (f_sem_id_same_mut_pair [.pair (.lit (.int v₀)) (.lit (.int v₁))]) (fun r => iprop(
        ⌜r.1 = .pair (.lit (.int v₀)) (.lit (.int v₁))⌝ ∗
        ∃ b₂, ⌜r.2 = [b₂]⌝ ∗
          (∀ (z₀ z₁ : Int), wpPure ⊤ (b₂ [.lit (.int z₀), .lit (.int z₁)])
            (fun outs => iprop(⌜outs = [.lit (.int z₀), .lit (.int z₁)]⌝))))) := by
  istart
  unfold wpPure f_sem_id_same_mut_pair idSameMutPairSem synthGenFnSemFlatExpandFanout
  conv => arg 2; arg 3; norm_itree_lhs
  rw [id_same_ret_get_eq₁]
  conv => arg 2; arg 3; norm_itree_lhs
  have h2 := id_same_ret_get_eq₂
  change Quot.lift (fun m => Std.DTreeMap.Const.get? m (LLBCSharp.Ident.var "ret")) _
      ((id_same_Ω_mid.update
        ((substGHoleFanout (GHole.inVar (LLBCSharp.Ident.var "ret") GHole.hole)).step
          LLBCSharp.ValStep.fst)
        (expandSymBVal efLoanOf efSymOf 2 [false]
          (toSymbolicTy (LLBC.Ty.refMut 2 LLBC.Ty.int)))).getD id_same_Ω_mid).env.inner.inner = _ at h2
  rw [h2]
  conv => arg 2; arg 3; norm_itree_lhs
  try wp_val
  imodintro
  isplitl []
  · ipureintro; trivial
  iexists _
  isplitl []
  · ipureintro; rfl
  iintro %z₀ %z₁
  conv => arg 2; arg 3; norm_itree_lhs
  try wp_val

def mainIdSameMutPairDecl : LLBC.FunDecl :=
  let ty : LLBC.Ty := .pair (.refMut 2 .int) (.refMut 2 .int)
  let (x, y) := (Var.of "x" .int, Var.of "y" .int)
  let (rx, ry) := (Var.of "rx" (.refMut 2 .int), Var.of "ry" (.refMut 2 .int))
  let (pr, res) := (Var.of "pr" ty, Var.of "res" ty)
  let (c1, c2, s, ret) := (Var.of "c1" .bool, Var.of "c2" .bool, Var.of "s" .int, Var.of "ret" .int)
  { name := "main_id_same_mut_pair"
    regions := [2]
    params := []
    locals := [x.decl, y.decl, rx.decl, ry.decl, pr.decl, res.decl, c1.decl, c2.decl, s.decl]
    retVar := ret
    retTy := .int
    body := seq [
      x.assign_to (i 10), y.assign_to (i 20),
      rx.assign_to (x.borrowed Mut), ry.assign_to (y.borrowed Mut),
      pr.assign_to (p rx.moved ry.moved),
      call res "id" [pr.moved],
      (res.toPlace.proj .fst).deref.assign_to (i 100),
      (res.toPlace.proj .snd).deref.assign_to (i 200),
      c1.assign_to (x.copied.eq (i 100)), assert_ c1.copied,
      c2.assign_to (y.copied.eq (i 200)), assert_ c2.copied,
      s.assign_to (x.copied.add y.copied),
      ret.assign_to s.moved,
      .ret
    ] }

def mainIdSameMutPairProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [idSameMutPairSafeDecl, SafeFunDecl.ofDecl mainIdSameMutPairDecl]

def mainIdSameMutPairSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainIdSameMutPairProg fnEnv
    (SafeFunDecl.ofDecl mainIdSameMutPairDecl).toSymbolicFunDecl 200).get rfl

theorem mainIdSameMutPair_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainIdSameMutPairProg fnEnv
      (SafeFunDecl.ofDecl mainIdSameMutPairDecl).toSymbolicFunDecl (mainIdSameMutPairSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

private theorem mainIdSameMutPair_wp (f_sem_id : FnSem EmptyE)
    (hwp_id : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (v₀ v₁ : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_id [.pair (.lit (.int v₀)) (.lit (.int v₁))]) (fun r => iprop(
          ⌜r.1 = .pair (.lit (.int v₀)) (.lit (.int v₁))⌝ ∗
          ∃ b₂, ⌜r.2 = [b₂]⌝ ∗
            (∀ (z₀ z₁ : Int), wpPure ⊤ (b₂ [.lit (.int z₀), .lit (.int z₁)])
              (fun outs => iprop(⌜outs = [.lit (.int z₀), .lit (.int z₁)]⌝))))))
    [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] :
    ⊢@{IProp LLBC.Iris.LLBCS}
      ITree.Iris.wp MagicSpecs.empty ⊤
        (mainIdSameMutPairSem (fun nm => if nm == "id" then some f_sem_id else none) [])
        (fun r => iprop(⌜r.1 = .lit (.int 300)⌝)) := by
  istart
  unfold mainIdSameMutPairSem
  conv => arg 2; arg 3; congr; · cbv
  dsimp only [Option.get]
  step_wp_itree_wp
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(⌜r.1 = .pair (.lit (.int 10)) (.lit (.int 20))⌝ ∗
      ∃ b₂, ⌜r.2 = [b₂]⌝ ∗
        (∀ (z₀ z₁ : Int), wpPure ⊤ (b₂ [.lit (.int z₀), .lit (.int z₁)])
          (fun outs => iprop(⌜outs = [.lit (.int z₀), .lit (.int z₁)]⌝))))))
  · iintro %res ⟨%hres, %b₂, %hbacks, Hb₂⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks
    step_wp_itree_wp
    wp_bind
    ispecialize Hb₂ $$ %(100 : Int) %(200 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 100), .lit (.int 200)]⌝))) $$ [] Hb₂
    iintro %outs₂ %houts₂
    subst houts₂
    step_wp_itree_wp
  · iapply (hwp_id 10 20)

theorem id_same_mut_pair_adequate :
    let lp := multiCallerLinkedProg idSameMutPairSafeDecl mainIdSameMutPairDecl
      f_sem_id_same_mut_pair
      (mainIdSameMutPairSem (fun nm => if nm == "id" then some f_sem_id_same_mut_pair else none))
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_same_mut_pair" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 300)]) :=
  multiCaller_adequate_of_wp idSameMutPairSafeDecl mainIdSameMutPairDecl
    f_sem_id_same_mut_pair mainIdSameMutPairSem 300
    idSameMutPairSafeDecl_wf (by decide) (by decide) (by decide)
    (idSameMutPair_borrowChecksSafeNested _ _)
    (mainIdSameMutPair_borrowChecksSafeNested _)
    (hwp := fun [_] => mainIdSameMutPair_wp f_sem_id_same_mut_pair
      (fun [_] v₀ v₁ => idSameMutPair_wp_spec v₀ v₁))

/-! ## Section 2: `id_rep_mut_triple_adequate` (`id<((&'2 mut Int, &'3 mut Int), &'2 mut Int)>`) -/

def idRepMutTripleSafeDecl : SafeFunDecl :=
  let ty : LLBC.Ty := .pair (.pair (.refMut 2 .int) (.refMut 3 .int)) (.refMut 2 .int)
  { decl :=
      { name := "id"
        regions := [2, 3]
        params := [("x", ty)]
        locals := []
        retVar := "ret"
        retTy := ty
        body := .seq (.assign (.var "ret" ty) (.op (.move (.var "x" ty)))) .ret }
    remSlotTys := []
    remEdgeSlotTys := [] }

theorem idRepMutTripleSafeDecl_wf :
    funDeclNestedSigWF idRepMutTripleSafeDecl.toSymbolicFunDecl = true := by decide

private theorem idRepMutTriple_exit_valid :
    GenDerivFlatExitValidExpandFanout efLoanOf efSymOf idFinalHint θ_repMutTriple
      idGenDeriv.hinitOfEF idGenDeriv.hexitOfEF := by
  intro p hp hret
  simp only [GenDeriv.SOfEF, GenDeriv.hinitOfEF, idGenDeriv] at hp ⊢
  simp only [List.mem_singleton] at hp; subst hp
  dsimp only [pickFinalRetEF, pickFinalEF]
  rw [idFinalHint_exit]
  refine ⟨rfl, ?_,
    fun σ pt => id_Ω_exit_freshLoan _,
    fun σ pt => id_Ω_exit_freshSym (efSymOf_ge σ pt),
    fun σ pt => idFinalState_freshLoan _,
    fun σ pt => idFinalState_freshSym (efSymOf_ge σ pt)⟩
  dsimp only [finalSymRelOfEF, idFinal, StateRelGen.validTopExpandFanout,
    StateRelGen.validForConcreteExpandFanout, StateRelGen.validToAbsNonNestedExpandFanout]
  refine ⟨⟨trivial, trivial, trivial⟩, ⟨⟨trivial, trivial, fun _ h => by cases h⟩, ?_, ?_⟩,
    ⟨by (conv => whnf); trivial, trivial, trivial⟩⟩
  · right
    refine ⟨by decide, efLoanOf_inj, efSymOf_inj,
      fun pt => id_Ω_er_freshLoan _,
      fun pt => id_Ω_er_freshLoan _,
      fun pt => id_Ω_er_freshSym (efSymOf_ge 0 pt),
      fun pt => id_Ω_er_freshSym (efSymOf_ge 2 pt),
      fun σ₀ pt _ => by
        have hge := efSymOf_ge σ₀ pt
        dsimp only [LLBCSharp.SymId] at hge ⊢; omega, ?_⟩
    dsimp only [refMutPathsEF, validSubstSymBLoanFoldEF, substGTySym, θ_repMutTriple]
    refine ⟨freshLoan_of_2vars (fun _ _ => id_Ω_er_c_get?_cases θ_repMutTriple) rfl,
      validSubstLoan_mut_of_2vars (fun _ _ => id_Ω_er_c_get?_cases θ_repMutTriple) rfl,
      freshLoan_of_2vars (fun _ _ => id_Ω_er_c_substLoan_get?_cases _ _ _
        (fun _ _ => id_Ω_er_c_get?_cases θ_repMutTriple)) rfl,
      validSubstLoan_mut_of_2vars (fun _ _ => id_Ω_er_c_substLoan_get?_cases _ _ _
        (fun _ _ => id_Ω_er_c_get?_cases θ_repMutTriple)) rfl,
      freshLoan_of_2vars (fun _ _ => id_Ω_er_c_substLoan_get?_cases _ _ _
        (fun _ _ => id_Ω_er_c_substLoan_get?_cases _ _ _
          (fun _ _ => id_Ω_er_c_get?_cases θ_repMutTriple))) rfl,
      validSubstLoan_mut_of_2vars (fun _ _ => id_Ω_er_c_substLoan_get?_cases _ _ _
        (fun _ _ => id_Ω_er_c_substLoan_get?_cases _ _ _
          (fun _ _ => id_Ω_er_c_get?_cases θ_repMutTriple))) rfl,
      trivial⟩
  · intro idx A_c hA
    exact (by decide : ∀ B ∈ _,
      B.pendingProjLoansData.Nodup ∧ B.pendingProjBorrowsData.Nodup)
      A_c (List.mem_of_find?_eq_some hA)

noncomputable def idRepMutTripleSem (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  synthGenFnSemFlatExpandFanout efLoanOf efSymOf
    (noReorgHintEF idGenDecl.tyParams) (noRelHintEF idGenDecl.tyParams)
    prog fnEnv θ_repMutTriple [] [] idGenDeriv idFinalHint

noncomputable def f_sem_id_rep_mut_triple : FnSem EmptyE :=
  idRepMutTripleSem [] (fun _ => none)

theorem idRepMutTriple_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv idRepMutTripleSafeDecl.toSymbolicFunDecl
      f_sem_id_rep_mut_triple := by
  change BorrowChecksSafeNested prog fnEnv
    (substGFunDecl θ_repMutTriple idGenDecl [] []).toSymbolicFunDecl
    (synthGenFnSemFlatExpandFanout efLoanOf efSymOf
      (noReorgHintEF idGenDecl.tyParams) (noRelHintEF idGenDecl.tyParams)
      prog fnEnv θ_repMutTriple [] [] idGenDeriv idFinalHint)
  exact borrowChecksSafeNested_of_genDeriv_flat_expand_fanout_with
    efLoanOf efSymOf _ _ prog fnEnv θ_repMutTriple [] []
    efLoanOf_inj efSymOf_inj (idWF_of_bool θ_repMutTriple (by decide) (by decide) (by decide))
    idGenDeriv idFinalHint
    (fun σ pt => id_Ω₀_freshLoan _)
    (fun σ pt => id_Ω₀_freshSym (efSymOf_ge σ pt))
    (id_eval_valid_ef θ_repMutTriple) idRepMutTriple_exit_valid

private abbrev id_rep_Ω_mid : LLBCSharp.State :=
  applySubstSymBLoanFoldEF efLoanOf 2 0
    (substGStateExpandFanout efLoanOf efSymOf idGenDecl.tyParams
      θ_repMutTriple (id_Ω_exit.eraseIdent (LLBCSharp.Ident.unnamed 0)))
    [[false, false], [false, true], [true]]

private theorem id_rep_ret_get_eq₁ :
    Std.DTreeMap.Internal.Impl.Const.get?
      (@Std.DTreeMap.filterMap LLBCSharp.Ident (fun _ => LLBCSharp.Val) (fun _ => LLBCSharp.Val) compare
        (fun _ v => some (LLBCSharp.Val.substLoan (efLoanOf 2 [true]) (efLoanOf 0 [true]) v))
        (@Std.DTreeMap.filterMap LLBCSharp.Ident (fun _ => LLBCSharp.Val) (fun _ => LLBCSharp.Val) compare
          (fun _ v => some (LLBCSharp.Val.substLoan (efLoanOf 2 [false, true]) (efLoanOf 0 [false, true]) v))
          (@Std.DTreeMap.filterMap LLBCSharp.Ident (fun _ => LLBCSharp.Val) (fun _ => LLBCSharp.Val) compare
            (fun _ v => some (LLBCSharp.Val.substLoan (efLoanOf 2 [false, false]) (efLoanOf 0 [false, false]) v))
            (@Std.DTreeMap.Const.alter LLBCSharp.Ident compare LLBCSharp.Val
              (@Std.DTreeMap.Const.alter LLBCSharp.Ident compare LLBCSharp.Val
                (@Std.DTreeMap.empty LLBCSharp.Ident (fun _ => LLBCSharp.Val) compare)
                (LLBCSharp.Ident.var "ret") fun _ =>
                some (substGValExpandPath efLoanOf efSymOf θ_repMutTriple (GVal.symB 0 (GTy.tvar 0))))
              (LLBCSharp.Ident.var "x") fun _ =>
              some (substGValExpandPath efLoanOf efSymOf θ_repMutTriple (GVal.bot (GTy.tvar 0))))))).inner
      (LLBCSharp.Ident.var "ret") =
      some (LLBCSharp.Val.substLoan (efLoanOf 2 [true]) (efLoanOf 0 [true])
        (LLBCSharp.Val.substLoan (efLoanOf 2 [false, true]) (efLoanOf 0 [false, true])
          (LLBCSharp.Val.substLoan (efLoanOf 2 [false, false]) (efLoanOf 0 [false, false])
            (substGValExpandPath efLoanOf efSymOf θ_repMutTriple (GVal.symB 0 (GTy.tvar 0)))))) := by
  change Std.DTreeMap.Const.get? _ _ = _
  simp only [Std.DTreeMap.Const.get?_filterMap, Std.DTreeMap.Const.get?_alter]
  rfl

private theorem id_rep_ret_val_eq :
    LLBCSharp.Val.substLoan (efLoanOf 2 [true]) (efLoanOf 0 [true])
      (LLBCSharp.Val.substLoan (efLoanOf 2 [false, true]) (efLoanOf 0 [false, true])
        (LLBCSharp.Val.substLoan (efLoanOf 2 [false, false]) (efLoanOf 0 [false, false])
          (substGValExpandPath efLoanOf efSymOf θ_repMutTriple (GVal.symB 0 (GTy.tvar 0))))) =
      .pair
        (.pair (.borrowMut (efLoanOf 2 [false, false]) (.sym (efSymOf 0 [false, false]) .int))
               (.borrowMut (efLoanOf 2 [false, true]) (.sym (efSymOf 0 [false, true]) .int)))
        (.borrowMut (efLoanOf 2 [true]) (.sym (efSymOf 0 [true]) .int)) := by
  decide

private theorem id_rep_ret_get_eq₁' :
    id_rep_Ω_mid.get? (LLBCSharp.Ident.var "ret") =
      some (.pair
        (.pair (.borrowMut (efLoanOf 2 [false, false]) (.sym (efSymOf 0 [false, false]) .int))
               (.borrowMut (efLoanOf 2 [false, true]) (.sym (efSymOf 0 [false, true]) .int)))
        (.borrowMut (efLoanOf 2 [true]) (.sym (efSymOf 0 [true]) .int))) :=
  id_rep_ret_get_eq₁.trans (congrArg some id_rep_ret_val_eq)

private theorem id_rep_ret_get_eq₂ :
    let Ω₂ := (id_rep_Ω_mid.update
      (((substGHoleFanout (GHole.inVar (LLBCSharp.Ident.var "ret") GHole.hole)).step
        LLBCSharp.ValStep.fst).step LLBCSharp.ValStep.fst)
      (expandSymBVal efLoanOf efSymOf 2 [false, false]
        (toSymbolicTy (LLBC.Ty.refMut 2 LLBC.Ty.int)))).getD id_rep_Ω_mid
    Ω₂.get? (LLBCSharp.Ident.var "ret") =
      some (.pair
        (.pair (.borrowMut (efLoanOf 2 [false, false]) (.sym (efSymOf 2 [false, false]) .int))
               (.borrowMut (efLoanOf 2 [false, true]) (.sym (efSymOf 0 [false, true]) .int)))
        (.borrowMut (efLoanOf 2 [true]) (.sym (efSymOf 0 [true]) .int))) := by
  have h1 := id_rep_ret_get_eq₁'
  have hupd : id_rep_Ω_mid.update
      (((substGHoleFanout (GHole.inVar (LLBCSharp.Ident.var "ret") GHole.hole)).step
        LLBCSharp.ValStep.fst).step LLBCSharp.ValStep.fst)
      (expandSymBVal efLoanOf efSymOf 2 [false, false]
        (toSymbolicTy (LLBC.Ty.refMut 2 LLBC.Ty.int))) =
      some (id_rep_Ω_mid.set (LLBCSharp.Ident.var "ret")
        (.pair
          (.pair (.borrowMut (efLoanOf 2 [false, false]) (.sym (efSymOf 2 [false, false]) .int))
                 (.borrowMut (efLoanOf 2 [false, true]) (.sym (efSymOf 0 [false, true]) .int)))
          (.borrowMut (efLoanOf 2 [true]) (.sym (efSymOf 0 [true]) .int)))) := by
    dsimp only [substGHoleFanout, substGValHole, LLBCSharp.State.update, LLBCSharp.State.lookup]
    rw [h1]
    rfl
  dsimp only
  rw [hupd, Option.getD_some]
  change (id_rep_Ω_mid.set (LLBCSharp.Ident.var "ret") _ (LLBCSharp.Ident.var "ret")) = _
  simp [LLBCSharp.State.set_apply]

private theorem id_rep_ret_get_eq_fst :
    let Ω_f := (id_rep_Ω_mid.update
      ((substGHoleFanout (GHole.inVar (LLBCSharp.Ident.var "ret") GHole.hole)).step
        LLBCSharp.ValStep.fst)
      (expandSymBVal efLoanOf efSymOf 2 [false]
        (toSymbolicTy ((LLBC.Ty.refMut 2 LLBC.Ty.int).pair (LLBC.Ty.refMut 3 LLBC.Ty.int))))).getD id_rep_Ω_mid
    Ω_f.get? (LLBCSharp.Ident.var "ret") =
      some (.pair
        (.pair (.borrowMut (efLoanOf 2 [false, false]) (.sym (efSymOf 2 [false, false]) .int))
               (.borrowMut (efLoanOf 2 [false, true]) (.sym (efSymOf 2 [false, true]) .int)))
        (.borrowMut (efLoanOf 2 [true]) (.sym (efSymOf 0 [true]) .int))) := by
  have h1 := id_rep_ret_get_eq₁'
  have hupd : id_rep_Ω_mid.update
      ((substGHoleFanout (GHole.inVar (LLBCSharp.Ident.var "ret") GHole.hole)).step
        LLBCSharp.ValStep.fst)
      (expandSymBVal efLoanOf efSymOf 2 [false]
        (toSymbolicTy ((LLBC.Ty.refMut 2 LLBC.Ty.int).pair (LLBC.Ty.refMut 3 LLBC.Ty.int)))) =
      some (id_rep_Ω_mid.set (LLBCSharp.Ident.var "ret")
        (.pair
          (.pair (.borrowMut (efLoanOf 2 [false, false]) (.sym (efSymOf 2 [false, false]) .int))
                 (.borrowMut (efLoanOf 2 [false, true]) (.sym (efSymOf 2 [false, true]) .int)))
          (.borrowMut (efLoanOf 2 [true]) (.sym (efSymOf 0 [true]) .int)))) := by
    dsimp only [substGHoleFanout, substGValHole, LLBCSharp.State.update, LLBCSharp.State.lookup]
    rw [h1]
    rfl
  dsimp only
  rw [hupd, Option.getD_some]
  change (id_rep_Ω_mid.set (LLBCSharp.Ident.var "ret") _ (LLBCSharp.Ident.var "ret")) = _
  simp [LLBCSharp.State.set_apply]

theorem idRepMutTriple_wp_spec [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (v₀ v₁ v₂ : Int) :
    ⊢@{IProp LLBC.Iris.LLBCS}
      wpPure ⊤ (f_sem_id_rep_mut_triple [.pair (.pair (.lit (.int v₀)) (.lit (.int v₁))) (.lit (.int v₂))]) (fun r => iprop(
        ⌜r.1 = .pair (.pair (.lit (.int v₀)) (.lit (.int v₁))) (.lit (.int v₂))⌝ ∗
        ∃ b₂ b₃, ⌜r.2 = [b₂, b₃]⌝ ∗
          (∀ (z₀ z₂ : Int), wpPure ⊤ (b₂ [.lit (.int z₀), .lit (.int z₂)])
            (fun outs => iprop(⌜outs = [.lit (.int z₀), .lit (.int z₂)]⌝))) ∗
          (∀ (z₁ : Int), wpPure ⊤ (b₃ [.lit (.int z₁)])
            (fun outs => iprop(⌜outs = [.lit (.int z₁)]⌝))))) := by
  istart
  unfold wpPure f_sem_id_rep_mut_triple idRepMutTripleSem synthGenFnSemFlatExpandFanout
  conv => arg 2; arg 3; norm_itree_lhs
  rw [id_rep_ret_get_eq₁, id_rep_ret_val_eq]
  conv => arg 2; arg 3; norm_itree_lhs
  have h2 := id_rep_ret_get_eq₂
  dsimp only [LLBCSharp.State.get?] at h2
  change Quot.lift (fun m => Std.DTreeMap.Const.get? m (LLBCSharp.Ident.var "ret")) _ _ = _ at h2
  rw [h2]
  conv => arg 2; arg 3; norm_itree_lhs
  have h_fst := id_rep_ret_get_eq_fst
  dsimp only [LLBCSharp.State.get?] at h_fst
  change Quot.lift (fun m => Std.DTreeMap.Const.get? m (LLBCSharp.Ident.var "ret")) _ _ = _ at h_fst
  rw [h_fst]
  conv => arg 2; arg 3; norm_itree_lhs
  try wp_val
  imodintro
  isplitl []
  · ipureintro; trivial
  iexists _, _
  isplitl []
  · ipureintro; rfl
  isplitl []
  · iintro %z₀ %z₂
    conv => arg 2; arg 3; norm_itree_lhs
    try wp_val
  · iintro %z₁
    conv => arg 2; arg 3; norm_itree_lhs
    try wp_val

def mainIdRepMutTripleDecl : LLBC.FunDecl :=
  let innerTy : LLBC.Ty := .pair (.refMut 2 .int) (.refMut 3 .int)
  let ty : LLBC.Ty := .pair innerTy (.refMut 2 .int)
  let (x, y, z) := (Var.of "x" .int, Var.of "y" .int, Var.of "z" .int)
  let (rx, ry, rz) := (Var.of "rx" (.refMut 2 .int), Var.of "ry" (.refMut 3 .int), Var.of "rz" (.refMut 2 .int))
  let (p1, pr, res) := (Var.of "p1" innerTy, Var.of "pr" ty, Var.of "res" ty)
  let (chk, acc, ret) := (Var.of "chk" .bool, Var.of "acc" .int, Var.of "ret" .int)
  { name := "main_id_rep_mut_triple"
    regions := [2, 3]
    params := []
    locals := [x.decl, y.decl, z.decl, rx.decl, ry.decl, rz.decl, p1.decl, pr.decl, res.decl,
      chk.decl, acc.decl]
    retVar := ret
    retTy := .int
    body := seq [
      x.assign_to (i 1), y.assign_to (i 2), z.assign_to (i 3),
      rx.assign_to (x.borrowed Mut), ry.assign_to (y.borrowed Mut), rz.assign_to (z.borrowed Mut),
      p1.assign_to (p rx.moved ry.moved),
      pr.assign_to (p p1.moved rz.moved),
      call res "id" [pr.moved],
      ((res.toPlace.proj .fst).proj .fst).deref.assign_to (i 100),
      ((res.toPlace.proj .fst).proj .snd).deref.assign_to (i 200),
      (res.toPlace.proj .snd).deref.assign_to (i 300),
      chk.assign_to (x.copied.eq (i 100)), assert_ chk.copied,
      chk.assign_to (y.copied.eq (i 200)), assert_ chk.copied,
      chk.assign_to (z.copied.eq (i 300)), assert_ chk.copied,
      acc.assign_to (x.copied.add y.copied),
      ret.assign_to (acc.copied.add z.copied),
      .ret
    ] }

def mainIdRepMutTripleProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [idRepMutTripleSafeDecl, SafeFunDecl.ofDecl mainIdRepMutTripleDecl]

def mainIdRepMutTripleSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainIdRepMutTripleProg fnEnv
    (SafeFunDecl.ofDecl mainIdRepMutTripleDecl).toSymbolicFunDecl 200).get rfl

theorem mainIdRepMutTriple_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainIdRepMutTripleProg fnEnv
      (SafeFunDecl.ofDecl mainIdRepMutTripleDecl).toSymbolicFunDecl (mainIdRepMutTripleSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

private def mainIdRepMutTripleBody (f_sem_id : FnSem EmptyE) :
    ITree (BaseE ⊕ₑ EmptyE) (LLBC.DataVal × List (LLBCSharp.BackClosure EmptyE)) := by
  mk_multi_caller_body (mainIdRepMutTripleSem (fun nm => if nm == "id" then some f_sem_id else none) [])

private theorem mainIdRepMutTripleBody_eq (f_sem_id : FnSem EmptyE) :
    mainIdRepMutTripleSem (fun nm => if nm == "id" then some f_sem_id else none) [] =
      mainIdRepMutTripleBody f_sem_id := by
  rfl

private theorem mainIdRepMutTriple_wp (f_sem_id : FnSem EmptyE)
    (hwp_id : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (v₀ v₁ v₂ : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_id [.pair (.pair (.lit (.int v₀)) (.lit (.int v₁))) (.lit (.int v₂))]) (fun r => iprop(
          ⌜r.1 = .pair (.pair (.lit (.int v₀)) (.lit (.int v₁))) (.lit (.int v₂))⌝ ∗
          ∃ b₂ b₃, ⌜r.2 = [b₂, b₃]⌝ ∗
            (∀ (z₀ z₂ : Int), wpPure ⊤ (b₂ [.lit (.int z₀), .lit (.int z₂)])
              (fun outs => iprop(⌜outs = [.lit (.int z₀), .lit (.int z₂)]⌝))) ∗
            (∀ (z₁ : Int), wpPure ⊤ (b₃ [.lit (.int z₁)])
              (fun outs => iprop(⌜outs = [.lit (.int z₁)]⌝))))))
    [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] :
    ⊢@{IProp LLBC.Iris.LLBCS}
      ITree.Iris.wp MagicSpecs.empty ⊤
        (mainIdRepMutTripleSem (fun nm => if nm == "id" then some f_sem_id else none) [])
        (fun r => iprop(⌜r.1 = .lit (.int 600)⌝)) := by
  istart
  rw [mainIdRepMutTripleBody_eq f_sem_id]
  dsimp only [mainIdRepMutTripleBody]
  step_wp_itree_wp
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(
      ⌜r.1 = .pair (.pair (.lit (.int 1)) (.lit (.int 2))) (.lit (.int 3))⌝ ∗
      ∃ b₂ b₃, ⌜r.2 = [b₂, b₃]⌝ ∗
        (∀ (z₀ z₂ : Int), wpPure ⊤ (b₂ [.lit (.int z₀), .lit (.int z₂)])
          (fun outs => iprop(⌜outs = [.lit (.int z₀), .lit (.int z₂)]⌝))) ∗
        (∀ (z₁ : Int), wpPure ⊤ (b₃ [.lit (.int z₁)])
          (fun outs => iprop(⌜outs = [.lit (.int z₁)]⌝))))))
  · iintro %res ⟨%hres, %b₂, %b₃, %hbacks, Hb₂, Hb₃⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks
    step_wp_itree_wp
    wp_bind
    ispecialize Hb₂ $$ %(100 : Int) %(300 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 100), .lit (.int 300)]⌝))) $$ [Hb₃] Hb₂
    iintro %outs₂ %houts₂
    subst houts₂
    step_wp_itree_wp
    wp_bind
    ispecialize Hb₃ $$ %(200 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 200)]⌝))) $$ [] Hb₃
    iintro %outs₃ %houts₃
    subst houts₃
    step_wp_itree_wp
  · iapply (hwp_id 1 2 3)

theorem id_rep_mut_triple_adequate :
    let lp := multiCallerLinkedProg idRepMutTripleSafeDecl mainIdRepMutTripleDecl
      f_sem_id_rep_mut_triple
      (mainIdRepMutTripleSem (fun nm => if nm == "id" then some f_sem_id_rep_mut_triple else none))
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_rep_mut_triple" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 600)]) :=
  multiCaller_adequate_of_wp idRepMutTripleSafeDecl mainIdRepMutTripleDecl
    f_sem_id_rep_mut_triple mainIdRepMutTripleSem 600
    idRepMutTripleSafeDecl_wf (by decide) (by decide) (by decide)
    (idRepMutTriple_borrowChecksSafeNested _ _)
    (mainIdRepMutTriple_borrowChecksSafeNested _)
    (hwp := fun [_] => mainIdRepMutTriple_wp f_sem_id_rep_mut_triple
      (fun [_] v₀ v₁ v₂ => idRepMutTriple_wp_spec v₀ v₁ v₂))

/-! ## Shared DAG Fanout Helpers (for `swap` and `choose` Sections 3–7) -/

private theorem length_ge_two_of_mem_ne {α : Type} {a b : α} {l : List α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : 2 ≤ l.length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with h | hb'
      · exact absurd h.symm hne
      · have := List.length_pos_of_mem hb'; simp; omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have := List.length_pos_of_mem ha'; simp; omega
      · have := ih ha' hb'; simp; omega

private theorem concrete_state_validSubstLoan_mut_fanout {Ω : LLBCSharp.State} {ℓ : LLBC.Loan}
    (hlm : Ω.hasLoanMut ℓ = true := by decide)
    (h1 : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).all
      (fun p => decide (p.2.countBorrowMut ℓ ≤ 1)) = true := by decide)
    (h2 : ((Iris.Std.FiniteMap.toList (M := StateF) Ω.env).filter
      (fun p => p.2.containsBorrowMut ℓ)).length ≤ 1 := by decide)
    (h3 : Ω.absCountBorrowMut ℓ = 0 := by decide)
    (hls : Ω.hasLoanShr ℓ = false := by decide)
    (hbs : Ω.hasBorrowShrRes ℓ = false := by decide) :
    Ω.ValidSubstLoan ℓ := by
  left
  have hclm : Ω.containsLoanMut ℓ := by
    simp only [LLBCSharp.State.hasLoanMut, Bool.or_eq_true, List.any_eq_true] at hlm
    rcases hlm with ⟨⟨id, v⟩, hmem, hlm⟩ | ⟨A, hA, hlm⟩
    · exact Or.inl ⟨id, v,
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem,
        hlm⟩
    · exact Or.inr ⟨A, hA, hlm⟩
  refine ⟨hclm, ⟨?_, ?_, by omega, ?_⟩,
    LLBCSharp.State.not_containsLoanShr_of_hasLoanShr_false hls,
    LLBCSharp.State.not_containsBorrowShrRes_of_hasBorrowShrRes_false hbs⟩
  · intro id v hget
    have hmem := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
    rw [List.all_eq_true] at h1
    simpa [decide_eq_true_eq] using h1 (id, v) hmem
  · intro id₁ id₂ v₁ v₂ hne hg₁ hg₂ hb₁
    cases hb₂ : v₂.containsBorrowMut ℓ with
    | false => rfl
    | true =>
      have hm₁ : (id₁, v₁) ∈ (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).filter
          (fun p => p.2.containsBorrowMut ℓ) :=
        List.mem_filter.mpr
          ⟨(Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id₁) (v := v₁)).mpr hg₁, hb₁⟩
      have hm₂ : (id₂, v₂) ∈ (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).filter
          (fun p => p.2.containsBorrowMut ℓ) :=
        List.mem_filter.mpr
          ⟨(Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id₂) (v := v₂)).mpr hg₂, hb₂⟩
      have hge := length_ge_two_of_mem_ne hm₁ hm₂ (fun h => hne (congrArg Prod.fst h))
      omega
  · rintro ⟨_, hlt⟩; omega

private theorem mem_of_list_lookup {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β}
    {l : List (α × β)} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [List.lookup] at h
    split at h
    · rename_i hbeq
      simp only [Option.some.injEq] at h
      subst h
      have := beq_iff_eq.mp hbeq
      subst this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem dagSubstWF_fanout_single_tp0 {gfd : GFunDecl} {θ : TySubst}
    (outs : List LLBC.RegionVar)
    {rem : List (LLBC.RegionVar × List LLBC.Ty)}
    {remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty)}
    (htps : gfd.tyParams = [{ id := 0, implicitRegion := some 10, outlivesRegions := outs }])
    (hval : validTySubstMultiBool gfd.tyParams gfd.regions θ = true)
    (h1 : (∀ p ∈ gfd.params, SubstInitFinalDagFanout.tvarIn gfd.tyParams p.2 = true) ∧
      SubstInitFinalDagFanout.tvarIn gfd.tyParams gfd.retTy = true ∧
      (∀ p ∈ gfd.params, SubstInitFinalDagFanout.explicitRegsIn gfd.regions p.2 = true) ∧
      SubstInitFinalDagFanout.explicitRegsIn gfd.regions gfd.retTy = true ∧
      (∀ p ∈ gfd.params, SubstInitFinalDagFanout.gtyDagShapeOk gfd.tyParams p.2 = true) ∧
      SubstInitFinalDagFanout.gtyDagShapeOk gfd.tyParams gfd.retTy = true ∧
      (∀ p ∈ gfd.params, SubstInitFinalDagFanout.adtTyArgsNoBorrows gfd.tyParams p.2 = true) ∧
      SubstInitFinalDagFanout.adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true ∧
      SubstInitFinalDagFanout.explicitNotNestedInMut gfd = true ∧
      (∀ p ∈ gfd.params, SubstInitFinalDagFanout.tvarSymProjOk gfd.tyParams θ p.2 = true) ∧
      SubstInitFinalDagFanout.tvarSymProjOk gfd.tyParams θ gfd.retTy = true ∧
      gfd.outlives = [])
    (hnotin : 10 ∉ gfd.regions)
    (hout_dag : (LLBCSharp.toSymbolicTy (θ 0)).hasBorrows = true →
      ∀ rs ∈ outs, rs ∈ gfd.outerRegionsOfImplicit 10)
    (hdag : let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
      ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []) ∧
      LLBCSharp.wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = true ∧
      (fd.hasMutSignature = false → fd.remSlotTys = [] ∧ fd.remEdgeSlotTys = []) ∧
      fd.isStage1bNested2Sig = false) :
    FunDeclDagSubstWFFanout gfd θ rem remE := by
  refine ⟨validTySubstMultiBool_sound hval, by simp [htps], ?_, ?_, ?_, ?_,
    h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2,
    ?_, hdag.1, hdag.2.1, hdag.2.2.1, hdag.2.2.2⟩
  · intro tp htp _; rw [htps, List.mem_singleton] at htp; subst htp; exact ⟨10, rfl⟩
  · intro tp htp hnb; rw [htps, List.mem_singleton] at htp; subst htp; cases hnb
  · intro tp htp r_tp hr; rw [htps, List.mem_singleton] at htp; subst htp
    simp only [Option.some.injEq] at hr; subst hr; exact hnotin
  · intro tp htp tp' htp' hne; rw [htps, List.mem_singleton] at htp htp'
    subst htp; subst htp'; exact absurd rfl hne
  · intro tp htp _ r_tp hr hbor rs hrs; rw [htps, List.mem_singleton] at htp; subst htp
    simp only [Option.some.injEq] at hr; subst hr; exact hout_dag hbor rs hrs

local macro "solve_rel_valid_fanout" : tactic =>
  `(tactic| (
    try dsimp only [StateRelGen.validFanout]
    repeat' apply And.intro
    all_goals first
      | exact trivial
      | exact concrete_state_validSubstLoan_mut_fanout
      | (intro _idx A_c hA
         exact (by decide : ∀ B ∈ _,
           B.pendingProjLoansData.Nodup ∧ B.pendingProjBorrowsData.Nodup)
           A_c (List.mem_of_find?_eq_some hA))
      | (intro _ h; cases h)
      | rfl
      | decide))

local macro "solve_gty_bool" : tactic =>
  `(tactic| (
    try (intro a b hp
         first
         | (simp only [swapGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hp;
            rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩)
         | (simp only [chooseGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hp;
            rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩))
    all_goals simp [swapGenDecl, chooseGenDecl,
      SubstInitFinalDagFanout.tvarIn, SubstInitFinalDagFanout.tvarInList,
      SubstInitFinalDagFanout.explicitRegsIn, SubstInitFinalDagFanout.explicitRegsInList,
      SubstInitFinalDagFanout.adtTyArgsNoBorrows, SubstInitFinalDagFanout.adtTyArgsNoBorrowsList,
      GTy.hasBorrowsOf]))

local macro "solve_taint_ok" : tactic =>
  `(tactic| (
    repeat' (
      first
      | exact True.intro
      | apply And.intro
      | (simp [StateRelGenTaintOk_fan]; done)
      | (conv => arg 3; whnf
         first
         | (simp [StateRelGenTaintOk_fan]; done)
         | (dsimp only [StateRelGenTaintOk_fan]; apply And.intro)))))

@[simp] private theorem pickRelBranch_cons_hit {tps : List TyParamDecl} {relHint : RelHint tps}
    {p q : LLBCSharp.Outcome × GState} {qs : List (LLBCSharp.Outcome × GState)}
    (heq : p.1 = q.1) {h : StateRelGen tps p.2 q.2} (hopt : relHint p.2 q.2 = some h)
    (hex : ∃ q' ∈ q :: qs, p.1 = q'.1 ∧ Nonempty (StateRelGen tps p.2 q'.2)) :
    pickRelBranch relHint hex = ⟨⟨0, Nat.succ_pos _⟩, ⟨heq⟩, h⟩ := by
  simp only [pickRelBranch, findRelIdx?, heq, ↓reduceDIte, hopt]

private theorem validFanout_pickRelBranch_cons_hit {tps : List TyParamDecl}
    {relHint : RelHint tps} {θ : TySubst}
    {p : LLBCSharp.Outcome × GState} {S : List (LLBCSharp.Outcome × GState)}
    {o₀ o₁ : LLBCSharp.Outcome} {Ω₀ Ω₁ : GState} {qs : List (LLBCSharp.Outcome × GState)}
    {h : StateRelGen tps Ω₀ Ω₁} (hopt : relHint Ω₀ Ω₁ = some h)
    (hp : p = (o₀, Ω₀)) (hS : S = (o₁, Ω₁) :: qs) (heq : o₀ = o₁)
    (hex : ∃ q' ∈ S, p.1 = q'.1 ∧ Nonempty (StateRelGen tps p.2 q'.2))
    (hvalid : h.validFanout tps θ) :
    (pickRelBranch relHint hex).2.2.validFanout tps θ := by
  subst hp; subst hS; subst heq
  let w := pickRelBranch relHint hex
  have hw : w = ⟨⟨0, Nat.succ_pos _⟩, ⟨rfl⟩, h⟩ :=
    pickRelBranch_cons_hit (p := (_, Ω₀)) (q := (_, Ω₁)) rfl hopt hex
  change w.2.2.validFanout tps θ
  generalize hw' : w = w' at hw
  subst hw
  exact hvalid

private theorem taintOk_pickRelBranch_cons_hit {tps : List TyParamDecl}
    {relHint : RelHint tps} {ids : List LLBCSharp.AbsId} {b : Bool}
    {p : LLBCSharp.Outcome × GState} {S : List (LLBCSharp.Outcome × GState)}
    {o₀ o₁ : LLBCSharp.Outcome} {Ω₀ Ω₁ : GState} {qs : List (LLBCSharp.Outcome × GState)}
    {h : StateRelGen tps Ω₀ Ω₁} (hopt : relHint Ω₀ Ω₁ = some h)
    (hp : p = (o₀, Ω₀)) (hS : S = (o₁, Ω₁) :: qs) (heq : o₀ = o₁)
    (hex : ∃ q' ∈ S, p.1 = q'.1 ∧ Nonempty (StateRelGen tps p.2 q'.2))
    (htok : StateRelGenTaintOk_fan ids b h) :
    StateRelGenTaintOk_fan ids b (pickRelBranch relHint hex).2.2 := by
  subst hp; subst hS; subst heq
  let w := pickRelBranch relHint hex
  have hw : w = ⟨⟨0, Nat.succ_pos _⟩, ⟨rfl⟩, h⟩ :=
    pickRelBranch_cons_hit (p := (_, Ω₀)) (q := (_, Ω₁)) rfl hopt hex
  change StateRelGenTaintOk_fan ids b w.2.2
  generalize hw' : w = w' at hw
  subst hw
  exact htok

private theorem swap_eval_valid_fanout (θ : TySubst) :
    symEvalStmtGen_validFanout (fun _ _ => none) (fun _ _ => none)
      θ swapGenDeriv.hevalOf := by
  dsimp only [GenDeriv.hevalOf, swapGenDeriv]
  repeat' constructor
  all_goals first | rfl | trivial

noncomputable def swapSemDagFanout (θ : TySubst) (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    FnSem EmptyE :=
  synthGenFnSemDagFanout (fun _ _ => none) (fun _ _ => none) prog fnEnv θ [] []
    swapGenDeriv swapFinalHint

noncomputable def chooseSemDagFanout (θ : TySubst)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  synthGenFnSemDagFanout (fun _ _ => none) chooseRelHint prog fnEnv θ rem []
    chooseGenDeriv chooseFinalHint

/-! ## Section 3: `swap_same_mut_pair_adequate` (`swap<'0, (&'2 mut Int, &'2 mut Int)>`) -/

def swapSameMutPairSafeDecl : SafeFunDecl :=
  let pairTy : LLBC.Ty := .pair (.refMut 2 .int) (.refMut 2 .int)
  let rTy : LLBC.Ty := .refMut 0 pairTy
  let pTy : LLBC.Ty := .pair rTy rTy
  { decl :=
      { name := "swap"
        regions := [0, 2]
        params := [("x", rTy), ("y", rTy)]
        locals := []
        retVar := "ret"
        retTy := pTy
        outlives := [(2, 0)]
        body :=
          .seq
            (.assign (.var "ret" pTy)
              (.op (.pair (.move (.var "y" rTy)) (.move (.var "x" rTy)))))
            .ret }
    remSlotTys := []
    remEdgeSlotTys := [] }

theorem swapSameMutPairSafeDecl_wf :
    funDeclDagSigWF swapSameMutPairSafeDecl.toSymbolicFunDecl = true := by decide

theorem swapSameMutPair_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv swapSameMutPairSafeDecl.toSymbolicFunDecl
      (swapSemDagFanout θ_sameMutPair prog fnEnv) := by
  have hwf : FunDeclDagSubstWFFanout swapGenDecl θ_sameMutPair [] [] :=
    dagSubstWF_fanout_single_tp0 (gfd := swapGenDecl) [0] (by decide) (by decide)
      ⟨by solve_gty_bool, by solve_gty_bool, by solve_gty_bool, by solve_gty_bool,
        by decide, by decide, by solve_gty_bool, by solve_gty_bool,
        by decide, by decide, by decide, rfl⟩
      (by decide) (fun _ => by decide) ⟨by decide, by decide, by decide, by decide⟩
  refine borrowChecksSafeNested_of_genDeriv_dag_fanout_with (fun _ _ => none) (fun _ _ => none)
    prog fnEnv θ_sameMutPair [] [] hwf swapGenDeriv swapFinalHint
    (swap_eval_valid_fanout θ_sameMutPair) ?_
    (hexit_taint := by
      intro p hp hret
      dsimp only [GenDeriv.SOf, GenDeriv.Ω₀Of, GenDeriv.hexitOf, swapGenDeriv] at hp hret ⊢
      simp only [List.mem_singleton] at hp; subst hp
      dsimp only [pickFinalRet, pickFinal]
      rw [swapFinalHint_exit]
      dsimp only [finalSymRelOf, swapFinal]
      solve_taint_ok)
  intro p hp hret
  dsimp only [GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hexitOf, swapGenDeriv] at hp ⊢
  simp only [List.mem_singleton] at hp; subst hp
  dsimp only [pickFinalRet, pickFinal]
  rw [swapFinalHint_exit]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · solve_rel_valid_fanout
  · intro q hq c hc hne l hl
    have hqe : q.snd = 10 :=
      (by decide : ∀ x ∈ swapGenDecl.implicitRegions, x.snd = 10) q hq
    rw [hqe] at hl; change l ∈ [] at hl; cases hl
  · intro q hq _ l hl
    have hqe : q.snd = 10 :=
      (by decide : ∀ x ∈ swapGenDecl.implicitRegions, x.snd = 10) q hq
    rw [hqe] at hl; change l ∈ [] at hl; cases hl
  · intro c hc
    have hce : c = 2 :=
      (by decide : ∀ x ∈ (substGFunDecl θ_sameMutPair swapGenDecl [] []).toSymbolicFunDecl.nestedInnerRegionsDag,
        x = 2) c hc
    subst hce; rfl

noncomputable def f_sem_swap_same_mut_pair : FnSem EmptyE :=
  swapSemDagFanout θ_sameMutPair [] (fun _ => none)

theorem swapSameMutPair_wp_spec [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (a b c d : Int) :
    ⊢@{IProp LLBC.Iris.LLBCS}
      wpPure ⊤ (f_sem_swap_same_mut_pair [.pair (.lit (.int a)) (.lit (.int b)),
          .pair (.lit (.int c)) (.lit (.int d))]) (fun r => iprop(
        ⌜r.1 = .pair (.pair (.lit (.int c)) (.lit (.int d))) (.pair (.lit (.int a)) (.lit (.int b)))⌝ ∗
        ∃ b₀ b_pipe₂ b_main₂,
          ⌜r.2 = [b₀, b_pipe₂, b_main₂]⌝ ∗
          (∀ (u₀₀ u₀₁ u₁₀ u₁₁ : Int), wpPure ⊤
            (b₀ [.pair (.lit (.int u₀₀)) (.lit (.int u₀₁)), .pair (.lit (.int u₁₀)) (.lit (.int u₁₁))])
            (fun outs => iprop(⌜outs = [
              .pair (.lit (.int u₁₀)) (.lit (.int u₁₁)),
              .pair (.lit (.int u₀₀)) (.lit (.int u₀₁)),
              .pair (.lit (.int u₀₀)) (.lit (.int u₀₁)),
              .pair (.lit (.int u₁₀)) (.lit (.int u₁₁))]⌝))) ∗
          (∀ (p₀₀ p₀₁ p₁₀ p₁₁ c₀₀ c₀₁ c₁₀ c₁₁ : Int), wpPure ⊤
            (b_pipe₂ [.pair (.lit (.int p₀₀)) (.lit (.int p₀₁)),
                      .pair (.lit (.int p₁₀)) (.lit (.int p₁₁)),
                      .pair (.lit (.int c₀₀)) (.lit (.int c₀₁)),
                      .pair (.lit (.int c₁₀)) (.lit (.int c₁₁))])
            (fun outs => iprop(⌜outs = [
              .pair (.lit (.int p₁₀)) (.lit (.int p₁₁)),
              .pair (.lit (.int p₀₀)) (.lit (.int p₀₁))]⌝))) ∗
          (∀ (wx₀ wx₁ wy₀ wy₁ : Int), wpPure ⊤
            (b_main₂ [.pair (.lit (.int wx₀)) (.lit (.int wx₁)),
                      .pair (.lit (.int wy₀)) (.lit (.int wy₁))])
            (fun outs => iprop(⌜outs = [
              .pair (.lit (.int wy₀)) (.lit (.int wy₁)),
              .pair (.lit (.int wx₀)) (.lit (.int wx₁))]⌝))))) := by
  istart
  unfold wpPure f_sem_swap_same_mut_pair swapSemDagFanout synthGenFnSemDagFanout
  conv => arg 2; arg 3; norm_itree_lhs
  try wp_val
  imodintro
  isplitl []
  · ipureintro; trivial
  · iexists _, _, _
    isplitl []
    · ipureintro; rfl
    · isplitl []
      · iintro %u₀₀ %u₀₁ %u₁₀ %u₁₁
        simp only [pickFinalRet, pickFinal, swapFinalHint_exit]
        conv => arg 2; arg 3; norm_itree_lhs
        try wp_val
      · isplitl []
        · iintro %p₀₀ %p₀₁ %p₁₀ %p₁₁ %c₀₀ %c₀₁ %c₁₀ %c₁₁
          conv => arg 2; arg 3; norm_itree_lhs
          try wp_val
        · iintro %wx₀ %wx₁ %wy₀ %wy₁
          simp only [pickFinalRet, pickFinal, swapFinalHint_exit]
          conv => arg 2; arg 3; norm_itree_lhs
          try wp_val

private def rseq : List LLBC.Stmt → LLBC.Stmt
  | [] => .skip
  | [s] => s
  | s :: rest => .seq s (rseq rest)

private def evalBlocksWithPolicyITree? {E : Effect}
    (policy : LLBCSharp.State → LLBCSharp.Stmt → Option (List ReorgStep)) (fixedAbs : List AbsId)
    (fuel : Nat) (prog : LLBCSharp.Prog) (fnEnv : FnEnv E) (retVar : LLBC.Var) {R : Type} :
    LLBCSharp.State → List LLBCSharp.Stmt → LLBCSharp.Stmt →
      Option (List (Outcome × LLBCSharp.State) × BranchContI E R)
  | Ω, [], s_last => evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv Ω s_last retVar
  | Ω, s :: rest, s_last =>
    match evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv Ω s retVar with
    | some ([(.unit, Ω')], F₀) =>
      match evalBlocksWithPolicyITree? policy fixedAbs fuel prog fnEnv retVar Ω' rest s_last with
      | some (S, F₁) =>
        some (S, fun K => (F₁ K).bind (fun k₁ => F₀ [k₁]))
      | none => none
    | _ => none

private theorem symEvalStmtITree_of_evalBlocks {E : Effect}
    {policy : LLBCSharp.State → LLBCSharp.Stmt → Option (List ReorgStep)} {fixedAbs : List AbsId}
    {fuel : Nat} {prog : LLBCSharp.Prog} {fnEnv : FnEnv E} {retVar : LLBC.Var} {R : Type}
    {Ω : LLBCSharp.State} {blocks : List LLBCSharp.Stmt} {s_last : LLBCSharp.Stmt}
    {S : List (Outcome × LLBCSharp.State)} {F : BranchContI E R}
    {K : List (ContITree E R)} {k_out : ContITree E R}
    (h : evalBlocksWithPolicyITree? policy fixedAbs fuel prog fnEnv retVar Ω blocks s_last = some (S, F))
    (hF : F K = some k_out) :
    SymEvalStmtITree prog fnEnv Ω (blocks.foldr LLBCSharp.Stmt.seq s_last) S K k_out := by
  induction blocks generalizing Ω S F k_out with
  | nil => exact symEvalStmtITree_of_evalStmtWithPolicyITree? h hF
  | cons s rest ih =>
    simp only [evalBlocksWithPolicyITree?] at h
    split at h <;> try contradiction
    rename_i Ω' F₀ hs
    split at h <;> try contradiction
    rename_i S₁ F₁ hrest
    injection h with hEq
    obtain ⟨hS, hF_eq⟩ := Prod.mk.inj hEq
    subst hS; subst hF_eq
    simp only [Option.bind_eq_some_iff] at hF
    obtain ⟨k₁, hk₁, hk₀⟩ := hF
    have heval₀ := symEvalStmtITree_of_evalStmtWithPolicyITree? hs hk₀
    have heval₁ := ih hrest hk₁
    have hcont : SymEvalContITree prog fnEnv [(.unit, Ω')]
        (rest.foldr LLBCSharp.Stmt.seq s_last) S₁ K [k₁] := by
      simpa using SymEvalContITree.consUnit heval₁
        (SymEvalContITree.nil (rest.foldr LLBCSharp.Stmt.seq s_last))
    exact .seq heval₀ hcont

private def synthesizeBlocksSemITree? {E : Effect}
    (policy : LLBCSharp.State → LLBCSharp.Stmt → Option (List ReorgStep))
    (prog : LLBCSharp.Prog) (fnEnv : FnEnv E) (fd : LLBCSharp.FunDecl)
    (blocks : List LLBCSharp.Stmt) (s_last : LLBCSharp.Stmt) (fuel : Nat := 50) :
    Option (FnSem E) :=
  match fd.initStateAuto? with
  | some (paramVals, Ω₀) =>
    if decide (∀ p ∈ fd.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ fd.regions) &&
       decide (∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions) then
      if blocks.foldr LLBCSharp.Stmt.seq s_last == fd.body then
        match evalBlocksWithPolicyITree? policy fd.regions fuel prog fnEnv fd.retVar Ω₀ blocks s_last with
        | some (S, F) =>
          match finalContsITree? fd Ω₀ S with
          | some K => (F K).map (initSymWrapITree fd fd.regions paramVals Ω₀.abs)
          | none => none
        | none => none
      else none
    else none
  | none => none

private theorem borrowChecksSafeNested_of_synthBlocks {E : Effect}
    {policy : LLBCSharp.State → LLBCSharp.Stmt → Option (List ReorgStep)}
    {prog : LLBCSharp.Prog} {fnEnv : FnEnv E} {fd : LLBCSharp.FunDecl}
    {blocks : List LLBCSharp.Stmt} {s_last : LLBCSharp.Stmt} {fuel : Nat} {fnSem : FnSem E}
    (h : synthesizeBlocksSemITree? policy prog fnEnv fd blocks s_last fuel = some fnSem) :
    BorrowChecksSafeNested prog fnEnv fd fnSem := by
  simp only [synthesizeBlocksSemITree?] at h
  split at h <;> try contradiction
  rename_i paramVals Ω₀ hinit
  split at h <;> try contradiction
  rename_i hregs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hregs
  split at h <;> try contradiction
  rename_i hbody
  simp only [beq_iff_eq] at hbody
  split at h <;> try contradiction
  rename_i S F heval
  split at h <;> try contradiction
  rename_i K hK
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨e_body, hF, rfl⟩ := h
  have hout : fd.outlives = [] := by
    simp only [LLBCSharp.FunDecl.initStateAuto?] at hinit
    split at hinit <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, List.isEmpty_iff] at hc; exact hc.2.2
  have hflat : fd.nestedInnerRegions = [] := by
    simp only [LLBCSharp.FunDecl.initStateAuto?] at hinit
    split at hinit <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, List.isEmpty_iff] at hc; exact hc.1.1.1.1
  obtain ⟨hlen, hbranches⟩ := finalContsITree?_spec hK hout
  refine borrowChecksSafeNested_of_flat_compiled
    ⟨fd.regions, fd.extAbs, paramVals, Ω₀, S, K, e_body,
      initSym_of_initStateAuto? hinit,
      hbody ▸ symEvalStmtITree_of_evalBlocks heval hF,
      hlen, hregs.1, hregs.2, fun _ => rfl, hbranches, hflat⟩

private theorem borrowChecksSafeNested_of_synthBlocks_get {E : Effect}
    {policy : LLBCSharp.State → LLBCSharp.Stmt → Option (List ReorgStep)}
    {prog : LLBCSharp.Prog} {fnEnv : FnEnv E} {fd : LLBCSharp.FunDecl}
    {blocks : List LLBCSharp.Stmt} {s_last : LLBCSharp.Stmt} {fuel : Nat}
    (hsome : (synthesizeBlocksSemITree? policy prog fnEnv fd blocks s_last fuel).isSome = true) :
    BorrowChecksSafeNested prog fnEnv fd
      ((synthesizeBlocksSemITree? policy prog fnEnv fd blocks s_last fuel).get hsome) :=
  borrowChecksSafeNested_of_synthBlocks (Option.some_get hsome).symm

private def mainSwapSameMutPairB0 : LLBC.Stmt :=
  let pairTy : LLBC.Ty := .pair (.refMut 2 .int) (.refMut 2 .int)
  let (x1, y1, x2, y2) := (Var.of "x1" .int, Var.of "y1" .int, Var.of "x2" .int, Var.of "y2" .int)
  let (rx1, ry1, rx2, ry2) :=
    (Var.of "rx1" (.refMut 2 .int), Var.of "ry1" (.refMut 2 .int),
     Var.of "rx2" (.refMut 2 .int), Var.of "ry2" (.refMut 2 .int))
  let (p1, p2) := (Var.of "p1" pairTy, Var.of "p2" pairTy)
  let (rp1, rp2) := (Var.of "rp1" (.refMut 0 pairTy), Var.of "rp2" (.refMut 0 pairTy))
  let res := Var.of "res" (.pair (.refMut 0 pairTy) (.refMut 0 pairTy))
  rseq [
    x1.assign_to (i 1), y1.assign_to (i 2), x2.assign_to (i 3), y2.assign_to (i 4),
    rx1.assign_to (x1.borrowed Mut), ry1.assign_to (y1.borrowed Mut),
    rx2.assign_to (x2.borrowed Mut), ry2.assign_to (y2.borrowed Mut),
    p1.assign_to (p rx1.moved ry1.moved), p2.assign_to (p rx2.moved ry2.moved),
    rp1.assign_to (p1.borrowed Mut), rp2.assign_to (p2.borrowed Mut),
    call res "swap" [rp1.moved, rp2.moved]
  ]

private def mainSwapSameMutPairB1a : LLBC.Stmt :=
  let pairTy : LLBC.Ty := .pair (.refMut 2 .int) (.refMut 2 .int)
  let res := Var.of "res" (.pair (.refMut 0 pairTy) (.refMut 0 pairTy))
  rseq [
    ((res.toPlace.proj .fst).deref.proj .fst).deref.assign_to (i 100),
    ((res.toPlace.proj .fst).deref.proj .snd).deref.assign_to (i 200)
  ]

private def mainSwapSameMutPairB1b : LLBC.Stmt :=
  let pairTy : LLBC.Ty := .pair (.refMut 2 .int) (.refMut 2 .int)
  let res := Var.of "res" (.pair (.refMut 0 pairTy) (.refMut 0 pairTy))
  rseq [
    ((res.toPlace.proj .snd).deref.proj .fst).deref.assign_to (i 300),
    ((res.toPlace.proj .snd).deref.proj .snd).deref.assign_to (i 400)
  ]

private def mainSwapSameMutPairB1c : LLBC.Stmt :=
  let (x1, y1, x2, y2) := (Var.of "x1" .int, Var.of "y1" .int, Var.of "x2" .int, Var.of "y2" .int)
  let (acc, ret) := (Var.of "acc" .int, Var.of "ret" .int)
  rseq [
    acc.assign_to (x1.copied.add y1.copied),
    acc.assign_to (acc.copied.add x2.copied),
    ret.assign_to (acc.copied.add y2.copied)
  ]

private def mainSwapSameMutPairB2 : LLBC.Stmt :=
  let (x1, y1, x2, y2) := (Var.of "x1" .int, Var.of "y1" .int, Var.of "x2" .int, Var.of "y2" .int)
  let chk := Var.of "chk" .bool
  rseq [
    chk.assign_to (x1.copied.eq (i 300)), assert_ chk.copied,
    chk.assign_to (y1.copied.eq (i 400)), assert_ chk.copied,
    chk.assign_to (x2.copied.eq (i 100)), assert_ chk.copied,
    chk.assign_to (y2.copied.eq (i 200)), assert_ chk.copied,
    .ret
  ]

def mainSwapSameMutPairDecl : LLBC.FunDecl :=
  let pairTy : LLBC.Ty := .pair (.refMut 2 .int) (.refMut 2 .int)
  let (x1, y1, x2, y2) := (Var.of "x1" .int, Var.of "y1" .int, Var.of "x2" .int, Var.of "y2" .int)
  let (rx1, ry1, rx2, ry2) :=
    (Var.of "rx1" (.refMut 2 .int), Var.of "ry1" (.refMut 2 .int),
     Var.of "rx2" (.refMut 2 .int), Var.of "ry2" (.refMut 2 .int))
  let (p1, p2) := (Var.of "p1" pairTy, Var.of "p2" pairTy)
  let (rp1, rp2) := (Var.of "rp1" (.refMut 0 pairTy), Var.of "rp2" (.refMut 0 pairTy))
  let res := Var.of "res" (.pair (.refMut 0 pairTy) (.refMut 0 pairTy))
  let (chk, acc, ret) := (Var.of "chk" .bool, Var.of "acc" .int, Var.of "ret" .int)
  { name := "main_swap_same_mut_pair"
    regions := [0, 2]
    params := []
    locals := [x1.decl, y1.decl, x2.decl, y2.decl, rx1.decl, ry1.decl, rx2.decl, ry2.decl,
      p1.decl, p2.decl, rp1.decl, rp2.decl, res.decl, chk.decl, acc.decl]
    retVar := ret
    retTy := .int
    body := [mainSwapSameMutPairB0, mainSwapSameMutPairB1a, mainSwapSameMutPairB1b,
      mainSwapSameMutPairB1c].foldr .seq mainSwapSameMutPairB2 }

def mainSwapSameMutPairProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [swapSameMutPairSafeDecl, SafeFunDecl.ofDecl mainSwapSameMutPairDecl]

local elab "cbv_norm_val " stx:term : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let tm ← Lean.Elab.Term.elabTerm stx none
  Lean.withOptions (fun o => Lean.Meta.Tactic.Cbv.cbv.maxSteps.set o 1000000) do
    match ← Lean.Meta.Tactic.Cbv.cbvEntry tm with
    | .step e' _ _ _ => g.assign e'
    | .rfl _ _ => g.assign tm

private def mainSwapΩ₀ : LLBCSharp.State :=
  ((SafeFunDecl.ofDecl mainSwapSameMutPairDecl).toSymbolicFunDecl.initStateAuto?.get rfl).2

private def mainSwapB0Res (f_sem_swap : FnSem EmptyE) :
    List (Outcome × LLBCSharp.State) × BranchContI EmptyE (FnRetData EmptyE) := by
  cbv_norm_val (evalStmtWithPolicyITree? noPol [0, 2] 50 mainSwapSameMutPairProg
    (fun nm => if nm == "swap" then some f_sem_swap else none)
    (R := FnRetData EmptyE) mainSwapΩ₀
    (toSymbolicStmt mainSwapSameMutPairB0) "ret").getD ([], fun _ => none)

private def mainSwapΩ₁ : LLBCSharp.State := by
  cbv_norm_val ((mainSwapB0Res (fun _ => ITree.panic)).1.head?.getD (.unit, LLBCSharp.State.empty)).2

private theorem mainSwapB0_eq (f_sem_swap : FnSem EmptyE) :
    evalStmtWithPolicyITree? noPol [0, 2] 50 mainSwapSameMutPairProg
      (fun nm => if nm == "swap" then some f_sem_swap else none)
      (R := FnRetData EmptyE) mainSwapΩ₀
      (toSymbolicStmt mainSwapSameMutPairB0) "ret" =
        some ([(.unit, mainSwapΩ₁)], (mainSwapB0Res f_sem_swap).2) := by
  rfl

private def mainSwapB1aRes :
    List (Outcome × LLBCSharp.State) × BranchContI EmptyE (FnRetData EmptyE) := by
  cbv_norm_val (evalStmtWithPolicyITree? (E := EmptyE) noPol [0, 2] 50 mainSwapSameMutPairProg
    (fun _ => none)
    (R := FnRetData EmptyE) mainSwapΩ₁
    (toSymbolicStmt mainSwapSameMutPairB1a) "ret").getD ([], fun _ => none)

private def mainSwapΩ₂ : LLBCSharp.State := by
  cbv_norm_val (mainSwapB1aRes.1.head?.getD (.unit, LLBCSharp.State.empty)).2

private theorem mainSwapB1a_eq (f_sem_swap : FnSem EmptyE) :
    evalStmtWithPolicyITree? noPol [0, 2] 50 mainSwapSameMutPairProg
      (fun nm => if nm == "swap" then some f_sem_swap else none)
      (R := FnRetData EmptyE) mainSwapΩ₁
      (toSymbolicStmt mainSwapSameMutPairB1a) "ret" =
        some ([(.unit, mainSwapΩ₂)], mainSwapB1aRes.2) := by
  rfl

private def mainSwapB1bRes :
    List (Outcome × LLBCSharp.State) × BranchContI EmptyE (FnRetData EmptyE) := by
  cbv_norm_val (evalStmtWithPolicyITree? (E := EmptyE) noPol [0, 2] 50 mainSwapSameMutPairProg
    (fun _ => none)
    (R := FnRetData EmptyE) mainSwapΩ₂
    (toSymbolicStmt mainSwapSameMutPairB1b) "ret").getD ([], fun _ => none)

private def mainSwapΩ₃ : LLBCSharp.State := by
  cbv_norm_val (mainSwapB1bRes.1.head?.getD (.unit, LLBCSharp.State.empty)).2

private theorem mainSwapB1b_eq (f_sem_swap : FnSem EmptyE) :
    evalStmtWithPolicyITree? noPol [0, 2] 50 mainSwapSameMutPairProg
      (fun nm => if nm == "swap" then some f_sem_swap else none)
      (R := FnRetData EmptyE) mainSwapΩ₂
      (toSymbolicStmt mainSwapSameMutPairB1b) "ret" =
        some ([(.unit, mainSwapΩ₃)], mainSwapB1bRes.2) := by
  rfl

private def mainSwapB1cRes :
    List (Outcome × LLBCSharp.State) × BranchContI EmptyE (FnRetData EmptyE) := by
  cbv_norm_val (evalStmtWithPolicyITree? (E := EmptyE) noPol [0, 2] 50 mainSwapSameMutPairProg
    (fun _ => none)
    (R := FnRetData EmptyE) mainSwapΩ₃
    (toSymbolicStmt mainSwapSameMutPairB1c) "ret").getD ([], fun _ => none)

private def mainSwapΩ₄ : LLBCSharp.State := by
  cbv_norm_val (mainSwapB1cRes.1.head?.getD (.unit, LLBCSharp.State.empty)).2

private theorem mainSwapB1c_eq (f_sem_swap : FnSem EmptyE) :
    evalStmtWithPolicyITree? noPol [0, 2] 50 mainSwapSameMutPairProg
      (fun nm => if nm == "swap" then some f_sem_swap else none)
      (R := FnRetData EmptyE) mainSwapΩ₃
      (toSymbolicStmt mainSwapSameMutPairB1c) "ret" =
        some ([(.unit, mainSwapΩ₄)], mainSwapB1cRes.2) := by
  rfl

private def mainSwapB2Res :
    List (Outcome × LLBCSharp.State) × BranchContI EmptyE (FnRetData EmptyE) := by
  cbv_norm_val (evalStmtWithPolicyITree? (E := EmptyE) noPol [0, 2] 50 mainSwapSameMutPairProg
    (fun _ => none)
    (R := FnRetData EmptyE) mainSwapΩ₄
    (toSymbolicStmt mainSwapSameMutPairB2) "ret").getD ([], fun _ => none)

private theorem mainSwapB2_eq (f_sem_swap : FnSem EmptyE) :
    evalStmtWithPolicyITree? noPol [0, 2] 50 mainSwapSameMutPairProg
      (fun nm => if nm == "swap" then some f_sem_swap else none)
      (R := FnRetData EmptyE) mainSwapΩ₄
      (toSymbolicStmt mainSwapSameMutPairB2) "ret" = some mainSwapB2Res := by
  rfl

private def mainSwapK : List (ContITree EmptyE (FnRetData EmptyE)) := by
  cbv_norm_val (finalContsITree? (E := EmptyE)
    (SafeFunDecl.ofDecl mainSwapSameMutPairDecl).toSymbolicFunDecl mainSwapΩ₀ mainSwapB2Res.1).getD []

private theorem mainSwapK_eq :
    finalContsITree? (E := EmptyE)
      (SafeFunDecl.ofDecl mainSwapSameMutPairDecl).toSymbolicFunDecl mainSwapΩ₀ mainSwapB2Res.1 =
        some mainSwapK := by
  rfl

private theorem toSymbolicStmt_seq (a b : LLBC.Stmt) :
    toSymbolicStmt (.seq a b) = .seq (toSymbolicStmt a) (toSymbolicStmt b) := rfl

private theorem list_foldr_seq_toSymbolicStmt (bs : List LLBC.Stmt) (s_last : LLBC.Stmt) :
    toSymbolicStmt (bs.foldr LLBC.Stmt.seq s_last) =
      (bs.map toSymbolicStmt).foldr LLBCSharp.Stmt.seq (toSymbolicStmt s_last) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.foldr_cons, List.map_cons, toSymbolicStmt_seq, ih]

private def mainSwapK2 : ContITree EmptyE (FnRetData EmptyE) := by
  cbv_norm_val ((mainSwapB2Res.2 mainSwapK).getD (fun _ => ITree.panic))

private theorem option_eq_some_getD {α : Type} {x : Option α} {d : α}
    (h : x.isSome = true) : x = some (x.getD d) := by
  cases x <;> simp at h ⊢

private theorem mainSwapK2_eq :
    mainSwapB2Res.2 mainSwapK = some mainSwapK2 :=
  option_eq_some_getD (d := fun _ => ITree.panic) (by rfl)

private def mainSwapK1c (k : ContITree EmptyE (FnRetData EmptyE)) :
    ContITree EmptyE (FnRetData EmptyE) := by
  cbv_norm_val ((mainSwapB1cRes.2 [k]).getD (fun _ => ITree.panic))

private theorem mainSwapK1c_eq (k : ContITree EmptyE (FnRetData EmptyE)) :
    mainSwapB1cRes.2 [k] = some (mainSwapK1c k) :=
  option_eq_some_getD (d := fun _ => ITree.panic) (by rfl)

private def mainSwapK1b (k : ContITree EmptyE (FnRetData EmptyE)) :
    ContITree EmptyE (FnRetData EmptyE) := by
  cbv_norm_val ((mainSwapB1bRes.2 [k]).getD (fun _ => ITree.panic))

private theorem mainSwapK1b_eq (k : ContITree EmptyE (FnRetData EmptyE)) :
    mainSwapB1bRes.2 [k] = some (mainSwapK1b k) :=
  option_eq_some_getD (d := fun _ => ITree.panic) (by rfl)

private def mainSwapK1a (k : ContITree EmptyE (FnRetData EmptyE)) :
    ContITree EmptyE (FnRetData EmptyE) := by
  cbv_norm_val ((mainSwapB1aRes.2 [k]).getD (fun _ => ITree.panic))

private theorem mainSwapK1a_eq (k : ContITree EmptyE (FnRetData EmptyE)) :
    mainSwapB1aRes.2 [k] = some (mainSwapK1a k) :=
  option_eq_some_getD (d := fun _ => ITree.panic) (by rfl)

private def mainSwapB0Body (f_sem_swap : FnSem EmptyE)
    (k : ContITree EmptyE (FnRetData EmptyE)) : FnSem EmptyE := by
  cbv_norm_val (initSymWrapITree
    (SafeFunDecl.ofDecl mainSwapSameMutPairDecl).toSymbolicFunDecl [0, 2] [] mainSwapΩ₀.abs
    (((mainSwapB0Res f_sem_swap).2 [k]).getD (fun _ => ITree.panic)))

private theorem mainSwapB0_wrap_eq (f_sem_swap : FnSem EmptyE)
    (k : ContITree EmptyE (FnRetData EmptyE)) :
    (mainSwapB0Res f_sem_swap).2 [k] =
      some (((mainSwapB0Res f_sem_swap).2 [k]).getD (fun _ => ITree.panic)) :=
  option_eq_some_getD (d := fun _ => ITree.panic) (by rfl)

private theorem mainSwapB0Body_eq (f_sem_swap : FnSem EmptyE)
    (k : ContITree EmptyE (FnRetData EmptyE)) :
    initSymWrapITree
      (SafeFunDecl.ofDecl mainSwapSameMutPairDecl).toSymbolicFunDecl [0, 2] [] mainSwapΩ₀.abs
      (((mainSwapB0Res f_sem_swap).2 [k]).getD (fun _ => ITree.panic)) =
        mainSwapB0Body f_sem_swap k := by
  rfl

def mainSwapSameMutPairSem (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  mainSwapB0Body ((fnEnv "swap").getD (fun _ => ITree.panic))
    (mainSwapK1a (mainSwapK1b (mainSwapK1c mainSwapK2)))

private theorem mainSwapSameMutPair_synthEq (f_sem_swap : FnSem EmptyE) :
    synthesizeBlocksSemITree? noPol mainSwapSameMutPairProg
      (fun nm => if nm == "swap" then some f_sem_swap else none)
      (SafeFunDecl.ofDecl mainSwapSameMutPairDecl).toSymbolicFunDecl
      [toSymbolicStmt mainSwapSameMutPairB0, toSymbolicStmt mainSwapSameMutPairB1a,
       toSymbolicStmt mainSwapSameMutPairB1b, toSymbolicStmt mainSwapSameMutPairB1c]
      (toSymbolicStmt mainSwapSameMutPairB2) 50 =
        some (mainSwapSameMutPairSem (fun nm => if nm == "swap" then some f_sem_swap else none)) := by
  dsimp only [synthesizeBlocksSemITree?]
  have hinit : (SafeFunDecl.ofDecl mainSwapSameMutPairDecl).toSymbolicFunDecl.initStateAuto? =
      some ([], mainSwapΩ₀) := by rfl
  rw [hinit]
  have hregs : (decide (∀ p ∈ (SafeFunDecl.ofDecl mainSwapSameMutPairDecl).toSymbolicFunDecl.params,
      ∀ ρ ∈ p.2.allRegions, ρ ∈ [0, 2]) &&
      decide (∀ ρ ∈ (SafeFunDecl.ofDecl mainSwapSameMutPairDecl).toSymbolicFunDecl.retTy.allRegions,
      ρ ∈ [0, 2])) = true := by rfl
  have hbody_eq : ([toSymbolicStmt mainSwapSameMutPairB0, toSymbolicStmt mainSwapSameMutPairB1a,
      toSymbolicStmt mainSwapSameMutPairB1b, toSymbolicStmt mainSwapSameMutPairB1c].foldr
      LLBCSharp.Stmt.seq (toSymbolicStmt mainSwapSameMutPairB2)) =
      (SafeFunDecl.ofDecl mainSwapSameMutPairDecl).toSymbolicFunDecl.body := by
    dsimp only [mainSwapSameMutPairDecl, SafeFunDecl.ofDecl, SafeFunDecl.toSymbolicFunDecl,
      toSymbolicFunDecl]
    rw [list_foldr_seq_toSymbolicStmt]
    rfl
  have hbody : ([toSymbolicStmt mainSwapSameMutPairB0, toSymbolicStmt mainSwapSameMutPairB1a,
      toSymbolicStmt mainSwapSameMutPairB1b, toSymbolicStmt mainSwapSameMutPairB1c].foldr
      LLBCSharp.Stmt.seq (toSymbolicStmt mainSwapSameMutPairB2) ==
      (SafeFunDecl.ofDecl mainSwapSameMutPairDecl).toSymbolicFunDecl.body) = true := by
    rw [hbody_eq]; exact decide_eq_true rfl
  have hreg_eq : (SafeFunDecl.ofDecl mainSwapSameMutPairDecl).toSymbolicFunDecl.regions = [0, 2] := rfl
  have hret_eq : (SafeFunDecl.ofDecl mainSwapSameMutPairDecl).toSymbolicFunDecl.retVar = "ret" := rfl
  rw [hreg_eq, hret_eq, hregs, hbody]
  simp only [↓reduceIte, evalBlocksWithPolicyITree?, mainSwapB0_eq,
    mainSwapB1a_eq, mainSwapB1b_eq, mainSwapB1c_eq, mainSwapB2_eq, mainSwapK_eq]
  rw [mainSwapK2_eq, Option.bind_some, mainSwapK1c_eq, Option.bind_some,
    mainSwapK1b_eq, Option.bind_some, mainSwapK1a_eq, Option.bind_some,
    mainSwapB0_wrap_eq, Option.map_some, mainSwapB0Body_eq]
  rfl

theorem mainSwapSameMutPair_borrowChecksSafeNested :
    let baseEnv : FnEnv EmptyE := fun nm => if nm == "swap" then some f_sem_swap_same_mut_pair else none
    BorrowChecksSafeNested mainSwapSameMutPairProg baseEnv
      (SafeFunDecl.ofDecl mainSwapSameMutPairDecl).toSymbolicFunDecl (mainSwapSameMutPairSem baseEnv) :=
  borrowChecksSafeNested_of_synthBlocks (mainSwapSameMutPair_synthEq f_sem_swap_same_mut_pair)

private theorem mainSwapSameMutPair_wp (f_sem_swap : FnSem EmptyE)
    (hwp_swap : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (a b c d : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_swap [.pair (.lit (.int a)) (.lit (.int b)),
            .pair (.lit (.int c)) (.lit (.int d))]) (fun r => iprop(
          ⌜r.1 = .pair (.pair (.lit (.int c)) (.lit (.int d))) (.pair (.lit (.int a)) (.lit (.int b)))⌝ ∗
          ∃ b₀ b_pipe₂ b_main₂,
            ⌜r.2 = [b₀, b_pipe₂, b_main₂]⌝ ∗
            (∀ (u₀₀ u₀₁ u₁₀ u₁₁ : Int), wpPure ⊤
              (b₀ [.pair (.lit (.int u₀₀)) (.lit (.int u₀₁)), .pair (.lit (.int u₁₀)) (.lit (.int u₁₁))])
              (fun outs => iprop(⌜outs = [
                .pair (.lit (.int u₁₀)) (.lit (.int u₁₁)),
                .pair (.lit (.int u₀₀)) (.lit (.int u₀₁)),
                .pair (.lit (.int u₀₀)) (.lit (.int u₀₁)),
                .pair (.lit (.int u₁₀)) (.lit (.int u₁₁))]⌝))) ∗
            (∀ (p₀₀ p₀₁ p₁₀ p₁₁ c₀₀ c₀₁ c₁₀ c₁₁ : Int), wpPure ⊤
              (b_pipe₂ [.pair (.lit (.int p₀₀)) (.lit (.int p₀₁)),
                        .pair (.lit (.int p₁₀)) (.lit (.int p₁₁)),
                        .pair (.lit (.int c₀₀)) (.lit (.int c₀₁)),
                        .pair (.lit (.int c₁₀)) (.lit (.int c₁₁))])
              (fun outs => iprop(⌜outs = [
                .pair (.lit (.int p₁₀)) (.lit (.int p₁₁)),
                .pair (.lit (.int p₀₀)) (.lit (.int p₀₁))]⌝))) ∗
            (∀ (wx₀ wx₁ wy₀ wy₁ : Int), wpPure ⊤
              (b_main₂ [.pair (.lit (.int wx₀)) (.lit (.int wx₁)),
                        .pair (.lit (.int wy₀)) (.lit (.int wy₁))])
              (fun outs => iprop(⌜outs = [
                .pair (.lit (.int wy₀)) (.lit (.int wy₁)),
                .pair (.lit (.int wx₀)) (.lit (.int wx₁))]⌝))))))
    [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] :
    ⊢@{IProp LLBC.Iris.LLBCS}
      ITree.Iris.wp MagicSpecs.empty ⊤
        (mainSwapSameMutPairSem (fun nm => if nm == "swap" then some f_sem_swap else none) [])
        (fun r => iprop(⌜r.1 = .lit (.int 1000)⌝)) := by
  dsimp only [mainSwapSameMutPairSem]
  have hf_eq : ((fun nm => if (nm == "swap") = true then some f_sem_swap else none) "swap").getD
      (fun _ => ITree.panic) = f_sem_swap := rfl
  rw [hf_eq]
  generalize hk1a : mainSwapK1a (mainSwapK1b (mainSwapK1c mainSwapK2)) = k1a
  istart
  dsimp only [mainSwapB0Body]
  step_wp_itree_dag
  wp_step_later
  wp_bind
  gen_wp_cont
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(
      ⌜r.1 = .pair (.pair (.lit (.int 3)) (.lit (.int 4))) (.pair (.lit (.int 1)) (.lit (.int 2)))⌝ ∗
      ∃ b₀ b_pipe₂ b_main₂,
        ⌜r.2 = [b₀, b_pipe₂, b_main₂]⌝ ∗
        (∀ (u₀₀ u₀₁ u₁₀ u₁₁ : Int), wpPure ⊤
          (b₀ [.pair (.lit (.int u₀₀)) (.lit (.int u₀₁)), .pair (.lit (.int u₁₀)) (.lit (.int u₁₁))])
          (fun outs => iprop(⌜outs = [
            .pair (.lit (.int u₁₀)) (.lit (.int u₁₁)),
            .pair (.lit (.int u₀₀)) (.lit (.int u₀₁)),
            .pair (.lit (.int u₀₀)) (.lit (.int u₀₁)),
            .pair (.lit (.int u₁₀)) (.lit (.int u₁₁))]⌝))) ∗
        (∀ (p₀₀ p₀₁ p₁₀ p₁₁ c₀₀ c₀₁ c₁₀ c₁₁ : Int), wpPure ⊤
          (b_pipe₂ [.pair (.lit (.int p₀₀)) (.lit (.int p₀₁)),
                    .pair (.lit (.int p₁₀)) (.lit (.int p₁₁)),
                    .pair (.lit (.int c₀₀)) (.lit (.int c₀₁)),
                    .pair (.lit (.int c₁₀)) (.lit (.int c₁₁))])
          (fun outs => iprop(⌜outs = [
            .pair (.lit (.int p₁₀)) (.lit (.int p₁₁)),
            .pair (.lit (.int p₀₀)) (.lit (.int p₀₁))]⌝))) ∗
        (∀ (wx₀ wx₁ wy₀ wy₁ : Int), wpPure ⊤
          (b_main₂ [.pair (.lit (.int wx₀)) (.lit (.int wx₁)),
                    .pair (.lit (.int wy₀)) (.lit (.int wy₁))])
          (fun outs => iprop(⌜outs = [
            .pair (.lit (.int wy₀)) (.lit (.int wy₁)),
            .pair (.lit (.int wx₀)) (.lit (.int wx₁))]⌝))))))
  · iintro %res ⟨%hres, %b₀, %b_pipe₂, %b_main₂, %hbacks, Hb₀, Hb_pipe₂, Hb_main₂⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks; subst hk_wp
    rw [← hk1a]
    generalize hk1b : mainSwapK1b (mainSwapK1c mainSwapK2) = k1b
    dsimp only [mainSwapK1a]
    step_wp_itree_dag
    rw [← hk1b]
    generalize hk1c : mainSwapK1c mainSwapK2 = k1c
    dsimp only [mainSwapK1b]
    step_wp_itree_dag
    rw [← hk1c]
    generalize hk2 : mainSwapK2 = k2
    dsimp only [mainSwapK1c]
    step_wp_itree_dag
    wp_bind
    gen_wp_cont
    ispecialize Hb₀ $$ %(100 : Int) %(200 : Int) %(300 : Int) %(400 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [
        .pair (.lit (.int 300)) (.lit (.int 400)),
        .pair (.lit (.int 100)) (.lit (.int 200)),
        .pair (.lit (.int 100)) (.lit (.int 200)),
        .pair (.lit (.int 300)) (.lit (.int 400))]⌝))) $$ [Hb_pipe₂ Hb_main₂] Hb₀
    iintro %outs₀ %houts₀
    subst houts₀; subst hk_wp
    dsimp only
    step_wp_itree_dag
    wp_bind
    gen_wp_cont
    ispecialize Hb_pipe₂ $$ %(300 : Int) %(400 : Int) %(100 : Int) %(200 : Int)
      %(100 : Int) %(200 : Int) %(300 : Int) %(400 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [
        .pair (.lit (.int 100)) (.lit (.int 200)),
        .pair (.lit (.int 300)) (.lit (.int 400))]⌝))) $$ [Hb_main₂] Hb_pipe₂
    iintro %outs_p2 %houts_p2
    subst houts_p2; subst hk_wp
    dsimp only
    step_wp_itree_dag
    wp_bind
    gen_wp_cont
    ispecialize Hb_main₂ $$ %(100 : Int) %(200 : Int) %(300 : Int) %(400 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [
        .pair (.lit (.int 300)) (.lit (.int 400)),
        .pair (.lit (.int 100)) (.lit (.int 200))]⌝))) $$ [] Hb_main₂
    iintro %outs_m2 %houts_m2
    subst houts_m2; subst hk_wp
    rw [← hk2]
    dsimp only [mainSwapK2]
    step_wp_itree_dag
    try wp_val
  · iapply (hwp_swap 1 2 3 4)

theorem swap_same_mut_pair_adequate :
    let baseEnv : FnEnv EmptyE := fun nm => if nm == "swap" then some f_sem_swap_same_mut_pair else none
    let lp := multiCallerLinkedProg swapSameMutPairSafeDecl mainSwapSameMutPairDecl
      f_sem_swap_same_mut_pair (mainSwapSameMutPairSem baseEnv)
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_same_mut_pair" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 1000)]) :=
  multiCallerDag_adequate_of_wp
    swapSameMutPairSafeDecl mainSwapSameMutPairDecl f_sem_swap_same_mut_pair mainSwapSameMutPairSem 1000
    swapSameMutPairSafeDecl_wf (by decide) (by decide) (by decide)
    (swapSameMutPair_borrowChecksSafeNested _ _)
    mainSwapSameMutPair_borrowChecksSafeNested
    (hwp := fun [_] => mainSwapSameMutPair_wp f_sem_swap_same_mut_pair
      (fun [_] a b c d => swapSameMutPair_wp_spec a b c d))

end LeanDev.LLBC.GenericSafeRepeatedLifetimes
