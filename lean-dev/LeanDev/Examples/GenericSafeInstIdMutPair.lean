import LeanDev.LLBCSharp.Generic.SubstTopExpandFanoutDeriv
import LeanDev.LLBCSharp.Generic.GenDerivs
import LeanDev.Examples.GenericSafeCallersMulti
import LeanDev.Examples.NormITreeLhs
import LeanDev.LinkedProgNestedAdequacy

/-!
# Closed Multi-Lifetime `id<(&'2 mut Int, &'3 mut Int)>` Instantiation & Adequacy (`Examples/GenericSafeInstIdMutPair.lean`)

Self-contained Stage 3b-3 payoff instantiating the single-pass polymorphic `idGenDeriv` at
`θ_mutPair 2 3 := fun _ => .pair (.refMut 2 .int) (.refMut 3 .int)` (2 distinct inner mutable
lifetimes) via path-indexed `expandRefMut = true` fan-out
(`borrowChecksSafeNested_of_genDeriv_flat_expand_fanout_with` / `synthGenFnSemFlatExpandFanout`),
proving its full `wpPure` functional correctness specification (`idMutPair_wp_spec`), and
deriving the closed, unconditional `_root_.Iris.ProgramLogic.adequate .NotStuck` theorem
`id_mut_pair_adequate` returning `.val [.lit (.int 0)]` (zero monomorphic re-borrow-checking!).
-/

namespace LeanDev.LLBC.GenericSafeMultiInst

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.Generic LeanDev.LLBCSharp.Generic.Decls
open LeanDev.LLBC.GenericSafeMulti
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Path-Indexed Loan/Sym Maps & Concrete State Helpers -/

private def θ_mutPair (r₁ r₂ : LLBC.RegionVar) : TySubst :=
  fun _ => .pair (.refMut r₁ .int) (.refMut r₂ .int)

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

private def idMutPairLoanOf : PathLoanFn :=
  fun σ p => 100 + pairNat σ (encodePath p)

private def idMutPairSymOf : PathSymFn :=
  fun σ p => 100 + pairNat σ (encodePath p)

private theorem idMutPairSymOf_ge (σ : LLBCSharp.SymId) (p : List Bool) :
    100 ≤ (idMutPairSymOf σ p : Nat) :=
  Nat.le_add_right 100 _

private theorem idMutPairLoanOf_inj : PathFnInjective idMutPairLoanOf := by
  intro σ₁ p₁ σ₂ p₂ h
  unfold idMutPairLoanOf at h
  have hp := pairNat_inj (Nat.add_left_cancel h)
  exact ⟨hp.1, encodePath_inj hp.2⟩

private theorem idMutPairSymOf_inj : PathFnInjective idMutPairSymOf := by
  intro σ₁ p₁ σ₂ p₂ h
  unfold idMutPairSymOf at h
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

/-! ## Section 2: `id<(&'2 mut Int, &'3 mut Int)>` Generic Instantiation -/

private theorem idMutPair_wf : FunDeclFlatSubstWFExpandFanout idGenDecl (θ_mutPair 2 3) := by
  refine ⟨validTySubstMultiBool_sound (by decide), by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, rfl, ?_, rfl, rfl, by decide, by decide, rfl, by decide⟩
  · intro tp htp _; simp only [idGenDecl, List.mem_singleton] at htp; subst htp; rfl
  · intro tp htp hnb; simp only [idGenDecl, List.mem_singleton] at htp; subst htp; cases hnb
  · intro tp htp r_tp hr; simp only [idGenDecl, List.mem_singleton] at htp; subst htp; cases hr; decide
  · intro tp htp tp' htp' hne _
    simp only [idGenDecl, List.mem_singleton] at htp htp'; subst htp htp'; exact absurd rfl hne
  · intro tp htp _; simp only [idGenDecl, List.mem_singleton] at htp; subst htp; decide
  · intro p hp; simp only [idGenDecl, List.mem_singleton] at hp; subst hp
    simp [idGenDecl, tvarInEF]
  · simp [idGenDecl, tvarInEF]
  · intro p hp; simp only [idGenDecl, List.mem_singleton] at hp; subst hp
    simp [idGenDecl, explicitRegsInEF]
  · simp [idGenDecl, explicitRegsInEF]
  · intro p hp; simp only [idGenDecl, List.mem_singleton] at hp; subst hp; decide
  · decide
  · intro p hp; simp only [idGenDecl, List.mem_singleton] at hp; subst hp
    simp [idGenDecl, adtTyArgsNoBorrowsEF]
  · simp [idGenDecl, adtTyArgsNoBorrowsEF]
  · intro tp htp _ _
    simp only [idGenDecl, List.mem_singleton] at htp; subst htp; rfl

private theorem idMutPair_eval_valid :
    symEvalStmtGen_validExpandFanout idMutPairLoanOf idMutPairSymOf
      (noReorgHintEF idGenDecl.tyParams) (noRelHintEF idGenDecl.tyParams)
      idGenDecl.regions (θ_mutPair 2 3) idGenDeriv.hevalOfEF := by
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

private theorem id_Ω_er_c_get?_cases {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (h : (substGStateExpandFanout idMutPairLoanOf idMutPairSymOf idGenDecl.tyParams (θ_mutPair 2 3)
      (id_Ω_exit.eraseIdent (.unnamed 0))).get? id = some v) :
    (id = .var "ret" ∧ v = substGValExpandPath idMutPairLoanOf idMutPairSymOf (θ_mutPair 2 3) (.symB 0 (.tvar 0))) ∨
    (id = .var "x" ∧ v = substGValExpandPath idMutPairLoanOf idMutPairSymOf (θ_mutPair 2 3) (.bot (.tvar 0))) := by
  rw [substGStateExpandFanout_lookupIdent?] at h
  cases hlk : (id_Ω_exit.eraseIdent (.unnamed 0)).lookupIdent? id with
  | none => rw [hlk] at h; cases h
  | some gv =>
    rw [hlk] at h; cases h
    rcases id_Ω_er_lookupIdent?_cases hlk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

private theorem id_Ω_er_c_subst0_get?_cases {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (h : ((substGStateExpandFanout idMutPairLoanOf idMutPairSymOf idGenDecl.tyParams (θ_mutPair 2 3)
      (id_Ω_exit.eraseIdent (.unnamed 0))).substLoan
      (idMutPairLoanOf 2 [false]) (idMutPairLoanOf 0 [false])).get? id = some v) :
    (id = .var "ret" ∧ v = (substGValExpandPath idMutPairLoanOf idMutPairSymOf (θ_mutPair 2 3) (.symB 0 (.tvar 0))).substLoan
      (idMutPairLoanOf 2 [false]) (idMutPairLoanOf 0 [false])) ∨
    (id = .var "x" ∧ v = (substGValExpandPath idMutPairLoanOf idMutPairSymOf (θ_mutPair 2 3) (.bot (.tvar 0))).substLoan
      (idMutPairLoanOf 2 [false]) (idMutPairLoanOf 0 [false])) := by
  change ((substGStateExpandFanout idMutPairLoanOf idMutPairSymOf idGenDecl.tyParams (θ_mutPair 2 3)
    (id_Ω_exit.eraseIdent (.unnamed 0))).substLoan
    (idMutPairLoanOf 2 [false]) (idMutPairLoanOf 0 [false])) id = some v at h
  rw [LLBCSharp.State.substLoan_apply] at h
  cases hlk : (substGStateExpandFanout idMutPairLoanOf idMutPairSymOf idGenDecl.tyParams (θ_mutPair 2 3)
      (id_Ω_exit.eraseIdent (.unnamed 0))).get? id with
  | none => change _ = none at hlk; rw [hlk] at h; cases h
  | some cv =>
    change _ = some cv at hlk; rw [hlk] at h; cases h
    rcases id_Ω_er_c_get?_cases hlk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

private theorem idMutPair_exit_valid :
    GenDerivFlatExitValidExpandFanout idMutPairLoanOf idMutPairSymOf idFinalHint (θ_mutPair 2 3)
      idGenDeriv.hinitOfEF idGenDeriv.hexitOfEF := by
  refine ⟨?_, fun p hp hpan => by
    simp only [GenDeriv.SOfEF, idGenDeriv, List.mem_singleton] at hp
    subst hp; cases hpan⟩
  intro p hp hret
  simp only [GenDeriv.SOfEF, GenDeriv.hinitOfEF, idGenDeriv] at hp ⊢
  simp only [List.mem_singleton] at hp
  subst hp
  dsimp only [pickFinalRetEF, pickFinalEF]
  rw [idFinalHint_exit]
  refine ⟨rfl, ?_,
    fun σ pt => id_Ω_exit_freshLoan _,
    fun σ pt => id_Ω_exit_freshSym (idMutPairSymOf_ge σ pt),
    fun σ pt => idFinalState_freshLoan _,
    fun σ pt => idFinalState_freshSym (idMutPairSymOf_ge σ pt)⟩
  dsimp only [finalSymRelOfEF, idFinal, StateRelGen.validTopExpandFanout,
    StateRelGen.validForConcreteExpandFanout, StateRelGen.validToAbsNonNestedExpandFanout]
  refine ⟨⟨trivial, trivial, trivial⟩, ⟨⟨trivial, trivial, fun _ h => by cases h⟩, ?_, ?_⟩,
    ⟨by (conv => whnf); trivial, trivial, trivial⟩⟩
  · right
    refine ⟨by decide, idMutPairLoanOf_inj, idMutPairSymOf_inj,
      fun pt => id_Ω_er_freshLoan _,
      fun pt => id_Ω_er_freshLoan _,
      fun pt => id_Ω_er_freshSym (idMutPairSymOf_ge 0 pt),
      fun pt => id_Ω_er_freshSym (idMutPairSymOf_ge 2 pt),
      fun σ₀ pt _ => by
        have hge := idMutPairSymOf_ge σ₀ pt
        dsimp only [LLBCSharp.SymId] at hge ⊢; omega, ?_⟩
    dsimp only [refMutPathsEF, validSubstSymBLoanFoldEF, substGTySym, θ_mutPair]
    refine ⟨freshLoan_of_2vars (fun _ _ => id_Ω_er_c_get?_cases) rfl,
      validSubstLoan_mut_of_2vars (fun _ _ => id_Ω_er_c_get?_cases) rfl,
      freshLoan_of_2vars (fun _ _ => id_Ω_er_c_subst0_get?_cases) rfl,
      validSubstLoan_mut_of_2vars (fun _ _ => id_Ω_er_c_subst0_get?_cases) rfl,
      trivial⟩
  · intro idx A_c hA
    exact (by decide : ∀ B ∈ _,
      B.pendingProjLoansData.Nodup ∧ B.pendingProjBorrowsData.Nodup)
      A_c (List.mem_of_find?_eq_some hA)

noncomputable def idMutPairSem (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  synthGenFnSemFlatExpandFanout idMutPairLoanOf idMutPairSymOf
    (noReorgHintEF idGenDecl.tyParams) (noRelHintEF idGenDecl.tyParams)
    prog fnEnv (θ_mutPair 2 3) idGenDeriv idFinalHint

noncomputable def f_sem_id_mut_pair : FnSem EmptyE :=
  idMutPairSem [] (fun _ => none)

theorem idMutPair_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv idMutPairSafeDecl.toSymbolicFunDecl f_sem_id_mut_pair := by
  change BorrowChecksSafeNested prog fnEnv
    (substGFunDecl (θ_mutPair 2 3) idGenDecl).toSymbolicFunDecl
    (synthGenFnSemFlatExpandFanout idMutPairLoanOf idMutPairSymOf
      (noReorgHintEF idGenDecl.tyParams) (noRelHintEF idGenDecl.tyParams)
      prog fnEnv (θ_mutPair 2 3) idGenDeriv idFinalHint)
  exact borrowChecksSafeNested_of_genDeriv_flat_expand_fanout_with
    idMutPairLoanOf idMutPairSymOf _ _ prog fnEnv (θ_mutPair 2 3)
    idMutPairLoanOf_inj idMutPairSymOf_inj idMutPair_wf idGenDeriv idFinalHint
    (fun σ pt => id_Ω₀_freshLoan _)
    (fun σ pt => id_Ω₀_freshSym (idMutPairSymOf_ge σ pt))
    idMutPair_eval_valid idMutPair_exit_valid

/-! ## Section 3: Functional Correctness (`idMutPair_wp_spec`) -/

private abbrev id_Ω_mid : LLBCSharp.State :=
  applySubstSymBLoanFoldEF idMutPairLoanOf 2 0
    (substGStateExpandFanout idMutPairLoanOf idMutPairSymOf idGenDecl.tyParams
      (θ_mutPair 2 3) (id_Ω_exit.eraseIdent (LLBCSharp.Ident.unnamed 0)))
    [[false], [true]]

private theorem id_ret_get_eq₁ :
    Std.DTreeMap.Internal.Impl.Const.get?
      (@Std.DTreeMap.filterMap LLBCSharp.Ident (fun _ => LLBCSharp.Val) (fun _ => LLBCSharp.Val) compare
        (fun _ v => some (LLBCSharp.Val.substLoan (idMutPairLoanOf 2 [true]) (idMutPairLoanOf 0 [true]) v))
        (@Std.DTreeMap.filterMap LLBCSharp.Ident (fun _ => LLBCSharp.Val) (fun _ => LLBCSharp.Val) compare
          (fun _ v => some (LLBCSharp.Val.substLoan (idMutPairLoanOf 2 [false]) (idMutPairLoanOf 0 [false]) v))
          (@Std.DTreeMap.Const.alter LLBCSharp.Ident compare LLBCSharp.Val
            (@Std.DTreeMap.Const.alter LLBCSharp.Ident compare LLBCSharp.Val
              (@Std.DTreeMap.empty LLBCSharp.Ident (fun _ => LLBCSharp.Val) compare)
              (LLBCSharp.Ident.var "ret") fun _ =>
              some (substGValExpandPath idMutPairLoanOf idMutPairSymOf (θ_mutPair 2 3) (GVal.symB 0 (GTy.tvar 0))))
            (LLBCSharp.Ident.var "x") fun _ =>
            some (substGValExpandPath idMutPairLoanOf idMutPairSymOf (θ_mutPair 2 3) (GVal.bot (GTy.tvar 0)))))).inner
      (LLBCSharp.Ident.var "ret") =
      some (.pair (.borrowMut 112 (.sym 105 .int)) (.borrowMut 118 (.sym 109 .int))) := by
  change Std.DTreeMap.Const.get? _ _ = _
  simp only [Std.DTreeMap.Const.get?_filterMap, Std.DTreeMap.Const.get?_alter]
  decide

private theorem id_ret_get_eq₂ :
    ((id_Ω_mid.update
      ((substGHoleFanout (GHole.inVar (LLBCSharp.Ident.var "ret") GHole.hole)).step
        LLBCSharp.ValStep.fst)
      (expandSymBVal idMutPairLoanOf idMutPairSymOf 2 [false]
        (toSymbolicTy (LLBC.Ty.refMut 2 LLBC.Ty.int)))).getD id_Ω_mid).get?
      (LLBCSharp.Ident.var "ret") =
      some (.pair (.borrowMut 112 (.sym 112 .int)) (.borrowMut 118 (.sym 109 .int))) := by
  have h1 : id_Ω_mid.get? (LLBCSharp.Ident.var "ret") =
      some (.pair (.borrowMut 112 (.sym 105 .int)) (.borrowMut 118 (.sym 109 .int))) :=
    id_ret_get_eq₁
  have hupd : id_Ω_mid.update
      ((substGHoleFanout (GHole.inVar (LLBCSharp.Ident.var "ret") GHole.hole)).step
        LLBCSharp.ValStep.fst)
      (expandSymBVal idMutPairLoanOf idMutPairSymOf 2 [false]
        (toSymbolicTy (LLBC.Ty.refMut 2 LLBC.Ty.int))) =
      some (id_Ω_mid.set (LLBCSharp.Ident.var "ret")
        (.pair (.borrowMut 112 (.sym 112 .int)) (.borrowMut 118 (.sym 109 .int)))) := by
    have hlook : id_Ω_mid.lookup (LLBCSharp.Hole.id (LLBCSharp.Ident.var "ret")) =
        some (.pair (.borrowMut 112 (.sym 105 .int)) (.borrowMut 118 (.sym 109 .int))) := h1
    dsimp only [substGHoleFanout, substGValHole, LLBCSharp.State.update]
    rw [hlook]
    dsimp only [LLBCSharp.State.update]
    rfl
  rw [hupd, Option.getD_some]
  change (id_Ω_mid.set (LLBCSharp.Ident.var "ret")
    (.pair (.borrowMut 112 (.sym 112 .int)) (.borrowMut 118 (.sym 109 .int))))
    (LLBCSharp.Ident.var "ret") = _
  simp [LLBCSharp.State.set_apply]

theorem idMutPair_wp_spec [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (v₀ v₁ : Int) :
    ⊢@{IProp LLBC.Iris.LLBCS}
      wpPure ⊤ (f_sem_id_mut_pair [.pair (.lit (.int v₀)) (.lit (.int v₁))]) (fun r => Sum.casesOn r (fun r => iprop(
        ⌜r.1 = .pair (.lit (.int v₀)) (.lit (.int v₁))⌝ ∗
        ∃ b₂ b₃, ⌜r.2 = [b₂, b₃]⌝ ∗
          (∀ (z₀ : Int), wpPure ⊤ (b₂ [.lit (.int z₀)])
            (fun outs => iprop(⌜outs = [.lit (.int z₀)]⌝))) ∗
          (∀ (z₁ : Int), wpPure ⊤ (b₃ [.lit (.int z₁)])
            (fun outs => iprop(⌜outs = [.lit (.int z₁)]⌝)))))
        (fun _ => iprop(False))) := by
  istart
  unfold wpPure f_sem_id_mut_pair idMutPairSem synthGenFnSemFlatExpandFanout
  conv => arg 2; arg 3; norm_itree_lhs
  rw [id_ret_get_eq₁]
  conv => arg 2; arg 3; norm_itree_lhs
  have h2 := id_ret_get_eq₂
  change Quot.lift (fun m => Std.DTreeMap.Const.get? m (LLBCSharp.Ident.var "ret")) _
      ((id_Ω_mid.update
        ((substGHoleFanout (GHole.inVar (LLBCSharp.Ident.var "ret") GHole.hole)).step
          LLBCSharp.ValStep.fst)
        (expandSymBVal idMutPairLoanOf idMutPairSymOf 2 [false]
          (toSymbolicTy (LLBC.Ty.refMut 2 LLBC.Ty.int)))).getD id_Ω_mid).env.inner.inner = _ at h2
  rw [h2]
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

/-! ## Section 4: Closed End-to-End Adequacy (`id_mut_pair_adequate`) -/

private theorem borrowChecksSafeNested_congr_fnEnv {E : Effect}
    {prog : LLBCSharp.Prog} {fnEnv₀ fnEnv₁ : FnEnv E} {fd : LLBCSharp.FunDecl}
    {fSem : FnSem E}
    (h : ∀ fn ∈ fd.body.calledFuns, fnEnv₁ fn = fnEnv₀ fn)
    (hbc : BorrowChecksSafeNested prog fnEnv₀ fd fSem) :
    BorrowChecksSafeNested prog fnEnv₁ fd fSem := by
  have h' : ∀ fn, fd.body.callsFun? fn = true → fnEnv₁ fn = fnEnv₀ fn :=
    fun fn hc => h fn (fd.body.callsFun?_mem_calledFuns fn hc)
  rcases hbc with hflat | hnest | ⟨hnot1b, hdag⟩
  · exact .inl (BorrowChecksSem.congr_fnEnv h' hflat)
  · exact .inr (.inl (BorrowChecksSemNested.congr_fnEnv h' hnest))
  · exact .inr (.inr ⟨hnot1b, BorrowChecksSemDag.congr_fnEnv h' hdag⟩)

def mainIdMutPairLinkedProg (f_sem_id : FnSem EmptyE) : LinkedProgNested EmptyE :=
  let baseEnv : FnEnv EmptyE := fun nm => if nm == "id" then some f_sem_id else none
  { externFuns := []
    safeFuns := [idMutPairSafeDecl, SafeFunDecl.ofDecl mainIdMutPairDecl]
    safeFnEnv := fun nm =>
      if nm == idMutPairSafeDecl.decl.name then some f_sem_id
      else if nm == mainIdMutPairDecl.name then some (mainIdMutPairSem baseEnv)
      else none }

local macro "step_wp_itree_wp" : tactic =>
  `(tactic| ((conv => arg 2; arg 3; norm_itree_lhs); try wp_pures))

private theorem mainIdMutPair_adequate (f_sem_id : FnSem EmptyE)
    (hbc_id : BorrowChecksSafeNested (mainIdMutPairLinkedProg f_sem_id).toSymbolicProg
      (mainIdMutPairLinkedProg f_sem_id).fnEnv idMutPairSafeDecl.toSymbolicFunDecl f_sem_id)
    (hwp_id : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (v₀ v₁ : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_id [.pair (.lit (.int v₀)) (.lit (.int v₁))]) (fun r => Sum.casesOn r (fun r => iprop(
          ⌜r.1 = .pair (.lit (.int v₀)) (.lit (.int v₁))⌝ ∗
          ∃ b₂ b₃, ⌜r.2 = [b₂, b₃]⌝ ∗
            (∀ (z₀ : Int), wpPure ⊤ (b₂ [.lit (.int z₀)])
              (fun outs => iprop(⌜outs = [.lit (.int z₀)]⌝))) ∗
            (∀ (z₁ : Int), wpPure ⊤ (b₃ [.lit (.int z₁)])
              (fun outs => iprop(⌜outs = [.lit (.int z₁)]⌝)))))
          (fun _ => iprop(False)))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_mut_pair" [])
      (initPLProgRtState (mainIdMutPairLinkedProg f_sem_id).toPLProg)
      (fun v _ => v = .val [.lit (.int 0)]) := by
  let baseEnv : FnEnv EmptyE := fun nm => if nm == "id" then some f_sem_id else none
  let lp := mainIdMutPairLinkedProg f_sem_id
  have hne : idMutPairSafeDecl.decl.name ≠ mainIdMutPairDecl.name := by decide
  have hnodup : (lp.allSigs.map (·.name)).Nodup := by
    simp [lp, mainIdMutPairLinkedProg, LinkedProgNested.allSigs, LLBC.FunDecl.sig, hne]
  have hsafe_wf : ∀ fd ∈ lp.safeFuns, funDeclNestedSigWF fd.toSymbolicFunDecl = true := by
    intro fd hfd
    simp only [lp, mainIdMutPairLinkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
    rcases hfd with rfl | rfl
    · exact idMutPairSafeDecl_wf
    · decide
  have hcalled : (SafeFunDecl.ofDecl mainIdMutPairDecl).toSymbolicFunDecl.body.calledFuns = ["id"] := by
    decide
  have hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem := by
    intro fd hfd
    simp only [lp, mainIdMutPairLinkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
    rcases hfd with rfl | rfl
    · exact ⟨f_sem_id,
        by simp only [lp, mainIdMutPairLinkedProg, LinkedProgNested.fnEnv, List.find?_nil,
          beq_self_eq_true, ↓reduceIte],
        hbc_id⟩
    · refine ⟨mainIdMutPairSem baseEnv,
        by simp only [lp, mainIdMutPairLinkedProg, LinkedProgNested.fnEnv, List.find?_nil,
          _root_.beq_false_of_ne hne.symm, beq_self_eq_true, ↓reduceIte]; rfl, ?_⟩
      refine borrowChecksSafeNested_congr_fnEnv (fun fn hmem => ?_)
        (mainIdMutPair_borrowChecksSafeNested baseEnv)
      rw [hcalled] at hmem
      simp only [List.mem_singleton] at hmem
      subst hmem
      simp only [lp, mainIdMutPairLinkedProg, LinkedProgNested.fnEnv, List.find?_nil,
        idMutPairSafeDecl, SafeFunDecl.inferOfDecl, beq_self_eq_true, ↓reduceIte, baseEnv]
  refine pl_adequate_lit_of_linkedProgNested_wp (GF := LLBC.Iris.LLBCS) (lp := lp)
    hnodup (fun _ h => nomatch h) hsafe_wf hbc (.int 0)
    (sig := mainIdMutPairDecl.sig)
    (by simp [lp, LinkedProgNested.findSig?, mainIdMutPairLinkedProg, LinkedProgNested.allSigs,
      LLBC.FunDecl.sig, hne])
    rfl rfl (f_sem := mainIdMutPairSem baseEnv)
    (by simp only [lp, mainIdMutPairLinkedProg, LinkedProgNested.fnEnv, LLBC.FunDecl.sig,
      List.find?_nil, _root_.beq_false_of_ne hne.symm, beq_self_eq_true, ↓reduceIte]; rfl)
    (fun [_] _ => ?_) rfl
  imodintro; iexists (fun _ => MagicSpecs.empty)
  isplitl []
  · ipureintro; exact fun _ h => nomatch h
  unfold mainIdMutPairSem
  conv => arg 2; arg 3; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree_wp
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => Sum.casesOn r (fun r => iprop(⌜r.1 = .pair (.lit (.int 10)) (.lit (.int 20))⌝ ∗
      ∃ b₂ b₃, ⌜r.2 = [b₂, b₃]⌝ ∗
        (∀ (z₀ : Int), wpPure ⊤ (b₂ [.lit (.int z₀)])
          (fun outs => iprop(⌜outs = [.lit (.int z₀)]⌝))) ∗
        (∀ (z₁ : Int), wpPure ⊤ (b₃ [.lit (.int z₁)])
          (fun outs => iprop(⌜outs = [.lit (.int z₁)]⌝)))))
      (fun _ => iprop(False))))
  · iintro %res Hres
    rcases res with ⟨rv, bs⟩ | pbs
    · icases Hres with ⟨%hres, %b₂, %b₃, %hbacks, Hb₂, Hb₃⟩
      dsimp only at hres hbacks
      subst hres; subst hbacks
      step_wp_itree_wp
      wp_bind
      ispecialize Hb₂ $$ %(100 : Int)
      iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
        (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 100)]⌝))) $$ [Hb₃] Hb₂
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
    · iexfalso; iexact Hres
  · iapply (hwp_id 10 20)

theorem id_mut_pair_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_mut_pair" [])
      (initPLProgRtState (mainIdMutPairLinkedProg f_sem_id_mut_pair).toPLProg)
      (fun v _ => v = .val [.lit (.int 0)]) :=
  mainIdMutPair_adequate f_sem_id_mut_pair
    (idMutPair_borrowChecksSafeNested _ _)
    (fun [_] v₀ v₁ => idMutPair_wp_spec v₀ v₁)

end LeanDev.LLBC.GenericSafeMultiInst
