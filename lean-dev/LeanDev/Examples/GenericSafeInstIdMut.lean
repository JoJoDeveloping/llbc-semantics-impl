import LeanDev.LLBCSharp.Generic.SubstTopExpand
import LeanDev.LLBCSharp.Generic.GenDerivs
import LeanDev.Examples.GenericSafeAdequacyPure

/-!
# Closed Stage 3 `id<&'2 mut Int>` Adequacy Instance (`Examples/GenericSafeInstIdMut.lean`)

Derives the closed, unconditional `_root_.Iris.ProgramLogic.adequate .NotStuck` theorem
`id_mut_int_adequate` directly from `idGenDeriv` + `θ_mutInt 2` + `idFinalHint` via
`borrowChecksSafeNested_of_genDeriv_flat_expand_with` and `synthGenFnSemFlatExpand`
(`expandRefMut = true`), without monomorphic re-borrow-checking.
-/

namespace LeanDev.LLBC.GenericSafe

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.Generic LeanDev.LLBCSharp.Generic.Decls
open LeanDev.LLBC.GenericSafeExterns
open LeanDev.LLBC.GenericSafeCallers
open LeanDev.LLBC.GenericSafeAdequacyPure
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

private abbrev noReorgHint (tps : List TyParamDecl) : ReorgHint tps := fun _ _ => none
private abbrev noRelHint (tps : List TyParamDecl) : RelHint tps := fun _ _ => none

private def idMutLoanOf : LLBCSharp.SymId → LLBC.Loan := fun σ => σ + 100

private theorem idMutLoanOf_inj : Function.Injective idMutLoanOf := by
  intro a b h
  unfold idMutLoanOf LLBC.Loan at h
  exact Nat.add_right_cancel h

private theorem idMutInt_wf : FunDeclFlatSubstWFExpand idGenDecl (θ_mutInt 2) := by
  refine ⟨validTySubst_id_mutInt, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_,
    by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro tp htp _; simp only [idGenDecl, List.mem_singleton] at htp; subst htp; exact ⟨10, rfl⟩
  · intro tp htp hnb; simp only [idGenDecl, List.mem_singleton] at htp; subst htp; simp at hnb
  · intro tp htp r_tp hr; simp only [idGenDecl, List.mem_singleton] at htp; subst htp; cases hr; decide
  · intro tp htp tp' htp' hne _
    simp only [idGenDecl, List.mem_singleton] at htp htp'; subst htp htp'; exact absurd rfl hne
  · intro tp htp _; simp only [idGenDecl, List.mem_singleton] at htp; subst htp; decide
  · intro p hp; simp only [idGenDecl, List.mem_singleton] at hp; subst hp; decide
  · decide
  · intro p hp; simp only [idGenDecl, List.mem_singleton] at hp; subst hp; decide
  · decide
  · intro p hp; simp only [idGenDecl, List.mem_singleton] at hp; subst hp; decide
  · decide
  · intro p hp; simp only [idGenDecl, List.mem_singleton] at hp; subst hp; decide
  · decide
  · intro tp htp _ _
    simp only [idGenDecl, List.mem_singleton] at htp; subst htp; rfl

private theorem idMutInt_eval_valid (fnRegs : List LLBC.RegionVar) :
    symEvalStmtGen_validExpand idMutLoanOf (noReorgHint idGenDecl.tyParams)
      (noRelHint idGenDecl.tyParams) fnRegs (θ_mutInt 2) idGenDeriv.hevalOf := by
  dsimp only [GenDeriv.hevalOf, idGenDeriv]
  repeat' constructor
  all_goals first | rfl | trivial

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

private theorem id_Ω_er_c_abs_eq :
    (substGStateWith true idMutLoanOf idGenDecl.tyParams (θ_mutInt 2)
      (id_Ω_exit.eraseIdent (.unnamed 0))).abs =
      [{ absId := 1, regions := [2],
         vals := [.borrowMut 101 (.ignored .int), .loanMut 100 .int],
         projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false }] := by
  decide

private theorem idMutInt_exit_valid :
    GenDerivFlatExitValidExpand idMutLoanOf idFinalHint (θ_mutInt 2)
      idGenDeriv.hinitOf idGenDeriv.hexitOf := by
  intro p hp hret
  simp only [GenDeriv.SOf, GenDeriv.hinitOf, idGenDeriv] at hp ⊢
  simp only [List.mem_singleton] at hp
  subst hp
  dsimp only [pickFinalRet]
  rw [pickFinal_some idFinalHint_exit]
  dsimp only [finalSymRelOf, idFinal, StateRelGen.validForConcrete]
  refine ⟨rfl, ?_, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · constructor
    · (conv => whnf); trivial
    · constructor
      · trivial
      · (conv => whnf); trivial
  · intro _ h; simp at h
  · intro _ h; simp at h
  · intro _ h; simp at h
  · intro _ h; simp at h
  · intro _ ρ_r τ_in hty _
    simp only [substGTySym] at hty
    cases hty
    let Ω_er := id_Ω_exit.eraseIdent (.unnamed 0)
    let Ω_c := substGStateWith true idMutLoanOf idGenDecl.tyParams (θ_mutInt 2) Ω_er
    refine ⟨fun σ hne => idMutLoanOf_inj.ne hne, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Ω_c.FreshLoan 102
      intro hmem
      rcases hmem with ⟨id, vc, hid, hvc⟩ | ⟨Ac, hAc, hAc_l⟩
      · rw [substGStateWith_lookupIdent?] at hid
        cases hlook : Ω_er.lookupIdent? id with
        | none => rw [hlook] at hid; cases hid
        | some v =>
          rw [hlook] at hid; cases hid
          rcases id_Ω_er_lookupIdent?_cases hlook with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            (revert hvc; decide)
      · dsimp only [Ω_c] at hAc
        rw [id_Ω_er_c_abs_eq, List.mem_singleton] at hAc
        subst hAc
        revert hAc_l; decide
    · show Ω_c.ValidSubstLoan 100
      left
      refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · let Ac : LLBCSharp.RegionAbs :=
          { absId := 1, regions := [2],
            vals := [.borrowMut 101 (.ignored .int), .loanMut 100 .int],
            projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false }
        refine Or.inr ⟨Ac, ?_, by decide⟩
        dsimp only [Ω_c]; rw [id_Ω_er_c_abs_eq]; exact List.mem_cons_self
      · intro id vc hvc
        rw [substGStateWith_lookupIdent?] at hvc
        cases hlook : Ω_er.lookupIdent? id with
        | none => rw [hlook] at hvc; cases hvc
        | some v =>
          rw [hlook] at hvc; cases hvc
          rcases id_Ω_er_lookupIdent?_cases hlook with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
      · intro id₁ id₂ vc₁ vc₂ hne hvc₁ hvc₂ hb₁
        rw [substGStateWith_lookupIdent?] at hvc₁ hvc₂
        cases hl₁ : Ω_er.lookupIdent? id₁ with
        | none => rw [hl₁] at hvc₁; cases hvc₁
        | some v₁ =>
          cases hl₂ : Ω_er.lookupIdent? id₂ with
          | none => rw [hl₂] at hvc₂; cases hvc₂
          | some v₂ =>
            rw [hl₁] at hvc₁; cases hvc₁
            rw [hl₂] at hvc₂; cases hvc₂
            rcases id_Ω_er_lookupIdent?_cases hl₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases id_Ω_er_lookupIdent?_cases hl₂ with ⟨hret2, _⟩ | ⟨_, rfl⟩
              · exact absurd hret2.symm hne
              · rfl
            · simp [substGValWith, LLBCSharp.Val.containsBorrowMut] at hb₁
      · have habs0 : Ω_c.absCountBorrowMut 100 = 0 := by
          dsimp only [Ω_c, LLBCSharp.State.absCountBorrowMut]
          rw [id_Ω_er_c_abs_eq]; decide
        omega
      · rintro ⟨_, h1⟩
        have habs0 : Ω_c.absCountBorrowMut 100 = 0 := by
          dsimp only [Ω_c, LLBCSharp.State.absCountBorrowMut]
          rw [id_Ω_er_c_abs_eq]; decide
        omega
      · rintro (⟨id, vc, hid, hvc⟩ | ⟨Ac, hAc, hAc_s⟩)
        · rw [substGStateWith_lookupIdent?] at hid
          cases hlook : Ω_er.lookupIdent? id with
          | none => rw [hlook] at hid; cases hid
          | some v =>
            rw [hlook] at hid; cases hid
            rcases id_Ω_er_lookupIdent?_cases hlook with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
              (revert hvc; decide)
        · dsimp only [Ω_c] at hAc
          rw [id_Ω_er_c_abs_eq, List.mem_singleton] at hAc
          subst hAc
          revert hAc_s; decide
      · rintro (⟨id, vc, hid, hvc⟩ | ⟨Ac, hAc, hAc_b⟩)
        · rw [substGStateWith_lookupIdent?] at hid
          cases hlook : Ω_er.lookupIdent? id with
          | none => rw [hlook] at hid; cases hid
          | some v =>
            rw [hlook] at hid; cases hid
            rcases id_Ω_er_lookupIdent?_cases hlook with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
              (revert hvc; decide)
        · dsimp only [Ω_c] at hAc
          rw [id_Ω_er_c_abs_eq, List.mem_singleton] at hAc
          subst hAc
          revert hAc_b; decide
    · intro A hA v hv
      rw [id_Ω_er_abs_eq, List.mem_singleton] at hA
      subst hA; cases hv
    · intro A hA q hq
      rw [id_Ω_er_abs_eq, List.mem_singleton] at hA
      subst hA
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> rfl
    · intro id' w hne hlook
      rcases id_Ω_er_lookupIdent?_cases hlook with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact absurd rfl hne
      · rfl
    · refine ⟨(id_Ω_exit.eraseIdent (.unnamed 0)).updateHole? (.inVar (.var "ret") .hole) (.bot (.tvar 0)) |>.get!,
        rfl, ?_⟩
      intro v_b hv
      change ((id_Ω_exit.eraseIdent (.unnamed 0)).updateHole? (.inVar (.var "ret") .hole)
        (.bot (.tvar 0))).get!.lookupIdent? (.var "ret") = some v_b at hv
      have heq : ((id_Ω_exit.eraseIdent (.unnamed 0)).updateHole? (.inVar (.var "ret") .hole)
          (.bot (.tvar 0))).get!.lookupIdent? (.var "ret") = some (.bot (.tvar 0)) := by decide
      rw [heq] at hv; cases hv; rfl
  · intro A_c hA
    conv at hA => lhs; whnf
    cases hA
    decide
  · intro σ
    dsimp only [GState.FreshLoan, GState.containsLoan, id_Ω_exit]
    conv => lhs; whnf
  · intro σ
    dsimp only [GState.FreshLoan, GState.containsLoan, idFinalState]
    conv => lhs; whnf

noncomputable def idMutIntSem (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  synthGenFnSemFlatExpand idMutLoanOf (noReorgHint idGenDecl.tyParams)
    (noRelHint idGenDecl.tyParams) prog fnEnv (θ_mutInt 2) idGenDeriv idFinalHint

private theorem idMutInt_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv idMutIntSafeDecl.toSymbolicFunDecl
      (idMutIntSem prog fnEnv) := by
  change BorrowChecksSafeNested prog fnEnv
    (substGFunDecl (θ_mutInt 2) idGenDecl).toSymbolicFunDecl
    (synthGenFnSemFlatExpand idMutLoanOf (noReorgHint idGenDecl.tyParams)
      (noRelHint idGenDecl.tyParams) prog fnEnv (θ_mutInt 2) idGenDeriv idFinalHint)
  refine borrowChecksSafeNested_of_genDeriv_flat_expand_with idMutLoanOf _ _ prog fnEnv
    (θ_mutInt 2) idMutLoanOf_inj idMutInt_wf idGenDeriv idFinalHint ?_
    (idMutInt_eval_valid idGenDecl.regions) idMutInt_exit_valid
  intro σ
  dsimp only [GenDeriv.Ω₀Of, idGenDeriv, GState.FreshLoan, GState.containsLoan, id_Ω₀]
  conv => lhs; whnf

noncomputable def f_sem_id_mut : FnSem EmptyE :=
  idMutIntSem [] (fun _ => none)

private theorem id_ret_get_eq :
    Std.DTreeMap.Internal.Impl.Const.get?
      (@Std.DTreeMap.filterMap LLBCSharp.Ident (fun _ => LLBCSharp.Val) (fun _ => LLBCSharp.Val) compare
          (fun _ v => some (LLBCSharp.Val.substLoan (idMutLoanOf 2) (idMutLoanOf 0) v))
          (@Std.DTreeMap.Const.alter LLBCSharp.Ident compare LLBCSharp.Val
            (@Std.DTreeMap.Const.alter LLBCSharp.Ident compare LLBCSharp.Val
              (@Std.DTreeMap.empty LLBCSharp.Ident (fun _ => LLBCSharp.Val) compare)
              (LLBCSharp.Ident.var "ret") fun _ =>
              some (substGValWith true idMutLoanOf (θ_mutInt 2) (GVal.symB 0 (GTy.tvar 0))))
            (LLBCSharp.Ident.var "x") fun _ =>
            some (substGValWith true idMutLoanOf (θ_mutInt 2) (GVal.bot (GTy.tvar 0))))).inner
      (LLBCSharp.Ident.var "ret") =
      some (.borrowMut 102 (.sym 0 .int)) := by
  change Std.DTreeMap.Const.get? _ _ = _
  simp only [Std.DTreeMap.Const.get?_filterMap, Std.DTreeMap.Const.get?_alter]
  decide

theorem id_mut_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_mut_int" [])
      (initPLProgRtState (mainIdMutIntLinkedProg f_sem_id_mut).toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  refine mainIdMutInt_adequate f_sem_id_mut (idMutInt_borrowChecksSafeNested _ _)
    (fun [_] v => ?_)
  istart
  unfold wpPure f_sem_id_mut idMutIntSem synthGenFnSemFlatExpand
  conv => arg 2; arg 3; congr; · whnf
  step_wp_itree
  rw [id_ret_get_eq]
  step_wp_itree
  imodintro
  isplitl []
  · ipureintro; trivial
  iexists _
  isplitl []
  · ipureintro; rfl
  iintro %z
  have h102 : ((SlotKey.loan 102, DataTy.int) == (SlotKey.loan 102, DataTy.int)) = true := rfl
  dsimp only [LLBCSharp.normalizeBackIn]
  have hdt : LLBCSharp.Ty.mutBorrowDataTysAt 2
      (substGFunDecl (θ_mutInt 2) idGenDecl).toSymbolicFunDecl.retTy = [DataTy.int] := by decide
  rw [hdt]
  dsimp only [LLBCSharp.toDataTupleD, LLBCSharp.fromDataTupleD,
    LLBCSharp.lookupSlotDataVal, List.zip, List.zipWith, List.findSome?,
    List.map, List.drop, List.append_nil]
  simp only [h102, ↓reduceIte]
  step_wp_itree

end LeanDev.LLBC.GenericSafe
