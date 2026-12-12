import LeanDev.LLBCSharp.Generic.SubstTop
import LeanDev.LLBCSharp.Generic.GenDerivs
import LeanDev.Examples.GenericSafeAdequacyPure

/-!
# Closed Stage 3 `Cell<Int>` Adequacy Instances (`Examples/GenericSafeInstCell.lean`)

Derives closed, unconditional `_root_.Iris.ProgramLogic.adequate .NotStuck` theorems
for the 4 `Cell<Int>` monomorphizations (`id`, `swap`, `choose`, `f_mut2`) by lowering
their single-pass `GenDeriv`s (`idGenDeriv`, `swapGenDeriv`, `chooseGenDeriv`, `fMut2GenDeriv`)
via `borrowChecksSafeNested_of_genDeriv_flat_with` and `synthGenFnSemFlat`, and plugging
them into `Examples/GenericSafeAdequacyPure.lean`.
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

private theorem concrete_subst_validSubstLoan {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} {ℓ : LLBC.Loan}
    (hl : Ω.containsLoanMut ℓ = true := by decide)
    (h1 : Ω.env.all (fun p => decide (p.2.countBorrowMut ℓ ≤ 1)) = true := by decide)
    (h2 : (Ω.env.filter (fun p => p.2.containsBorrowMut ℓ)).length ≤ 1 := by decide)
    (h3 : Ω.absCountBorrowMut ℓ = 0 := by decide)
    (hls : Ω.containsLoanShr ℓ = false := by decide)
    (hbs : Ω.containsBorrowShrRes ℓ = false := by decide)
    (hnodup : (Ω.env.map Prod.fst).Nodup := by decide)
    (her : Ω.abs.all (fun A => !A.isErased tps θ ||
      (A.vals.isEmpty && A.projs.all fun p => (substGAbsProj? tps θ p).isNone)) = true := by decide)
    (hnoShrRec : (Ω.env.all (fun p => !p.2.containsLoanShrRec ℓ) &&
      Ω.abs.all (fun A => A.vals.all (fun v => !v.containsLoanShrRec ℓ))) = true := by decide) :
    (substGStateWith false (fun _ => 0) tps θ Ω).ValidSubstLoan ℓ := by
  have hvalid : Ω.ValidSubstLoan ℓ := by
    left
    refine ⟨hl, ⟨?_, ?_, by omega, ?_⟩, hls, hbs⟩
    · intro id v hlook
      have hmem := mem_of_list_lookup hlook
      rw [List.all_eq_true] at h1
      simpa [decide_eq_true_eq] using h1 (id, v) hmem
    · intro id₁ id₂ v₁ v₂ hne hl₁ hl₂ hb₁
      cases hb₂ : v₂.containsBorrowMut ℓ with
      | false => rfl
      | true =>
        have hm₁ : (id₁, v₁) ∈ Ω.env.filter (fun p => p.2.containsBorrowMut ℓ) :=
          List.mem_filter.mpr ⟨mem_of_list_lookup hl₁, hb₁⟩
        have hm₂ : (id₂, v₂) ∈ Ω.env.filter (fun p => p.2.containsBorrowMut ℓ) :=
          List.mem_filter.mpr ⟨mem_of_list_lookup hl₂, hb₂⟩
        have hge := length_ge_two_of_mem_ne hm₁ hm₂ (fun h => hne (congrArg Prod.fst h))
        omega
    · rintro ⟨_, hlt⟩; omega
  have her' : ErasedAbsEmptyVals tps θ Ω := by
    intro A hA hAe
    rw [List.all_eq_true] at her
    have hA' := her A hA
    simp only [hAe, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.isEmpty_iff,
      List.all_eq_true, Option.isNone_iff_eq_none] at hA'
    exact hA'
  simp only [Bool.and_eq_true] at hnoShrRec
  exact substGStateWith_validSubstLoan false (fun _ => 0) tps θ hnodup her' hvalid
    (fun h => by cases h) (fun _ => Or.inl hnoShrRec)

/-! ## 1. `id<Cell<Int>>` (`id_cell_adequate`) -/

noncomputable def idCellSem (prog : LLBCSharp.Prog) (fnEnv : FnEnv SpecE) : FnSem SpecE :=
  synthGenFnSemFlat (noReorgHint idGenDecl.tyParams) (noRelHint idGenDecl.tyParams)
    prog fnEnv θ_cellInt idGenDeriv idFinalHint

private theorem idCell_wf : FunDeclFlatSubstWF idGenDecl θ_cellInt := by
  refine ⟨validTySubst_id_cellInt, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_,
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
  · intro tp htp _ hbor
    simp [θ_cellInt, LLBCSharp.toSymbolicTy, LLBC.CellLib.cellSpec,
      LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows] at hbor
    cases hbor

private theorem idCell_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv SpecE) :
    BorrowChecksSafeNested prog fnEnv idCellIntSafeDecl.toSymbolicFunDecl (idCellSem prog fnEnv) := by
  change BorrowChecksSafeNested prog fnEnv (substGFunDecl θ_cellInt idGenDecl).toSymbolicFunDecl
    (synthGenFnSemFlat (noReorgHint idGenDecl.tyParams) (noRelHint idGenDecl.tyParams)
      prog fnEnv θ_cellInt idGenDeriv idFinalHint)
  refine borrowChecksSafeNested_of_genDeriv_flat_with _ _ prog fnEnv θ_cellInt
    idCell_wf idGenDeriv idFinalHint ?_ ?_
  · dsimp only [idGenDeriv, GenDeriv.hevalOf]
    conv => whnf
    trivial
  · intro p hp hret
    dsimp only [GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hexitOf, idGenDeriv] at hp ⊢
    simp only [List.mem_singleton] at hp
    subst hp
    dsimp only [pickFinalRet, pickFinal]
    rw [idFinalHint_exit]
    refine ⟨rfl, ?_⟩
    dsimp only [finalSymRelOf, idFinal, StateRelGen.validForConcrete]
    constructor
    · conv => whnf
      simp
    · constructor
      · simp
      · conv => whnf
        simp
        decide

noncomputable def f_sem_id_cell : FnSem SpecE :=
  idCellSem [] (fun _ => none)

theorem id_cell_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_cell" [])
      (initPLProgRtState (mainIdCellLinkedProg f_sem_id_cell).toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  refine mainIdCell_adequate f_sem_id_cell ?_ ?_
  · exact idCell_borrowChecksSafeNested _ _
  · intro _ MSpecs cid
    istart
    unfold f_sem_id_cell idCellSem synthGenFnSemFlat
    conv => arg 2; arg 3; congr; · whnf
    step_wp_itree

/-! ## 2. `swap<'0, Cell<Int>>` (`swap_cell_adequate`) -/

noncomputable def swapCellSem (prog : LLBCSharp.Prog) (fnEnv : FnEnv SpecE) : FnSem SpecE :=
  synthGenFnSemFlat (noReorgHint swapGenDecl.tyParams) (noRelHint swapGenDecl.tyParams)
    prog fnEnv θ_cellInt swapGenDeriv swapFinalHint

private theorem swapCell_wf : FunDeclFlatSubstWF swapGenDecl θ_cellInt := by
  refine ⟨validTySubst_swap_cellInt, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_,
    by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro tp htp _; simp only [swapGenDecl, List.mem_singleton] at htp; subst htp; exact ⟨10, rfl⟩
  · intro tp htp hnb; simp only [swapGenDecl, List.mem_singleton] at htp; subst htp; simp at hnb
  · intro tp htp r_tp hr; simp only [swapGenDecl, List.mem_singleton] at htp; subst htp; cases hr; decide
  · intro tp htp tp' htp' hne _
    simp only [swapGenDecl, List.mem_singleton] at htp htp'; subst htp htp'; exact absurd rfl hne
  · intro tp htp _; simp only [swapGenDecl, List.mem_singleton] at htp; subst htp; decide
  · intro p hp
    simp only [swapGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl <;> decide
  · decide
  · intro p hp
    simp only [swapGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl <;> decide
  · decide
  · intro p hp
    simp only [swapGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl <;>
      · simp [swapGenDecl, noMutAroundBorrows, tvarIn, substGTySym, substGTy]
        exact Or.inr (by decide)
  · simp [swapGenDecl, noMutAroundBorrows, tvarIn, substGTySym, substGTy]
    exact Or.inr (by decide)
  · intro p hp
    simp only [swapGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl <;> decide
  · decide
  · intro tp htp _ hbor
    simp [θ_cellInt, LLBCSharp.toSymbolicTy, LLBC.CellLib.cellSpec,
      LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows] at hbor
    cases hbor

private theorem swapCell_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv SpecE) :
    BorrowChecksSafeNested prog fnEnv swapCellIntSafeDecl.toSymbolicFunDecl (swapCellSem prog fnEnv) := by
  change BorrowChecksSafeNested prog fnEnv (substGFunDecl θ_cellInt swapGenDecl).toSymbolicFunDecl
    (synthGenFnSemFlat (noReorgHint swapGenDecl.tyParams) (noRelHint swapGenDecl.tyParams)
      prog fnEnv θ_cellInt swapGenDeriv swapFinalHint)
  refine borrowChecksSafeNested_of_genDeriv_flat_with _ _ prog fnEnv θ_cellInt
    swapCell_wf swapGenDeriv swapFinalHint ?_ ?_
  · dsimp only [swapGenDeriv, GenDeriv.hevalOf]
    conv => whnf
    trivial
  · intro p hp hret
    dsimp only [GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hexitOf, swapGenDeriv] at hp ⊢
    simp only [List.mem_singleton] at hp
    subst hp
    dsimp only [pickFinalRet, pickFinal]
    rw [swapFinalHint_exit]
    refine ⟨rfl, ?_⟩
    dsimp only [finalSymRelOf, swapFinal]
    simp only [StateRelGen.validForConcrete]
    repeat' apply And.intro
    all_goals
      first
      | exact trivial
      | (intro h; exact False.elim (Bool.false_ne_true h))
      | (intro _ h; cases h)
      | exact concrete_subst_validSubstLoan
      | ((conv => whnf); decide)

noncomputable def f_sem_swap_cell : FnSem SpecE :=
  swapCellSem [] (fun _ => none)

theorem swap_cell_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_cell" [])
      (initPLProgRtState (mainSwapCellLinkedProg f_sem_swap_cell).toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) := by
  refine mainSwapCell_adequate f_sem_swap_cell ?_ ?_
  · exact swapCell_borrowChecksSafeNested _ _
  · intro _ MSpecs cid₁ cid₂
    istart
    unfold f_sem_swap_cell swapCellSem synthGenFnSemFlat
    conv => arg 2; arg 3; congr; · whnf
    step_wp_itree
    imodintro
    isplitl []
    · ipureintro; trivial
    · iexists _
      isplitl []
      · ipureintro; rfl
      · iintro %w₁ %w₂
        step_wp_itree

/-! ## 3. `f_mut2<'0, '1, Cell<Int>>` (`f_mut2_cell_adequate`) -/

noncomputable def fMut2CellSem (prog : LLBCSharp.Prog) (fnEnv : FnEnv SpecE) : FnSem SpecE :=
  synthGenFnSemFlat (noReorgHint fMut2GenDecl.tyParams) (noRelHint fMut2GenDecl.tyParams)
    prog fnEnv θ_cellInt fMut2GenDeriv fMut2FinalHint

private theorem fMut2Cell_wf : FunDeclFlatSubstWF fMut2GenDecl θ_cellInt := by
  refine ⟨validTySubst_fMut2_cellInt, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_,
    by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro tp htp _; simp only [fMut2GenDecl, List.mem_singleton] at htp; subst htp; exact ⟨10, rfl⟩
  · intro tp htp hnb; simp only [fMut2GenDecl, List.mem_singleton] at htp; subst htp; simp at hnb
  · intro tp htp r_tp hr; simp only [fMut2GenDecl, List.mem_singleton] at htp; subst htp; cases hr; decide
  · intro tp htp tp' htp' hne _
    simp only [fMut2GenDecl, List.mem_singleton] at htp htp'; subst htp htp'; exact absurd rfl hne
  · intro tp htp _; simp only [fMut2GenDecl, List.mem_singleton] at htp; subst htp; decide
  · intro p hp
    simp only [fMut2GenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl <;> decide
  · decide
  · intro p hp
    simp only [fMut2GenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl <;> decide
  · decide
  · intro p hp
    simp only [fMut2GenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl <;>
      · simp [fMut2GenDecl, noMutAroundBorrows, tvarIn, substGTySym, substGTy]
        exact Or.inr (by decide)
  · simp [fMut2GenDecl, noMutAroundBorrows, tvarIn, substGTySym, substGTy]
    exact Or.inr (by decide)
  · intro p hp
    simp only [fMut2GenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl <;> decide
  · decide
  · intro tp htp _ hbor
    simp [θ_cellInt, LLBCSharp.toSymbolicTy, LLBC.CellLib.cellSpec,
      LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows] at hbor
    cases hbor

private theorem fMut2Cell_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv SpecE) :
    BorrowChecksSafeNested prog fnEnv fMut2CellIntSafeDecl.toSymbolicFunDecl (fMut2CellSem prog fnEnv) := by
  change BorrowChecksSafeNested prog fnEnv (substGFunDecl θ_cellInt fMut2GenDecl).toSymbolicFunDecl
    (synthGenFnSemFlat (noReorgHint fMut2GenDecl.tyParams) (noRelHint fMut2GenDecl.tyParams)
      prog fnEnv θ_cellInt fMut2GenDeriv fMut2FinalHint)
  refine borrowChecksSafeNested_of_genDeriv_flat_with _ _ prog fnEnv θ_cellInt
    fMut2Cell_wf fMut2GenDeriv fMut2FinalHint ?_ ?_
  · dsimp only [fMut2GenDeriv, GenDeriv.hevalOf]
    conv => whnf
    trivial
  · intro p hp hret
    dsimp only [GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hexitOf, fMut2GenDeriv] at hp ⊢
    simp only [List.mem_singleton] at hp
    subst hp
    dsimp only [pickFinalRet, pickFinal]
    rw [fMut2FinalHint_exit]
    refine ⟨rfl, ?_⟩
    dsimp only [finalSymRelOf, fMut2Final]
    simp only [StateRelGen.validForConcrete]
    repeat' apply And.intro
    all_goals
      first
      | exact trivial
      | (intro h; exact False.elim (Bool.false_ne_true h))
      | (intro _ h; cases h)
      | exact concrete_subst_validSubstLoan
      | ((conv => whnf); decide)

noncomputable def f_sem_fmut2_cell : FnSem SpecE :=
  fMut2CellSem [] (fun _ => none)

theorem f_mut2_cell_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_cell" [])
      (initPLProgRtState (mainFMut2CellLinkedProg f_sem_fmut2_cell).toPLProg)
      (fun v _ => v = .val [.lit (.int 20)]) := by
  refine mainFMut2Cell_adequate f_sem_fmut2_cell ?_ ?_
  · exact fMut2Cell_borrowChecksSafeNested _ _
  · intro _ MSpecs cid₁ cid₂
    istart
    unfold f_sem_fmut2_cell fMut2CellSem synthGenFnSemFlat
    conv => arg 2; arg 3; congr; · whnf
    step_wp_itree
    imodintro
    isplitl []
    · ipureintro; trivial
    · iexists _, _
      isplitl []
      · ipureintro; rfl
      · isplitl []
        · iintro %w₁; step_wp_itree
        · iintro %w₂; step_wp_itree

/-! ## 4. `choose<'0, Cell<Int>>` (`choose_cell_adequate`) -/

noncomputable def chooseCellSem (prog : LLBCSharp.Prog) (fnEnv : FnEnv SpecE) : FnSem SpecE :=
  synthGenFnSemFlat (noReorgHint chooseGenDecl.tyParams) chooseRelHint
    prog fnEnv θ_cellInt chooseGenDeriv chooseFinalHint

private theorem chooseCell_wf : FunDeclFlatSubstWF chooseGenDecl θ_cellInt := by
  refine ⟨validTySubst_choose_cellInt, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_,
    by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro tp htp _; simp only [chooseGenDecl, List.mem_singleton] at htp; subst htp; exact ⟨10, rfl⟩
  · intro tp htp hnb; simp only [chooseGenDecl, List.mem_singleton] at htp; subst htp; simp at hnb
  · intro tp htp r_tp hr; simp only [chooseGenDecl, List.mem_singleton] at htp; subst htp; cases hr; decide
  · intro tp htp tp' htp' hne _
    simp only [chooseGenDecl, List.mem_singleton] at htp htp'; subst htp htp'; exact absurd rfl hne
  · intro tp htp _; simp only [chooseGenDecl, List.mem_singleton] at htp; subst htp; decide
  · intro p hp
    simp only [chooseGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide
  · intro p hp
    simp only [chooseGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide
  · intro p hp
    simp only [chooseGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      · simp [chooseGenDecl, noMutAroundBorrows, tvarIn, substGTySym, substGTy]
        try exact Or.inr (by decide)
  · simp [chooseGenDecl, noMutAroundBorrows, tvarIn, substGTySym, substGTy]
    exact Or.inr (by decide)
  · intro p hp
    simp only [chooseGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide
  · intro tp htp _ hbor
    simp [θ_cellInt, LLBCSharp.toSymbolicTy, LLBC.CellLib.cellSpec,
      LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows] at hbor
    cases hbor

private theorem validForConcrete_pickRelBranch_cons_hit {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} {relHint : RelHint tps}
    {p q : LLBCSharp.Outcome × GState} {qs : List (LLBCSharp.Outcome × GState)}
    {h : StateRelGen tps p.2 q.2} (hopt : relHint p.2 q.2 = some h)
    (heq : p.1 = q.1)
    (hv : h.validForConcrete false (fun _ => 0) tps fnRegs θ)
    (hex : ∃ q' ∈ q :: qs, p.1 = q'.1 ∧ Nonempty (StateRelGen tps p.2 q'.2)) :
    (pickRelBranch relHint hex).2.2.validForConcrete false (fun _ => 0) tps fnRegs θ := by
  have hp := pickRelBranch_of_find_some
    (findRelIdx?_cons_hit (tps := tps) (relHint := relHint) (qs := qs) heq hopt) hex
  rcases hres : pickRelBranch relHint hex with ⟨j, heq', h'⟩
  rw [hres] at hp
  cases hp
  exact hv

private theorem validForConcrete_pickRelBack_cons_hit {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} {relHint : RelHint tps}
    {q p : LLBCSharp.Outcome × GState} {ps : List (LLBCSharp.Outcome × GState)}
    {h : StateRelGen tps p.2 q.2} (hopt : relHint p.2 q.2 = some h)
    (heq : p.1 = q.1)
    (hv : h.validForConcrete false (fun _ => 0) tps fnRegs θ)
    (hex : ∃ p' ∈ p :: ps, p'.1 = q.1 ∧ Nonempty (StateRelGen tps p'.2 q.2)) :
    (pickRelBack relHint hex).2.2.2.validForConcrete false (fun _ => 0) tps fnRegs θ := by
  dsimp only [pickRelBack]
  split
  · next p' heq' h' hfind =>
    have heq_opt : findRelBack? relHint q (p :: ps) = some ⟨p, ⟨heq⟩, h⟩ := by
      simp [findRelBack?, heq, hopt]
    rw [heq_opt] at hfind
    cases hfind
    exact hv
  · next hnone =>
    simp [findRelBack?, heq, hopt] at hnone

private theorem choose_branch1_valid :
    StateRelGen.validForConcrete false (fun _ => 0)
      chooseGenDecl.tyParams chooseGenDecl.regions θ_cellInt choose_branch1_to_j := by
  dsimp only [choose_branch1_to_j]
  simp only [StateRelGen.validForConcrete]
  refine ⟨?_, ?_⟩
  · (conv => whnf)
    repeat' apply And.intro
    all_goals
      first
      | exact trivial
      | (intro _ h; cases h)
  · repeat' apply And.intro
    all_goals
      first
      | exact trivial
      | (intro h; exact False.elim (Bool.false_ne_true h))
      | (intro _ h; cases h)
      | exact concrete_subst_validSubstLoan
      | ((conv => whnf); decide)

private theorem choose_branch2_valid :
    StateRelGen.validForConcrete false (fun _ => 0)
      chooseGenDecl.tyParams chooseGenDecl.regions θ_cellInt choose_branch2_to_j := by
  dsimp only [choose_branch2_to_j]
  simp only [StateRelGen.validForConcrete]
  refine ⟨?_, ?_⟩
  · (conv => whnf)
    repeat' apply And.intro
    all_goals
      first
      | exact trivial
      | (intro _ h; cases h)
  · repeat' apply And.intro
    all_goals
      first
      | exact trivial
      | (intro h; exact False.elim (Bool.false_ne_true h))
      | (intro _ h; cases h)
      | exact concrete_subst_validSubstLoan
      | ((conv => whnf); decide)

private theorem noSymB_of_all {Ω : GState} {σ : LLBCSharp.SymId}
    (h1 : Ω.env.all (fun p => p.2.noSymB σ) = true := by decide)
    (h2 : Ω.abs.all (fun A => A.vals.all (fun v => v.noSymB σ)) = true := by decide) :
    Ω.noSymB σ :=
  ⟨fun id v hl => (List.all_eq_true.mp h1) (id, v) (mem_of_list_lookup hl),
   fun A hA v hv => (List.all_eq_true.mp ((List.all_eq_true.mp h2) A hA)) v hv⟩

private theorem symSizeMatchesAt_of_all {Ω : GState} {θ : TySubst} {σ : LLBCSharp.SymId} {w : GVal}
    (h1 : Ω.env.all (fun p => w.symSizeMatches false (fun _ => 0) θ σ p.2) = true := by decide)
    (h2 : Ω.abs.all (fun A => A.vals.all (fun v => w.symSizeMatches false (fun _ => 0) θ σ v)) = true := by decide) :
    Ω.symSizeMatchesAt θ σ w :=
  ⟨fun id v hl => (List.all_eq_true.mp h1) (id, v) (mem_of_list_lookup hl),
   fun A hA v hv => (List.all_eq_true.mp ((List.all_eq_true.mp h2) A hA)) v hv⟩

private theorem chooseCell_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv SpecE) :
    BorrowChecksSafeNested prog fnEnv chooseCellIntSafeDecl.toSymbolicFunDecl (chooseCellSem prog fnEnv) := by
  change BorrowChecksSafeNested prog fnEnv (substGFunDecl θ_cellInt chooseGenDecl).toSymbolicFunDecl
    (synthGenFnSemFlat (noReorgHint chooseGenDecl.tyParams) chooseRelHint
      prog fnEnv θ_cellInt chooseGenDeriv chooseFinalHint)
  refine borrowChecksSafeNested_of_genDeriv_flat_with _ _ prog fnEnv θ_cellInt
    chooseCell_wf chooseGenDeriv chooseFinalHint ?_ ?_
  · dsimp only [chooseGenDeriv, GenDeriv.hevalOf, GenDeriv.SOf]
    conv => whnf
    simp only [symEvalStmtGen_valid, symEvalContGen_valid]
    repeat' apply And.intro
    all_goals
      try first
      | exact True.intro
      | (dsimp only [EvalRvalGen.MoveTyEq, EvalOpGen.MoveTyEq]; decide)
      | (intro (h : (substGTySym θ_cellInt (.tvar 0)).hasBorrows = true);
          exact absurd h (by decide))
      | exact (noSymB_of_all (Ω := choose_Ω₀) (σ := 5)).1
      | exact (noSymB_of_all (Ω := choose_Ω₀) (σ := 5)).2
      | exact (symSizeMatchesAt_of_all (Ω := choose_Ω₀) (θ := θ_cellInt) (σ := 5) (w := .lit (.bool true))).1
      | exact (symSizeMatchesAt_of_all (Ω := choose_Ω₀) (θ := θ_cellInt) (σ := 5) (w := .lit (.bool true))).2
      | exact (symSizeMatchesAt_of_all (Ω := choose_Ω₀) (θ := θ_cellInt) (σ := 5) (w := .lit (.bool false))).1
      | exact (symSizeMatchesAt_of_all (Ω := choose_Ω₀) (θ := θ_cellInt) (σ := 5) (w := .lit (.bool false))).2
    · intro i hi
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      refine validForConcrete_pickRelBranch_cons_hit
        (p := (.unit, choose_Ω_exit₁)) (q := (.unit, choose_Ω_t_sub)) (qs := [])
        chooseRelHint_t_sub rfl ?_ _
      dsimp only [choose_t_sub_rel, StateRelGen.validForConcrete]
      intro h; cases h
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      refine validForConcrete_pickRelBack_cons_hit
        (q := (.unit, choose_Ω_t_sub)) (p := (.unit, choose_Ω_exit₁)) (ps := [])
        chooseRelHint_t_sub rfl ?_ _
      dsimp only [choose_t_sub_rel, StateRelGen.validForConcrete]
      intro h; cases h
    · intro i hi
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      refine validForConcrete_pickRelBranch_cons_hit
        (p := (.unit, choose_Ω_exit₂)) (q := (.unit, choose_Ω_f_sub)) (qs := [])
        chooseRelHint_f_sub rfl ?_ _
      dsimp only [choose_f_sub_rel, StateRelGen.validForConcrete]
      intro h; cases h
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      refine validForConcrete_pickRelBack_cons_hit
        (q := (.unit, choose_Ω_f_sub)) (p := (.unit, choose_Ω_exit₂)) (ps := [])
        chooseRelHint_f_sub rfl ?_ _
      dsimp only [choose_f_sub_rel, StateRelGen.validForConcrete]
      intro h; cases h
    · intro i hi
      rcases i with _ | _ | i
      · exact validForConcrete_pickRelBranch_cons_hit
          (p := (.ret, choose_Ω_t_split)) (q := (.ret, choose_Ω_j)) (qs := [])
          chooseRelHint_t rfl choose_branch1_valid _
      · exact validForConcrete_pickRelBranch_cons_hit
          (p := (.ret, choose_Ω_f_split)) (q := (.ret, choose_Ω_j)) (qs := [])
          chooseRelHint_f rfl choose_branch2_valid _
      · exfalso; simp at hi; omega
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact validForConcrete_pickRelBack_cons_hit
        (q := (.ret, choose_Ω_j)) (p := (.ret, choose_Ω_t_split)) (ps := [(.ret, choose_Ω_f_split)])
        chooseRelHint_t rfl choose_branch1_valid _
  · intro p hp hret
    dsimp only [GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hexitOf, chooseGenDeriv] at hp ⊢
    simp only [List.mem_singleton] at hp
    subst hp
    dsimp only [pickFinalRet, pickFinal]
    rw [chooseFinalHint_exit]
    refine ⟨rfl, ?_⟩
    dsimp only [finalSymRelOf, chooseFinal]
    constructor
    · simp only [StateRelGen.validForConcrete]
      refine ⟨fun h => False.elim (Bool.false_ne_true h), fun h => False.elim (Bool.false_ne_true h), ?_⟩
      exact concrete_subst_validSubstLoan
    · (conv => whnf)
      intro h; cases h

noncomputable def f_sem_choose_cell : FnSem SpecE :=
  chooseCellSem [] (fun _ => none)

theorem choose_cell_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_cell" [])
      (initPLProgRtState (mainChooseCellLinkedProg f_sem_choose_cell).toPLProg)
      (fun v _ => v = .val [.lit (.int 77)]) := by
  refine mainChooseCell_adequate f_sem_choose_cell ?_ ?_
  · exact chooseCell_borrowChecksSafeNested _ _
  · intro _ MSpecs cid₁ cid₂
    istart
    unfold f_sem_choose_cell chooseCellSem synthGenFnSemFlat
    conv => arg 2; arg 3; congr; · whnf
    step_wp_itree
    imodintro
    isplitl []
    · ipureintro; trivial
    · iexists _
      isplitl []
      · ipureintro; rfl
      · iintro %w
        step_wp_itree

end LeanDev.LLBC.GenericSafe
