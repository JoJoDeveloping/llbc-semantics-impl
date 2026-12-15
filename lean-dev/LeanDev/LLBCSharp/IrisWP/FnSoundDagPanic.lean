import LeanDev.LLBCSharp.IrisWP.FnSoundDagTop
import LeanDev.LLBCSharp.IrisWP.FnSoundNestedRetHelpers
import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedDriver

/-!
# Stage 2b General-DAG Panic-Exit Soundness (`FnSoundDagPanic`)

Companion module to `FnSoundDagFinal` proving Stage 2b general-DAG `.eff .panic` exit extraction
(`FinalSymDagPanic.mk`, `finalContDagPanicITree`) onto `funSpecPostNested` Branch 3:
1. Pure & Iris contract helpers (`adaptWrapDagPanic`, `mkPanicFunDecl` reducing `main_r` panic
   extraction to `main_entry_to_ConcreteAbsInterpDagMainG`, and `concreteAbsInterpDagPipeG_drop_nil_rot`
   reducing `pipe_r` panic extraction to `pipe_entry_to_ConcreteAbsInterpDagPipeG`).
2. `finalSymDagPanic_env_extract`, `mkDagPanic_regions_extract`, `mkDagPanic_regions_extract_noMut`,
   and `finalSymDagPanic_exit_to_funSpecPostNested`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

/-! ## Section 1: Pure, Synthetic `mkPanicFunDecl`, & Iris Contract Helpers -/

section DagPanicHelpers

private theorem flatMap_congr_left_dag_p {α β : Type _} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with | nil => rfl | cons a l ih => simp [h a (.head _), ih fun x hx => h x (.tail _ hx)]

private def adaptWrapDagPanic {E : LeanDev.ITree.Effect} (fd : FunDecl) (Ω₁_p : State)
    (pipeIds : List AbsId) (nestedInner : List RegionVar) :
    List (AbsId × RegionVar) → List (BackClosure E) → List (BackClosure E)
  | [], _ => []
  | (id_m, r) :: ps, bs =>
    let permMain (id_pipe? : Option AbsId) (id_main : AbsId) (b_main : BackClosure E) : BackClosure E :=
      fun mainIns => LeanDev.ITree.ITree.bind (b_main (permMainDagInPanic fd Ω₁_p id_pipe? id_main r mainIns))
        fun outVals => .ret (permMainDagOutPanic fd Ω₁_p id_main r outVals)
    if nestedInner.contains r then
      match bs with
      | b_p :: b_m :: bs_tl =>
        let id_p := (lookupDagAbsId? (pipeIds.zip nestedInner) r).getD 0
        (fun pipeIns => b_p (pipeIns.take (fd.pipeInPendLenDagAt r))) ::
          permMain (some id_p) id_m b_m :: adaptWrapDagPanic fd Ω₁_p pipeIds nestedInner ps bs_tl
      | _ => bs
    else
      match bs with
      | b_m :: bs_tl => permMain none id_m b_m :: adaptWrapDagPanic fd Ω₁_p pipeIds nestedInner ps bs_tl
      | _ => bs

private theorem adaptWrapDagPanic_length {E : LeanDev.ITree.Effect} (fd : FunDecl) (Ω₁_p : State)
    (pipeIds : List AbsId) (nestedInner : List RegionVar) :
    ∀ (ps : List (AbsId × RegionVar)) (bs : List (BackClosure E)),
      bs.length = (ps.flatMap fun p => if nestedInner.contains p.2 then [0, 1] else [0]).length →
      (adaptWrapDagPanic fd Ω₁_p pipeIds nestedInner ps bs).length = bs.length
  | [], bs, h => by simp at h; subst h; rfl
  | (id_m, r) :: ps, bs, h => by
    dsimp only [adaptWrapDagPanic]
    by_cases hni : nestedInner.contains r = Bool.true
    · rw [List.flatMap_cons, List.length_append] at h
      simp only [hni, ↓reduceIte, List.length_cons, List.length_nil] at h ⊢
      rcases bs with _ | ⟨b_p, _ | ⟨b_m, bs_tl⟩⟩ <;> simp only [List.length_nil, List.length_cons] at h ⊢ <;> try omega
      rw [adaptWrapDagPanic_length fd Ω₁_p pipeIds nestedInner ps bs_tl (by omega)]
    · have hnf : nestedInner.contains r = Bool.false := Bool.eq_false_iff.mpr hni
      rw [List.flatMap_cons, List.length_append] at h
      simp only [hnf, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at h ⊢
      cases bs with
      | nil => simp only [List.length_nil] at h; omega
      | cons b_m bs_tl =>
        simp only [List.length_cons] at h ⊢; rw [adaptWrapDagPanic_length fd Ω₁_p pipeIds nestedInner ps bs_tl (by omega)]

private theorem adaptWrapDagPanic_eq_adaptFinalBacksDagPanicAux {E : LeanDev.ITree.Effect}
    (fd : FunDecl) (Ω₁_p : State) (pipeIds : List AbsId) :
    ∀ (ps : List (AbsId × RegionVar)) (bs : List (BackClosure E)),
      bs.length = (ps.flatMap fun p => if fd.nestedInnerRegionsDag.contains p.2 then [0, 1] else [0]).length →
      adaptWrapDagPanic fd Ω₁_p pipeIds fd.nestedInnerRegionsDag ps bs =
        adaptFinalBacksDagPanicAux fd Ω₁_p (ps.map Prod.snd)
          (ps.flatMap fun p => if fd.nestedInnerRegionsDag.contains p.2 then
            [(lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) p.2).getD 0, p.1] else [p.1]) bs
  | [], bs, h => by simp at h; subst h; rfl
  | (id_m, r) :: ps, bs, h => by
    dsimp only [adaptWrapDagPanic]
    by_cases hni : fd.nestedInnerRegionsDag.contains r = Bool.true
    · rw [List.flatMap_cons, List.length_append] at h
      simp only [hni, ↓reduceIte, List.length_cons, List.length_nil] at h ⊢
      rcases bs with _ | ⟨b_p, _ | ⟨b_m, bs_tl⟩⟩
      · simp only [List.length_nil] at h; omega
      · simp only [List.length_cons, List.length_nil] at h; omega
      · simp only [List.map_cons, List.flatMap_cons, hni, ↓reduceIte, List.cons_append, List.nil_append,
          adaptFinalBacksDagPanicAux]
        congr 2; exact adaptWrapDagPanic_eq_adaptFinalBacksDagPanicAux fd Ω₁_p pipeIds ps bs_tl
          (by simp only [List.length_cons] at h; omega)
    · have hnf : fd.nestedInnerRegionsDag.contains r = Bool.false := Bool.eq_false_iff.mpr hni
      have hni_m : r ∉ fd.nestedInnerRegionsDag := fun hm => hni (List.contains_iff_mem.mpr hm)
      rw [List.flatMap_cons, List.length_append] at h
      simp only [hnf, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at h ⊢
      cases bs with
      | nil => simp only [List.length_nil] at h; omega
      | cons b_o bs_tl =>
        cases ps with
        | nil =>
          simp only [List.flatMap_nil, List.length_nil, List.length_cons] at h
          obtain rfl : bs_tl = [] := List.eq_nil_of_length_eq_zero (by omega)
          simp [adaptWrapDagPanic, adaptFinalBacksDagPanicAux, hni_m]
        | cons p₁ ps' =>
          have hids_tl : (if fd.nestedInnerRegionsDag.contains p₁.2 then
              [(lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) p₁.2).getD 0, p₁.1] else [p₁.1]) ++
            (ps'.flatMap fun p => if fd.nestedInnerRegionsDag.contains p.2 then
              [(lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) p.2).getD 0, p.1] else [p.1]) =
            (if fd.nestedInnerRegionsDag.contains p₁.2 then
              (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) p₁.2).getD 0 else p₁.1) ::
            ((if fd.nestedInnerRegionsDag.contains p₁.2 then [p₁.1] else []) ++
              (ps'.flatMap fun p => if fd.nestedInnerRegionsDag.contains p.2 then
                [(lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) p.2).getD 0, p.1] else [p.1])) := by
            cases fd.nestedInnerRegionsDag.contains p₁.2 <;> simp
          cases bs_tl with
          | nil =>
            simp only [List.length_cons, List.flatMap_cons, List.length_append, List.length_nil] at h
            cases hni₁ : fd.nestedInnerRegionsDag.contains p₁.2
            · simp only [hni₁, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at h; omega
            · simp only [hni₁, ↓reduceIte, List.length_cons, List.length_nil] at h; omega
          | cons b₁ bs₁ =>
            simp only [List.map_cons, List.flatMap_cons, hnf, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
            rw [hids_tl]; conv => rhs; unfold adaptFinalBacksDagPanicAux
            simp only [hnf, Bool.false_eq_true, ↓reduceIte]; congr 1; rw [← hids_tl]
            exact adaptWrapDagPanic_eq_adaptFinalBacksDagPanicAux fd Ω₁_p pipeIds (p₁ :: ps') (b₁ :: bs₁)
              (by simp only [List.length_cons] at h ⊢; omega)

private theorem list_nodup_perm_iff_dag_p {α : Type _} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hiff : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => exact .nil | cons y _ => exact absurd ((hiff y).mpr (.head _)) (by simp)
  | cons x xs ih =>
    obtain ⟨ys₁, ys₂, rfl⟩ := List.mem_iff_append.mp ((hiff x).mp (.head _))
    obtain ⟨hxn, hx_tl⟩ := List.nodup_cons.mp hx
    have hy_tl : (ys₁ ++ ys₂).Nodup := hy.sublist (List.Sublist.append (.refl ys₁) (List.sublist_cons_self x ys₂))
    have hx_not : x ∉ ys₁ ++ ys₂ := fun hmem => (List.mem_append.mp hmem).elim
      (fun h1 => absurd rfl ((List.nodup_append.mp hy).2.2 x h1 x List.mem_cons_self))
      ((List.nodup_cons.mp (List.nodup_append.mp hy).2.1).1)
    refine ((ih hx_tl hy_tl fun a => ⟨fun ha => ?_, fun ha => ?_⟩).cons x).trans List.perm_middle.symm
    · have hne : a ≠ x := fun h => hxn (h ▸ ha)
      rcases List.mem_append.mp ((hiff a).mp (.tail _ ha)) with h1 | h2
      · exact List.mem_append_left _ h1
      · exact (List.mem_cons.mp h2).elim (fun h => absurd h hne) (List.mem_append_right _)
    · have hne : a ≠ x := fun h => hx_not (h ▸ ha)
      have hay : a ∈ ys₁ ++ x :: ys₂ := (List.mem_append.mp ha).elim
        (List.mem_append_left _) (fun h2 => List.mem_append_right _ (.tail _ h2))
      exact (List.mem_cons.mp ((hiff a).mpr hay)).elim (fun h => absurd h hne) id

private theorem list_zip_flatMap_eq_dag_p {α β γ : Type _}
    (xs : List α) (ys : List β) (hxy : xs.length = ys.length) (g : β → List γ) :
    ys.flatMap g = (xs.zip ys).flatMap fun p => g p.2 := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at hxy
  | cons x xs ih => cases ys with
    | nil => simp at hxy
    | cons y ys => simp [List.zip_cons_cons, List.flatMap_cons, ih ys (Nat.succ.inj hxy)]

private theorem flatMap_append_eq_of_noMix_dag_p
    (fd : FunDecl) (arg_llbcs : List LLBC.Val) (arg_hvs : List DataVal)
    (hdag : ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []))
    (hwsDag : wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = Bool.true)
    (hlen_arg : fd.params.length = arg_llbcs.length) (hlen_hvs : arg_hvs.length = fd.params.length)
    (htm_args : List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) fd.params (arg_llbcs.zip arg_hvs))
    {r : RegionVar} (hr_in : r ∈ fd.nestedInnerRegionsDag) :
    ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2) =
    ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) := by
  have hne : ¬ (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] ∧ fd.outlives = []) := hdag
  rcases ((wellShapedDagSig_unfold_ne hne hwsDag).2.2.2.2.2.1 r hr_in).2.2.2.1 with hemp | hnoEmit
  · have hemp' := List.isEmpty_iff.mp hemp
    have hdag_nil : ∀ {ps : List (Var × Ty)} {vs : List LLBC.Val} {hvs : List DataVal},
        ps.length = vs.length → hvs.length = ps.length →
        List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) ps (vs.zip hvs) →
        (ps.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r) = [] →
        (ps.zip vs).flatMap (fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) = [] := by
      intro ps vs hvs hl hh htm hnil; induction ps generalizing vs hvs with
      | nil => cases vs <;> simp at hl ⊢
      | cons p ps ih =>
        rcases vs with _ | ⟨v, vs⟩; · simp at hl
        rcases hvs with _ | ⟨hv, hvs⟩; · simp at hh
        cases htm with | cons htm₀ htm_tl =>
          simp only [List.map_cons, List.flatMap_cons, List.append_eq_nil_iff] at hnil
          have hmap0 := TyMatchesLLBCDag.llbcDagParamMutSlotsAt_map_giveBackDataTy (r := r) htm₀
          rw [hnil.1] at hmap0
          simp [List.zip_cons_cons, List.flatMap_cons, List.map_eq_nil_iff.mp hmap0,
            ih (Nat.succ.inj hl) (Nat.succ.inj hh) htm_tl hnil.2]
    have h2 := hdag_nil hlen_arg hlen_hvs htm_args hemp'
    rw [h2, List.append_nil]; apply flatMap_congr_left_dag_p; intro q hq
    rw [(List.flatMap_eq_nil_iff.mp h2) q hq, List.append_nil]
  · have hdir_nil : ∀ {ps : List (Var × Ty)} {vs : List LLBC.Val} {hvs : List DataVal},
        ps.length = vs.length → hvs.length = ps.length →
        List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) ps (vs.zip hvs) →
        (∀ τ ∈ ps.map Prod.snd, τ.mayEmitDirectMutProjDag r = Bool.false) →
        (ps.zip vs).flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2) = [] := by
      intro ps vs hvs hl hh htm hall; induction ps generalizing vs hvs with
      | nil => cases vs <;> simp at hl ⊢
      | cons p ps ih =>
        rcases vs with _ | ⟨v, vs⟩; · simp at hl
        rcases hvs with _ | ⟨hv, hvs⟩; · simp at hh
        cases htm with | cons htm₀ htm_tl =>
          simp [List.zip_cons_cons, List.flatMap_cons,
            llbcMutProjSlotsAt_eq_nil_of_mayEmit_false (r := r) htm₀ (hall p.2 List.mem_cons_self),
            ih (Nat.succ.inj hl) (Nat.succ.inj hh) htm_tl fun τ hτ => hall τ (.tail _ hτ)]
    have h1 := hdir_nil hlen_arg hlen_hvs htm_args hnoEmit
    rw [h1, List.nil_append]; apply flatMap_congr_left_dag_p; intro q hq
    rw [(List.flatMap_eq_nil_iff.mp h1) q hq, List.nil_append]

private theorem dagBackInDataTysPanicList_len_dag (fd : FunDecl)
    (hnd_reg : fd.regions.Nodup) (hnd_nest : fd.nestedInnerRegionsDag.Nodup) :
    fd.dagBackInDataTysPanicList.length = fd.regions.length + fd.nestedInnerRegionsDag.length := by
  dsimp only [FunDecl.dagBackInDataTysPanicList]
  have go : ∀ (rs : List RegionVar),
      (rs.flatMap fun ρ => if fd.nestedInnerRegionsDag.contains ρ then
        [fd.pipeInDataTysDagPanicAt ρ, fd.mainInDataTysDagPanicAt ρ] else [fd.mainInDataTysDagPanicAt ρ]).length =
      rs.length + (rs.filter fun ρ => fd.nestedInnerRegionsDag.contains ρ).length := fun rs => by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.filter_cons, List.length_cons]
      cases fd.nestedInnerRegionsDag.contains r <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] <;> omega
  rw [go]; congr 1
  refine (list_nodup_perm_iff_dag_p (hnd_reg.sublist List.filter_sublist) hnd_nest fun ρ => ?_).length_eq
  simp only [List.mem_filter, List.contains_iff_mem, and_iff_right_iff_imp]
  exact fun hm => fd.nestedInnerRegionsDag_sub _ hm

private theorem pairRegionsWithDagBacks_map_unitBack_p {E : LeanDev.ITree.Effect} :
    ∀ (rs : List RegionVar),
      pairRegionsWithDagBacks rs [] (rs.flatMap fun _ => [unitBackITreeNested (Eff := E)]) =
        rs.map fun r => (r, Bool.false, [unitBackITreeNested (Eff := E)])
  | [] => rfl
  | r :: rs => by
    rw [List.flatMap_cons, List.singleton_append, List.map_cons]; dsimp only [pairRegionsWithDagBacks]
    simp only [List.not_mem_nil, List.elem_eq_mem, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact congrArg ((r, Bool.false, [unitBackITreeNested (Eff := E)]) :: ·) (pairRegionsWithDagBacks_map_unitBack_p rs)

private theorem lookupBacksITree_eq_some_iff_dag_p {E : LeanDev.ITree.Effect} {ρ : SemEnv E} :
    ∀ {ids : List AbsId} {bs : List (BackClosure E)},
      lookupBacksITree ρ ids = some bs ↔ List.Forall₂ (fun id b => ρ.getBack id = some b) ids bs
  | [], [] => by simp [lookupBacksITree]
  | [], _ :: _ => by constructor <;> intro h <;> cases h
  | id :: ids, bs => by
    dsimp only [lookupBacksITree]
    cases hb : ρ.getBack id with
    | none => simp only [reduceCtorEq, false_iff]; intro hfa; cases hfa with | cons h1 _ => simp [hb] at h1
    | some b =>
      cases hrec : lookupBacksITree ρ ids with
      | none =>
        simp only [reduceCtorEq, false_iff]; intro hfa; cases hfa with | cons _ htl =>
          have hc := (lookupBacksITree_eq_some_iff_dag_p (ids := ids)).mpr htl; simp [hrec] at hc
      | some bs' =>
        simp only [Option.some.injEq]
        refine ⟨by rintro rfl; exact .cons hb ((lookupBacksITree_eq_some_iff_dag_p (ids := ids)).mp hrec), fun hfa => ?_⟩
        cases hfa with | cons h1 htl =>
          obtain rfl := Option.some.inj (hb.symm.trans h1)
          have h1' := (lookupBacksITree_eq_some_iff_dag_p (ids := ids)).mpr htl
          rw [hrec] at h1'; exact congrArg (b :: ·) (Option.some.inj h1')

private theorem bigSepL_sep_combine_dag_p {GF : BundledGFunctors} {α : Type _} (P Q : α → IProp GF) :
    ∀ (l : List α), ([∗list] x ∈ l, P x) ∗ ([∗list] x ∈ l, Q x) ⊢ [∗list] x ∈ l, P x ∗ Q x
  | [] => by iintro ⟨_, _⟩; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | _ :: xs => by
    iintro ⟨Hp, Hq⟩
    icases BI.BigSepL.bigSepL_cons.mp $$ Hp with ⟨Hp1, Hpt⟩
    icases BI.BigSepL.bigSepL_cons.mp $$ Hq with ⟨Hq1, Hqt⟩
    iapply BI.BigSepL.bigSepL_cons.mpr
    isplitl [Hp1 Hq1]; · iframe Hp1 Hq1
    · iapply (bigSepL_sep_combine_dag_p P Q xs); iframe Hpt Hqt

private theorem llbcDagPendingLoansAt_filterMap_giveBackDataTyDag_p {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal}, TyMatchesLLBCDag τ v hv →
      (llbcDagPendingLoansAt r τ v).filterMap (fun p => giveBackDataTyDag? [r] p.2) = τ.nestedMutInnerDataTysAtDag r
  | _, _, _, .plain hnb _ => by
    have h1 : ∀ {τ₀ : Ty} {v₀ : LLBC.Val}, τ₀.hasBorrows = Bool.false → llbcDagPendingLoansAt r τ₀ v₀ = [] := by
      intro τ₀ v₀ ht; induction τ₀ generalizing v₀ with
      | pair _ _ iha ihb =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
        cases v₀ with | pair _ _ => simp [llbcDagPendingLoansAt, iha ht.1, ihb ht.2] | _ => rfl
      | refMut _ _ => simp [Ty.hasBorrows] at ht
      | _ => cases v₀ <;> rfl
    have h2 : ∀ {τ₀ : Ty}, τ₀.hasBorrows = Bool.false → τ₀.nestedMutInnerDataTysAtDag r = [] := by
      intro τ₀ ht; induction τ₀ with
      | pair _ _ iha ihb =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht; simp [Ty.nestedMutInnerDataTysAtDag, iha ht.1, ihb ht.2]
      | refMut _ _ => simp [Ty.hasBorrows] at ht
      | _ => rfl
    rw [h1 hnb, h2 hnb, List.filterMap_nil]
  | _, _, _, .pair h₀ h₁ => by
    simp [llbcDagPendingLoansAt, Ty.nestedMutInnerDataTysAtDag, List.filterMap_append,
      llbcDagPendingLoansAt_filterMap_giveBackDataTyDag_p h₀, llbcDagPendingLoansAt_filterMap_giveBackDataTyDag_p h₁]
  | .refMut ρ' τ_in, .borrowMut _ _, _, .mut _ _ | .refMut ρ' τ_in, .borrowMut _ _, _, .mutProj _ _ _ => by
    dsimp only [llbcDagPendingLoansAt, Ty.nestedMutInnerDataTysAtDag]
    by_cases hc : (ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r) = Bool.true
    · simp only [hc, ↓reduceIte]; cases hgb : giveBackDataTyDag? [r] τ_in <;> simp [hgb]
    · simp [Bool.eq_false_iff.mpr hc]
  | _, _, _, .shr _ | _, _, _, .shrProj _ _ _ | _, _, _, .left _ _
  | _, _, _, .right _ _ | _, _, _, .adt _ _ _ _ => rfl

private theorem llbcDagPendingLoansListAt_filterMap_giveBackDataTyDag_p {r : RegionVar} :
    ∀ {ps : List (Var × Ty)} {vs : List LLBC.Val} {hvs : List DataVal},
      ps.length = vs.length → hvs.length = ps.length →
      List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) ps (vs.zip hvs) →
      (llbcDagPendingLoansListAt r ps vs).filterMap (fun p => giveBackDataTyDag? [r] p.2) =
        (ps.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)
  | [], [], [], _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, hl, hh, .cons htm₀ htm_tl => by
    simp only [llbcDagPendingLoansListAt, List.filterMap_append, List.map_cons, List.flatMap_cons,
      llbcDagPendingLoansAt_filterMap_giveBackDataTyDag_p htm₀,
      llbcDagPendingLoansListAt_filterMap_giveBackDataTyDag_p (Nat.succ.inj hl) (Nat.succ.inj hh) htm_tl]
  | [], _ :: _, _, hl, _, _ | _ :: _, [], _, hl, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, hh, _ | [], [], _ :: _, _, hh, _ => by simp at hh

private theorem pipe_ext_filter_isPendingProjLoans_p
    {params : List (Var × Ty)} {A_ext A_out : RegionVar → List Val × List AbsProj}
    {P_ext P_out : RegionVar → List AbsProj} {paramVals : List Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
    (hb : InitParamsBundleDag params A_ext P_ext paramVals A_out P_out arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    (r : RegionVar) : (P_ext r ++ P_out r).filter AbsProj.isPendingProjLoans = P_ext r := by
  rw [hb.pipe_ext_eq r, hb.pipe_out_eq r, List.filter_append]
  have h1 : ((muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
      fun m => AbsProj.pendingProjLoans m.ℓ_ext m.τ [r]).filter AbsProj.isPendingProjLoans =
      (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
        fun m => AbsProj.pendingProjLoans m.ℓ_ext m.τ [r] :=
    List.filter_eq_self.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  have h2 : ((muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
      fun m => AbsProj.pendingProjBorrows m.ℓ_out m.τ [r]).filter AbsProj.isPendingProjLoans = [] :=
    List.filter_eq_nil_iff.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; simp [AbsProj.isPendingProjLoans]
  rw [h1, h2, List.append_nil]

private theorem buildDagAbsList_congr_pipeProjs_dag_p (fd : FunDecl) (absIds pipeIds : List AbsId)
    (A_ext : RegionVar → List Val × List AbsProj) (P_ext A_ext_pipe : RegionVar → List AbsProj)
    (pipeLinks : RegionVar → List InternalLink) (outlLinks : RegionVar × RegionVar → List InternalLink)
    (hpipe_ext : ∀ r ∈ fd.nestedInnerRegionsDag, A_ext_pipe r = P_ext r) (nps : Bool := Bool.false) :
    let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives
    buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds fd.outerRegionsOfInnerDag fd.outlives
      (fun ρ => (pipeLinks ρ).flatMap InternalLink.pipeVals)
      (fun ρ => A_ext_pipe ρ ++ (pipeLinks ρ).flatMap (InternalLink.pipeProjs ρ))
      (fun ρ => (A_ext ρ).1 ++ (pipeLinks ρ).flatMap InternalLink.mainVals ++
        (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap InternalLink.mainVals) ++
        (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap (fun rl => (outlLinks (ρ, rl)).flatMap InternalLink.pipeVals))
      (fun ρ => (A_ext ρ).2 ++ (pipeLinks ρ).flatMap (InternalLink.mainProjs ρ) ++
        (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap (InternalLink.mainProjs rs)) ++
        (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap (fun rl => (outlLinks (ρ, rl)).flatMap (InternalLink.pipeProjs ρ)))
      (fun _ => []) (fun _ _ => []) (fun _ _ => []) nps =
    buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds fd.outerRegionsOfInnerDag fd.outlives
      (fun ρ => (pipeLinks ρ).flatMap InternalLink.pipeVals)
      (fun ρ => P_ext ρ ++ (pipeLinks ρ).flatMap (InternalLink.pipeProjs ρ))
      (fun ρ => (A_ext ρ).1 ++ (pipeLinks ρ).flatMap InternalLink.mainVals ++
        (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap InternalLink.mainVals) ++
        (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap (fun rl => (outlLinks (ρ, rl)).flatMap InternalLink.pipeVals))
      (fun ρ => (A_ext ρ).2 ++ (pipeLinks ρ).flatMap (InternalLink.mainProjs ρ) ++
        (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap (InternalLink.mainProjs rs)) ++
        (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap (fun rl => (outlLinks (ρ, rl)).flatMap (InternalLink.pipeProjs ρ)))
      (fun _ => []) (fun _ _ => []) (fun _ _ => []) nps := by
  intro outlChildren
  have h1 := buildDagAbsList_eq_flatMap_dag fd absIds pipeIds (fun _ => ([], [])) A_ext (fun _ => []) A_ext_pipe pipeLinks outlLinks nps
  have h2 := buildDagAbsList_eq_flatMap_dag fd absIds pipeIds (fun _ => ([], [])) A_ext (fun _ => []) P_ext pipeLinks outlLinks nps
  dsimp only [List.nil_append] at h1 h2; rw [h1, h2]
  apply flatMap_congr_left_dag_p; intro r _
  by_cases hc : fd.nestedInnerRegionsDag.contains r = Bool.true
  · simp only [hc, ↓reduceIte]; congr 1; dsimp only [pipeRegAbsDag]; rw [hpipe_ext r (List.contains_iff_mem.mp hc)]
  · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]

private theorem find?_graph_eq_some_p {κ ν : Type _} [BEq κ] [LawfulBEq κ]
    {tbl : List (κ × ν)} {F : κ → ν} {k : κ} (hgraph : ∀ p ∈ tbl, p.2 = F p.1) (hmem : (k, F k) ∈ tbl) :
    tbl.find? (fun p => p.1 == k) = some (k, F k) := by
  cases hf : tbl.find? (fun p => p.1 == k) with
  | none => have hfalse := List.find?_eq_none.mp hf (k, F k) hmem; simp at hfalse
  | some p =>
    have hpk : p.1 = k := beq_iff_eq.mp (List.find?_some (p := fun q : κ × ν => q.1 == k) hf)
    have hpv : p.2 = F k := (hgraph p (List.mem_of_find?_eq_some hf)).trans (congrArg F hpk)
    rcases p with ⟨pk, pv⟩; dsimp only at hpk hpv; subst hpk hpv; rfl

/-- Synthetic `FunDecl` preserving `fd.regions`, `fd.params`, `fd.outlives`, `fd.nestedInnerRegionsDag`,
    and `fd.outerRegionsOfInnerDag` by `rfl` (via `retTy := .ref staticRegion fd.retTy`), while
    redirecting `remSlotTysFor` / `remEdgeSlotTysFor` onto `remSlotTysPanicFor` / `remEdgeSlotTysPanicFor`. -/
private def mkPanicFunDecl (fd : FunDecl) : FunDecl :=
  let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives
  { fd with
    retTy := .ref staticRegion fd.retTy
    remSlotTys := fd.regions.map fun r => (r, (fd.remSlotTysPanicFor r).map (fun dt => toSymbolicTy (dataTyToDummyLLBCTy dt)))
    remEdgeSlotTys := fd.regions.flatMap fun r_long => (outlChildren r_long).map fun r_short =>
      ((r_short, r_long), (fd.remEdgeSlotTysPanicFor r_short r_long).map (fun dt => toSymbolicTy (dataTyToDummyLLBCTy dt))) }

private theorem mkPanicFunDecl_remSlotTysFor (fd : FunDecl) {r : RegionVar} (hr : r ∈ fd.regions) :
    (mkPanicFunDecl fd).remSlotTysFor r = fd.remSlotTysPanicFor r := by
  dsimp only [FunDecl.remSlotTysFor, lookupErasedSlotTys, mkPanicFunDecl]
  have hf := find?_graph_eq_some_p
    (tbl := fd.regions.map fun r' => (r', (fd.remSlotTysPanicFor r').map (fun dt => toSymbolicTy (dataTyToDummyLLBCTy dt))))
    (F := fun r' => (fd.remSlotTysPanicFor r').map (fun dt => toSymbolicTy (dataTyToDummyLLBCTy dt))) (k := r)
    (fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl) (List.mem_map.mpr ⟨r, hr, rfl⟩)
  erw [hf]; simp [List.map_map, Function.comp_def]

private theorem mkPanicFunDecl_remEdgeSlotTysFor (fd : FunDecl) {r_short r_long : RegionVar}
    (hrl : r_long ∈ fd.regions)
    (hrs : r_short ∈ outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long) :
    (mkPanicFunDecl fd).remEdgeSlotTysFor r_short r_long = fd.remEdgeSlotTysPanicFor r_short r_long := by
  let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives
  dsimp only [FunDecl.remEdgeSlotTysFor, mkPanicFunDecl]
  have hf := find?_graph_eq_some_p
    (tbl := fd.regions.flatMap fun rl => (outlChildren rl).map fun rs =>
      ((rs, rl), (fd.remEdgeSlotTysPanicFor rs rl).map (fun dt => toSymbolicTy (dataTyToDummyLLBCTy dt))))
    (F := fun e => (fd.remEdgeSlotTysPanicFor e.1 e.2).map (fun dt => toSymbolicTy (dataTyToDummyLLBCTy dt)))
    (k := (r_short, r_long))
    (fun p hp => by obtain ⟨_, _, hp'⟩ := List.mem_flatMap.mp hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp'; rfl)
    (List.mem_flatMap.mpr ⟨r_long, hrl, List.mem_map.mpr ⟨r_short, hrs, rfl⟩⟩)
  erw [hf]; simp [List.map_map, Function.comp_def]

private theorem mkPanicFunDecl_outlInDataTysAt (fd : FunDecl) {r : RegionVar} (hr : r ∈ fd.regions) :
    (mkPanicFunDecl fd).outlInDataTysAt r = fd.outlInDataTysPanicAt r := by
  dsimp only [FunDecl.outlInDataTysAt, FunDecl.outlInDataTysPanicAt]
  change (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r).flatMap
      (fun rs => (mkPanicFunDecl fd).remEdgeSlotTysFor rs r) = _
  have go : ∀ (xs : List RegionVar),
      (∀ rs ∈ xs, rs ∈ outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r) →
      xs.flatMap (fun rs => (mkPanicFunDecl fd).remEdgeSlotTysFor rs r) = xs.flatMap (fun rs => fd.remEdgeSlotTysPanicFor rs r) := by
    intro xs hsub; induction xs with
    | nil => rfl
    | cons rs rest ih => simp [mkPanicFunDecl_remEdgeSlotTysFor fd hr (hsub rs (.head _)), ih fun x hx => hsub x (.tail _ hx)]
  exact go _ (fun _ h => h)

private theorem mkPanicFunDecl_mainInDataTysDagAt (fd : FunDecl) {r : RegionVar} (hr : r ∈ fd.regions) :
    (mkPanicFunDecl fd).mainInDataTysDagAt r = fd.mainInDataTysDagPanicAt r := by
  dsimp only [FunDecl.mainInDataTysDagAt, FunDecl.mainInDataTysDagPanicAt]
  have hmut : (mkPanicFunDecl fd).retTy.mutBorrowDataTysAt r = [] := rfl
  have hnest : (mkPanicFunDecl fd).retTy.nestedMutInnerDataTysAtDag r = [] := rfl
  have hni : (mkPanicFunDecl fd).nestedInnerRegionsDag = fd.nestedInnerRegionsDag := rfl
  rw [hmut, hnest, hni, mkPanicFunDecl_remSlotTysFor fd hr, mkPanicFunDecl_outlInDataTysAt fd hr]; simp

private theorem mkPanicFunDecl_permMainDagIn (fd : FunDecl) (Ω₁_p : State)
    (id_pipe? : Option AbsId) (id_m : AbsId) {r : RegionVar} (hr : r ∈ fd.regions) (ins : List DataVal) :
    permMainDagIn (mkPanicFunDecl fd) Ω₁_p id_pipe? id_m r ins = permMainDagInPanic fd Ω₁_p id_pipe? id_m r ins := by
  dsimp only [permMainDagIn, permMainDagInPanic]
  have hdir : ((mkPanicFunDecl fd).retTy.directMutDataTysAt r).length = 0 := rfl
  have hpmut : ((mkPanicFunDecl fd).retTy.projMutDataTysAt r).length = 0 := rfl
  have hni : (mkPanicFunDecl fd).nestedInnerRegionsDag = fd.nestedInnerRegionsDag := rfl
  have hnest : ((mkPanicFunDecl fd).retTy.nestedMutInnerDataTysAtDag r).length = 0 := rfl
  rw [hdir, hpmut, hni, hnest, mkPanicFunDecl_remSlotTysFor fd hr]; simp

private theorem mkPanicFunDecl_permMainDagOut (fd : FunDecl) (Ω₁_p : State)
    (id_m : AbsId) (r : RegionVar) (ins outs : List DataVal) :
    permMainDagOut (mkPanicFunDecl fd) Ω₁_p id_m r ins outs = permMainDagOutPanic fd Ω₁_p id_m r outs := by
  have hchild : outerChildValsForDag (mkPanicFunDecl fd) r ins = [] := List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
  dsimp only [permMainDagOut, permMainDagOutPanic]
  have hp : (mkPanicFunDecl fd).params = fd.params := rfl
  have hni : (mkPanicFunDecl fd).nestedInnerRegionsDag = fd.nestedInnerRegionsDag := rfl
  rw [hchild, hp, hni, List.append_nil]

private theorem concreteChildEdgesOut_emp_p {GF : BundledGFunctors} (r : RegionVar) :
    ∀ (edges : List (RegionVar × Nat)), (edges.map Prod.snd).sum = 0 →
      (⊢@{IProp GF} concreteChildEdgesOut (fun _ _ _ => iprop(emp)) r edges [])
  | [], _ => by dsimp only [concreteChildEdgesOut]; ipureintro; trivial
  | (_, n) :: rest, hsum => by
    simp only [List.map_cons, List.sum_cons] at hsum; obtain rfl : n = 0 := by omega
    simp only [concreteChildEdgesOut, List.length_nil, Nat.le_refl, ↓reduceIte, List.drop_zero]
    isplitl []; · ipureintro; trivial
    · iapply (concreteChildEdgesOut_emp_p r rest (by omega))

private theorem concreteAbsInterpDagPipeG_drop_nil_rot {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF} {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF} {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {pendingLoansIn : List (LLBC.Loan × Ty)} {outerParents : List (RegionVar × Nat)}
    {pipeInTys : List DataTy} {nPendIn nRem : Nat} {v_back : BackClosure Eff} {pureShr : Bool} :
    ConcreteAbsInterpDagPipeG (GF := GF) γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr
        r pendingLoansIn outerParents [] nRem
        (normalizeBackIn pipeInTys (fun ins => LeanDev.ITree.ITree.bind (v_back (ins.take nPendIn)) fun outs =>
          .ret (outs.drop nRem ++ outs.take nRem))) pureShr ⊢
      ConcreteAbsInterpDagPipeG γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr
        r pendingLoansIn outerParents [] nRem (normalizeBackIn pipeInTys (fun ins => v_back (ins.take nPendIn))) pureShr := by
  dsimp only [ConcreteAbsInterpDagPipeG]; iintro H; isplit
  · ihave Hl := BI.and_elim_l $$ H; iexact Hl
  · iintro %pipeIns %Φ_fail %Ψ %hlen Hwp Hpend Hchild Hchild_shr
    ihave Hr := BI.and_elim_r $$ H
    let Ψ' : List DataVal → IProp GF := fun pipeOuts =>
      iprop(∃ rawOuts : List DataVal, ⌜pipeOuts = rawOuts.drop nRem ++ rawOuts.take nRem⌝ ∗ Ψ rawOuts)
    ihave Hwp_rot : LeanDev.ITree.Iris.wpMWithFail E Φ_fail
        (normalizeBackIn pipeInTys (fun ins => LeanDev.ITree.ITree.bind (v_back (ins.take nPendIn)) fun outs =>
          .ret (outs.drop nRem ++ outs.take nRem)) pipeIns) Ψ' $$ [Hwp]
    · dsimp only [LeanDev.ITree.Iris.wpMWithFail, normalizeBackIn]; rw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
      iapply LeanDev.ITree.Iris.wpWithFail_wand_fupd $$ [] [] [] Hwp
      · iintro Hu; imodintro; iexact Hu
      · iintro Ha; imodintro; iexact Ha
      · iintro %rawOuts HΨ; rw [LeanDev.ITree.Iris.wpWithFail_ret]; imodintro; imodintro
        iexists rawOuts; isplitl []; · ipureintro; rfl
        · iexact HΨ
    imod Hr $$ %pipeIns %Φ_fail %Ψ' %hlen Hwp_rot Hpend Hchild Hchild_shr with
      ⟨%pipeOuts, %hlen_out, ⟨%rawOuts, %hrot, HΨ⟩, Hpout, Hrem, Hrem_shr⟩
    have hlen_p : pipeOuts.length = nRem := by simpa using hlen_out
    have hlen_r : rawOuts.length = nRem := by
      have h1 := congrArg List.length hrot; rw [hlen_p, List.length_append, List.length_drop, List.length_take] at h1; omega
    have hpeq : pipeOuts = rawOuts := by
      rw [hrot, List.drop_eq_nil_of_le (Nat.le_of_eq hlen_r), List.take_of_length_le (Nat.le_of_eq hlen_r), List.nil_append]
    imodintro; iexists pipeOuts
    isplitl []; · ipureintro; exact hlen_out
    isplitl [HΨ]; · rw [hpeq]; iexact HΨ
    iframe Hpout Hrem Hrem_shr

private theorem concreteAbsInterpDagPipeG_mono_pureShr_p {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF} {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF} {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {pendingLoansIn : List (LLBC.Loan × Ty)} {outerParents : List (RegionVar × Nat)}
    {pendingBorrowsOut : List (LLBC.Loan × Ty)} {remTysLen : Nat} {v_back : BackClosure Eff} {pureShr targetPure : Bool}
    (hpure : targetPure = Bool.true → pureShr = Bool.true) :
    ConcreteAbsInterpDagPipeG (GF := GF) γt E resBor resLoan remAbs outerChildEdge
        remAbsShr outerChildEdgeShr r pendingLoansIn outerParents pendingBorrowsOut remTysLen v_back pureShr ⊢
      ConcreteAbsInterpDagPipeG γt E resBor resLoan remAbs outerChildEdge
        remAbsShr outerChildEdgeShr r pendingLoansIn outerParents pendingBorrowsOut remTysLen v_back targetPure := by
  dsimp only [ConcreteAbsInterpDagPipeG]; iintro H; isplit
  · iintro %ht Hpin_shr Hchild_shr; ihave Hl := BI.and_elim_l $$ H; ihave Hl1 := Hl $$ []
    · ipureintro; exact hpure ht
    iapply Hl1 $$ Hpin_shr Hchild_shr
  · iintro %pipeIns %Φ_fail %Ψ %hlen Hwp Hpend Hchild Hchild_shr; ihave Hr := BI.and_elim_r $$ H
    ihave Hr1 := Hr $$ %pipeIns %Φ_fail %Ψ []
    · ipureintro; exact hlen
    iapply Hr1 $$ Hwp Hpend Hchild Hchild_shr

private theorem concreteAbsInterpDagMainG_mono_pureShr_p {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF} {outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF} {outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {isInner : Bool} {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {remPipeLen : Nat} {outlInEdges : List (RegionVar × Nat)}
    {borrowsOut : List (LLBC.Loan × Ty)} {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {nestOutTargets outlOutTargets : List (RegionVar × Nat)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)} {v_back : BackClosure Eff} {pureShr targetPure : Bool}
    (hpure : targetPure = Bool.true → pureShr = Bool.true) :
    ConcreteAbsInterpDagMainG (GF := GF) γt E resBor resLoan remAbs outerChildEdge outlEdge
        remAbsShr outerChildEdgeShr outlEdgeShr r isInner loansIn projMutIn projShrIn remPipeLen
        outlInEdges borrowsOut projMutOut projShrOut nestOutTargets outlOutTargets shrIn shrOut v_back pureShr ⊢
      ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs outerChildEdge outlEdge
        remAbsShr outerChildEdgeShr outlEdgeShr r isInner loansIn projMutIn projShrIn remPipeLen
        outlInEdges borrowsOut projMutOut projShrOut nestOutTargets outlOutTargets shrIn shrOut v_back targetPure := by
  dsimp only [ConcreteAbsInterpDagMainG]; iintro H; isplit
  · iintro %ht Hraw Hps Hrem Houtl; ihave Hl := BI.and_elim_l $$ H; ihave Hl1 := Hl $$ []
    · ipureintro; exact hpure ht
    iapply Hl1 $$ Hraw Hps Hrem Houtl
  · iintro %mainIns %nestedIns %Φ_fail %Ψ %hlen Hwp Hmut Hpmut Hrem Hrem_shr Houtl_in Houtl_shr Hraw Hps
    ihave Hr := BI.and_elim_r $$ H; ihave Hr1 := Hr $$ %mainIns %nestedIns %Φ_fail %Ψ []
    · ipureintro; exact hlen
    iapply Hr1 $$ Hwp Hmut Hpmut Hrem Hrem_shr Houtl_in Houtl_shr Hraw Hps

private theorem concreteAbsInterpDagMainG_unitBack_of_noMut_p {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF} {outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF} {outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {projShrIn projShrOut : List (Ty × LLBC.Val)}
    {outlInEdges nestOutTargets outlOutTargets : List (RegionVar × Nat)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)} {v_back : BackClosure Eff} {targetPure : Bool}
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true)
    (hin_sum : (outlInEdges.map Prod.snd).sum = 0)
    (hnest_sum : (nestOutTargets.map Prod.snd).sum = 0) (hout_sum : (outlOutTargets.map Prod.snd).sum = 0) :
    ConcreteAbsInterpDagMainG (GF := GF) γt E resBor resLoan remAbs outerChildEdge outlEdge
        remAbsShr outerChildEdgeShr outlEdgeShr r Bool.false [] [] projShrIn 0
        outlInEdges [] [] projShrOut nestOutTargets outlOutTargets shrIn shrOut
        v_back (LeanDev.ITree.Iris.pureShrM GF Eff) ⊢
      ConcreteAbsInterpDagMainG (GF := GF) (Eff := Eff) γt E resBor resLoan
        (fun _ _ => iprop(emp)) (fun _ _ _ => iprop(emp)) (fun _ _ _ => iprop(emp))
        remAbsShr outerChildEdgeShr outlEdgeShr r Bool.false [] [] projShrIn 0
        outlInEdges [] [] projShrOut nestOutTargets outlOutTargets shrIn shrOut
        (unitBackITreeNested (Eff := Eff)) targetPure := by
  dsimp only [ConcreteAbsInterpDagMainG]; iintro H; isplit
  · iintro _ Hraw Hps Hrem Houtl; ihave Hl := BI.and_elim_l $$ H; ihave Hl1 := Hl $$ []
    · ipureintro; exact hpure
    iapply Hl1 $$ Hraw Hps Hrem Houtl
  · iintro %mainIns %nestedIns %Φ_fail %Ψ %hlen Hwp Hmut _ _ _ _ Houtl_shr Hraw Hps
    obtain rfl : mainIns = [] := List.eq_nil_of_length_eq_zero (by simpa [hin_sum] using hlen)
    cases nestedIns with
    | cons _ _ =>
      iexfalso; irevert Hmut; simp only [List.length_nil, List.take_nil]
      dsimp only [absMutLoanInputsNested]; iintro Hmut; iexact Hmut
    | nil =>
      ihave Hl := BI.and_elim_l $$ H; ihave Hl1 := Hl $$ []
      · ipureintro; exact hpure
      ihave Hl2 := Hl1 $$ Hraw Hps [] Houtl_shr
      · simp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
      imod Hl2 with ⟨Hraw', Hps', Hnest_shr, Houtl_shr'⟩
      irevert Hwp; dsimp only [unitBackITreeNested, LeanDev.ITree.Iris.wpMWithFail]
      rw [LeanDev.ITree.Iris.wpWithFail_ret]; iintro HΨ_upd; imod HΨ_upd with HΨ; imodintro
      iexists []; simp only [List.length_nil, List.take_nil, List.drop_nil, Nat.add_zero]
      isplitl []; · ipureintro; simp [hnest_sum, hout_sum]
      isplitl [HΨ]; · iexact HΨ
      isplitl []; · dsimp only [concreteAbsMutOutputsDag]; ipureintro; trivial
      isplitl []; · dsimp only [concreteProjMut]; ipureintro; trivial
      isplitl []; · dsimp only [absNestedLoanResiduals]; ipureintro; trivial
      isplitl []; · iapply (concreteChildEdgesOut_emp_p r nestOutTargets hnest_sum)
      isplitl [Hnest_shr]; · iexact Hnest_shr
      isplitl []; · iapply (concreteChildEdgesOut_emp_p r outlOutTargets hout_sum)
      iframe Houtl_shr' Hraw' Hps'

end DagPanicHelpers

/-! ## Section 2: `.bot`-Return-State Extraction & Per-Region `pipe`/`main` Panic Extraction -/

section DagPanicEnvAndRegionExtract

private theorem fd_nestedInnerRegionsDag_eq_p (fd : FunDecl) :
    fd.nestedInnerRegionsDag = nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy := rfl

private theorem fd_outerRegionsOfInnerDag_eq_p (fd : FunDecl) :
    fd.outerRegionsOfInnerDag = outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy := by
  funext r; dsimp only [FunDecl.outerRegionsOfInnerDag, outerRegionsOfInnerDag, outerRegionsOfInnerDagTys]
  simp [List.flatMap_map, Function.comp_def]

private theorem map_inj_on_dag_p {α β : Type _} {f : α → β} {xs : List α}
    (hnd : xs.Nodup) (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨hx, htl⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih htl fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb)⟩
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
    exact hx ((hinj x (.head _) y (.tail _ hy) heq.symm) ▸ hy)

private theorem ownEnv_bot_foldEnvFrac_empty_dag_p {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {vars_ρ : DataEnv} {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} :
    ∀ (vars : List (Var × Ty)) (Ω : State), (vars.map Prod.fst).Nodup →
      (∀ p ∈ vars, Ω (.var p.1) = some (.bot p.2)) →
      (∀ id, id ∉ (vars.map fun p => Ident.var p.1) → Ω id = none) →
      ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry (GF := GF) γt L S S_sym vars_ρ uMap bMap fracsEnv loanFracsEnv id v) ⊢
        ⌜∀ ℓ, foldEnvFrac Ω.env fracsEnv ℓ = none⌝
  | [], Ω, _, _, hnone => by
    iintro _; ipureintro; intro ℓ; refine foldEnvFrac_eq_none_of_forall fun id _ h => ?_
    change Ω id = some _ at h; rw [hnone id (by nofun)] at h; cases h
  | (x, τ) :: vs, Ω, hnd, hget, hnone => by
    obtain ⟨hx_not, hnd_vs⟩ := List.nodup_cons.mp hnd
    have hx_get : Ω (.var x) = some (.bot τ) := hget (x, τ) (.head _)
    have hget_vs : ∀ q ∈ vs, (Ω.erase (.var x)) (.var q.1) = some (.bot q.2) := fun q hq => by
      have hne : Ident.var q.1 ≠ Ident.var x := fun h => hx_not ((by injection h : q.1 = x) ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      rw [State.erase_apply]; simp [beq_false_of_ne hne, hget q (.tail _ hq)]
    have hnone_vs : ∀ id, id ∉ (vs.map fun p => Ident.var p.1) → (Ω.erase (.var x)) id = none := fun id hid => by
      rw [State.erase_apply]; by_cases heq : id = .var x
      · subst heq; simp
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]; exact hnone id fun hm => (List.mem_cons.mp hm).elim heq hid
    iintro Henv
    icases (BI.BigSepM.bigSepM_delete (M := StateF) hx_get).1 $$ Henv with ⟨Hx, Hdel⟩
    have hrec := ownEnv_bot_foldEnvFrac_empty_dag_p (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym)
      (vars_ρ := vars_ρ) (uMap := uMap) (bMap := bMap) (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv)
      vs (Ω.erase (.var x)) hnd_vs hget_vs hnone_vs
    dsimp only [State.erase] at hrec; icases hrec $$ Hdel with %hrest
    irevert Hx; dsimp only [OwnIdEntry]; unfold OwnVarEntry; iintro ⟨%_, %_, %_, %_, _, Hv⟩
    icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows (v := .bot τ) rfl)).trans
      BI.persistent_and_sep_mp) $$ Hv with ⟨_, %hfb⟩
    ipureintro; intro ℓ
    rw [congrArg (fun m => m ℓ) (foldEnvFrac_delete (env := Ω.env) fracsEnv hx_get)]
    dsimp only [FracMap.add]; rw [hfb, hrest ℓ]; rfl

private theorem ownAbsListNested_extract_fout_dom_dag_p {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {extraOutsOf extraInsOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInsOf : AbsId → List (AbsId × IProp GF)} (abs : List RegionAbs) :
    OwnAbsListNested (GF := GF) (Eff := Eff) γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInsOf extraShrOutsOf extraShrInsOf ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInsOf extraShrOutsOf extraShrInsOf ∗
      ⌜∀ A ∈ abs, ∀ ℓ, (fracsOut A.absId ℓ).isSome = A.containsTopBorrowShrRes ℓ⌝ := by
  unfold OwnAbsListNested; induction abs with
  | nil => iintro H; isplitl [H]; · iexact H
           · ipureintro; nofun
  | cons A as_tl ih =>
    iintro H; icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Ha, Htl⟩
    icases ownAbsEntryNested_extract_fout_dom_static $$ Ha with ⟨Ha, %hf₀⟩
    icases ih $$ Htl with ⟨Htl, %hf_tl⟩
    isplitl [Ha Htl]; · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Ha Htl
    · ipureintro; intro B hB; exact (List.mem_cons.mp hB).elim (fun h => h ▸ hf₀) (hf_tl B)

private theorem finalSymDagPanic_env_extract {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {fd_sym : FunDecl} {A_sig : List RegionAbs}
    (hnodupVars : (fd_sym.retVar :: (fd_sym.params.map Prod.fst ++ fd_sym.locals.map Prod.fst)).Nodup)
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)} {symBs : List InitSymBLeafDag}
    (hsymBs_ext_nd : ((symBs.filter InitSymBLeafDag.isOwned).map InitSymBLeafDag.σ_ext).Nodup)
    {bMap : Var → Option PL.BlockId} {ctx₁ : NestedResCtx GF} {ρ₁ : SemEnv Eff}
    (_hrwf₁ : NestedReorgBaseWF (fd_sym.finalSymState (.bot fd_sym.retTy) A_sig) ρ₁) :
    let Ω₁_p := fd_sym.finalSymState (.bot fd_sym.retTy) A_sig
    OwnStateNestedBaseFrameAt (GF := GF) (Eff := Eff) γt E bMap (shrExtFullFold paramShrs.flatten)
      (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) ctx₁ Ω₁_p ρ₁ (initExtSymCtxDag symBs) ⊢
      ∃ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
        (fracsAbsReq fracsAbsOut : AbsId → FracMap) (f_pool : FracMap) (ls_pool : List Loan)
        (edges : List (HandoffEdge GF)),
        ⌜(∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real) ∧
          ls_pool.Nodup ∧ (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
          (∀ ℓ, ∀ A ∈ A_sig, A.containsLoanShr ℓ = Bool.true →
            optQpLe (fracsAbsReq A.absId ℓ) (optQpAdd (f_pool ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ))) ∧
          (∀ ℓ q, shrExtFullFold paramShrs.flatten ℓ = some q →
            Ω₁_p.containsBorrowShrRes ℓ ∧ ¬ Ω₁_p.containsLoanShr ℓ ∧
              optQpAdd (f_pool ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ) = some q) ∧
          (∀ ℓ ℓ_pl, initLoanExt muts paramShrs.flatten ℓ = some ℓ_pl → L ℓ = ℓ_pl) ∧
          (∀ ℓ us, initShrExt paramShrs.flatten ℓ = some us → S ℓ = some us) ∧
          HandoffEdgesWF Ω₁_p edges ∧
          (∀ A ∈ A_sig, ∀ ℓ, (fracsAbsOut A.absId ℓ).isSome = A.containsTopBorrowShrRes ℓ) ∧
          (∀ P ∈ A_sig, (ctx₁.consumers P.absId).Nodup ∧
            (∀ cid, cid ∈ ctx₁.consumers P.absId ↔ ∃ C ∈ A_sig, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
            (∀ cid, ctx₁.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧ ctx₁.consumers P.absId = P.consumers) ∧
          (∀ A ∈ A_sig, ∀ p ∈ A.projs, p.isPending = Bool.false →
            ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))⌝ ∗
        shrTokBag γt L S f_pool ls_pool ∗
        OwnAbsListNested γt E L S S_sym ρ₁ ctx₁ fracsAbsReq fracsAbsOut A_sig
          (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) := by
  intro Ω₁_p
  let vars_all : List (Var × Ty) := (fd_sym.retVar, fd_sym.retTy) :: (fd_sym.params ++ fd_sym.locals)
  have hnd_all : (vars_all.map Prod.fst).Nodup := by dsimp only [vars_all]; rw [List.map_cons, List.map_append]; exact hnodupVars
  obtain ⟨hr_not, hnd_pl⟩ := List.nodup_cons.mp hnodupVars
  have hget_all : ∀ p ∈ vars_all, Ω₁_p (.var p.1) = some (.bot p.2) := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | htl
    · exact State.set_self _ _ _
    · have hne : Ident.var p.1 ≠ Ident.var fd_sym.retVar := fun h => by
        injection h with h'; exact hr_not (h' ▸ (by rw [← List.map_append]; exact List.mem_map.mpr ⟨p, htl, rfl⟩))
      change (((State.empty.bindBotVars fd_sym.params).bindBotVars fd_sym.locals).set
        (.var fd_sym.retVar) (.bot fd_sym.retTy)) (.var p.1) = some (.bot p.2)
      rw [State.set_ne _ _ hne]; rw [List.nodup_append] at hnd_pl
      rcases List.mem_append.mp htl with hp_p | hp_l
      · rw [State.bindBotVars_apply_of_not_mem _ _ (fun q hq h =>
          hnd_pl.2.2 p.1 (List.mem_map.mpr ⟨p, hp_p, rfl⟩) q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩) (by injection h))]
        exact State.bindBotVars_apply_mem _ _ hnd_pl.1 hp_p
      · exact State.bindBotVars_apply_mem _ _ hnd_pl.2.1 hp_l
  have hnone_other : ∀ id, id ∉ (vars_all.map fun p => Ident.var p.1) → Ω₁_p id = none := fun id hm => by
    have hne_ret : id ≠ .var fd_sym.retVar := fun heq => hm (heq ▸ List.mem_cons_self)
    change (((State.empty.bindBotVars fd_sym.params).bindBotVars fd_sym.locals).set (.var fd_sym.retVar) (.bot fd_sym.retTy)) id = none
    rw [State.set_ne _ _ hne_ret]
    cases id with
    | unnamed _ => rw [State.bindBotVars_apply_of_not_mem _ _ (by nofun), State.bindBotVars_apply_of_not_mem _ _ (by nofun)]; rfl
    | var y =>
      have hy_not : y ∉ (fd_sym.params ++ fd_sym.locals).map Prod.fst := fun hy => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy; exact hm (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
      rw [State.bindBotVars_apply_of_not_mem _ _ (fun q hq h => hy_not (List.mem_map.mpr ⟨q, List.mem_append_right _ hq, (by injection h : y = q.1).symm⟩)),
        State.bindBotVars_apply_of_not_mem _ _ (fun q hq h => hy_not (List.mem_map.mpr ⟨q, List.mem_append_left _ hq, (by injection h : y = q.1).symm⟩))]; rfl
  unfold OwnStateNestedBaseFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, %hpin, Hst₁⟩
  have hS_ext : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real := fun b hb_m hb_own =>
    (hpin b.σ_ext b.real (initExtSymCtxDag_apply_of_mem hsymBs_ext_nd hb_m hb_own)).2.2.2
  unfold OwnStateNested
  icases Hst₁ with ⟨%edges, ⟨⟨_, _, _, %hprojs_shr, %hls_nd, %hcov_pool, _, _, %hshr_a, %hqt,
      _, _, _, %hL_ext, %hS_ext_map, %hdag_rem⟩, %hedges⟩, Henv, Habs_rem, Hpool, _⟩
  icases (ownEnv_bot_foldEnvFrac_empty_dag_p vars_all Ω₁_p hnd_all hget_all hnone_other) $$ Henv with %hfe_empty
  have habs_eq : Ω₁_p.abs = A_sig := FunDecl.finalSymState_abs _ _ _
  irevert Habs_rem; rw [habs_eq]; iintro Habs_rem
  icases ownAbsListNested_extract_fout_dom_dag_p A_sig $$ Habs_rem with ⟨Habs_rem, %hfout_dom⟩
  have hft_eq : ∀ ℓ, FracMap.add f_pool (FracMap.add (foldEnvFrac Ω₁_p.env fracsEnv) (foldAbsFrac Ω₁_p.abs fracsAbsOut)) ℓ =
      optQpAdd (f_pool ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ) := fun ℓ => by
    rw [habs_eq]; dsimp only [FracMap.add]; rw [hfe_empty ℓ]; cases foldAbsFrac A_sig fracsAbsOut ℓ <;> rfl
  iexists L, S, S_sym, fracsAbsReq, fracsAbsOut, f_pool, ls_pool, edges
  isplitl []
  · ipureintro
    refine ⟨hS_ext, hls_nd, hcov_pool, fun ℓ A hA hc => ?_, fun ℓ q hq => ?_,
      fun ℓ ℓ_pl hLe => (hL_ext ℓ ℓ_pl hLe).2.2.2, fun ℓ us hSe => (hS_ext_map ℓ us hSe).2,
      hedges, hfout_dom, (by rw [habs_eq] at hdag_rem; exact hdag_rem),
      fun A hA => hprojs_shr A (by rw [habs_eq]; exact hA)⟩
    · rw [← hft_eq ℓ]; exact hshr_a ℓ A (by rw [habs_eq]; exact hA) hc
    · obtain ⟨h1, h2, h3⟩ := hqt ℓ q hq; rw [hft_eq ℓ] at h3; exact ⟨h1, h2, h3⟩
  iframe Hpool Habs_rem

private theorem retProjBundleDag_emp_p (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx) :
    RetProjBundleDag L S S_sym .unit (fun _ => ([], [])) (fun _ => [])
      (.lit .unit) (.lit .unit) (retShrEnvFold []) FracMap.empty [] [] [] [] :=
  { f_loan_empty := rfl, f_bor_eq := rfl, ty_match := .plain rfl .unit, shr_match := .nil,
    shrRets_perm := .nil, shr_LS := by nofun, symB_S := by nofun, v_in_noBorrowMut := by nofun,
    mut_out := fun _ => rfl, mut_llbc := fun _ => rfl, mut_nested_props := by nofun,
    pipe_projs_eq := fun _ => rfl, pipe_llbc_eq := fun _ => rfl,
    out_mem := fun _ _ => Iff.intro (fun h => by cases h)
      (fun h => by rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h),
    out_projs_mem := fun _ _ => Iff.intro (fun h => by cases h) (fun ⟨_, h, _⟩ => by cases h),
    shrs_nodup := .nil, projLoans_len := fun _ => rfl }

private theorem outlivesChildrenFor_mem_regions_p
    {regions nestedInner : List RegionVar} {outerOf : RegionVar → List RegionVar}
    {outlives : List (RegionVar × RegionVar)} {r_long rs : RegionVar}
    (hrs : rs ∈ outlivesChildrenFor regions nestedInner outerOf outlives r_long) :
    rs ∈ regions := by
  dsimp only [outlivesChildrenFor] at hrs
  obtain ⟨⟨rl, rs'⟩, _, hf⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hrs)
  by_cases hc : (rl == r_long && regions.contains rs' && rs' != r_long &&
      !(nestedInner.contains r_long && (outerOf r_long).contains rs')) = Bool.true
  · simp only [hc, ↓reduceIte, Option.some.injEq] at hf
    subst hf; simp only [Bool.and_eq_true] at hc; exact List.contains_iff_mem.mp hc.1.1.2
  · rw [Bool.eq_false_iff.mpr hc] at hf; simp at hf

private theorem edgeOutTysFor_eq_nil_of_all_empty_p {A : RegionAbs}
    (hall : ∀ p ∈ A.edgeOutTys, p.2 = []) (cid : AbsId) : A.edgeOutTysFor cid = [] := by
  dsimp only [RegionAbs.edgeOutTysFor]
  cases hf : A.edgeOutTys.find? (fun p => p.1 == cid) with
  | none => rfl
  | some p => exact hall p (List.mem_of_find?_eq_some hf)

private theorem dag_panic_regions_split_bundle {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₁ : SemEnv Eff} {ctx₁ : NestedResCtx GF}
    {edges : List (HandoffEdge GF)} {fd_sym : FunDecl} {absIds pipeIds : List AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
    {pipeLinks : RegionVar → List InternalLink}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {A_sig : List RegionAbs} {Ω₁_p : State}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool : FracMap} {ls_pool : List Loan}
    (hlen_abs : absIds.length = fd_sym.regions.length)
    (hnodupReg : fd_sym.regions.Nodup)
    (hnodupAll : (absIds ++ pipeIds).Nodup)
    (hnoStaticReg : fd_sym.regions.contains staticRegion = Bool.false)
    (hb_p : InitParamsBundleDag fd_sym.params A_ext P_ext paramVals A_out_params P_out_params
      arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    {noPureShr : Bool}
    (hA_sig : A_sig =
      let outlChildren := outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag
        fd_sym.outerRegionsOfInnerDag fd_sym.outlives
      buildDagAbsList fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds
        fd_sym.outerRegionsOfInnerDag fd_sym.outlives
        (fun ρ => (pipeLinks ρ).flatMap InternalLink.pipeVals)
        (fun ρ => P_ext ρ ++ (pipeLinks ρ).flatMap (InternalLink.pipeProjs ρ))
        (fun ρ => (A_ext ρ).1 ++
          (pipeLinks ρ).flatMap InternalLink.mainVals ++
          (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap InternalLink.mainVals) ++
          (fd_sym.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun rl => (outlLinks (ρ, rl)).flatMap InternalLink.pipeVals))
        (fun ρ => (A_ext ρ).2 ++
          (pipeLinks ρ).flatMap (InternalLink.mainProjs ρ) ++
          (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap (InternalLink.mainProjs rs)) ++
          (fd_sym.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun rl => (outlLinks (ρ, rl)).flatMap (InternalLink.pipeProjs ρ)))
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) noPureShr)
    (habs_nd : (A_sig.map RegionAbs.absId).Nodup)
    (hqt : ∀ ℓ q, shrExtFullFold paramShrs.flatten ℓ = some q →
      Ω₁_p.containsBorrowShrRes ℓ ∧
      ¬ Ω₁_p.containsLoanShr ℓ ∧
      optQpAdd (f_pool ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ) = some q)
    (hls_pool_nd : ls_pool.Nodup)
    (hls_pool_cov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hnd_ext : (paramShrs.flatten.map InitShrLeaf.ℓ_ext).Nodup)
    (hfout_dom : ∀ A ∈ A_sig, ∀ ℓ, (fracsAbsOut A.absId ℓ).isSome = A.containsTopBorrowShrRes ℓ)
    (hreq : ∀ ℓ, ∀ A ∈ A_sig, A.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsAbsReq A.absId ℓ)
        (optQpAdd (f_pool ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ))) :
    OwnAbsListNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ fracsAbsReq fracsAbsOut A_sig
        (edgesExtraOuts edges) (edgesExtraIns edges)
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ∗
      shrTokBag γt L S f_pool ls_pool ⊢
      ⌜(∀ id_r r, (id_r, r) ∈ absIds.zip fd_sym.regions → ∀ e ∈ paramShrs.flatten, e.ρ = r →
          foldAbsFrac A_sig fracsAbsOut e.ℓ_ext = fracsAbsOut id_r e.ℓ_ext) ∧
        (∀ r_long ∈ fd_sym.regions,
          ∀ rs ∈ outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag
            fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long, rs ∈ fd_sym.regions) ∧
        (∀ r_long ∈ fd_sym.regions,
          (outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag
            fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long).Nodup)⌝ ∗
      ([∗list] p ∈ absIds.zip fd_sym.regions,
        ([∗list] A ∈ (if fd_sym.nestedInnerRegionsDag.contains p.2 then
            [pipeRegAbsDag fd_sym absIds pipeIds (fun _ => []) P_ext pipeLinks noPureShr p.2,
             mainRegAbsDag fd_sym absIds pipeIds (fun _ => ([], [])) A_ext pipeLinks outlLinks noPureShr p.2]
          else [mainRegAbsDag fd_sym absIds pipeIds (fun _ => ([], [])) A_ext pipeLinks outlLinks noPureShr p.2]),
          OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ (fracsAbsReq A.absId) (fracsAbsOut A.absId) A
            (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
            (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId)) ∗
        shrTokBag γt L S (regionPoolInFrac [] paramShrs.flatten fracsAbsReq f_pool p.2 p.1)
          (regionPoolInLs [] paramShrs.flatten p.2)) := by
  obtain ⟨hnd_abs, _, _⟩ := List.nodup_append.mp hnodupAll
  have hbuild_eq := buildDagAbsList_eq_flatMap_dag fd_sym absIds pipeIds
    (fun _ => ([], [])) A_ext (fun _ => []) P_ext pipeLinks outlLinks noPureShr
  dsimp only [List.nil_append] at hbuild_eq
  have hb_emp := retProjBundleDag_emp_p L S S_sym
  have hA_main_mem : ∀ id_r r, (id_r, r) ∈ absIds.zip fd_sym.regions →
      ∃ A ∈ A_sig, A.absId = id_r ∧
        ∀ ℓ v, .loanShr ℓ v ∈ ([] : List Val) → .loanShr ℓ v ∈ A.vals := by
    intro id_r r hzr
    have hr := (List.of_mem_zip hzr).2
    obtain ⟨k, hk, hzk⟩ := List.getElem_of_mem hzr
    have hk_r : k < fd_sym.regions.length := by simp [List.length_zip] at hk; omega
    rw [List.getElem_zip] at hzk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzk
    have hmem : mainRegAbsDag fd_sym absIds pipeIds (fun _ => ([], [])) A_ext pipeLinks outlLinks noPureShr
        (fd_sym.regions[k]'hk_r) ∈ A_sig := by
      rw [hA_sig, hbuild_eq]
      refine List.mem_flatMap.mpr ⟨fd_sym.regions[k]'hk_r, hr, ?_⟩
      by_cases hc : fd_sym.nestedInnerRegionsDag.contains (fd_sym.regions[k]'hk_r) = Bool.true
      · simp only [hc, ↓reduceIte]; exact .tail _ (.head _)
      · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]; exact .head _
    refine ⟨_, hmem, ?_, by nofun⟩
    dsimp only [mainRegAbsDag]
    rw [lookupDagAbsId?_getElem hlen_abs hnodupReg hk_r]; rfl
  have hext_shr_mem : ∀ r w, w ∈ (A_ext r).1 →
      (∃ e ∈ paramShrs.flatten, e.ρ = r ∧ w = .borrowShr e.ℓ_ext e.τ) ∨
      (∃ m_ℓ m_τ, w = .borrowMut m_ℓ (.ignored m_τ)) := by
    intro r w hw
    rcases (hb_p.ext_mem r w).mp hw with ⟨e, he, hr_e, rfl⟩ | ⟨m, _, _, rfl⟩
    · exact .inl ⟨e, he, hr_e, rfl⟩
    · exact .inr ⟨m.ℓ_ext, m.τ, rfl⟩
  have hB_shape : ∀ B ∈ A_sig,
      (∃ id_b r_b, (id_b, r_b) ∈ absIds.zip fd_sym.regions ∧ B.absId = id_b ∧
        ∀ ℓ, B.containsTopBorrowShrRes ℓ = Bool.true →
          ∃ w ∈ ([] : List Val) ++ (A_ext r_b).1, w.containsTopBorrowShrRes ℓ = Bool.true) ∨
      (∀ ℓ, B.containsTopBorrowShrRes ℓ = Bool.false) := by
    intro B hB
    rw [hA_sig, hbuild_eq] at hB
    obtain ⟨r_b, hr_b, hBr⟩ := List.mem_flatMap.mp hB
    have hpipe_no_res : ∀ ℓ, (pipeRegAbsDag fd_sym absIds pipeIds (fun _ => []) P_ext
        pipeLinks noPureShr r_b).containsTopBorrowShrRes ℓ = Bool.false := by
      intro ℓ
      dsimp only [pipeRegAbsDag, RegionAbs.containsTopBorrowShrRes]
      rw [List.any_eq_false]; intro w hw
      obtain ⟨l, _, hvl⟩ := List.mem_flatMap.mp hw
      cases l <;> simp [InternalLink.pipeVals] at hvl; cases hvl; simp [Val.containsTopBorrowShrRes]
    obtain ⟨k, hk, hk_eq⟩ := List.getElem_of_mem hr_b
    have hk_a : k < absIds.length := by rw [hlen_abs]; exact hk
    have hzk : (absIds[k]'hk_a, r_b) ∈ absIds.zip fd_sym.regions := by
      rw [← hk_eq]; exact List.mem_iff_getElem.mpr ⟨k, by simp [List.length_zip, hlen_abs, hk], by simp [List.getElem_zip]⟩
    have hl : lookupDagAbsId? (absIds.zip fd_sym.regions) r_b = some (absIds[k]'hk_a) := by
      rw [← hk_eq]; exact lookupDagAbsId?_getElem hlen_abs hnodupReg hk
    have hmain_res : ∀ ℓ,
        (mainRegAbsDag fd_sym absIds pipeIds (fun _ => ([], [])) A_ext pipeLinks outlLinks noPureShr r_b).containsTopBorrowShrRes ℓ =
          Bool.true →
        ∃ w ∈ ([] : List Val) ++ (A_ext r_b).1, w.containsTopBorrowShrRes ℓ = Bool.true := by
      intro ℓ hℓ
      dsimp only [mainRegAbsDag, RegionAbs.containsTopBorrowShrRes, List.nil_append] at hℓ ⊢
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.mp hℓ
      rcases List.mem_append.mp hw with hw4 | hw5
      · rcases List.mem_append.mp hw4 with hw3 | hw4'
        · rcases List.mem_append.mp hw3 with hw12 | hw3'
          · exact ⟨w, hw12, hwt⟩
          · obtain ⟨l, _, hvl⟩ := List.mem_flatMap.mp hw3'
            cases l <;> simp [InternalLink.mainVals] at hvl; cases hvl; simp [Val.containsTopBorrowShrRes] at hwt
        · obtain ⟨rs, _, hw_rs⟩ := List.mem_flatMap.mp hw4'
          obtain ⟨l, _, hvl⟩ := List.mem_flatMap.mp hw_rs
          cases l <;> simp [InternalLink.mainVals] at hvl; cases hvl; simp [Val.containsTopBorrowShrRes] at hwt
      · obtain ⟨rl, _, hw_rl⟩ := List.mem_flatMap.mp hw5
        obtain ⟨l, _, hvl⟩ := List.mem_flatMap.mp hw_rl
        cases l <;> simp [InternalLink.pipeVals] at hvl; cases hvl; simp [Val.containsTopBorrowShrRes] at hwt
    by_cases hc : fd_sym.nestedInnerRegionsDag.contains r_b = Bool.true
    · simp only [hc, ↓reduceIte, List.mem_cons, List.not_mem_nil, _root_.or_false] at hBr
      rcases hBr with rfl | rfl
      · exact .inr hpipe_no_res
      · exact .inl ⟨absIds[k]'hk_a, r_b, hzk, by dsimp only [mainRegAbsDag]; rw [hl]; rfl, hmain_res⟩
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hBr
      subst hBr
      exact .inl ⟨absIds[k]'hk_a, r_b, hzk, by dsimp only [mainRegAbsDag]; rw [hl]; rfl, hmain_res⟩
  obtain ⟨_, _, hfa_in⟩ := finalSymDag_absFrac_values hb_emp hnd_ext hext_shr_mem
    hlen_abs hnd_abs hnodupReg hnoStaticReg (by nofun) habs_nd hfout_dom hB_shape
    (fun id_r r hz => let ⟨A, hA, hid, _⟩ := hA_main_mem id_r r hz; ⟨A, hA, hid⟩)
  have hws_outl_sub : ∀ r_long ∈ fd_sym.regions,
      ∀ rs ∈ outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag
        fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long, rs ∈ fd_sym.regions := fun _ _ rs hrs =>
    outlivesChildrenFor_mem_regions_p hrs
  have hnd_outl_in : ∀ r_long ∈ fd_sym.regions,
      (outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag
        fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long).Nodup := fun r_long _ =>
    outlivesChildrenFor_nodup _ _ _ _ r_long
  iintro ⟨Habs, Hpool⟩
  ihave Hpools := dag_shr_pool_split (fd_sym := { fd_sym with retTy := .unit }) (Ω₁_st := Ω₁_p)
    hls_pool_nd hls_pool_cov hb_emp hnd_ext hlen_abs hnd_abs hnodupReg hnoStaticReg habs_nd
    hA_main_mem (fun _ _ _ h => by cases h) hfout_dom hB_shape hext_shr_mem
    (fun ℓ A hA hc => by simpa [retShrFold, optQpAdd] using hreq ℓ A hA hc)
    (fun ℓ q hq => by simpa [retShrFold, optQpAdd] using hqt ℓ q hq) $$ Hpool
  have hmap_snd : (absIds.zip fd_sym.regions).map Prod.snd = fd_sym.regions :=
    List.map_snd_zip (Nat.le_of_eq hlen_abs.symm)
  have hmap_abs := BI.BigSepL.bigSepL_map (PROP := IProp GF) (l := absIds.zip fd_sym.regions) (f := Prod.snd)
    (Φ := fun _ r => [∗list] A ∈ (if fd_sym.nestedInnerRegionsDag.contains r then
        [pipeRegAbsDag fd_sym absIds pipeIds (fun _ => []) P_ext pipeLinks noPureShr r,
         mainRegAbsDag fd_sym absIds pipeIds (fun _ => ([], [])) A_ext pipeLinks outlLinks noPureShr r]
      else [mainRegAbsDag fd_sym absIds pipeIds (fun _ => ([], [])) A_ext pipeLinks outlLinks noPureShr r]),
      OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ (fracsAbsReq A.absId) (fracsAbsOut A.absId) A
        (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
        (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId))
  rw [hmap_snd] at hmap_abs
  ihave Habs' : [∗list] p ∈ absIds.zip fd_sym.regions,
      ([∗list] A ∈ (if fd_sym.nestedInnerRegionsDag.contains p.2 then
          [pipeRegAbsDag fd_sym absIds pipeIds (fun _ => []) P_ext pipeLinks noPureShr p.2,
           mainRegAbsDag fd_sym absIds pipeIds (fun _ => ([], [])) A_ext pipeLinks outlLinks noPureShr p.2]
        else [mainRegAbsDag fd_sym absIds pipeIds (fun _ => ([], [])) A_ext pipeLinks outlLinks noPureShr p.2]),
        OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ (fracsAbsReq A.absId) (fracsAbsOut A.absId) A
          (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
          (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId)) $$ [Habs]
  · irevert Habs; rw [hA_sig, hbuild_eq]
    unfold OwnAbsListNested
    rw [BI.BigSepL.bigSepL_flatMap, ← hmap_abs]
    iintro H; iexact H
  isplitl []
  · ipureintro; exact ⟨hfa_in, hws_outl_sub, hnd_outl_in⟩
  · iapply (bigSepL_sep_combine_dag_p _ _ (absIds.zip fd_sym.regions))
    isplitl [Habs']; · iexact Habs'
    · iexact Hpools

private noncomputable def panicResBorPullbackDag {GF : BundledGFunctors} (ctx₁ : NestedResCtx GF)
    (muts : List InitMutLeaf) (ℓ_pl : LLBC.Loan) (v : LLBC.Val) (shr : ShrList) : IProp GF :=
  match muts.find? (fun m => m.ℓ_pl == ℓ_pl) with
  | some m => ctx₁.resBor m.ℓ_ext v shr
  | none => iprop(False)

private theorem panicResBorPullbackDag_dup {GF : BundledGFunctors} {ctx₁ : NestedResCtx GF}
    (hctx : UniversalNestedCtxWF ctx₁)
    (muts : List InitMutLeaf) (ℓ_pl : LLBC.Loan) (v : LLBC.Val) (shr : ShrList) :
    panicResBorPullbackDag ctx₁ muts ℓ_pl v shr ⊢
      panicResBorPullbackDag ctx₁ muts ℓ_pl v shr ∗ panicResBorPullbackDag ctx₁ muts ℓ_pl v shr := by
  dsimp only [panicResBorPullbackDag]
  cases muts.find? (fun m => m.ℓ_pl == ℓ_pl) with
  | some m => exact hctx.hresBor_dup m.ℓ_ext v shr
  | none => iintro H; icases H with ⟨⟩

private theorem panicResBorPullbackDag_in {GF : BundledGFunctors} (ctx₁ : NestedResCtx GF)
    {muts : List InitMutLeaf} (hnd : (muts.map InitMutLeaf.ℓ_pl).Nodup)
    {m : InitMutLeaf} (hm : m ∈ muts) (v : LLBC.Val) (shr : ShrList) :
    panicResBorPullbackDag ctx₁ muts m.ℓ_pl v shr ⊢ ctx₁.resBor m.ℓ_ext v shr := by
  dsimp only [panicResBorPullbackDag]
  rw [list_find?_unique_key InitMutLeaf.ℓ_pl hnd hm]

private theorem panicResBorPullbackDag_out {GF : BundledGFunctors} (ctx₁ : NestedResCtx GF)
    {muts : List InitMutLeaf} (hnd : (muts.map InitMutLeaf.ℓ_pl).Nodup)
    {m : InitMutLeaf} (hm : m ∈ muts) (v : LLBC.Val) (shr : ShrList) :
    ctx₁.resBor m.ℓ_ext v shr ⊢ panicResBorPullbackDag ctx₁ muts m.ℓ_pl v shr := by
  dsimp only [panicResBorPullbackDag]
  rw [list_find?_unique_key InitMutLeaf.ℓ_pl hnd hm]

private theorem outlLink_length_eq_remEdgeSlotTysPanicFor {fd : FunDecl}
    {outlLinks : RegionVar × RegionVar → List InternalLink} {r_short r_long : RegionVar}
    (hvalid : ∀ l ∈ outlLinks (r_short, r_long), (InternalLink.dataTy r_short l).isSome = Bool.true)
    (htys : (outlLinks (r_short, r_long)).filterMap (InternalLink.dataTy r_short) =
      fd.remEdgeSlotTysPanicFor r_short r_long) :
    (outlLinks (r_short, r_long)).length = (fd.remEdgeSlotTysPanicFor r_short r_long).length := by
  rw [← htys]; clear htys
  have hlen : ∀ (ls : List InternalLink),
      (∀ l ∈ ls, (InternalLink.dataTy r_short l).isSome = Bool.true) →
      ls.length = (ls.filterMap (InternalLink.dataTy r_short)).length := by
    intro ls hval; induction ls with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨dt, hdt⟩ := Option.isSome_iff_exists.mp (hval l (.head _))
      simp [hdt, ih (fun x hx => hval x (.tail _ hx))]
  exact hlen _ hvalid

private theorem dag_pipe_panic_extract_one {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₁ : SemEnv Eff} {ctx₁ : NestedResCtx GF}
    {edges : List (HandoffEdge GF)} {fd_sym : FunDecl} {absIds pipeIds : List AbsId}
    {A_ext_pipe : RegionVar → List AbsProj}
    {pipeLinks : RegionVar → List InternalLink}
    {muts : List InitMutLeaf}
    {arg_llbcs : List LLBC.Val}
    {r : RegionVar} {id_p id_m : AbsId} {outerParents : List (RegionVar × Nat)}
    (hid_p : (lookupDagAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) r).getD 0 = id_p)
    (hid_m : (lookupDagAbsId? (absIds.zip fd_sym.regions) r).getD 0 = id_m)
    (hcons_p : ctx₁.consumers id_p = [id_m])
    (hnd_pl : (muts.map InitMutLeaf.ℓ_pl).Nodup)
    (hlinksOrder : InternalLink.mutBeforeSymProjDag (pipeLinks r) = Bool.true)
    (hpipe_ext : A_ext_pipe r =
      (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
        fun m => AbsProj.pendingProjLoans m.ℓ_ext m.τ [r])
    (hpending_eq : llbcDagPendingLoansListAt r fd_sym.params arg_llbcs =
      (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map fun m => (m.ℓ_pl, m.τ))
    (hpending_tys : (llbcDagPendingLoansListAt r fd_sym.params arg_llbcs).filterMap
      (fun p => giveBackDataTyDag? [r] p.2) = fd_sym.pipeInDataTysDagPanicAt r)
    (hnRem : (fd_sym.remSlotTysPanicFor r).length = ((pipeLinks r).filterMap (InternalLink.dataTy r)).length)
    (hnChild_zero : (outerParents.map Prod.snd).sum = 0)
    (hL_eq : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.ℓ_pl = L m.ℓ_ext)
    (hnd_op : (outerParents.map fun p => (lookupDagAbsId? (absIds.zip fd_sym.regions) p.1).getD 0).Nodup)
    (hwaits_perm : (outerParents.map fun p => (lookupDagAbsId? (absIds.zip fd_sym.regions) p.1).getD 0).Perm
      (((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).filterMap
        (lookupDagAbsId? (absIds.zip fd_sym.regions))))
    (hcov_in : ∀ e ∈ edges, e.consId = id_p →
      e.prodId ∈ outerParents.map fun p => (lookupDagAbsId? (absIds.zip fd_sym.regions) p.1).getD 0)
    (hchild_nil : ∀ cid ∈ (((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).filterMap
      (lookupDagAbsId? (absIds.zip fd_sym.regions))), ctx₁.edgeChildTys cid id_p = [])
    (hpipe_child_nil : ctx₁.childTys id_p = [])
    (hne_r : r ≠ staticRegion)
    {noPureShr : Bool} :
    let pipe_r := pipeRegAbsDag fd_sym absIds pipeIds (fun _ => []) A_ext_pipe pipeLinks noPureShr r
    OwnAbsEntryNested γt E L S S_sym ρ₁ ctx₁ FracMap.empty FracMap.empty pipe_r
        (edgesExtraOuts edges id_p) (edgesExtraIns edges id_p)
        (edgesExtraShrOuts edges id_p) (edgesExtraShrIns edges id_p) ⊢
      ∃ v_back, ⌜ρ₁.getBack id_p = some v_back⌝ ∗
        ConcreteAbsInterpDagPipeG γt E
          (panicResBorPullbackDag ctx₁ muts) (retResLoanPullback ctx₁ L [])
          (dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks)
          (retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
          (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
          (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
          r (llbcDagPendingLoansListAt r fd_sym.params arg_llbcs) outerParents
          [] (fd_sym.remSlotTysPanicFor r).length
          (normalizeBackIn (fd_sym.pipeInDataTysDagPanicAt r)
            (fun ins => v_back (ins.take (fd_sym.pipeInPendLenDagAt r))))
          (!noPureShr && LeanDev.ITree.Iris.pureShrM GF Eff) := by
  intro pipe_r
  obtain ⟨ls_mut, ls_sym, hlinks_eq, hmut_l, hsym_l⟩ := mutBeforeSymProjDag_split hlinksOrder
  have hresBor_eq : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion r = Bool.true →
      ∀ v shr, panicResBorPullbackDag ctx₁ muts m.ℓ_pl v shr ⊢ ctx₁.resBor m.ℓ_ext v shr :=
    fun _ hm _ _ v shr => panicResBorPullbackDag_in ctx₁ hnd_pl hm v shr
  let remAbsRaw : RegionVar → List DataVal → IProp GF := fun r' hvs =>
    iprop(remLinksResDag γt L S_sym r' (pipeLinks r') hvs ∗
      absChildOutOutputs ctx₁ id_p (ctx₁.consumers id_p) [] ∗
      extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) [])
  let remAbsShrRaw : RegionVar → IProp GF := fun _ =>
    iprop(absChildOutShrOutputs ctx₁ id_p (ctx₁.consumers id_p) ∗
      extraShrEval (edgesExtraShrOuts edges id_p))
  have hrem_eqv : ∀ hvs, remAbsRaw r hvs ⊣⊢
      dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks r hvs := by
    intro hvs
    have he_nil : ctx₁.edgeChildTys id_p id_m = [] := by
      have hc := hpipe_child_nil
      dsimp only [NestedResCtx.childTys] at hc
      rw [hcons_p] at hc
      simpa using hc
    dsimp only [remAbsRaw, dagRemAbs]
    rw [hid_p, hid_m, hcons_p]
    have ha : absChildOutOutputs (GF := GF) ctx₁ id_p [id_m] [] ⊣⊢ ctx₁.remAbs id_p id_m [] := by
      dsimp only [absChildOutOutputs]; rw [he_nil]; exact BI.sep_emp
    exact BI.sep_congr_right (BI.sep_congr_left ha)
  have hremShr_eqv : remAbsShrRaw r ⊣⊢
      dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds r := by
    dsimp only [remAbsShrRaw, dagRemAbsShr]
    rw [hid_p, hid_m, hcons_p]
    have ha : absChildOutShrOutputs (GF := GF) ctx₁ id_p [id_m] ⊣⊢ ctx₁.remAbsShr id_p id_m := by
      dsimp only [absChildOutShrOutputs]; exact BI.sep_emp
    exact BI.sep_congr_left ha
  have hpipe_thm := pipe_entry_to_ConcreteAbsInterpDagPipeG (GF := GF) (Eff := Eff) (γt := γt) (E := E)
    (L := L) (S := S) (S_sym := S_sym) (ρ₁ := ρ₁) (ctx₁ := ctx₁)
    (resBor := panicResBorPullbackDag ctx₁ muts) (resLoan := retResLoanPullback ctx₁ L [])
    (remAbs := remAbsRaw)
    (outerChildEdge := retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
    (remAbsShr := remAbsShrRaw)
    (outerChildEdgeShr := retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
    (r := r) (id_p := id_p) (links_r := pipeLinks r) (ls_mut := ls_mut) (ls_sym := ls_sym)
    (A_ret_pipe_r := []) (A_ext_pipe_r := A_ext_pipe r)
    (outerWaits := ((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).filterMap
      (lookupDagAbsId? (absIds.zip fd_sym.regions)))
    (pipeEdgeOutTys := [((lookupDagAbsId? (absIds.zip fd_sym.regions) r).getD 0, [])])
    (edges := edges) (muts_ret := []) (muts := muts)
    (pendingLoansIn := llbcDagPendingLoansListAt r fd_sym.params arg_llbcs)
    (pendingBorrowsOut := [])
    (outerParents := outerParents)
    (pipeInTys := fd_sym.pipeInDataTysDagPanicAt r)
    (remTysLen := (fd_sym.remSlotTysPanicFor r).length)
    (nPendIn := fd_sym.pipeInPendLenDagAt r) (nRem := (fd_sym.remSlotTysPanicFor r).length)
    hlinks_eq hmut_l hsym_l hnRem.symm rfl rfl hpipe_ext hpending_eq
    hpending_tys (congrArg List.length hpending_tys.symm) rfl hnChild_zero hL_eq hresBor_eq (by nofun)
    (fun _ => rfl) rfl hchild_nil hpipe_child_nil
    (fun cvs hcvs => retOuterChildEdge_extract hid_p hnd_op hwaits_perm hcov_in cvs hcvs)
    (retOuterChildEdgeShr_extract hid_p hnd_op hwaits_perm hcov_in) hne_r (noPureShr := noPureShr)
  dsimp only [pipe_r, pipeRegAbsDag]
  rw [hid_p]
  refine hpipe_thm.trans ?_
  iintro ⟨%v_back, %hv_back, Hpipe⟩
  iexists v_back
  isplitl []; · ipureintro; exact hv_back
  ihave Hpipe' := concreteAbsInterpDagPipeG_drop_nil_rot $$ Hpipe
  iapply (concreteAbsInterpDagPipeG_mono_remAbs hrem_eqv hremShr_eqv)
  iexact Hpipe'

private theorem lookupDagAbsId?_mem_zip_p {xs : List (AbsId × RegionVar)} {r : RegionVar} {id : AbsId}
    (h : lookupDagAbsId? xs r = some id) : (id, r) ∈ xs := by
  induction xs with
  | nil => simp [lookupDagAbsId?] at h
  | cons p ps ih =>
    rcases p with ⟨id', r'⟩
    dsimp only [lookupDagAbsId?, List.findSome?_cons] at h
    by_cases heq : r' == r
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      rw [beq_iff_eq.mp heq, h]; exact List.Mem.head ps
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem (id', r') (ih h)

private theorem pipeVals_borrowsMutData_len_dag_p :
    ∀ {ls_mut ls_sym : List InternalLink},
      (∀ l ∈ ls_mut, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
        (τ.hasBorrows = Bool.false ∨ τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)) →
      (∀ l ∈ ls_sym, ∃ σ τ, l = .symProj σ τ) →
      (((ls_mut ++ ls_sym).flatMap InternalLink.pipeVals).flatMap Val.activeBorrowsMutData).length = ls_mut.length := by
  intro ls_mut ls_sym hm hs
  have h1 : ((ls_mut.flatMap InternalLink.pipeVals).flatMap Val.activeBorrowsMutData).length = ls_mut.length := by
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hm l (.head _)
      simp [InternalLink.pipeVals, Val.activeBorrowsMutData, ih (fun x hx => hm x (.tail _ hx))]
  have h2 : ls_sym.flatMap InternalLink.pipeVals = [] :=
    List.flatMap_eq_nil_iff.mpr fun l hl => by obtain ⟨σ, τ, rfl⟩ := hs l hl; rfl
  simp [List.flatMap_append, h2, h1]

private theorem mainVals_no_loanShr_dag_p {ℓ : Loan} (ls : List InternalLink) :
    ∀ w ∈ ls.flatMap InternalLink.mainVals, w.containsLoanShr ℓ = Bool.false := fun w hw => by
  obtain ⟨l, _, hvl⟩ := List.mem_flatMap.mp hw
  cases l <;> simp [InternalLink.mainVals] at hvl; cases hvl; rfl

private theorem pipeVals_no_loanShr_dag_p {ℓ : Loan} (ls : List InternalLink) :
    ∀ w ∈ ls.flatMap InternalLink.pipeVals, w.containsLoanShr ℓ = Bool.false := fun w hw => by
  obtain ⟨l, _, hvl⟩ := List.mem_flatMap.mp hw
  cases l <;> simp [InternalLink.pipeVals] at hvl; cases hvl; rfl

private theorem params_directMut_len_dag_p (r : RegionVar) :
    ∀ {ps : List (Var × Ty)} {vs : List LLBC.Val} {hvs : List DataVal},
      ps.length = vs.length → hvs.length = ps.length →
      List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) ps (vs.zip hvs) →
      ((ps.zip vs).flatMap fun q => llbcLoansAt r q.1.2 q.2).length =
        ((ps.map Prod.snd).flatMap fun τ => τ.directMutDataTysAt r).length
  | [], [], [], _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, hl, hh, .cons htm₀ htm_tl => by
    simp only [List.zip_cons_cons, List.flatMap_cons, List.map_cons, List.length_append]
    have h0 := congrArg List.length (htm₀.llbcLoansAt_map_eraseTyData (r := r))
    simp only [List.length_map] at h0
    rw [h0, params_directMut_len_dag_p r (Nat.succ.inj hl) (Nat.succ.inj hh) htm_tl]
  | [], _ :: _, _, hl, _, _ | _ :: _, [], _, hl, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, hh, _ | [], [], _ :: _, _, hh, _ => by simp at hh

private theorem params_projMut_sum_len_dag_p (r : RegionVar) :
    ∀ {ps : List (Var × Ty)} {vs : List LLBC.Val} {hvs : List DataVal},
      ps.length = vs.length → hvs.length = ps.length →
      List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) ps (vs.zip hvs) →
      ((ps.map Prod.snd).flatMap fun τ => τ.projMutDataTysAt r).length +
        ((ps.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length =
        ((ps.zip vs).flatMap fun q =>
          llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2).length
  | [], [], [], _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, hl, hh, .cons htm₀ htm_tl => by
    have ih := params_projMut_sum_len_dag_p r (Nat.succ.inj hl) (Nat.succ.inj hh) htm_tl
    have h1 := congrArg List.length (llbcMutProjSlotsAt_map_giveBackDataTy_dag (r := r) htm₀)
    have h2 := congrArg List.length (TyMatchesLLBCDag.llbcDagParamMutSlotsAt_map_giveBackDataTy (r := r) htm₀)
    simp only [List.length_map] at h1 h2
    simp only [List.zip_cons_cons, List.flatMap_cons, List.map_cons, List.length_append]
    omega
  | [], _ :: _, _, hl, _, _ | _ :: _, [], _, hl, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, hh, _ | [], [], _ :: _, _, hh, _ => by simp at hh

private theorem dag_main_panic_extract_one {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₁ : SemEnv Eff} {ctx₁ : NestedResCtx GF}
    {edges : List (HandoffEdge GF)} {fd_sym : FunDecl} {absIds pipeIds : List AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
    {pipeLinks : RegionVar → List InternalLink}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {A_sig : List RegionAbs}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool : FracMap} {noPureShr : Bool}
    (hlen_abs : absIds.length = fd_sym.regions.length)
    (hlen_pipe : pipeIds.length = fd_sym.nestedInnerRegionsDag.length)
    (hnodupReg : fd_sym.regions.Nodup)
    (hnd_nest : fd_sym.nestedInnerRegionsDag.Nodup)
    (hnodupAll : (absIds ++ pipeIds).Nodup)
    (hnoStaticReg : fd_sym.regions.contains staticRegion = Bool.false)
    (hlen_arg : fd_sym.params.length = arg_llbcs.length)
    (hlen_hvs : arg_hvs.length = fd_sym.params.length)
    (htm_args : List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) fd_sym.params (arg_llbcs.zip arg_hvs))
    (hb_p : InitParamsBundleDag fd_sym.params A_ext P_ext paramVals A_out_params P_out_params
      arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    (hnd_pl : (muts.map InitMutLeaf.ℓ_pl).Nodup)
    (hL_ext : ∀ ℓ ℓ_pl, initLoanExt muts paramShrs.flatten ℓ = some ℓ_pl → L ℓ = ℓ_pl)
    (hS_ext : ∀ ℓ us, initShrExt paramShrs.flatten ℓ = some us → S ℓ = some us)
    (hmap_m_ext : ∀ m ∈ muts, m.ρ ≠ staticRegion → initLoanExt muts paramShrs.flatten m.ℓ_ext = some m.ℓ_pl)
    (hmap_s_ext : ∀ e ∈ paramShrs.flatten, e.ρ ≠ staticRegion →
      initLoanExt muts paramShrs.flatten e.ℓ_ext = some e.ℓ_pl ∧
      initShrExt paramShrs.flatten e.ℓ_ext = some (e.u_pl, e.hv))
    (hA_sig : A_sig =
      let outlChildren := outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag
        fd_sym.outerRegionsOfInnerDag fd_sym.outlives
      buildDagAbsList fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds
        fd_sym.outerRegionsOfInnerDag fd_sym.outlives
        (fun ρ => (pipeLinks ρ).flatMap InternalLink.pipeVals)
        (fun ρ => P_ext ρ ++ (pipeLinks ρ).flatMap (InternalLink.pipeProjs ρ))
        (fun ρ => (A_ext ρ).1 ++
          (pipeLinks ρ).flatMap InternalLink.mainVals ++
          (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap InternalLink.mainVals) ++
          (fd_sym.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun rl => (outlLinks (ρ, rl)).flatMap InternalLink.pipeVals))
        (fun ρ => (A_ext ρ).2 ++
          (pipeLinks ρ).flatMap (InternalLink.mainProjs ρ) ++
          (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap (InternalLink.mainProjs rs)) ++
          (fd_sym.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun rl => (outlLinks (ρ, rl)).flatMap (InternalLink.pipeProjs ρ)))
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) noPureShr)
    (habs_nd : (A_sig.map RegionAbs.absId).Nodup)
    (hlinksValid : ∀ ρ ∈ fd_sym.nestedInnerRegionsDag, ∀ l ∈ pipeLinks ρ,
      fd_sym.hasNonStaticMutSignature = Bool.true ∨ (InternalLink.dataTy ρ l).isSome = Bool.true)
    (hlinkTys : ∀ ρ ∈ fd_sym.nestedInnerRegionsDag,
      (pipeLinks ρ).filterMap (InternalLink.dataTy ρ) = fd_sym.remSlotTysPanicFor ρ)
    (houter_links : ∀ ρ, ρ ∉ fd_sym.nestedInnerRegionsDag → pipeLinks ρ = [])
    (hlinksOrder : ∀ ρ ∈ fd_sym.nestedInnerRegionsDag, InternalLink.mutBeforeSymProjDag (pipeLinks ρ) = Bool.true)
    (houtlLinksValid : ∀ r_long ∈ fd_sym.regions,
      ∀ r_short ∈ outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long,
        ∀ l ∈ outlLinks (r_short, r_long), (InternalLink.dataTy r_short l).isSome = Bool.true)
    (houtlLinkTys : ∀ r_long ∈ fd_sym.regions,
      ∀ r_short ∈ outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long,
        (outlLinks (r_short, r_long)).filterMap (InternalLink.dataTy r_short) = fd_sym.remEdgeSlotTysPanicFor r_short r_long)
    (houtlLinksOrder : ∀ r_long ∈ fd_sym.regions,
      ∀ r_short ∈ outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long,
        InternalLink.mutBeforeSymProjDag (outlLinks (r_short, r_long)) = Bool.true)
    (houtlOutLinksOrder : ∀ r_short ∈ fd_sym.regions,
      let outlChildren := outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag fd_sym.outerRegionsOfInnerDag fd_sym.outlives
      InternalLink.mutBeforeSymProjDag
        ((fd_sym.regions.filter (fun rl => (outlChildren rl).contains r_short)).flatMap
          fun rl => outlLinks (r_short, rl)) = Bool.true)
    (houtlInLinksOrder : ∀ r_long ∈ fd_sym.regions,
      let outlChildren := outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag fd_sym.outerRegionsOfInnerDag fd_sym.outlives
      InternalLink.mutBeforeSymProjDag
        ((outlChildren r_long).flatMap fun rs => outlLinks (rs, r_long)) = Bool.true)
    (hws_outl_sub : ∀ r_long ∈ fd_sym.regions,
      ∀ rs ∈ outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long,
        rs ∈ fd_sym.regions)
    (hnd_outl_in : ∀ r_long ∈ fd_sym.regions,
      (outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long).Nodup)
    (hedges : HandoffEdgesWF (fd_sym.finalSymState (.bot fd_sym.retTy) A_sig) edges)
    (hchildTys : ∀ P ∈ A_sig,
      (ctx₁.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx₁.consumers P.absId ↔ ∃ C ∈ A_sig, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx₁.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      ctx₁.consumers P.absId = P.consumers)
    (hS_sym_cov : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real)
    (hpmut_ext : ∀ r S_sym', (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      ∀ hvs, hvs.length =
        ((fd_sym.params.zip arg_llbcs).flatMap fun q =>
          llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2).length →
      absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
        concreteProjMut γt r
          ((fd_sym.params.zip arg_llbcs).flatMap fun q =>
            llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2) hvs)
    (hpshr_ext : ∀ r S_sym', (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeafDag.shrArgs)) ∗
          concreteProjShr γt r
            ((fd_sym.params.zip arg_llbcs).flatMap fun q =>
              adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2))
    (hqt : ∀ ℓ q, shrExtFullFold paramShrs.flatten ℓ = some q →
      optQpAdd (f_pool ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ) = some q)
    (hfa_in : ∀ id_r r, (id_r, r) ∈ absIds.zip fd_sym.regions → ∀ e ∈ paramShrs.flatten, e.ρ = r →
      foldAbsFrac A_sig fracsAbsOut e.ℓ_ext = fracsAbsOut id_r e.ℓ_ext)
    (hnps_def : noPureShr = (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee))
    (hnoPure : (!fd_sym.isPureShrCallee) = Bool.false)
    (hnoMutRemEmpty : fd_sym.hasNonStaticMutSignature = Bool.false →
      (∀ ρ ∈ fd_sym.nestedInnerRegionsDag, fd_sym.remSlotTysPanicFor ρ = []) ∧
      (∀ r_long ∈ fd_sym.regions,
        ∀ r_short ∈ outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag
          fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long,
          fd_sym.remEdgeSlotTysPanicFor r_short r_long = []))
    {r : RegionVar} (hr : r ∈ fd_sym.regions) :
    let Ω₁_p := fd_sym.finalSymState (.bot fd_sym.retTy) A_sig
    let outlChildren := outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag
      fd_sym.outerRegionsOfInnerDag fd_sym.outlives
    let id_p := (lookupDagAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) r).getD 0
    let id_m := (lookupDagAbsId? (absIds.zip fd_sym.regions) r).getD 0
    let isInner := fd_sym.nestedInnerRegionsDag.contains r
    let outlInRegs := outlChildren r
    let nestInners := fd_sym.nestedInnerRegionsDag.filter (fun ρ_in => (fd_sym.outerRegionsOfInnerDag ρ_in).contains r)
    let outlOutRegs := fd_sym.regions.filter (fun rl => (outlChildren rl).contains r)
    let main_r := mainRegAbsDag fd_sym absIds pipeIds (fun _ => ([], [])) A_ext pipeLinks outlLinks noPureShr r
    OwnAbsEntryNested γt E L S S_sym ρ₁ ctx₁ (fracsAbsReq id_m) (fracsAbsOut id_m) main_r
        (edgesExtraOuts edges id_m) (edgesExtraIns edges id_m)
        (edgesExtraShrOuts edges id_m) (edgesExtraShrIns edges id_m) ∗
      shrTokBag γt L S (regionPoolInFrac [] paramShrs.flatten fracsAbsReq f_pool r id_m)
        (regionPoolInLs [] paramShrs.flatten r) ⊢
      ∃ v_back, ⌜ρ₁.getBack id_m = some v_back⌝ ∗
        ConcreteAbsInterpDagMainG γt E
          (panicResBorPullbackDag ctx₁ muts) (retResLoanPullback ctx₁ L [])
          (dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks)
          (retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
          (dagOutlEdge γt L S_sym ctx₁ edges fd_sym.regions absIds outlLinks)
          (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
          (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
          (dagOutlEdgeShr ctx₁ edges fd_sym.regions absIds)
          r isInner [] [] []
          (if isInner then (fd_sym.remSlotTysPanicFor r).length else 0)
          (outlInRegs.map fun rs => (rs, (outlLinks (rs, r)).length))
          (llbcBorrowsOutListAtNested r fd_sym.params arg_llbcs)
          (if isInner then
            (fd_sym.params.zip arg_llbcs).flatMap (fun q =>
              llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2)
          else (fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
          (if isInner then
            (fd_sym.params.zip arg_llbcs).flatMap (fun q =>
              adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2)
          else (fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
          (nestInners.map fun ρ_in => (ρ_in, 0))
          (outlOutRegs.map fun rl => (rl, (fd_sym.remEdgeSlotTysPanicFor r rl).length))
          [] (shrTokAt r shrArgs)
          (normalizeBackIn (fd_sym.mainInDataTysDagPanicAt r) fun ins =>
            LeanDev.ITree.ITree.bind
              (v_back (permMainDagInPanic fd_sym Ω₁_p (if isInner = Bool.true then some id_p else none) id_m r ins))
              fun outs => .ret (permMainDagOutPanic fd_sym Ω₁_p id_m r outs))
          (!noPureShr && LeanDev.ITree.Iris.pureShrM GF Eff) := by
  intro Ω₁_p outlChildren id_p id_m isInner outlInRegs nestInners outlOutRegs main_r
  let fd_p := mkPanicFunDecl fd_sym
  have hbuild_eq := buildDagAbsList_eq_flatMap_dag fd_sym absIds pipeIds
    (fun _ => ([], [])) A_ext (fun _ => []) P_ext pipeLinks outlLinks noPureShr
  dsimp only [List.nil_append] at hbuild_eq
  have hsub_nest : ∀ ρ ∈ fd_sym.nestedInnerRegionsDag, ρ ∈ fd_sym.regions := fd_sym.nestedInnerRegionsDag_sub
  have hmain_of : ∀ ρ (hρ : ρ ∈ fd_sym.regions),
      mainRegAbsDag fd_sym absIds pipeIds (fun _ => ([], [])) A_ext pipeLinks outlLinks noPureShr ρ ∈ A_sig := by
    intro ρ hρ; rw [hA_sig, hbuild_eq]; refine List.mem_flatMap.mpr ⟨ρ, hρ, ?_⟩
    by_cases h : fd_sym.nestedInnerRegionsDag.contains ρ = Bool.true
    · simp only [h, ↓reduceIte]; exact .tail _ (.head _)
    · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]; exact .head _
  have hpipe_of : ∀ ρ (hρ : ρ ∈ fd_sym.nestedInnerRegionsDag),
      pipeRegAbsDag fd_sym absIds pipeIds (fun _ => []) P_ext pipeLinks noPureShr ρ ∈ A_sig := by
    intro ρ hρ; rw [hA_sig, hbuild_eq]; refine List.mem_flatMap.mpr ⟨ρ, hsub_nest ρ hρ, ?_⟩
    simp only [List.contains_iff_mem.mpr hρ, ↓reduceIte]; exact .head _
  have hmain_mem : main_r ∈ A_sig := hmain_of r hr
  have hfind_m : Ω₁_p.findAbs? id_m = some main_r := by
    dsimp only [Ω₁_p, FunDecl.finalSymState, State.findAbs?, State.pushAbsList, State.set, State.empty]
    rw [State.abs_bindBotVars, State.abs_bindBotVars]
    change List.find? (fun A => A.absId == main_r.absId) A_sig = some main_r
    exact list_find?_unique_key RegionAbs.absId habs_nd hmain_mem
  have ⟨ls_mut_p, ls_sym_p, hpipe_eq, hpipe_mut_l, hpipe_sym_l⟩ :
      ∃ ls_mut_p ls_sym_p, pipeLinks r = ls_mut_p ++ ls_sym_p ∧
        (∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
          (τ.hasBorrows = Bool.false ∨ τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)) ∧
        (∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ) := by
    by_cases h : fd_sym.nestedInnerRegionsDag.contains r = Bool.true
    · exact mutBeforeSymProjDag_split (hlinksOrder r (List.contains_iff_mem.mp h))
    · refine ⟨[], [], houter_links r (fun hm => h (List.contains_iff_mem.mpr hm)), by nofun, by nofun⟩
  have hwaits_eq_r : main_r.waitsOn = (if isInner = Bool.true then [id_p] else []) ++
      outlInRegs.map (fun rs => (lookupRegionAbsId? (absIds.zip fd_sym.regions) rs).getD 0) := by
    have hmap := filterMap_lookupDagAbsId?_eq_map hlen_abs hnodupReg (hws_outl_sub r hr)
    dsimp only [main_r, mainRegAbsDag]
    by_cases h : fd_sym.nestedInnerRegionsDag.contains r = Bool.true
    · simp only [isInner, h, ↓reduceIte, hmap]; rfl
    · simp only [isInner, Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte, hmap]; rfl
  have hcons_eq_r : main_r.consumers =
      nestInners.map (fun ρ_in => (lookupRegionAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) ρ_in).getD 0) ++
        outlOutRegs.map (fun rl => (lookupRegionAbsId? (absIds.zip fd_sym.regions) rl).getD 0) := by
    dsimp only [RegionAbs.consumers, main_r, mainRegAbsDag]; rw [List.map_append]
    have hgo : ∀ {ids regs : List _} (hl : ids.length = regs.length) (hnd : regs.Nodup)
        (xs : List RegionVar), (∀ x ∈ xs, x ∈ regs) →
        (xs.filterMap fun x => (lookupDagAbsId? (ids.zip regs) x).map fun id => (id, ([] : List DataTy))).map Prod.fst =
        xs.map (fun x => (lookupRegionAbsId? (ids.zip regs) x).getD 0) := by
      intro ids regs hl hnd xs hsub; induction xs with
      | nil => rfl
      | cons x rest ih =>
        obtain ⟨id', _, hlk⟩ := lookupDagAbsId?_mem hl hnd (hsub x (.head _))
        have h1 : lookupDagAbsId? (ids.zip regs) x = some id' := hlk
        have h2 : lookupRegionAbsId? (ids.zip regs) x = some id' := hlk
        simp [List.map_cons, h1, h2, ih (fun y hy => hsub y (.tail _ hy))]
    rw [hgo hlen_pipe hnd_nest nestInners (fun _ hm => (List.mem_filter.mp hm).1),
      hgo hlen_abs hnodupReg outlOutRegs (fun _ hm => (List.mem_filter.mp hm).1)]
  have hinj_gen : ∀ {ids : List AbsId} {regs : List RegionVar}
      (hl : ids.length = regs.length) (hnd_r : regs.Nodup) (hnd_i : ids.Nodup)
      {x y : RegionVar}, x ∈ regs → y ∈ regs →
      (lookupRegionAbsId? (ids.zip regs) x).getD 0 = (lookupRegionAbsId? (ids.zip regs) y).getD 0 → x = y := by
    intro ids regs hl hnd_r hnd_i x y hx hy heq
    have hnd_z : (ids.zip regs |>.map Prod.fst).Nodup := by rw [List.map_fst_zip (by omega)]; exact hnd_i
    obtain ⟨idx, _, hlx⟩ := lookupDagAbsId?_mem hl hnd_r hx
    obtain ⟨idy, _, hly⟩ := lookupDagAbsId?_mem hl hnd_r hy
    have heq' : idx = idy := by
      have h1 : lookupRegionAbsId? (ids.zip regs) x = some idx := hlx
      have h2 : lookupRegionAbsId? (ids.zip regs) y = some idy := hly
      rw [h1, h2] at heq; exact heq
    subst heq'
    have hf1 := list_find?_unique_key Prod.fst hnd_z (lookupDagAbsId?_mem_zip_p hlx)
    have hf2 := list_find?_unique_key Prod.fst hnd_z (lookupDagAbsId?_mem_zip_p hly)
    rw [hf1] at hf2; exact congrArg Prod.snd (Option.some.inj hf2)
  have hinj_abs := fun {x y} => hinj_gen hlen_abs hnodupReg (List.nodup_append.mp hnodupAll).1 (x := x) (y := y)
  have hinj_pipe := fun {x y} => hinj_gen hlen_pipe hnd_nest (List.nodup_append.mp hnodupAll).2.1 (x := x) (y := y)
  have hdisj_pipe_abs : ∀ {x y : RegionVar}, x ∈ fd_sym.nestedInnerRegionsDag → y ∈ fd_sym.regions →
      (lookupRegionAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) x).getD 0 ≠
        (lookupRegionAbsId? (absIds.zip fd_sym.regions) y).getD 0 := fun hx hy heq => by
    obtain ⟨idx, _, hlx⟩ := lookupDagAbsId?_mem hlen_pipe hnd_nest hx
    obtain ⟨idy, _, hly⟩ := lookupDagAbsId?_mem hlen_abs hnodupReg hy
    have heq' : idx = idy := by
      have h1 : lookupRegionAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) _ = some idx := hlx
      have h2 : lookupRegionAbsId? (absIds.zip fd_sym.regions) _ = some idy := hly
      rw [h1, h2] at heq; exact heq
    subst heq'
    exact (List.nodup_append.mp hnodupAll).2.2 idx (List.of_mem_zip (lookupDagAbsId?_mem_zip_p hly)).1
      idx (List.of_mem_zip (lookupDagAbsId?_mem_zip_p hlx)).1 rfl
  have hchild_m := hchildTys main_r hmain_mem
  have hne_r : r ≠ staticRegion := ne_staticRegion_of_mem_regions hnoStaticReg hr
  have hmain_no_loanShr : ∀ v ∈ main_r.vals, ∀ ℓ, v.containsLoanShr ℓ = Bool.false := fun v hv ℓ => by
    dsimp only [main_r, mainRegAbsDag, List.nil_append] at hv
    rcases List.mem_append.mp hv with hv1 | hv4
    · rcases List.mem_append.mp hv1 with hv2 | hv3
      · rcases List.mem_append.mp hv2 with hv_ext | hv_pipe
        · rcases (hb_p.ext_mem r v).mp hv_ext with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
        · exact mainVals_no_loanShr_dag_p (pipeLinks r) v hv_pipe
      · obtain ⟨rs, _, hv2⟩ := List.mem_flatMap.mp hv3; exact mainVals_no_loanShr_dag_p (outlLinks (rs, r)) v hv2
    · obtain ⟨rl, _, hv2⟩ := List.mem_flatMap.mp hv4; exact pipeVals_no_loanShr_dag_p (outlLinks (r, rl)) v hv2
  have hmain_edge_empty : ∀ ρ cid,
      (mainRegAbsDag fd_sym absIds pipeIds (fun _ => ([], [])) A_ext pipeLinks outlLinks noPureShr ρ).edgeOutTysFor cid = [] :=
    fun ρ cid => edgeOutTysFor_eq_nil_of_all_empty_p (fun p hp => by
      dsimp only [mainRegAbsDag] at hp
      rcases List.mem_append.mp hp with hp1 | hp2 <;>
        (obtain ⟨_, _, hm⟩ := List.mem_filterMap.mp ‹_›; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm; rfl)) cid
  have hedges_cons_mem : ∀ {e : HandoffEdge GF},
      e ∈ edges.filter (fun e => e.prodId == id_m) →
      e.consId ∈ nestInners.map (fun ρ_in => (lookupRegionAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) ρ_in).getD 0) ∨
        e.consId ∈ outlOutRegs.map (fun rl => (lookupRegionAbsId? (absIds.zip fd_sym.regions) rl).getD 0) := fun he => by
    obtain ⟨he_m, he_p⟩ := List.mem_filter.mp he
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hedges _ he_m
    rw [fd_sym.finalSymState_abs] at hP hC
    have hf1 := list_find?_unique_key RegionAbs.absId habs_nd hmain_mem
    have hf2 := list_find?_unique_key RegionAbs.absId habs_nd hP
    rw [show main_r.absId = id_m from rfl] at hf1; rw [hPid, beq_iff_eq.mp he_p, hf1] at hf2
    obtain rfl : P = main_r := Option.some.inj hf2.symm
    rw [← hPid] at hCw
    have hmem_c := (hchildTys main_r hmain_mem).2.1 _ |>.mpr ⟨C, hC, hCid, hCw⟩
    rw [show main_r.absId = id_m from rfl] at hchild_m hmem_c
    rw [hchild_m.2.2.2, hcons_eq_r] at hmem_c; exact List.mem_append.mp hmem_c
  iintro ⟨Habs, Hpool⟩
  icases ownAbsEntryNested_extract_qreq_dom_static $$ Habs with ⟨Habs, %hqreq_dom⟩
  have hmain_thm := main_entry_to_ConcreteAbsInterpDagMainG (GF := GF) (Eff := Eff) (γt := γt) (E := E)
    (L := L) (S := S) (S_sym := S_sym) (ρ₁ := ρ₁) (ctx₁ := ctx₁) (Ω₁ := Ω₁_p)
    (resBor := panicResBorPullbackDag ctx₁ muts) (resLoan := retResLoanPullback ctx₁ L [])
    (remAbs := dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks)
    (remAbsShr := dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
    (edges := edges) (regions := fd_sym.regions) (nestedInner := fd_sym.nestedInnerRegionsDag)
    (absIds := absIds) (pipeIds := pipeIds) (outlLinks := outlLinks)
    (r := r) (isInner := isInner) (fd := fd_p) (id_p := id_p) (id_m := id_m)
    (pipeLinks_r := pipeLinks r) (ls_mut_p := ls_mut_p) (ls_sym_p := ls_sym_p)
    (outlInRegs := outlInRegs) (outlOutRegs := outlOutRegs)
    (A_out_ret_vals := []) (A_out_ret_projs := []) (A_ext_vals := (A_ext r).1) (A_ext_projs := (A_ext r).2)
    (waits := main_r.waitsOn) (mainEdgeOutTys := main_r.edgeOutTys) (main_r := main_r)
    (muts_ret := []) (muts := muts) (shrs_ret := []) (paramShrs_flat := paramShrs.flatten)
    (fracsAbsReq := fracsAbsReq) (f_pool := f_pool) (q_req := fracsAbsReq id_m) (f_out := fracsAbsOut id_m)
    (loansIn := []) (projMutIn := []) (projShrIn := [])
    (borrowsOut := llbcBorrowsOutListAtNested r fd_sym.params arg_llbcs)
    (projMutOut := if isInner then (fd_sym.params.zip arg_llbcs).flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2)
      else (fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
    (projShrOut := if isInner then (fd_sym.params.zip arg_llbcs).flatMap (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2)
      else (fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
    (remPipeLen := if isInner then (fd_sym.remSlotTysPanicFor r).length else 0)
    (outlInEdges := outlInRegs.map fun rs => (rs, (outlLinks (rs, r)).length))
    (nestOutTargets := nestInners.map fun ρ_in => (ρ_in, 0))
    (outlOutTargets := outlOutRegs.map fun rl => (rl, (fd_sym.remEdgeSlotTysPanicFor r rl).length))
    (nestInners := nestInners) (shrIn := []) (shrSymIn := []) (shrOut := shrTokAt r shrArgs)
    (shrSymOut := shrTokAt r (symBs.flatMap InitSymBLeafDag.shrArgs)) (noPureShr := noPureShr)
    (hmain_r := rfl) (hne_r := hne_r)
    (hpipe := ⟨hpipe_eq, hpipe_mut_l, hpipe_sym_l,
      (by
        rw [mkPanicFunDecl_remSlotTysFor fd_sym hr]
        by_cases h : isInner = Bool.true
        · simp only [h, ↓reduceIte]; exact hlinkTys r (List.contains_iff_mem.mp h)
        · simp [Bool.eq_false_iff.mpr h, houter_links r (fun hm => h (List.contains_iff_mem.mpr hm))]),
      by rw [mkPanicFunDecl_remSlotTysFor fd_sym hr],
      fun h => houter_links r fun hm => by dsimp only [isInner] at h; rw [List.contains_iff_mem.mpr hm] at h; cases h⟩)
    (houtl := ⟨rfl, houtlInLinksOrder r hr, houtlLinksOrder r hr, houtlLinksValid r hr,
      by rw [mkPanicFunDecl_outlInDataTysAt fd_sym hr]; exact flatMap_congr_left_dag_p (houtlLinkTys r hr),
      List.map_congr_left (fun rl hrl => congrArg (rl, ·) (outlLink_length_eq_remEdgeSlotTysPanicFor
        (houtlLinksValid rl (List.mem_filter.mp hrl).1 r (List.contains_iff_mem.mp (List.mem_filter.mp hrl).2))
        (houtlLinkTys rl (List.mem_filter.mp hrl).1 r (List.contains_iff_mem.mp (List.mem_filter.mp hrl).2))).symm),
      houtlOutLinksOrder r hr,
      fun rl hrl => houtlLinksOrder rl (List.mem_filter.mp hrl).1 r (List.contains_iff_mem.mp (List.mem_filter.mp hrl).2),
      fun rl hrl => houtlLinksValid rl (List.mem_filter.mp hrl).1 r (List.contains_iff_mem.mp (List.mem_filter.mp hrl).2),
      rfl, rfl, rfl⟩)
    (hmut_slots := ⟨(fun w hw => by
        rw [hwaits_eq_r] at hw; rcases List.mem_append.mp hw with h1 | h2
        · by_cases hi : isInner = Bool.true
          · simp only [hi, ↓reduceIte, List.mem_singleton] at h1; subst h1
            have hce := (hchildTys _ (hpipe_of r (List.contains_iff_mem.mp hi))).2.2.1 id_m
            dsimp only [pipeRegAbsDag] at hce; rw [hce]
            exact edgeOutTysFor_eq_nil_of_all_empty_p (fun p hp => by simp at hp; exact congrArg Prod.snd hp) id_m
          · simp [hi] at h1
        · obtain ⟨rs, hrs, rfl⟩ := List.mem_map.mp h2
          have hce := (hchildTys _ (hmain_of rs (hws_outl_sub r hr rs hrs))).2.2.1 id_m
          dsimp only [mainRegAbsDag] at hce
          change ctx₁.edgeChildTys ((lookupDagAbsId? (absIds.zip fd_sym.regions) rs).getD 0) id_m = []
          rw [hce]; exact hmain_edge_empty rs id_m),
      (by
        dsimp only [NestedResCtx.childTys]; rw [List.flatMap_eq_nil_iff]; intro cid _
        rw [show main_r.absId = id_m from rfl] at hchild_m; rw [hchild_m.2.2.1 cid]; exact hmain_edge_empty r cid),
      by nofun,
      fun w hw => by rcases (hb_p.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [activeLoanMutTys],
      rfl, rfl, (llbcBorrowsOutListAtNested_eq_flatMap_dag r hlen_arg).trans (hb_p.mut_llbc r), hb_p.mut_ext r,
      fun m hm hne_m => (hL_ext m.ℓ_ext m.ℓ_pl (hmap_m_ext m hm hne_m)).symm, by nofun,
      fun p hp => by rw [hb_p.ext_projs_eq] at hp; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp; exact ⟨b.σ_ext, b.τ, rfl⟩,
      rfl,
      (by
        have h1 := hb_p.projBorrows_len r
        by_cases h : isInner = Bool.true
        · simp only [h, ↓reduceIte]; exact h1
        · have hnil := llbcDagParamMutSlotsAt_eq_nil_of_not_inner hr (fun hm => h (List.contains_iff_mem.mpr hm))
          simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]; rw [h1]; congr 1
          exact flatMap_congr_left_dag_p fun q hq => by
            rw [hnil.1 q.1.2 (List.mem_map_of_mem (f := Prod.snd) (List.of_mem_zip hq).1), List.append_nil]),
      rfl, by change ([] : List DataTy) = ([] : List DataTy) ++ (if isInner = Bool.true then [] else []); cases isInner <;> rfl,
      by rw [llbcBorrowsOutListAtNested_eq_flatMap_dag r hlen_arg]; exact params_directMut_len_dag_p r hlen_arg hlen_hvs htm_args,
      (by
        by_cases h : isInner = Bool.true
        · simp only [h, ↓reduceIte]; exact params_projMut_sum_len_dag_p r hlen_arg hlen_hvs htm_args
        · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact (params_projMut_len_dag r hlen_arg hlen_hvs htm_args).1)⟩)
    (hrem_dag := ⟨(fun _ _ => rfl), (fun _ => rfl), hfind_m,
      (fun hi => by
        have hp_m := hpipe_of r (List.contains_iff_mem.mp hi)
        dsimp only [Ω₁_p, FunDecl.finalSymState, State.findAbs?, State.pushAbsList, State.set, State.empty]
        rw [State.abs_bindBotVars, State.abs_bindBotVars]
        change ((List.find? (fun A => A.absId ==
          (pipeRegAbsDag fd_sym absIds pipeIds (fun _ => []) P_ext pipeLinks noPureShr r).absId) A_sig).map
            (fun A => A.borrowsMutData.length)).getD 0 = ls_mut_p.length
        rw [list_find?_unique_key RegionAbs.absId habs_nd hp_m]
        dsimp only [Option.map, Option.getD, RegionAbs.borrowsMutData, pipeRegAbsDag]
        rw [hpipe_eq]; exact pipeVals_borrowsMutData_len_dag_p hpipe_mut_l hpipe_sym_l),
      rfl, hwaits_eq_r,
      (by
        rw [hwaits_eq_r]; by_cases hi : isInner = Bool.true
        · simp only [hi, ↓reduceIte, List.cons_append, List.nil_append]
          refine List.nodup_cons.mpr ⟨fun hm => ?_,
            map_inj_on_dag_p (hnd_outl_in r hr) fun x hx y hy => hinj_abs (hws_outl_sub r hr x hx) (hws_outl_sub r hr y hy)⟩
          obtain ⟨rs, hrs, heq⟩ := List.mem_map.mp hm
          exact hdisj_pipe_abs (List.contains_iff_mem.mp hi) (hws_outl_sub r hr rs hrs) heq.symm
        · simp only [hi, Bool.false_eq_true, ↓reduceIte, List.nil_append]
          exact map_inj_on_dag_p (hnd_outl_in r hr) fun x hx y hy => hinj_abs (hws_outl_sub r hr x hx) (hws_outl_sub r hr y hy)),
      (fun e he hcons => by
        obtain ⟨_, ⟨C, hC, hCid, hCw⟩⟩ := hedges e he
        rw [fd_sym.finalSymState_abs] at hC
        have hf1 := list_find?_unique_key RegionAbs.absId habs_nd hmain_mem
        have hf2 := list_find?_unique_key RegionAbs.absId habs_nd hC
        rw [show main_r.absId = id_m from rfl] at hf1; rw [hCid, hcons, hf1] at hf2
        obtain rfl : C = main_r := Option.some.inj hf2.symm; exact hCw),
      (fun hi e he hprod => by
        have hp_m := hpipe_of r (List.contains_iff_mem.mp hi)
        obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hedges e he
        rw [fd_sym.finalSymState_abs] at hP hC
        have hf1 := list_find?_unique_key RegionAbs.absId habs_nd hp_m
        have hf2 := list_find?_unique_key RegionAbs.absId habs_nd hP
        rw [hPid, hprod] at hf2; dsimp only [pipeRegAbsDag] at hf1
        rw [show (lookupDagAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) r).getD 0 = id_p from rfl] at hf1
        rw [hf1] at hf2; obtain rfl : P = _ := Option.some.inj hf2.symm
        rw [← hPid] at hCw
        have hmem_c : C.absId ∈ (pipeRegAbsDag fd_sym absIds pipeIds (fun _ => []) P_ext pipeLinks noPureShr r).consumers := by
          rw [← (hchildTys _ hp_m).2.2.2]; exact (hchildTys _ hp_m).2.1 C.absId |>.mpr ⟨C, hC, rfl, hCw⟩
        simp only [RegionAbs.consumers, pipeRegAbsDag, List.map_singleton, List.mem_singleton] at hmem_c
        exact hCid.symm.trans hmem_c),
      by rw [show main_r.absId = id_m from rfl] at hchild_m; rw [hchild_m.2.2.2, hcons_eq_r],
      fun cid _ => by rw [show main_r.absId = id_m from rfl] at hchild_m; rw [hchild_m.2.2.1 cid]; exact hmain_edge_empty r cid,
      (by
        rw [List.nodup_append]
        refine ⟨map_inj_on_dag_p ((List.filter_sublist).nodup hnd_nest) (fun x hx y hy =>
            hinj_pipe (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1),
          map_inj_on_dag_p ((List.filter_sublist).nodup hnodupReg) (fun x hx y hy =>
            hinj_abs (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1),
          fun x hx y hy heq => ?_⟩
        subst heq; obtain ⟨ρ_in, hρ_in, heq1⟩ := List.mem_map.mp hx; obtain ⟨rl, hrl, heq2⟩ := List.mem_map.mp hy
        exact hdisj_pipe_abs (List.mem_filter.mp hρ_in).1 (List.mem_filter.mp hrl).1 (heq1.trans heq2.symm)),
      (fun _ hp => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp; exact hedges_cons_mem he),
      (fun _ hp => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp; exact hedges_cons_mem he)⟩)
    (hshr_pure := ⟨(fun w hw ℓ hcls => by rw [hmain_no_loanShr w hw ℓ] at hcls; cases hcls),
      (fun w hw e _ _ => hmain_no_loanShr w hw e.ℓ_ext), by nofun,
      (fun e hei hne_e => ⟨hL_ext e.ℓ_ext e.ℓ_pl (hmap_s_ext e hei hne_e).1,
        hS_ext e.ℓ_ext (e.u_pl, e.hv) (hmap_s_ext e hei hne_e).2⟩),
      .nil, hb_p.shrs_ext_nodup, by nofun,
      (fun ℓ => by
        cases hq : fracsAbsReq id_m ℓ with
        | none => exact optQpLe_none _
        | some _ =>
          obtain ⟨w, hw_mem, hw_cls⟩ := List.any_eq_true.mp (hqreq_dom ℓ (by rw [hq]; rfl))
          rw [hmain_no_loanShr w hw_mem ℓ] at hw_cls; cases hw_cls),
      (fun e hei hre => by
        dsimp only [regionPoolInFrac]
        have hnot_ret : e.ℓ_ext ∉ ((([] : List RetShrLeaf).filter fun x => x.ρ == r).map RetShrLeaf.ℓ_ret) := by nofun
        have hmem_ext : e.ℓ_ext ∈ ((paramShrs.flatten.filter fun x => x.ρ == r).map InitShrLeaf.ℓ_ext) :=
          List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨hei, beq_iff_eq.mpr hre⟩, rfl⟩
        simp only [hnot_ret, ↓reduceIte, hmem_ext]
        have hft := hqt e.ℓ_ext e.q.toShrFrac (shrExtFullFold_apply_uniq_ns hb_p.shrs_ext_nodup e hei (hre ▸ hne_r))
        have hz_r : (id_m, r) ∈ absIds.zip fd_sym.regions := by
          obtain ⟨id', _, hl⟩ := lookupDagAbsId?_mem hlen_abs hnodupReg hr
          have hid : id_m = id' := by simp [id_m, hl]
          rw [hid]; exact lookupDagAbsId?_mem_zip_p hl
        rw [hfa_in id_m r hz_r e hei hre] at hft; simpa [optQpAdd] using hft),
      .nil,
      (by have h1 := shrTokAt_perm r hb_p.shrArgs_perm; rw [shrTokAt_append_ns] at h1
          simpa [shrTokAt, List.filter_map, List.map_map, Function.comp_def] using h1)⟩)
    (hresBor_out := fun _ hm v shr => panicResBorPullbackDag_out ctx₁ hnd_pl hm v shr)
    (hresLoan_out := by nofun)
    (hpmut_in := fun pmut hlen => by
        obtain rfl : pmut = [] := List.eq_nil_of_length_eq_zero hlen
        dsimp only [concreteProjMut, absProjMutInputs]; iintro _; ipureintro; trivial)
    (hpmut_out := fun pout hlen => by
        by_cases h : isInner = Bool.true
        · simp only [h, ↓reduceIte] at hlen ⊢; exact hpmut_ext r S_sym hS_sym_cov pout hlen
        · have hnil := (llbcDagParamMutSlotsAt_eq_nil_of_not_inner hr (fun hm => h (List.contains_iff_mem.mpr hm))).1
          have heq_l : (fd_sym.params.zip arg_llbcs).flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2) =
              (fd_sym.params.zip arg_llbcs).flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2) :=
            flatMap_congr_left_dag_p fun q hq => by
              rw [hnil q.1.2 (List.mem_map_of_mem (f := Prod.snd) (List.of_mem_zip hq).1), List.append_nil]
          simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
          rw [heq_l] at hlen ⊢; exact hpmut_ext r S_sym hS_sym_cov pout hlen)
    (hpshr_in := by dsimp only [rawShrTokBag, concreteProjShr, absProjShrInputs]; iintro _; ipureintro; trivial)
    (hpshr_out := by
        by_cases h : isInner = Bool.true
        · simp only [h, ↓reduceIte]; exact hpshr_ext r S_sym hS_sym_cov
        · have hnil := (llbcDagAdtShrSlotsAt_eq_nil_of_not_inner hr (fun hm => h (List.contains_iff_mem.mpr hm))).1
          have heq_l : (fd_sym.params.zip arg_llbcs).flatMap (fun q => adtShrSlotsAt r q.1.2 q.2) =
              (fd_sym.params.zip arg_llbcs).flatMap (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2) :=
            flatMap_congr_left_dag_p fun q hq => by
              rw [hnil q.1.2 (List.mem_map_of_mem (f := Prod.snd) (List.of_mem_zip hq).1), List.append_nil]
          simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
          rw [heq_l]; exact hpshr_ext r S_sym hS_sym_cov)
    (hlinks_shr_in := fun hnp_f _ => by
        have hmf : fd_sym.hasNonStaticMutSignature = Bool.false := by
          rw [hnps_def, hnoPure] at hnp_f; cases hm : fd_sym.hasNonStaticMutSignature; · rfl
          · rw [hm] at hnp_f; simp at hnp_f
        obtain ⟨hrem_nil, hremEdge_nil⟩ := hnoMutRemEmpty hmf
        have hls_sym_nil : ls_sym_p = [] := by
          cases hls : ls_sym_p with
          | nil => rfl
          | cons l _ =>
            exfalso; by_cases h : fd_sym.nestedInnerRegionsDag.contains r = Bool.true
            · have hr_in := List.contains_iff_mem.mp h
              have hmem : l ∈ pipeLinks r := by rw [hpipe_eq, hls]; exact List.mem_append_right _ (.head _)
              obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp ((hlinksValid r hr_in l hmem).resolve_left (by simp [hmf]))
              have hfm : d ∈ (pipeLinks r).filterMap (InternalLink.dataTy r) := List.mem_filterMap.mpr ⟨l, hmem, hd⟩
              rw [hlinkTys r hr_in, hrem_nil r hr_in] at hfm; cases hfm
            · rw [houter_links r (fun hm => h (List.contains_iff_mem.mpr hm)), hls] at hpipe_eq
              cases ls_mut_p <;> cases hpipe_eq
        have houtl_nil : (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)) = [] := by
          rw [List.flatMap_eq_nil_iff]; intro rs hrs; rw [List.flatMap_eq_nil_iff]; intro l hl; exfalso
          obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (houtlLinksValid r hr rs hrs l hl)
          have hfm : d ∈ (outlLinks (rs, r)).filterMap (InternalLink.dataTy rs) := List.mem_filterMap.mpr ⟨l, hl, hd⟩
          rw [houtlLinkTys r hr rs hrs, hremEdge_nil r hr rs hrs] at hfm; cases hfm
        isplitl []; · rw [hls_sym_nil, List.flatMap_nil]; dsimp only [absProjShrInputs]; ipureintro; trivial
        · rw [houtl_nil]; dsimp only [absProjShrInputs]; ipureintro; trivial)
  icases hmain_thm $$ [Habs Hpool] with ⟨%v_back, %hv_back, Hmain⟩
  · iframe Habs Hpool
  iexists v_back; isplitl []; · ipureintro; exact hv_back
  have hback_eq :
      normalizeBackIn (fd_p.mainInDataTysDagAt r) (fun ins =>
        LeanDev.ITree.ITree.bind (v_back (permMainDagIn fd_p Ω₁_p (if isInner then some id_p else none) id_m r ins))
          fun outs => .ret (permMainDagOut fd_p Ω₁_p id_m r ins outs)) =
      normalizeBackIn (fd_sym.mainInDataTysDagPanicAt r) (fun ins =>
        LeanDev.ITree.ITree.bind (v_back (permMainDagInPanic fd_sym Ω₁_p (if isInner = Bool.true then some id_p else none) id_m r ins))
          fun outs => .ret (permMainDagOutPanic fd_sym Ω₁_p id_m r outs)) := by
    dsimp only [fd_p]; rw [mkPanicFunDecl_mainInDataTysDagAt fd_sym hr]; congr 1; funext ins
    rw [mkPanicFunDecl_permMainDagIn fd_sym Ω₁_p _ id_m hr ins]
    rw [show (if isInner then some id_p else none) = (if isInner = Bool.true then some id_p else none) by cases isInner <;> rfl]
    congr 1; funext outs; rw [mkPanicFunDecl_permMainDagOut fd_sym Ω₁_p id_m r ins outs]
  rw [← hback_eq]; iexact Hmain

end DagPanicEnvAndRegionExtract

/-! ## Section 3: Top-Level Stage 2b Panic-Exit Extraction (`finalSymDagPanic_exit_to_funSpecPostNested`) -/

section DagPanicFinalExtract

private theorem llbcLoansAt_static_hasBorrows_false_p :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.staticShapeOk = Bool.true →
      ∀ p ∈ llbcLoansAt staticRegion τ v, p.2.hasBorrows = Bool.false := by
  intro τ; induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v hs p hp; simp only [Ty.staticShapeOk, Bool.and_eq_true] at hs
    cases v with
    | pair v₀ v₁ => exact (List.mem_append.mp hp).elim (ih₀ hs.1 p) (ih₁ hs.2 p)
    | _ => cases hp
  | refMut ρ τ_in _ =>
    intro v hs p hp; dsimp only [Ty.staticShapeOk] at hs
    cases v with
    | borrowMut ℓ _ =>
      dsimp only [llbcLoansAt] at hp
      by_cases hr : (ρ == staticRegion) = Bool.true
      · rw [hr] at hs hp
        simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hs
        simp only [↓reduceIte, List.mem_singleton] at hp; subst hp; exact hs.1
      · rw [Bool.eq_false_iff.mpr hr] at hp; cases hp
    | _ => cases hp
  | _ => intro v _ _ hp; cases v <;> cases hp

private def dagPanicEntryGoal {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset) (fd_sym : FunDecl)
    (arg_llbcs : List LLBC.Val) (shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (remAbs : RegionVar → List DataVal → IProp GF)
    (outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (remAbsShr : RegionVar → IProp GF)
    (outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF)
    (entry : RegionVar × Bool × List (BackClosure Eff)) : IProp GF :=
  let nestedInnerDag := fd_sym.nestedInnerRegionsDag
  let outerOfDag := fd_sym.outerRegionsOfInnerDag
  let outlChildren := outlivesChildrenFor fd_sym.regions nestedInnerDag outerOfDag fd_sym.outlives
  let r := entry.1
  let outlInEdges := (outlChildren r).map (fun rs => (rs, (fd_sym.remEdgeSlotTysPanicFor rs r).length))
  let nestOutTargets := (nestedInnerDag.filter (fun ρ_in => (outerOfDag ρ_in).contains r)).map (fun ρ_in => (ρ_in, 0))
  let outlOutTargets := (fd_sym.regions.filter (fun rl => (outlChildren rl).contains r)).map
    (fun rl => (rl, (fd_sym.remEdgeSlotTysPanicFor r rl).length))
  if entry.2.1 then
    match entry.2.2 with
    | [b_pipe, b_main] =>
        let outerParents := ((outerOfDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).map (fun ρ' => (ρ', 0))
        iprop(ConcreteAbsInterpDagPipeG γt E resBor resLoan remAbs outerChildEdge
          remAbsShr outerChildEdgeShr r (llbcDagPendingLoansListAt r fd_sym.params arg_llbcs)
          outerParents [] (fd_sym.remSlotTysPanicFor r).length b_pipe (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature) ∗
        ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs outerChildEdge outlEdge
          remAbsShr outerChildEdgeShr outlEdgeShr r Bool.true [] [] []
          (fd_sym.remSlotTysPanicFor r).length outlInEdges
          (llbcBorrowsOutListAtNested r fd_sym.params arg_llbcs)
          (((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
            ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2))
          ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2)
          nestOutTargets outlOutTargets [] (shrTokAt r shrArgs) b_main (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature))
    | _ => iprop(False)
  else
    match entry.2.2 with
    | [b_main] =>
        ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs outerChildEdge outlEdge
          remAbsShr outerChildEdgeShr outlEdgeShr r Bool.false [] [] [] 0 outlInEdges
          (llbcBorrowsOutListAtNested r fd_sym.params arg_llbcs)
          ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
          ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
          nestOutTargets outlOutTargets [] (shrTokAt r shrArgs) b_main (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature)
    | _ => iprop(False)

theorem finalSymDagPanic_exit_to_funSpecPostNested {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {CtxWF : NestedResCtx GF → Prop}
    (hstateRel : StateRelNestedSoundProp GF Eff CtxWF)
    (hctx_univ : ∀ ctx, CtxWF ctx → UniversalNestedCtxWF ctx)
    {prog : Prog} {fd : SafeFunDecl}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = fd.toSymbolicFunDecl)
    (hnot1b : fd.toSymbolicFunDecl.isStage1bNested2Sig = Bool.false)
    (hlen_llbcs : fd.toSymbolicFunDecl.params.length = i.arg_llbcs.length)
    (hlen_hvs : i.arg_hvs.length = fd.toSymbolicFunDecl.params.length)
    (htm_args : List.Forall₂ (fun p v_hv => TyMatchesLLBCDag p.2 v_hv.1 v_hv.2)
      fd.toSymbolicFunDecl.params (i.arg_llbcs.zip i.arg_hvs))
    (hnodupVars : (fd.toSymbolicFunDecl.retVar ::
      (fd.toSymbolicFunDecl.params.map Prod.fst ++ fd.toSymbolicFunDecl.locals.map Prod.fst)).Nodup)
    (hnodupReg : fd.toSymbolicFunDecl.regions.Nodup)
    (hwf_reg : fd.toSymbolicFunDecl.regionsStaticWF = Bool.true)
    (hwsDag : wellShapedDagSig fd.toSymbolicFunDecl.regions (fd.toSymbolicFunDecl.params.map Prod.snd)
      fd.toSymbolicFunDecl.retTy fd.toSymbolicFunDecl.outlives = Bool.true)
    {absIds pipeIds_i : List AbsId} {staticId_i : AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {A_in : List RegionAbs} {Ω₀ Ω' Ω₁_p : State}
    (hdag : ¬ (fd.toSymbolicFunDecl.nestedInnerRegionsDag = [] ∧ fd.toSymbolicFunDecl.outlives = []))
    (hlenAbs : absIds.length = fd.toSymbolicFunDecl.regions.length)
    (hlenPipe_i : pipeIds_i.length = fd.toSymbolicFunDecl.nestedInnerRegionsDag.length)
    (hext : InitExternDagList State.empty (fd.toSymbolicFunDecl.params.map Prod.snd) A_ext P_ext)
    (hA_in : A_in = buildDagAbsList fd.toSymbolicFunDecl.regions
      fd.toSymbolicFunDecl.nestedInnerRegionsDag absIds pipeIds_i
      fd.toSymbolicFunDecl.outerRegionsOfInnerDag fd.toSymbolicFunDecl.outlives
      (fun _ => []) (fun ρ => P_ext ρ ++ P_out_params ρ)
      (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
      (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (fun _ => []) (fun _ _ => []) (fun _ _ => [])
        (fd.toSymbolicFunDecl.hasNonStaticMutSignature || !fd.toSymbolicFunDecl.isPureShrCallee) ++
      mkStaticOutAbs staticId_i (A_out_params staticRegion).1)
    (hΩ₀ : Ω₀ = fd.toSymbolicFunDecl.initSymState paramVals A_in)
    (hfinal_p : FinalSymDagPanic fd.toSymbolicFunDecl absIds A_ext Ω₀ Ω' Ω₁_p)
    {k_p : ContITree Eff (FnOutcome Eff)}
    (hsrel : StateRelITree Ω' Ω₁_p
      (finalContDagPanicITree fd.toSymbolicFunDecl ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁_p) k_p)
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
    (hb : InitParamsBundleDag fd.toSymbolicFunDecl.params A_ext P_ext paramVals
      A_out_params P_out_params i.arg_llbcs i.arg_hvs i.shrArgs muts paramShrs syms symBs)
    (hmut_pl_nodup : (muts.map InitMutLeaf.ℓ_pl).Nodup)
    (hpmut_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      ∀ hvs, hvs.length = ((fd.toSymbolicFunDecl.params.zip i.arg_llbcs).flatMap
          fun q => llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2).length →
        absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
          concreteProjMut γt r ((fd.toSymbolicFunDecl.params.zip i.arg_llbcs).flatMap
            fun q => llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2) hvs)
    (hpshr_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeafDag.shrArgs)) ∗
          concreteProjShr γt r ((fd.toSymbolicFunDecl.params.zip i.arg_llbcs).flatMap
            fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2))
    {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    {ctx : NestedResCtx GF} {ρ' : SemEnv Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    (hrwf : NestedReorgBaseWF Ω' ρ') (hctx : CtxWF ctx)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true) :
    ⊢@{IProp GF}
      OwnStateNestedBaseFrameAt γt E (entryBMap fd.toSymbolicFunDecl paramBlocks localBlocks' retBlock)
        (shrExtFullFold paramShrs.flatten) (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten)
        ctx Ω' ρ' (initExtSymCtxDag symBs) -∗
      LeanDev.ITree.Iris.wpMWithFail E i.Φ_fail (k_p ρ') i.Ψ_itree -∗
      LLBC.Iris.LWP γt
        (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.decl.retTy.sizeof
          (PL.Iris.Expr.val (PL.Iris.RtVal.eff PL.Iris.Effect.panic)))
        st E (funSpecPostNested γt E i) := by
  let fd_sym := fd.toSymbolicFunDecl
  have hnoPure : (!fd_sym.isPureShrCallee) = Bool.false := rfl
  have hnoStaticReg : fd_sym.regions.contains staticRegion = Bool.false :=
    fd_sym.regionsStaticWF_not_contains_static hwf_reg
  have hparamShape : (fd_sym.params.map Prod.snd).all Ty.staticShapeOk = Bool.true :=
    regionsStaticWF_params_staticShapeOk_all hwf_reg
  have hnd_nest : fd_sym.nestedInnerRegionsDag.Nodup := hnodupReg.sublist List.filter_sublist
  have hA_spec := hfinal_p.abs_spec hlenAbs hnodupReg hwsDag
  cases hfinal_p with
  | @mk pipeIds A_ext_pipe pipeLinks outlLinks A_sig
      _ _ hlenPipe hnodupAll hpipe₀
      hlinksValid hlinkTys houter_links hlinksOrder
      houtlLinksValid houtlLinkTys _ houtlLinksOrder houtlOutLinksOrder houtlInLinksOrder
      hnoMutRemEmpty hA_sig_eq _ hretShape =>
    rw [FunDecl.finalSymState_abs] at hA_spec
    obtain ⟨hA_len, habs_nd, _, _, _, _, hA_match⟩ := hA_spec
    have hpipe_eq_res := pipeIds_eq_of_hpipe0_dag hlenAbs hlenPipe_i hlenPipe hnodupReg hnd_nest
      hnodupAll hnoStaticReg hA_in hΩ₀ hpipe₀
    have hpipeIds_eq : pipeIds = pipeIds_i := hpipe_eq_res.1
    have hA_ext_pipe_eq : ∀ r ∈ fd_sym.nestedInnerRegionsDag, A_ext_pipe r = P_ext r := fun r hr => by
      rw [hpipe_eq_res.2 r hr, pipe_ext_filter_isPendingProjLoans_p hb r]
    let nps := fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee
    have hA_sig : A_sig =
        let outlChildren := outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag
          fd_sym.outerRegionsOfInnerDag fd_sym.outlives
        buildDagAbsList fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds
          fd_sym.outerRegionsOfInnerDag fd_sym.outlives
          (fun ρ => (pipeLinks ρ).flatMap InternalLink.pipeVals)
          (fun ρ => P_ext ρ ++ (pipeLinks ρ).flatMap (InternalLink.pipeProjs ρ))
          (fun ρ => (A_ext ρ).1 ++
            (pipeLinks ρ).flatMap InternalLink.mainVals ++
            (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap InternalLink.mainVals) ++
            (fd_sym.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
              (fun rl => (outlLinks (ρ, rl)).flatMap InternalLink.pipeVals))
          (fun ρ => (A_ext ρ).2 ++
            (pipeLinks ρ).flatMap (InternalLink.mainProjs ρ) ++
            (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap (InternalLink.mainProjs rs)) ++
            (fd_sym.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
              (fun rl => (outlLinks (ρ, rl)).flatMap (InternalLink.pipeProjs ρ)))
          (fun _ => []) (fun _ _ => []) (fun _ _ => []) nps :=
      hA_sig_eq.trans (buildDagAbsList_congr_pipeProjs_dag_p fd_sym absIds pipeIds A_ext P_ext
        A_ext_pipe pipeLinks outlLinks hA_ext_pipe_eq nps)
    have hbuild_eq := buildDagAbsList_eq_flatMap_dag fd_sym absIds pipeIds
      (fun _ => ([], [])) A_ext (fun _ => []) P_ext pipeLinks outlLinks nps
    dsimp only [List.nil_append] at hbuild_eq
    have hmap_ids_eq : ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) = A_sig.map RegionAbs.absId := by
      rw [hΩ₀, FunDecl.initSymState_abs, hA_in,
        filter_not_isStatic_append_mkStaticOutAbs _ _ (filter_not_isStatic_buildDagAbsList hnoStaticReg),
        ← hpipeIds_eq, hA_sig]
      exact buildDagAbsList_map_absId_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hdisjExt_m : ∀ m ∈ muts, m.ρ ≠ staticRegion → initLoanExt muts paramShrs.flatten m.ℓ_ext = some m.ℓ_pl := by
      intro m hm hne_m; dsimp only [initLoanExt]
      simp only [list_find?_filter_key_unique (fun x : InitMutLeaf => x.ρ != staticRegion) InitMutLeaf.ℓ_ext
        hb.muts_ext_nodup hm, bne_iff_ne.mpr hne_m, ↓reduceIte]
    have hdisjExt_s : ∀ e ∈ paramShrs.flatten, e.ρ ≠ staticRegion →
        initLoanExt muts paramShrs.flatten e.ℓ_ext = some e.ℓ_pl ∧
        initShrExt paramShrs.flatten e.ℓ_ext = some (e.u_pl, e.hv) := by
      intro e he hne_e
      have hm_none : muts.find? (fun m => m.ρ != staticRegion && m.ℓ_ext == e.ℓ_ext) = none :=
        list_find?_filter_eq_none_of_find?_none _ _
          (List.find?_eq_none.mpr fun m hm hbeq => hb.ext_mut_shr_disj m hm e he (beq_iff_eq.mp hbeq))
      refine ⟨by dsimp only [initLoanExt]; rw [hm_none]; simp only [list_find?_filter_key_unique
          (fun x : InitShrLeaf => x.ρ != staticRegion) InitShrLeaf.ℓ_ext hb.shrs_ext_nodup he, bne_iff_ne.mpr hne_e, ↓reduceIte]; rfl,
        by dsimp only [initShrExt]; simp only [list_find?_filter_key_unique
          (fun x : InitShrLeaf => x.ρ != staticRegion) InitShrLeaf.ℓ_ext hb.shrs_ext_nodup he, bne_iff_ne.mpr hne_e, ↓reduceIte]; rfl⟩
    have hflat_f : fd.toSymbolicFunDecl.isStage1aFlatSig = Bool.false := by
      dsimp only [FunDecl.isStage1aFlatSig]; rw [Bool.and_eq_false_iff]
      cases h1 : (nestedInnerRegionsDagOf fd.toSymbolicFunDecl.regions
          (fd.toSymbolicFunDecl.params.map Prod.snd) fd.toSymbolicFunDecl.retTy) with
      | nil => right; cases h2 : fd.toSymbolicFunDecl.outlives with
        | nil => exact absurd ⟨h1, h2⟩ hdag
        | cons _ _ => rfl
      | cons _ _ => left; rfl
    have hmap_snd : (absIds.zip fd_sym.regions).map Prod.snd = fd_sym.regions :=
      List.map_snd_zip (Nat.le_of_eq hlenAbs.symm)
    obtain ⟨hnd_abs, _, _⟩ := List.nodup_append.mp hnodupAll
    let outlChildren := outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag
      fd_sym.outerRegionsOfInnerDag fd_sym.outlives
    let Ω₁_st := fd_sym.finalSymState (.bot fd_sym.retTy) A_sig
    iintro Hframe Hwp_p
    iapply LLBC.Iris.LUpd_lwp
    imod (hstateRel hsub hsrel hrwf hctx) $$ Hframe Hwp_p with
      ⟨%ρ₁, %ctx₁, %⟨hrwf₁, hctx₁⟩, Hframe₁, Hwp₁⟩
    have hctx₁_wf := hctx_univ ctx₁ hctx₁
    icases (finalSymDagPanic_env_extract hnodupVars hb.symBs_ext_nodup hrwf₁) $$ Hframe₁ with
      ⟨%L, %S, %S_sym, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, %edges,
        %⟨hS_sym_cov, hls_pool_nd, hls_pool_cov, hreq, hqt, hL_ext, hS_ext, hedges, hfout_dom, hchildTys, _⟩,
        Hpool, Habs⟩
    icases dag_panic_regions_split_bundle hlenAbs hnodupReg hnodupAll hnoStaticReg hb hA_sig habs_nd
      hqt hls_pool_nd hls_pool_cov hb.shrs_ext_nodup hfout_dom hreq $$ [Habs Hpool] with
      ⟨%⟨hfa_in, hws_outl_sub, hnd_outl_in⟩, Hcomb⟩
    · iframe Habs Hpool
    iapply LLBC.Iris.LUpd_intro
    iapply LLBC.Iris.lwp_callWrap_panic
    iintro !>
    unfold funSpecPostNested; dsimp only []; rw [hi_fd, hflat_f, hnot1b]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hmain_fn : ∀ {r : RegionVar} (_hr : r ∈ fd_sym.regions),
        let id_p := (lookupDagAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) r).getD 0
        let id_m := (lookupDagAbsId? (absIds.zip fd_sym.regions) r).getD 0
        let isInner := fd_sym.nestedInnerRegionsDag.contains r
        let outlInRegs := outlChildren r
        let nestInners := fd_sym.nestedInnerRegionsDag.filter (fun ρ_in => (fd_sym.outerRegionsOfInnerDag ρ_in).contains r)
        let outlOutRegs := fd_sym.regions.filter (fun rl => (outlChildren rl).contains r)
        OwnAbsEntryNested γt E L S S_sym ρ₁ ctx₁ (fracsAbsReq id_m) (fracsAbsOut id_m)
            (mainRegAbsDag fd_sym absIds pipeIds (fun _ => ([], [])) A_ext pipeLinks outlLinks nps r)
            (edgesExtraOuts edges id_m) (edgesExtraIns edges id_m)
            (edgesExtraShrOuts edges id_m) (edgesExtraShrIns edges id_m) ∗
          shrTokBag γt L S (regionPoolInFrac [] paramShrs.flatten fracsAbsReq f_pool r id_m)
            (regionPoolInLs [] paramShrs.flatten r) ⊢
          ∃ v_back, ⌜ρ₁.getBack id_m = some v_back⌝ ∗
            ConcreteAbsInterpDagMainG γt E
              (panicResBorPullbackDag ctx₁ muts) (retResLoanPullback ctx₁ L [])
              (dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks)
              (retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
              (dagOutlEdge γt L S_sym ctx₁ edges fd_sym.regions absIds outlLinks)
              (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
              (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
              (dagOutlEdgeShr ctx₁ edges fd_sym.regions absIds)
              r isInner [] [] [] (if isInner then (fd_sym.remSlotTysPanicFor r).length else 0)
              (outlInRegs.map fun rs => (rs, (outlLinks (rs, r)).length))
              (llbcBorrowsOutListAtNested r fd_sym.params i.arg_llbcs)
              (if isInner then
                (fd_sym.params.zip i.arg_llbcs).flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2)
              else (fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
              (if isInner then
                (fd_sym.params.zip i.arg_llbcs).flatMap (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2)
              else (fd_sym.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
              (nestInners.map fun ρ_in => (ρ_in, 0))
              (outlOutRegs.map fun rl => (rl, (fd_sym.remEdgeSlotTysPanicFor r rl).length))
              [] (shrTokAt r i.shrArgs)
              (normalizeBackIn (fd_sym.mainInDataTysDagPanicAt r) fun ins =>
                LeanDev.ITree.ITree.bind
                  (v_back (permMainDagInPanic fd_sym Ω₁_st (if isInner = Bool.true then some id_p else none) id_m r ins))
                  fun outs => .ret (permMainDagOutPanic fd_sym Ω₁_st id_m r outs))
              (!nps && LeanDev.ITree.Iris.pureShrM GF Eff) :=
      fun hr => dag_main_panic_extract_one hlenAbs hlenPipe hnodupReg hnd_nest hnodupAll hnoStaticReg
        hlen_llbcs hlen_hvs htm_args hb hmut_pl_nodup hL_ext hS_ext hdisjExt_m hdisjExt_s hA_sig habs_nd
        hlinksValid hlinkTys houter_links hlinksOrder houtlLinksValid houtlLinkTys houtlLinksOrder
        houtlOutLinksOrder houtlInLinksOrder hws_outl_sub hnd_outl_in hedges hchildTys hS_sym_cov
        hpmut_ext hpshr_ext (fun ℓ q hq => (hqt ℓ q hq).2.2) hfa_in rfl hnoPure hnoMutRemEmpty hr
    have hpipe_fn : ∀ {r : RegionVar} (_hr : r ∈ fd_sym.regions)
        (_hni : fd_sym.nestedInnerRegionsDag.contains r = Bool.true),
        let id_p := (lookupDagAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) r).getD 0
        let outerParents := ((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).map (fun ρ' => (ρ', 0))
        OwnAbsEntryNested γt E L S S_sym ρ₁ ctx₁ FracMap.empty FracMap.empty
            (pipeRegAbsDag fd_sym absIds pipeIds (fun _ => []) P_ext pipeLinks nps r)
            (edgesExtraOuts edges id_p) (edgesExtraIns edges id_p)
            (edgesExtraShrOuts edges id_p) (edgesExtraShrIns edges id_p) ⊢
          ∃ v_back, ⌜ρ₁.getBack id_p = some v_back⌝ ∗
            ConcreteAbsInterpDagPipeG γt E
              (panicResBorPullbackDag ctx₁ muts) (retResLoanPullback ctx₁ L [])
              (dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks)
              (retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
              (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
              (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
              r (llbcDagPendingLoansListAt r fd_sym.params i.arg_llbcs) outerParents
              [] (fd_sym.remSlotTysPanicFor r).length
              (normalizeBackIn (fd_sym.pipeInDataTysDagPanicAt r) (fun ins => v_back (ins.take (fd_sym.pipeInPendLenDagAt r))))
              (!nps && LeanDev.ITree.Iris.pureShrM GF Eff) := by
      intro r hr hni
      have hr_ni : r ∈ fd_sym.nestedInnerRegionsDag := List.contains_iff_mem.mp hni
      let id_p := (lookupDagAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) r).getD 0
      let outerParents := ((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).map (fun ρ' => (ρ', 0))
      let pipe_r := pipeRegAbsDag fd_sym absIds pipeIds (fun _ => []) P_ext pipeLinks nps r
      have hpipe_mem : pipe_r ∈ A_sig := by
        rw [hA_sig, hbuild_eq]; refine List.mem_flatMap.mpr ⟨r, hr, ?_⟩
        simp only [hni, ↓reduceIte]; exact .head _
      have hL_eq : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.ℓ_pl = L m.ℓ_ext := fun m hm hnest_m => by
        have hne_m : m.ρ ≠ staticRegion := fun hst => by
          have hm_in : (m.ℓ_pl, m.τ) ∈ (fd_sym.params.zip i.arg_llbcs).flatMap (fun q => llbcLoansAt staticRegion q.1.2 q.2) := by
            rw [hb.mut_llbc staticRegion]; exact List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, beq_iff_eq.mpr hst⟩, rfl⟩
          obtain ⟨q, hq_z, hq_ll⟩ := List.mem_flatMap.mp hm_in
          have hnb := llbcLoansAt_static_hasBorrows_false_p
            (List.all_eq_true.mp hparamShape q.1.2 (List.mem_map_of_mem (List.of_mem_zip hq_z).1)) (m.ℓ_pl, m.τ) hq_ll
          rw [((Bool.and_eq_true _ _).mp hnest_m).1] at hnb; cases hnb
        exact (hL_ext m.ℓ_ext m.ℓ_pl (hdisjExt_m m hm hne_m)).symm
      have hfm_eq := filterMap_lookupDagAbsId?_eq_map hlenAbs hnodupReg
        (rs := (fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ'))
        (fun _ hx => List.contains_iff_mem.mp (List.mem_filter.mp hx).2)
      have hwaits_perm : (outerParents.map fun p => (lookupDagAbsId? (absIds.zip fd_sym.regions) p.1).getD 0).Perm
          (((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).filterMap
            (lookupDagAbsId? (absIds.zip fd_sym.regions))) := by
        dsimp only [outerParents]; rw [List.map_map, Function.comp_def]; erw [hfm_eq]; rfl
      have hnd_op : (outerParents.map fun p => (lookupDagAbsId? (absIds.zip fd_sym.regions) p.1).getD 0).Nodup := by
        dsimp only [outerParents]; rw [List.map_map, Function.comp_def]
        have hfm_eq' : ((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).filterMap
            (lookupDagAbsId? (absIds.zip fd_sym.regions)) =
            ((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).map
              (fun x => (lookupDagAbsId? (absIds.zip fd_sym.regions) x).getD 0) := hfm_eq
        rw [← hfm_eq']
        have hnd_o : (fd_sym.outerRegionsOfInnerDag r).Nodup := by
          rw [fd_outerRegionsOfInnerDag_eq_p]; exact outerRegionsOfInnerDag_nodup _ _ r
        have hnd_flt : ((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).Nodup :=
          hnd_o.sublist List.filter_sublist
        have hnd_fm : ∀ (l : List RegionVar), l.Nodup →
            (∀ a b y, a ∈ l → b ∈ l → lookupDagAbsId? (absIds.zip fd_sym.regions) a = some y →
              lookupDagAbsId? (absIds.zip fd_sym.regions) b = some y → a = b) →
            (l.filterMap (lookupDagAbsId? (absIds.zip fd_sym.regions))).Nodup := by
          intro l hnd hinj; induction l with
          | nil => exact .nil
          | cons a l ih =>
            cases hfa : lookupDagAbsId? (absIds.zip fd_sym.regions) a with
            | none => simp [hfa, ih (List.nodup_cons.mp hnd).2 fun x y z hx hy => hinj x y z (.tail _ hx) (.tail _ hy)]
            | some y =>
              simp only [List.filterMap_cons, hfa, List.nodup_cons]
              refine ⟨fun hy => ?_, ih (List.nodup_cons.mp hnd).2 fun x y z hx hy => hinj x y z (.tail _ hx) (.tail _ hy)⟩
              obtain ⟨b, hb', hfb⟩ := List.mem_filterMap.mp hy
              exact (List.nodup_cons.mp hnd).1 (hinj a b y (.head _) (.tail _ hb') hfa hfb ▸ hb')
        refine hnd_fm _ hnd_flt fun a b id_y ha hb' hfa hfb => ?_
        obtain ⟨ka, hka, hka_eq⟩ := List.getElem_of_mem (List.contains_iff_mem.mp (List.mem_filter.mp ha).2)
        obtain ⟨kb, hkb, hkb_eq⟩ := List.getElem_of_mem (List.contains_iff_mem.mp (List.mem_filter.mp hb').2)
        have hga := lookupDagAbsId?_getElem hlenAbs hnodupReg hka; rw [hka_eq] at hga
        have hgb := lookupDagAbsId?_getElem hlenAbs hnodupReg hkb; rw [hkb_eq] at hgb
        rw [hga] at hfa; rw [hgb] at hfb
        have hk_eq : ka = kb := (hnd_abs.getElem_inj).mp (Option.some.inj (hfa.trans hfb.symm))
        subst hk_eq; exact hka_eq.symm.trans hkb_eq
      have hcov_in : ∀ e ∈ edges, e.consId = id_p →
          e.prodId ∈ outerParents.map fun p => (lookupDagAbsId? (absIds.zip fd_sym.regions) p.1).getD 0 := by
        intro e he hce
        obtain ⟨C, hC_m, hC_id, hC_w⟩ := (hedges e he).2
        rw [fd_sym.finalSymState_abs] at hC_m
        have h1 := list_find?_unique_key RegionAbs.absId habs_nd hC_m
        have h2 := list_find?_unique_key RegionAbs.absId habs_nd hpipe_mem
        rw [show pipe_r.absId = id_p from rfl, ← hce, ← hC_id] at h2
        obtain rfl : C = pipe_r := Option.some.inj (h1.symm.trans h2)
        exact hwaits_perm.symm.subset hC_w
      have hchild_nil : ∀ cid ∈ (((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).filterMap
          (lookupDagAbsId? (absIds.zip fd_sym.regions))), ctx₁.edgeChildTys cid id_p = [] := by
        intro cid hcid
        obtain ⟨P, hP_m, hP_id, _⟩ := hA_match pipe_r hpipe_mem cid hcid
        rw [← hP_id, (hchildTys P hP_m).2.2.1 id_p]
        refine edgeOutTysFor_eq_nil_of_all_empty_p (fun p hp => ?_) id_p
        rw [hA_sig, hbuild_eq] at hP_m
        obtain ⟨r', _, hPr⟩ := List.mem_flatMap.mp hP_m
        by_cases hc' : fd_sym.nestedInnerRegionsDag.contains r' = Bool.true
        · simp only [hc', ↓reduceIte, List.mem_cons, List.not_mem_nil, _root_.or_false] at hPr
          rcases hPr with rfl | rfl
          · exact (Prod.mk.inj (List.mem_singleton.mp hp)).2
          · rcases List.mem_append.mp hp with h1 | h2 <;>
              (obtain ⟨_, _, hm⟩ := List.mem_filterMap.mp ‹_›; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm; rfl)
        · simp only [Bool.eq_false_iff.mpr hc', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hPr
          subst hPr
          rcases List.mem_append.mp hp with h1 | h2 <;>
            (obtain ⟨_, _, hm⟩ := List.mem_filterMap.mp ‹_›; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm; rfl)
      have hpipe_child_nil : ctx₁.childTys id_p = [] := by
        dsimp only [NestedResCtx.childTys]; rw [List.flatMap_eq_nil_iff]; intro cid _
        have hce := (hchildTys pipe_r hpipe_mem).2.2.1 cid
        dsimp only [pipe_r, pipeRegAbsDag] at hce; rw [hce]
        exact edgeOutTysFor_eq_nil_of_all_empty_p (fun p hp => (Prod.mk.inj (List.mem_singleton.mp hp)).2) cid
      have hsum0 : (outerParents.map Prod.snd).sum = 0 := by
        dsimp only [outerParents]
        induction ((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')) with
        | nil => rfl
        | cons _ rest ih => simp only [List.map_cons, List.sum_cons, ih]
      exact dag_pipe_panic_extract_one rfl rfl (hchildTys pipe_r hpipe_mem).2.2.2 hmut_pl_nodup
        (hlinksOrder r hr_ni) (hb.pipe_ext_eq r)
        (llbcDagPendingLoansListAt_eq_of_initParamsBundleDag hext hlen_llbcs.symm htm_args hb r)
        (llbcDagPendingLoansListAt_filterMap_giveBackDataTyDag_p hlen_llbcs hlen_hvs htm_args)
        (by rw [hlinkTys r hr_ni]) hsum0 hL_eq hnd_op hwaits_perm hcov_in hchild_nil hpipe_child_nil
        (ne_staticRegion_of_mem_regions hnoStaticReg hr) (noPureShr := nps)
    have hz_lookup : ∀ {id_m r}, (id_m, r) ∈ absIds.zip fd_sym.regions →
        r ∈ fd_sym.regions ∧ (lookupDagAbsId? (absIds.zip fd_sym.regions) r).getD 0 = id_m ∧
        (outlChildren r).map (fun rs => (rs, (outlLinks (rs, r)).length)) =
          (outlChildren r).map (fun rs => (rs, (fd_sym.remEdgeSlotTysPanicFor rs r).length)) := fun {id_m r} hz_mem => by
      have hr : r ∈ fd_sym.regions := (List.of_mem_zip hz_mem).2
      refine ⟨hr, ?_, List.map_congr_left fun rs hrs => congrArg (rs, ·)
        (outlLink_length_eq_remEdgeSlotTysPanicFor (houtlLinksValid r hr rs hrs) (houtlLinkTys r hr rs hrs))⟩
      obtain ⟨k, hk, hzk⟩ := List.getElem_of_mem hz_mem
      have hk_r : k < fd_sym.regions.length := by simp [List.length_zip] at hk; omega
      rw [List.getElem_zip] at hzk; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzk
      rw [lookupDagAbsId?_getElem hlenAbs hnodupReg hk_r]; rfl
    by_cases hm : fd_sym.hasNonStaticMutSignature = Bool.true
    · have hpass1 : ∀ (ps : List (AbsId × RegionVar)), (∀ p ∈ ps, p ∈ absIds.zip fd_sym.regions) →
          ([∗list] p ∈ ps,
            ([∗list] A ∈ (if fd_sym.nestedInnerRegionsDag.contains p.2 then
                [pipeRegAbsDag fd_sym absIds pipeIds (fun _ => []) P_ext pipeLinks nps p.2,
                 mainRegAbsDag fd_sym absIds pipeIds (fun _ => ([], [])) A_ext pipeLinks outlLinks nps p.2]
              else [mainRegAbsDag fd_sym absIds pipeIds (fun _ => ([], [])) A_ext pipeLinks outlLinks nps p.2]),
              OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ (fracsAbsReq A.absId) (fracsAbsOut A.absId) A
                (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
                (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId)) ∗
            shrTokBag γt L S (regionPoolInFrac [] paramShrs.flatten fracsAbsReq f_pool p.2 p.1)
              (regionPoolInLs [] paramShrs.flatten p.2)) ⊢
          ∃ (bs : List (BackClosure Eff)),
            ⌜bs.length = (ps.flatMap fun p => if fd_sym.nestedInnerRegionsDag.contains p.2 then [0, 1] else [0]).length ∧
              lookupBacksITree ρ₁ (ps.flatMap fun p => if fd_sym.nestedInnerRegionsDag.contains p.2 then
                [(lookupDagAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) p.2).getD 0, p.1] else [p.1]) = some bs⌝ ∗
            ([∗list] entry ∈ pairRegionsWithDagBacks (ps.map Prod.snd) fd_sym.nestedInnerRegionsDag
                (((ps.flatMap fun p => if fd_sym.nestedInnerRegionsDag.contains p.2 then
                    [fd_sym.pipeInDataTysDagPanicAt p.2, fd_sym.mainInDataTysDagPanicAt p.2]
                  else [fd_sym.mainInDataTysDagPanicAt p.2]).zip
                  (adaptWrapDagPanic fd_sym Ω₁_st pipeIds fd_sym.nestedInnerRegionsDag ps bs)).map
                  fun (inTys, b) => normalizeBackIn inTys b),
              dagPanicEntryGoal γt E fd_sym i.arg_llbcs i.shrArgs
                (panicResBorPullbackDag ctx₁ muts) (retResLoanPullback ctx₁ L [])
                (dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks)
                (retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                (dagOutlEdge γt L S_sym ctx₁ edges fd_sym.regions absIds outlLinks)
                (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                (dagOutlEdgeShr ctx₁ edges fd_sym.regions absIds) entry) := by
        intro ps hps; induction ps with
        | nil =>
          iintro _; iexists []; isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
          · simp only [List.map_nil, List.flatMap_nil, List.zip_nil_left, pairRegionsWithDagBacks]
            iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
        | cons hd tl ih =>
          rcases hd with ⟨id_m, r⟩
          obtain ⟨hr, hid_m_eq, houtl_in_eq⟩ := hz_lookup (hps (id_m, r) (.head _))
          have hpure_imp : (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature) = Bool.true →
              (!nps && LeanDev.ITree.Iris.pureShrM GF Eff) = Bool.true := fun ht => by
            have hns := ((Bool.and_eq_true _ _).mp ht).2; rw [hm] at hns; cases hns
          iintro Hcons; icases BI.BigSepL.bigSepL_cons.mp $$ Hcons with ⟨⟨Habs_hd, Hpool_hd⟩, Htl⟩
          icases ih (fun p hp => hps p (.tail _ hp)) $$ Htl with ⟨%bs_tl, %⟨hbs_len, hlook_tl⟩, Htl_res⟩
          by_cases hni : fd_sym.nestedInnerRegionsDag.contains r = Bool.true
          · have hr_ni := List.contains_iff_mem.mp hni
            let pipe_r := pipeRegAbsDag fd_sym absIds pipeIds (fun _ => []) P_ext pipeLinks nps r
            have hpipe_mem : pipe_r ∈ A_sig := by
              rw [hA_sig, hbuild_eq]; refine List.mem_flatMap.mpr ⟨r, hr, ?_⟩; simp only [hni, ↓reduceIte]; exact .head _
            have hpipe_fo_emp : fracsAbsOut pipe_r.absId = FracMap.empty := by
              funext ℓ; have hd := hfout_dom _ hpipe_mem ℓ
              have hno : pipe_r.containsTopBorrowShrRes ℓ = Bool.false := List.any_eq_false.mpr fun w hw => by
                obtain ⟨l, _, hvl⟩ := List.mem_flatMap.mp hw; cases l <;> simp [InternalLink.pipeVals] at hvl
                cases hvl; simp [Val.containsTopBorrowShrRes]
              rw [hno] at hd; cases hf : fracsAbsOut pipe_r.absId ℓ with | none => rfl | some _ => rw [hf] at hd; cases hd
            irevert Habs_hd; simp only [hni, ↓reduceIte]; iintro Habs_hd
            icases BI.BigSepL.bigSepL_cons.mp $$ Habs_hd with ⟨Hpipe_entry, Htail_hd⟩
            icases BI.BigSepL.bigSepL_cons.mp $$ Htail_hd with ⟨Hmain_entry, _⟩
            icases ownAbsEntryNested_extract_qreq_dom_static $$ Hpipe_entry with ⟨Hpipe_entry, %hpipe_qdom⟩
            have hpipe_fr_emp : fracsAbsReq pipe_r.absId = FracMap.empty := by
              funext ℓ; cases hf : fracsAbsReq pipe_r.absId ℓ with
              | none => rfl
              | some _ =>
                have hfalse := hpipe_qdom ℓ (by rw [hf]; rfl)
                have hno : pipe_r.containsLoanShr ℓ = Bool.false := List.any_eq_false.mpr fun w hw => by
                  obtain ⟨l, _, hvl⟩ := List.mem_flatMap.mp hw; cases l <;> simp [InternalLink.pipeVals] at hvl
                  cases hvl; simp [Val.containsLoanShr]
                rw [hno] at hfalse; cases hfalse
            icases (hpipe_fn hr hni) $$ [Hpipe_entry] with ⟨%b_p, %hb_p_get, Hpipe_c⟩
            · irevert Hpipe_entry; rw [hpipe_fr_emp, hpipe_fo_emp]; dsimp only [pipeRegAbsDag]; iintro H; iexact H
            icases (hmain_fn hr) $$ [Hmain_entry Hpool_hd] with ⟨%b_m, %hb_m_get, Hmain_c⟩
            · isplitl [Hmain_entry]; · dsimp only [mainRegAbsDag]; iexact Hmain_entry
              · irevert Hpool_hd; rw [← hid_m_eq]; iintro H; iexact H
            rw [hid_m_eq] at hb_m_get
            irevert Hpipe_c Hmain_c; rw [hid_m_eq, hni, houtl_in_eq]; simp only [↓reduceIte]; iintro Hpipe_c Hmain_c
            ihave Hpipe_c' := concreteAbsInterpDagPipeG_mono_pureShr_p hpure_imp $$ Hpipe_c
            ihave Hmain_c' := concreteAbsInterpDagMainG_mono_pureShr_p hpure_imp $$ Hmain_c
            iexists (b_p :: b_m :: bs_tl)
            isplitl []
            · ipureintro; simp only [List.length_cons, List.flatMap_cons, hni, ↓reduceIte, List.cons_append, List.nil_append, hbs_len, _root_.true_and]
              rw [lookupBacksITree_eq_some_iff_dag_p] at hlook_tl ⊢; exact .cons hb_p_get (.cons hb_m_get hlook_tl)
            · dsimp only [adaptWrapDagPanic]
              simp only [List.map_cons, List.flatMap_cons, hni, ↓reduceIte, List.cons_append, List.nil_append, List.zip_cons_cons, pairRegionsWithDagBacks]
              iapply BI.BigSepL.bigSepL_cons.mpr; dsimp only [dagPanicEntryGoal]; simp only [↓reduceIte]
              isplitl [Hpipe_c' Hmain_c']
              · isplitl [Hpipe_c']; · iexact Hpipe_c'
                · irevert Hmain_c'; rw [flatMap_append_eq_of_noMix_dag_p fd_sym i.arg_llbcs i.arg_hvs hdag hwsDag hlen_llbcs hlen_hvs htm_args hr_ni]
                  iintro Hmain_c'; iexact Hmain_c'
              · iexact Htl_res
          · have hnf : fd_sym.nestedInnerRegionsDag.contains r = Bool.false := Bool.eq_false_iff.mpr hni
            irevert Habs_hd; simp only [hnf, Bool.false_eq_true, ↓reduceIte]; iintro Habs_hd
            icases BI.BigSepL.bigSepL_cons.mp $$ Habs_hd with ⟨Hmain_entry, _⟩
            icases (hmain_fn hr) $$ [Hmain_entry Hpool_hd] with ⟨%b_m, %hb_m_get, Hmain_c⟩
            · isplitl [Hmain_entry]; · dsimp only [mainRegAbsDag]; iexact Hmain_entry
              · irevert Hpool_hd; rw [← hid_m_eq]; iintro H; iexact H
            rw [hid_m_eq] at hb_m_get
            irevert Hmain_c; rw [hid_m_eq, hnf, houtl_in_eq]; simp only [Bool.false_eq_true, ↓reduceIte]; iintro Hmain_c
            ihave Hmain_c' := concreteAbsInterpDagMainG_mono_pureShr_p hpure_imp $$ Hmain_c
            iexists (b_m :: bs_tl)
            isplitl []
            · ipureintro; simp only [List.length_cons, List.flatMap_cons, hnf, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, hbs_len, _root_.true_and]
              rw [lookupBacksITree_eq_some_iff_dag_p] at hlook_tl ⊢; exact .cons hb_m_get hlook_tl
            · dsimp only [adaptWrapDagPanic]
              simp only [List.map_cons, List.flatMap_cons, hnf, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.zip_cons_cons, pairRegionsWithDagBacks]
              iapply BI.BigSepL.bigSepL_cons.mpr; dsimp only [dagPanicEntryGoal]; simp only [Bool.false_eq_true, ↓reduceIte]
              iframe Hmain_c' Htl_res
      icases hpass1 (absIds.zip fd_sym.regions) (fun _ h => h) $$ Hcomb with ⟨%backs, %⟨hbacks_wrap_len, hlook⟩, Hconcs⟩
      have hids_eq : (A_sig.map RegionAbs.absId) = (absIds.zip fd_sym.regions).flatMap fun p =>
          if fd_sym.nestedInnerRegionsDag.contains p.2 then
            [(lookupDagAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) p.2).getD 0, p.1] else [p.1] := by
        rw [hA_sig, hbuild_eq, List.map_flatMap, list_zip_flatMap_eq_dag_p absIds fd_sym.regions hlenAbs]
        change (List.map _ _).flatten = (List.map _ _).flatten
        congr 1; apply List.map_congr_left; intro ⟨id_m, r⟩ hz
        obtain ⟨_, hid_eq, _⟩ := hz_lookup hz
        by_cases hni : fd_sym.nestedInnerRegionsDag.contains r = Bool.true
        · simp only [hni, ↓reduceIte, List.map_cons, List.map_nil]; exact congrArg (fun x => [_, x]) hid_eq
        · simp only [Bool.eq_false_iff.mpr hni, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]; exact congrArg (fun x => [x]) hid_eq
      have hlook_orig : lookupBacksITree ρ₁ ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) = some backs := by
        rw [hmap_ids_eq, hids_eq]; exact hlook
      have hbacks_len : backs.length = fd_sym.regions.length + fd_sym.nestedInnerRegionsDag.length :=
        (lookupBacksITree_eq_some_iff_dag_p.mp (hids_eq ▸ hlook)).length_eq.symm.trans (by rw [List.length_map]; exact hA_len)
      have hdag_b : (fd_sym.nestedInnerRegionsDag.isEmpty && fd_sym.outlives.isEmpty) = Bool.false := by
        cases h1 : fd_sym.nestedInnerRegionsDag <;> cases h2 : fd_sym.outlives; · exact absurd ⟨h1, h2⟩ hdag
        all_goals simp
      have hwrap_eq : adaptWrapDagPanic fd_sym Ω₁_st pipeIds fd_sym.nestedInnerRegionsDag (absIds.zip fd_sym.regions) backs =
          adaptFinalBacksDagPanic fd_sym Ω₁_st (A_sig.map RegionAbs.absId) backs := by
        dsimp only [adaptFinalBacksDagPanic]; rw [hdag_b]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hid_map := adaptWrapDagPanic_eq_adaptFinalBacksDagPanicAux fd_sym Ω₁_st pipeIds (absIds.zip fd_sym.regions) backs hbacks_wrap_len
        rwa [hmap_snd, ← hids_eq] at hid_map
      have hadapt_len : (adaptFinalBacksDagPanic fd_sym Ω₁_st (A_sig.map RegionAbs.absId) backs).length = backs.length :=
        hwrap_eq ▸ adaptWrapDagPanic_length fd_sym Ω₁_st pipeIds fd_sym.nestedInnerRegionsDag (absIds.zip fd_sym.regions) backs hbacks_wrap_len
      have hlen_in := dagBackInDataTysPanicList_len_dag fd_sym hnodupReg hnd_nest
      have hcond : (adaptFinalBacksDagPanic fd_sym Ω₁_st (A_sig.map RegionAbs.absId) backs).length =
          fd_sym.dagBackInDataTysPanicList.length := hadapt_len.trans (hbacks_len.trans hlen_in.symm)
      have hnorm_eq : normalizeFinalBacksDagPanic fd_sym (adaptFinalBacksDagPanic fd_sym Ω₁_st (A_sig.map RegionAbs.absId) backs) =
          (((absIds.zip fd_sym.regions).flatMap fun p => if fd_sym.nestedInnerRegionsDag.contains p.2 then
              [fd_sym.pipeInDataTysDagPanicAt p.2, fd_sym.mainInDataTysDagPanicAt p.2]
            else [fd_sym.mainInDataTysDagPanicAt p.2]).zip
            (adaptWrapDagPanic fd_sym Ω₁_st pipeIds fd_sym.nestedInnerRegionsDag (absIds.zip fd_sym.regions) backs)).map
            fun (inTys, b) => normalizeBackIn inTys b := by
        dsimp only [normalizeFinalBacksDagPanic]
        have hd_tys_eq : fd_sym.dagBackInDataTysPanicList = ((absIds.zip fd_sym.regions).flatMap fun p =>
            if fd_sym.nestedInnerRegionsDag.contains p.2 then [fd_sym.pipeInDataTysDagPanicAt p.2, fd_sym.mainInDataTysDagPanicAt p.2]
            else [fd_sym.mainInDataTysDagPanicAt p.2]) := list_zip_flatMap_eq_dag_p absIds fd_sym.regions hlenAbs _
        rw [hcond, hd_tys_eq, hwrap_eq]; simp only [↓reduceIte]
      have hwp_eq := wpWithFail_finalContDagPanicITree (LeanDev.ITree.Iris.HasMagicSpecs.mspecs (GF := GF) (E := Eff))
        E i.Φ_fail fd_sym ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁_st ρ₁ (backs := backs) (by rw [hm]; exact hlook_orig) i.Ψ_itree
      irevert Hwp₁; dsimp only [LeanDev.ITree.Iris.wpMWithFail]; rw [hwp_eq]; iintro HΨ
      let panicBacks := normalizeFinalBacksDagPanic fd_sym
        (adaptFinalBacksDagPanic fd_sym Ω₁_st ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) backs)
      have hpb_eq : panicBacks = normalizeFinalBacksDagPanic fd_sym
          (adaptFinalBacksDagPanic fd_sym Ω₁_st (A_sig.map RegionAbs.absId) backs) := by dsimp only [panicBacks]; rw [hmap_ids_eq]
      have hpb_len : panicBacks.length = fd_sym.regions.length + fd_sym.nestedInnerRegionsDag.length := by
        rw [hpb_eq]; dsimp only [normalizeFinalBacksDagPanic]; simp only [hcond, ↓reduceIte, List.length_map, List.length_zip, hlen_in]; omega
      iexists panicBacks, (panicResBorPullbackDag ctx₁ muts), (retResLoanPullback ctx₁ L []),
        (dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks),
        (retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds),
        (dagOutlEdge γt L S_sym ctx₁ edges fd_sym.regions absIds outlLinks),
        (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds),
        (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds),
        (dagOutlEdgeShr ctx₁ edges fd_sym.regions absIds)
      isplitl []
      · ipureintro; refine ⟨by rw [hm, hpb_len, ← fd_nestedInnerRegionsDag_eq_p]; rfl,
          retResLoanPullback_indep hctx₁_wf.hresLoan_indep, panicResBorPullbackDag_dup hctx₁_wf muts, retResLoanPullback_dup hctx₁_wf.hresLoan_dup⟩
      isplitl [HΨ]; · rw [hm]; simp only [↓reduceIte]; iexact HΨ
      · irevert Hconcs; rw [hmap_snd, ← hnorm_eq, ← hpb_eq, hm, ← fd_nestedInnerRegionsDag_eq_p]; simp only [↓reduceIte]
        iintro H; iapply (BI.BigSepL.bigSepL_mono ?_); rotate_left 1; · iexact H
        · intro k entry _; dsimp only [dagPanicEntryGoal]; rw [hm, ← fd_outerRegionsOfInnerDag_eq_p]; dsimp only [fd_sym]
          rcases entry with ⟨r_e, ⟨_ | _, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩⟩ <;> dsimp only <;> exact .rfl
    · have hmf : fd_sym.hasNonStaticMutSignature = Bool.false := Bool.eq_false_iff.mpr hm
      have hnest_nil : fd_sym.nestedInnerRegionsDag = [] :=
        nestedInnerRegionsDag_eq_nil_of_hasNonStaticMutSignature_false fd_sym hmf hparamShape hretShape
      have hnps_f : (!nps && LeanDev.ITree.Iris.pureShrM GF Eff) = LeanDev.ITree.Iris.pureShrM GF Eff := by dsimp only [nps]; rw [hmf, hnoPure]; simp
      obtain ⟨_, hp_no, _⟩ := (FunDecl.hasNonStaticMutSignature_eq_false_iff fd_sym).mp hmf
      have hp_no_all : ∀ p ∈ fd_sym.params, p.2.hasNonStaticMutBorrows = Bool.false := fun p hp =>
        Bool.eq_false_iff.mpr (List.any_eq_false.mp hp_no p hp)
      have hpass_noMut : ∀ (ps : List (AbsId × RegionVar)), (∀ p ∈ ps, p ∈ absIds.zip fd_sym.regions) →
          ([∗list] p ∈ ps,
            ([∗list] A ∈ (if fd_sym.nestedInnerRegionsDag.contains p.2 then
                [pipeRegAbsDag fd_sym absIds pipeIds (fun _ => []) P_ext pipeLinks nps p.2,
                 mainRegAbsDag fd_sym absIds pipeIds (fun _ => ([], [])) A_ext pipeLinks outlLinks nps p.2]
              else [mainRegAbsDag fd_sym absIds pipeIds (fun _ => ([], [])) A_ext pipeLinks outlLinks nps p.2]),
              OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ (fracsAbsReq A.absId) (fracsAbsOut A.absId) A
                (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
                (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId)) ∗
            shrTokBag γt L S (regionPoolInFrac [] paramShrs.flatten fracsAbsReq f_pool p.2 p.1)
              (regionPoolInLs [] paramShrs.flatten p.2)) ⊢
          ([∗list] r ∈ ps.map Prod.snd,
            dagPanicEntryGoal γt E fd_sym i.arg_llbcs i.shrArgs
              (panicResBorPullbackDag ctx₁ muts) (retResLoanPullback ctx₁ L [])
              (fun _ _ => iprop(emp)) (fun _ _ _ => iprop(emp)) (fun _ _ _ => iprop(emp))
              (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
              (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
              (dagOutlEdgeShr ctx₁ edges fd_sym.regions absIds) (r, Bool.false, [unitBackITreeNested (Eff := Eff)])) := by
        intro ps hps; induction ps with
        | nil => iintro _; simp only [List.map_nil]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
        | cons hd tl ih =>
          rcases hd with ⟨id_m, r⟩
          obtain ⟨hr, hid_m_eq, houtl_in_eq⟩ := hz_lookup (hps (id_m, r) (.head _))
          have hnf : fd_sym.nestedInnerRegionsDag.contains r = Bool.false := by simp [hnest_nil]
          have hin_sum : (((outlChildren r).map fun rs => (rs, (fd_sym.remEdgeSlotTysPanicFor rs r).length)).map Prod.snd).sum = 0 := by
            have go : ∀ (xs : List RegionVar), (∀ rs ∈ xs, rs ∈ outlChildren r) →
                ((xs.map fun rs => (rs, (fd_sym.remEdgeSlotTysPanicFor rs r).length)).map Prod.snd).sum = 0 := by
              intro xs hsub; induction xs with
              | nil => rfl
              | cons rs rest ihs =>
                rw [List.map_cons, List.map_cons, List.sum_cons]; dsimp only
                rw [(hnoMutRemEmpty hmf).2 r hr rs (hsub rs (.head _)), List.length_nil, Nat.zero_add, ihs fun x hx => hsub x (.tail _ hx)]
            exact go _ (fun _ h => h)
          have hout_sum : (((fd_sym.regions.filter (fun rl => (outlChildren rl).contains r)).map
              fun rl => (rl, (fd_sym.remEdgeSlotTysPanicFor r rl).length)).map Prod.snd).sum = 0 := by
            have go : ∀ (xs : List RegionVar), (∀ rl ∈ xs, rl ∈ fd_sym.regions.filter (fun rl => (outlChildren rl).contains r)) →
                ((xs.map fun rl => (rl, (fd_sym.remEdgeSlotTysPanicFor r rl).length)).map Prod.snd).sum = 0 := by
              intro xs hsub; induction xs with
              | nil => rfl
              | cons rl rest ihl =>
                have hm_rl := List.mem_filter.mp (hsub rl (.head _))
                rw [List.map_cons, List.map_cons, List.sum_cons]; dsimp only
                rw [(hnoMutRemEmpty hmf).2 rl hm_rl.1 r (List.contains_iff_mem.mp hm_rl.2), List.length_nil, Nat.zero_add,
                  ihl fun x hx => hsub x (.tail _ hx)]
            exact go _ (fun _ h => h)
          have hnest_filt_nil : (fd_sym.nestedInnerRegionsDag.filter (fun ρ_in =>
              (fd_sym.outerRegionsOfInnerDag ρ_in).contains r)).map (fun ρ_in => (ρ_in, 0)) = [] := by simp [hnest_nil]
          have hp_bor_nil : llbcBorrowsOutListAtNested r fd_sym.params i.arg_llbcs = [] :=
            llbcBorrowsOutListAtNested_eq_nil_of_hasNonStaticMutBorrows_false (ne_staticRegion_of_mem_regions hnoStaticReg hr) hp_no_all
          have hp_pmut_nil : ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) = [] :=
            List.flatMap_eq_nil_iff.mpr fun q hq => llbcMutProjSlotsAt_eq_nil_of_hasNonStaticMutBorrows_false q.2
              (List.all_eq_true.mp hparamShape q.1.2 (List.mem_map_of_mem (List.of_mem_zip hq).1)) (hp_no_all q.1 (List.of_mem_zip hq).1)
          iintro Hcons; icases BI.BigSepL.bigSepL_cons.mp $$ Hcons with ⟨⟨Habs_hd, Hpool_hd⟩, Htl⟩
          icases ih (fun p hp => hps p (.tail _ hp)) $$ Htl with Htl_res
          irevert Habs_hd; simp only [hnf, Bool.false_eq_true, ↓reduceIte]; iintro Habs_hd
          icases BI.BigSepL.bigSepL_cons.mp $$ Habs_hd with ⟨Hmain_entry, _⟩
          icases (hmain_fn hr) $$ [Hmain_entry Hpool_hd] with ⟨%b_m, _, Hmain_c⟩
          · isplitl [Hmain_entry]; · dsimp only [mainRegAbsDag]; iexact Hmain_entry
            · irevert Hpool_hd; rw [← hid_m_eq]; iintro H; iexact H
          irevert Hmain_c; rw [hnf, houtl_in_eq, hnps_f, hp_bor_nil, hp_pmut_nil]; simp only [Bool.false_eq_true, ↓reduceIte]; iintro Hmain_c
          ihave Hmain_unit := concreteAbsInterpDagMainG_unitBack_of_noMut_p
            (targetPure := !fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature)
            hpure hin_sum (by rw [hnest_filt_nil]; rfl) hout_sum $$ Hmain_c
          simp only [List.map_cons]; iapply BI.BigSepL.bigSepL_cons.mpr
          isplitl [Hmain_unit]
          · dsimp only [dagPanicEntryGoal]; simp only [Bool.false_eq_true, ↓reduceIte]
            irevert Hmain_unit; rw [hp_bor_nil, hp_pmut_nil]; iintro H; iexact H
          · iexact Htl_res
      ihave Hres := hpass_noMut (absIds.zip fd_sym.regions) (fun _ h => h) $$ Hcomb
      have hwp_eq := wpWithFail_finalContDagPanicITree (LeanDev.ITree.Iris.HasMagicSpecs.mspecs (GF := GF) (E := Eff))
        E i.Φ_fail fd_sym ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁_st ρ₁ (backs := []) (by simp [hmf]) i.Ψ_itree
      irevert Hwp₁; dsimp only [LeanDev.ITree.Iris.wpMWithFail]; rw [hwp_eq]; iintro HΨ
      have hpair_eq : pairRegionsWithDagBacks fd_sym.regions fd_sym.nestedInnerRegionsDag
          (fd_sym.regions.flatMap fun r => if fd_sym.nestedInnerRegionsDag.contains r then
            [unitBackITreeNested (Eff := Eff), unitBackITreeNested (Eff := Eff)] else [unitBackITreeNested (Eff := Eff)]) =
          fd_sym.regions.map (fun r => (r, Bool.false, [unitBackITreeNested (Eff := Eff)])) := by
        simp only [hnest_nil, List.contains_nil, Bool.false_eq_true, ↓reduceIte]; exact pairRegionsWithDagBacks_map_unitBack_p fd_sym.regions
      iexists [], (panicResBorPullbackDag ctx₁ muts), (retResLoanPullback ctx₁ L []),
        (fun _ _ => iprop(emp)), (fun _ _ _ => iprop(emp)), (fun _ _ _ => iprop(emp)),
        (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds),
        (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds),
        (dagOutlEdgeShr ctx₁ edges fd_sym.regions absIds)
      isplitl []
      · ipureintro; refine ⟨by rw [hmf]; rfl,
          retResLoanPullback_indep hctx₁_wf.hresLoan_indep, panicResBorPullbackDag_dup hctx₁_wf muts, retResLoanPullback_dup hctx₁_wf.hresLoan_dup⟩
      isplitl [HΨ]; · rw [hmf]; simp only [Bool.false_eq_true, ↓reduceIte]; iexact HΨ
      · irevert Hres
        rw [hmap_snd, ← BI.BigSepL.bigSepL_map (f := fun r => (r, Bool.false, [unitBackITreeNested (Eff := Eff)])), ← hpair_eq,
          hmf, ← fd_nestedInnerRegionsDag_eq_p]; simp only [Bool.false_eq_true, ↓reduceIte]
        iintro H; iapply (BI.BigSepL.bigSepL_mono ?_); rotate_left 1; · iexact H
        · intro k entry _; dsimp only [dagPanicEntryGoal]; rw [hmf, ← fd_outerRegionsOfInnerDag_eq_p]; dsimp only [fd_sym]
          rcases entry with ⟨r_e, ⟨_ | _, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩⟩ <;> dsimp only <;> exact .rfl

end DagPanicFinalExtract

end LeanDev.LLBCSharp.IrisWP
