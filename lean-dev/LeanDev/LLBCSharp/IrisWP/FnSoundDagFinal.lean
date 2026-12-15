import LeanDev.LLBCSharp.IrisWP.FnSoundDagTop
import LeanDev.LLBCSharp.IrisWP.FnSoundDagPanic
import LeanDev.LLBCSharp.IrisWP.FnSoundNestedRetHelpers
import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedDriver

/-!
# Stage 2b General-DAG Top-Level Function Soundness (`FnSoundDagFinal`)

Completes Stage 2b general-DAG verification:
1. Pure & Iris contract helpers (`adaptWrapDag`, `normalizeFinalBacksDag` alignment,
   `llbcDagPendingLoansAt` / `outerParents` DataTy lemmas, `hasMutSignature = Bool.false`
   unit-back specialization).
2. `mkDag_regions_extract` & `finalSymDag_exit_to_funSpecPostNested`:
   iterates `dag_pipe_extract_one` + `dag_main_extract_one` over `fd_sym.regions`
   and packages into `funSpecPostNested` Branch 3.
3. `fn_body_sound_sym_dag_gen` & `fn_body_sound_sym_dag`:
   connects `initSymDag_entry_sound`, `stmt_sound_nested`, and
   `finalSymDag_exit_to_funSpecPostNested` over `BorrowChecksSemDag`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

/-! ## Section 1: Pure, Slot, & Iris Contract Helpers for `FnSoundDagFinal` -/

section DagFinalHelpers

private def adaptWrapDag {E : LeanDev.ITree.Effect} (fd : FunDecl) (Ω₁ : State)
    (pipeIds : List AbsId) (nestedInner : List RegionVar) :
    List (AbsId × RegionVar) → List (BackClosure E) → List (BackClosure E)
  | [], _ => []
  | (id_m, r) :: ps, bs =>
    let permMain (id_pipe? : Option AbsId) (id_main : AbsId) (b_main : BackClosure E) : BackClosure E :=
      fun mainIns =>
        LeanDev.ITree.ITree.bind (b_main (permMainDagIn fd Ω₁ id_pipe? id_main r mainIns)) fun outVals =>
          .ret (permMainDagOut fd Ω₁ id_main r mainIns outVals)
    if nestedInner.contains r then
      match bs with
      | b_p :: b_m :: bs_tl =>
        let id_p := (lookupDagAbsId? (pipeIds.zip nestedInner) r).getD 0
        let nRem := (fd.remSlotTysFor r).length
        let b_p' : BackClosure E := fun pipeIns =>
          LeanDev.ITree.ITree.bind (b_p (pipeIns.take (fd.pipeInPendLenDagAt r))) fun outs =>
            .ret (outs.drop nRem ++ outs.take nRem)
        let b_m' := permMain (some id_p) id_m b_m
        b_p' :: b_m' :: adaptWrapDag fd Ω₁ pipeIds nestedInner ps bs_tl
      | _ => bs
    else
      match bs with
      | b_m :: bs_tl =>
        permMain none id_m b_m :: adaptWrapDag fd Ω₁ pipeIds nestedInner ps bs_tl
      | _ => bs

private theorem adaptWrapDag_length {E : LeanDev.ITree.Effect} (fd : FunDecl) (Ω₁ : State)
    (pipeIds : List AbsId) (nestedInner : List RegionVar) :
    ∀ (ps : List (AbsId × RegionVar)) (bs : List (BackClosure E)),
      bs.length = (ps.flatMap fun p => if nestedInner.contains p.2 then [0, 1] else [0]).length →
      (adaptWrapDag fd Ω₁ pipeIds nestedInner ps bs).length = bs.length
  | [], bs, h => by simp at h; subst h; rfl
  | (id_m, r) :: ps, bs, h => by
    dsimp only [adaptWrapDag]
    by_cases hni : nestedInner.contains r = Bool.true
    · rw [List.flatMap_cons, List.length_append] at h
      simp only [hni, ↓reduceIte, List.length_cons, List.length_nil] at h ⊢
      rcases bs with _ | ⟨b_p, _ | ⟨b_m, bs_tl⟩⟩
      · simp only [List.length_nil] at h; omega
      · simp only [List.length_cons, List.length_nil] at h; omega
      · simp only [List.length_cons] at h ⊢
        rw [adaptWrapDag_length fd Ω₁ pipeIds nestedInner ps bs_tl (by omega)]
    · have hnf : nestedInner.contains r = Bool.false := Bool.eq_false_iff.mpr hni
      rw [List.flatMap_cons, List.length_append] at h
      simp only [hnf, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at h ⊢
      cases bs with
      | nil => simp only [List.length_nil] at h; omega
      | cons b_m bs_tl =>
        simp only [List.length_cons] at h ⊢
        rw [adaptWrapDag_length fd Ω₁ pipeIds nestedInner ps bs_tl (by omega)]

private theorem adaptWrapDag_eq_adaptFinalBacksDagAux {E : LeanDev.ITree.Effect}
    (fd : FunDecl) (Ω₁ : State) (pipeIds : List AbsId) :
    ∀ (ps : List (AbsId × RegionVar)) (bs : List (BackClosure E)),
      bs.length = (ps.flatMap fun p => if fd.nestedInnerRegionsDag.contains p.2 then [0, 1] else [0]).length →
      adaptWrapDag fd Ω₁ pipeIds fd.nestedInnerRegionsDag ps bs =
        adaptFinalBacksDagAux fd Ω₁ (ps.map Prod.snd)
          (ps.flatMap fun p =>
            if fd.nestedInnerRegionsDag.contains p.2 then
              [(lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) p.2).getD 0, p.1]
            else [p.1]) bs
  | [], bs, h => by simp at h; subst h; rfl
  | (id_m, r) :: ps, bs, h => by
    dsimp only [adaptWrapDag]
    by_cases hni : fd.nestedInnerRegionsDag.contains r = Bool.true
    · rw [List.flatMap_cons, List.length_append] at h
      simp only [hni, ↓reduceIte, List.length_cons, List.length_nil] at h ⊢
      rcases bs with _ | ⟨b_p, _ | ⟨b_m, bs_tl⟩⟩
      · simp only [List.length_nil] at h; omega
      · simp only [List.length_cons, List.length_nil] at h; omega
      · simp only [List.map_cons, List.flatMap_cons, hni, ↓reduceIte, List.cons_append, List.nil_append,
          adaptFinalBacksDagAux]
        congr 2
        exact adaptWrapDag_eq_adaptFinalBacksDagAux fd Ω₁ pipeIds ps bs_tl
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
          have hbs_nil : bs_tl = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hbs_nil
          simp [adaptWrapDag, adaptFinalBacksDagAux, hni_m]
        | cons p₁ ps' =>
          have hids_tl :
              (if fd.nestedInnerRegionsDag.contains p₁.2 then
                [(lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) p₁.2).getD 0, p₁.1]
               else [p₁.1]) ++
              (ps'.flatMap fun p =>
                if fd.nestedInnerRegionsDag.contains p.2 then
                  [(lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) p.2).getD 0, p.1]
                else [p.1]) =
              (if fd.nestedInnerRegionsDag.contains p₁.2 then
                (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) p₁.2).getD 0
               else p₁.1) ::
              ((if fd.nestedInnerRegionsDag.contains p₁.2 then [p₁.1] else []) ++
                (ps'.flatMap fun p =>
                  if fd.nestedInnerRegionsDag.contains p.2 then
                    [(lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) p.2).getD 0, p.1]
                  else [p.1])) := by
            cases fd.nestedInnerRegionsDag.contains p₁.2 <;> simp
          cases bs_tl with
          | nil =>
            simp only [List.length_cons, List.flatMap_cons, List.length_append, List.length_nil] at h
            cases hni₁ : fd.nestedInnerRegionsDag.contains p₁.2
            · simp only [hni₁, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at h; omega
            · simp only [hni₁, ↓reduceIte, List.length_cons, List.length_nil] at h; omega
          | cons b₁ bs₁ =>
            simp only [List.map_cons, List.flatMap_cons, hnf, Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append]
            rw [hids_tl]
            conv => rhs; unfold adaptFinalBacksDagAux
            simp only [hnf, Bool.false_eq_true, ↓reduceIte]
            congr 1
            rw [← hids_tl]
            have hlen_sub : (b₁ :: bs₁).length =
                ((p₁ :: ps').flatMap fun p =>
                  if fd.nestedInnerRegionsDag.contains p.2 then [0, 1] else [0]).length := by
              simp only [List.length_cons] at h ⊢; omega
            exact adaptWrapDag_eq_adaptFinalBacksDagAux fd Ω₁ pipeIds (p₁ :: ps') (b₁ :: bs₁) hlen_sub

private theorem list_nodup_perm_iff_dag {α : Type _} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hiff : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons y _ => exact absurd ((hiff y).mpr (.head _)) (by simp)
  | cons x xs ih =>
    have hx_mem : x ∈ ys := (hiff x).mp (.head _)
    obtain ⟨ys₁, ys₂, rfl⟩ := List.mem_iff_append.mp hx_mem
    obtain ⟨hxn, hx_tl⟩ := List.nodup_cons.mp hx
    have hy_tl : (ys₁ ++ ys₂).Nodup := by
      refine hy.sublist ?_
      exact List.Sublist.append (List.Sublist.refl ys₁) (List.sublist_cons_self x ys₂)
    have hx_not : x ∉ ys₁ ++ ys₂ := by
      intro hmem
      have hdisj := (List.nodup_append.mp hy).2.2
      have hx_not2 := (List.nodup_cons.mp (List.nodup_append.mp hy).2.1).1
      rcases List.mem_append.mp hmem with h1 | h2
      · exact absurd rfl (hdisj x h1 x List.mem_cons_self)
      · exact hx_not2 h2
    have ihp := ih hx_tl hy_tl fun a => by
      constructor
      · intro ha
        have hne : a ≠ x := fun h => hxn (h ▸ ha)
        have hay := (hiff a).mp (.tail _ ha)
        rcases List.mem_append.mp hay with h1 | h2
        · exact List.mem_append_left _ h1
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact List.mem_append_right _ h2'
      · intro ha
        have hne : a ≠ x := fun h => hx_not (h ▸ ha)
        have hay : a ∈ ys₁ ++ x :: ys₂ := by
          rcases List.mem_append.mp ha with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (.tail _ h2)
        rcases List.mem_cons.mp ((hiff a).mpr hay) with rfl | ha'
        · exact absurd rfl hne
        · exact ha'
    exact (ihp.cons x).trans List.perm_middle.symm

private theorem list_zip_flatMap_eq_dag {α β γ : Type _}
    (xs : List α) (ys : List β) (hxy : xs.length = ys.length) (g : β → List γ) :
    ys.flatMap g = (xs.zip ys).flatMap fun p => g p.2 := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at hxy
  | cons x xs ih =>
    cases ys with
    | nil => simp at hxy
    | cons y ys => simp [List.zip_cons_cons, List.flatMap_cons, ih ys (Nat.succ.inj hxy)]

private theorem flatMap_append_eq_of_noMix_dag
    (fd : FunDecl) (arg_llbcs : List LLBC.Val) (arg_hvs : List DataVal)
    (hdag : ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []))
    (hwsDag : wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = Bool.true)
    (hlen_arg : fd.params.length = arg_llbcs.length)
    (hlen_hvs : arg_hvs.length = fd.params.length)
    (htm_args : List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) fd.params (arg_llbcs.zip arg_hvs))
    {r : RegionVar} (hr_in : r ∈ fd.nestedInnerRegionsDag) :
    ((fd.params.zip arg_llbcs).flatMap fun q =>
      llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2) =
    ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) := by
  have hne : ¬ (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] ∧
      fd.outlives = []) := by
    dsimp only [FunDecl.nestedInnerRegionsDag] at hdag; exact hdag
  have hno := (wellShapedDagSig_unfold_ne hne hwsDag).2.2.2.2.2.1 r hr_in
  rcases hno.2.2.2.1 with hemp | hnoEmit
  · have hemp' : (fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r) = [] :=
      List.isEmpty_iff.mp hemp
    have hnil_all : ∀ {ps : List (Var × Ty)} {vs : List LLBC.Val} {hvs : List DataVal},
        ps.length = vs.length → hvs.length = ps.length →
        List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) ps (vs.zip hvs) →
        (ps.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r) = [] →
        ((ps.zip vs).flatMap fun q =>
          llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2) =
        (ps.zip vs).flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
          (ps.zip vs).flatMap (fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) := by
      intro ps vs hvs hl hh htm hnil
      have hdag_nil : ∀ {ps : List (Var × Ty)} {vs : List LLBC.Val} {hvs : List DataVal},
          ps.length = vs.length → hvs.length = ps.length →
          List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) ps (vs.zip hvs) →
          (ps.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r) = [] →
          ((ps.zip vs).flatMap fun q =>
            llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2) =
          (ps.zip vs).flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2) ∧
          (ps.zip vs).flatMap (fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) = [] := by
        intro ps vs hvs hl hh htm hnil
        induction ps generalizing vs hvs with
        | nil => cases vs <;> simp at hl ⊢
        | cons p ps ih =>
          cases vs with
          | nil => simp at hl
          | cons v vs =>
            cases hvs with
            | nil => simp at hh
            | cons hv hvs =>
              cases htm with
              | cons htm₀ htm_tl =>
                simp only [List.map_cons, List.flatMap_cons, List.append_eq_nil_iff] at hnil
                have hmap0 := TyMatchesLLBCDag.llbcDagParamMutSlotsAt_map_giveBackDataTy (r := r) htm₀
                rw [hnil.1] at hmap0
                have h0 := List.map_eq_nil_iff.mp hmap0
                obtain ⟨ih1, ih2⟩ := ih (Nat.succ.inj hl) (Nat.succ.inj hh) htm_tl hnil.2
                simp only [List.zip_cons_cons, List.flatMap_cons, h0, List.append_nil]
                exact ⟨congrArg (_ ++ ·) ih1, ih2⟩
      obtain ⟨h1, h2⟩ := hdag_nil hl hh htm hnil
      rw [h1, h2, List.append_nil]
    exact hnil_all hlen_arg hlen_hvs htm_args hemp'
  · have hnil_all : ∀ {ps : List (Var × Ty)} {vs : List LLBC.Val} {hvs : List DataVal},
        ps.length = vs.length → hvs.length = ps.length →
        List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) ps (vs.zip hvs) →
        (∀ τ ∈ ps.map Prod.snd, τ.mayEmitDirectMutProjDag r = Bool.false) →
        ((ps.zip vs).flatMap fun q =>
          llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2) =
        ((ps.zip vs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
          ((ps.zip vs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) := by
      intro ps vs hvs hl hh htm hall
      have hdir_nil : ∀ {ps : List (Var × Ty)} {vs : List LLBC.Val} {hvs : List DataVal},
          ps.length = vs.length → hvs.length = ps.length →
          List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) ps (vs.zip hvs) →
          (∀ τ ∈ ps.map Prod.snd, τ.mayEmitDirectMutProjDag r = Bool.false) →
          ((ps.zip vs).flatMap fun q =>
            llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2) =
          (ps.zip vs).flatMap (fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) ∧
          (ps.zip vs).flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2) = [] := by
        intro ps vs hvs hl hh htm hall
        induction ps generalizing vs hvs with
        | nil => cases vs <;> simp at hl ⊢
        | cons p ps ih =>
          cases vs with
          | nil => simp at hl
          | cons v vs =>
            cases hvs with
            | nil => simp at hh
            | cons hv hvs =>
              cases htm with
              | cons htm₀ htm_tl =>
                have h0 := llbcMutProjSlotsAt_eq_nil_of_mayEmit_false (r := r) htm₀
                  (hall p.2 (List.mem_cons_self))
                obtain ⟨ih1, ih2⟩ := ih (Nat.succ.inj hl) (Nat.succ.inj hh) htm_tl
                  (fun τ hτ => hall τ (.tail _ hτ))
                simp only [List.zip_cons_cons, List.flatMap_cons, h0, List.nil_append]
                exact ⟨congrArg (_ ++ ·) ih1, ih2⟩
      obtain ⟨h1, h2⟩ := hdir_nil hl hh htm hall
      rw [h1, h2, List.nil_append]
    exact hnil_all hlen_arg hlen_hvs htm_args hnoEmit

private theorem dagBackInDataTysList_len_dag (fd : FunDecl)
    (hnd_reg : fd.regions.Nodup) (hnd_nest : fd.nestedInnerRegionsDag.Nodup) :
    fd.dagBackInDataTysList.length = fd.regions.length + fd.nestedInnerRegionsDag.length := by
  dsimp only [FunDecl.dagBackInDataTysList]
  have go : ∀ (rs : List RegionVar),
      (rs.flatMap fun ρ =>
        if fd.nestedInnerRegionsDag.contains ρ then
          [fd.pipeInDataTysDagAt ρ, fd.mainInDataTysDagAt ρ]
        else [fd.mainInDataTysDagAt ρ]).length =
      rs.length + (rs.filter fun ρ => fd.nestedInnerRegionsDag.contains ρ).length := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.filter_cons, List.length_cons]
      by_cases h : fd.nestedInnerRegionsDag.contains r = Bool.true
      · rw [h]; simp only [↓reduceIte, List.length_cons, List.length_nil]; omega
      · have hnf : fd.nestedInnerRegionsDag.contains r = Bool.false := Bool.eq_false_iff.mpr h
        rw [hnf]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]; omega
  rw [go]
  congr 1
  have hperm : (fd.regions.filter fun ρ => fd.nestedInnerRegionsDag.contains ρ).Perm fd.nestedInnerRegionsDag := by
    refine list_nodup_perm_iff_dag (hnd_reg.sublist List.filter_sublist) hnd_nest fun ρ => ?_
    simp only [List.mem_filter, List.contains_iff_mem, and_iff_right_iff_imp]
    exact fun hm => fd.nestedInnerRegionsDag_sub _ hm
  exact hperm.length_eq

private theorem pairRegionsWithDagBacks_map_unitBack {E : LeanDev.ITree.Effect} :
    ∀ (rs : List RegionVar),
      pairRegionsWithDagBacks rs [] (rs.flatMap fun _ => [unitBackITreeNested (Eff := E)]) =
        rs.map fun r => (r, Bool.false, [unitBackITreeNested (Eff := E)])
  | [] => rfl
  | r :: rs => by
    rw [List.flatMap_cons, List.singleton_append, List.map_cons]
    dsimp only [pairRegionsWithDagBacks]
    simp only [List.not_mem_nil, List.elem_eq_mem, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact congrArg ((r, Bool.false, [unitBackITreeNested (Eff := E)]) :: ·)
      (pairRegionsWithDagBacks_map_unitBack rs)

private theorem lookupBacksITree_eq_some_iff_dag {E : LeanDev.ITree.Effect} {ρ : SemEnv E} :
    ∀ {ids : List AbsId} {bs : List (BackClosure E)},
      lookupBacksITree ρ ids = some bs ↔ List.Forall₂ (fun id b => ρ.getBack id = some b) ids bs
  | [], [] => by simp [lookupBacksITree]
  | [], _ :: _ => by constructor <;> intro h <;> cases h
  | id :: ids, bs => by
    dsimp only [lookupBacksITree]
    cases hb : ρ.getBack id with
    | none =>
      simp only [reduceCtorEq, false_iff]
      intro hfa
      cases hfa with
      | cons h1 _ => simp [hb] at h1
    | some b =>
      cases hrec : lookupBacksITree ρ ids with
      | none =>
        simp only [reduceCtorEq, false_iff]
        intro hfa
        cases hfa with
        | cons _ htl =>
          have hc := (lookupBacksITree_eq_some_iff_dag (ids := ids)).mpr htl
          simp [hrec] at hc
      | some bs' =>
        simp only [Option.some.injEq]
        constructor
        · rintro rfl
          exact .cons hb ((lookupBacksITree_eq_some_iff_dag (ids := ids)).mp hrec)
        · intro hfa
          cases hfa with
          | cons h1 htl =>
            obtain rfl := Option.some.inj (hb.symm.trans h1)
            have h1 := (lookupBacksITree_eq_some_iff_dag (ids := ids)).mpr htl
            rw [hrec] at h1
            obtain rfl := Option.some.inj h1
            rfl

private theorem bigSepL_sep_combine_dag {GF : BundledGFunctors} {α : Type _}
    (P Q : α → IProp GF) :
    ∀ (l : List α),
      ([∗list] x ∈ l, P x) ∗ ([∗list] x ∈ l, Q x) ⊢ [∗list] x ∈ l, P x ∗ Q x
  | [] => by iintro ⟨_, _⟩; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | x :: xs => by
    iintro ⟨Hp, Hq⟩
    icases BI.BigSepL.bigSepL_cons.mp $$ Hp with ⟨Hp1, Hpt⟩
    icases BI.BigSepL.bigSepL_cons.mp $$ Hq with ⟨Hq1, Hqt⟩
    iapply BI.BigSepL.bigSepL_cons.mpr
    isplitl [Hp1 Hq1]
    · isplitl [Hp1]; · iexact Hp1
      · iexact Hq1
    · iapply (bigSepL_sep_combine_dag P Q xs)
      isplitl [Hpt]; · iexact Hpt
      · iexact Hqt

private theorem llbcDagPendingLoansAt_filterMap_giveBackDataTyDag {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal},
      TyMatchesLLBCDag τ v hv →
      (llbcDagPendingLoansAt r τ v).filterMap (fun p => giveBackDataTyDag? [r] p.2) =
        τ.nestedMutInnerDataTysAtDag r
  | _, _, _, .plain hnb _ => by
    have h1 : ∀ {τ₀ : Ty} {v₀ : LLBC.Val}, τ₀.hasBorrows = Bool.false →
        llbcDagPendingLoansAt r τ₀ v₀ = [] := by
      intro τ₀ v₀ ht
      induction τ₀ generalizing v₀ with
      | pair τa τb iha ihb =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
        cases v₀ with
        | pair va vb => simp [llbcDagPendingLoansAt, iha ht.1, ihb ht.2]
        | _ => rfl
      | refMut _ _ => simp [Ty.hasBorrows] at ht
      | _ => cases v₀ <;> rfl
    have h2 : ∀ {τ₀ : Ty}, τ₀.hasBorrows = Bool.false → τ₀.nestedMutInnerDataTysAtDag r = [] := by
      intro τ₀ ht
      induction τ₀ with
      | pair τa τb iha ihb =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
        simp [Ty.nestedMutInnerDataTysAtDag, iha ht.1, ihb ht.2]
      | refMut _ _ => simp [Ty.hasBorrows] at ht
      | _ => rfl
    rw [h1 hnb, h2 hnb, List.filterMap_nil]
  | _, _, _, .pair h₀ h₁ => by
    simp [llbcDagPendingLoansAt, Ty.nestedMutInnerDataTysAtDag, List.filterMap_append,
      llbcDagPendingLoansAt_filterMap_giveBackDataTyDag h₀,
      llbcDagPendingLoansAt_filterMap_giveBackDataTyDag h₁]
  | .refMut ρ' τ_in, .borrowMut _ _, _, .mut _ _
  | .refMut ρ' τ_in, .borrowMut _ _, _, .mutProj _ _ _ => by
    dsimp only [llbcDagPendingLoansAt, Ty.nestedMutInnerDataTysAtDag]
    by_cases hc : (ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r) = Bool.true
    · simp only [hc, ↓reduceIte]
      cases hgb : giveBackDataTyDag? [r] τ_in with
      | none => simp [hgb]
      | some dty => simp [hgb]
    · have hcf : (ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r) = Bool.false :=
        Bool.eq_false_iff.mpr hc
      simp [hcf]
  | _, _, _, .shr _ | _, _, _, .shrProj _ _ _ | _, _, _, .left _ _
  | _, _, _, .right _ _ | _, _, _, .adt _ _ _ _ => rfl

private theorem llbcDagPendingLoansListAt_filterMap_giveBackDataTyDag {r : RegionVar} :
    ∀ {ps : List (Var × Ty)} {vs : List LLBC.Val} {hvs : List DataVal},
      ps.length = vs.length → hvs.length = ps.length →
      List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) ps (vs.zip hvs) →
      (llbcDagPendingLoansListAt r ps vs).filterMap (fun p => giveBackDataTyDag? [r] p.2) =
        (ps.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)
  | [], [], [], _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, hl, hh, .cons htm₀ htm_tl => by
    simp only [llbcDagPendingLoansListAt, List.filterMap_append, List.map_cons, List.flatMap_cons,
      llbcDagPendingLoansAt_filterMap_giveBackDataTyDag htm₀,
      llbcDagPendingLoansListAt_filterMap_giveBackDataTyDag (Nat.succ.inj hl) (Nat.succ.inj hh) htm_tl]
  | [], _ :: _, _, hl, _, _ | _ :: _, [], _, hl, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, hh, _ | [], [], _ :: _, _, hh, _ => by simp at hh

private theorem outerParents_sum_eq_pendingBorrows_dag (fd : FunDecl) (r : RegionVar)
    {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    (hdag : ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []))
    (hwsDag : wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = Bool.true)
    (hr : r ∈ fd.nestedInnerRegionsDag)
    (htm_ret : TyMatchesLLBCDag fd.retTy v_ret_llbc hv_ret) :
    let outerOfDag := fd.outerRegionsOfInnerDag
    let outerParents := ((outerOfDag r).filter (fun ρ' => fd.regions.contains ρ')).map
      (fun ρ' => (ρ', (fd.dagOuterEdgeDataTysAt ρ' r).length))
    (outerParents.map Prod.snd).sum =
      ((llbcDagPendingBorrowsAt r fd.retTy v_ret_llbc).filterMap
        (fun p => giveBackDataTyDag? [r] p.2)).length := by
  intro outerOfDag outerParents
  have hne_of : ¬ (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] ∧ fd.outlives = []) := by
    simpa [FunDecl.nestedInnerRegionsDag, nestedInnerRegionsDagOf, List.flatMap_map] using hdag
  have huf := (wellShapedDagSig_unfold_ne hne_of hwsDag).2.2.2.2.2.1 r (by
    simpa [FunDecl.nestedInnerRegionsDag, nestedInnerRegionsDagOf, List.flatMap_map] using hr)
  have houter_eq : outerOfDag r = outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy r := by
    dsimp only [outerOfDag, FunDecl.outerRegionsOfInnerDag, outerRegionsOfInnerDag,
      outerRegionsOfInnerDagTys]
    simp [List.flatMap_map, Function.comp_def]
  have hsum_eq : (outerParents.map Prod.snd).sum =
      (((outerOfDag r).filter (fun ρ' => fd.regions.contains ρ')).flatMap
        (fun ρ' => fd.dagOuterEdgeDataTysAt ρ' r)).length := by
    dsimp only [outerParents]
    rw [List.map_map, Function.comp_def]
    induction ((outerOfDag r).filter (fun ρ' => fd.regions.contains ρ')) with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ih]
  rw [hsum_eq, houter_eq]
  have hch := congrArg List.length huf.2.1
  dsimp only [FunDecl.dagOuterEdgeDataTysAt]
  rw [hch, ← llbcDagPendingLoansAt_filterMap_giveBackDataTyDag (r := r) htm_ret]

private theorem llbcLoansAt_eq_nil_of_hasMutBorrows_false {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.hasMutBorrows = Bool.false → llbcLoansAt r τ v = []
  | .pair τ₀ τ₁, v, h => by
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    cases v with
    | pair v₀ v₁ =>
      simp [llbcLoansAt, llbcLoansAt_eq_nil_of_hasMutBorrows_false h.1,
        llbcLoansAt_eq_nil_of_hasMutBorrows_false h.2]
    | _ => rfl
  | .refMut _ _, _, h => by simp [Ty.hasMutBorrows] at h
  | .bool, v, _ | .int, v, _ | .unit, v, _ | .rawPtr _, v, _
  | .ref _ _, v, _ | .sum _ _, v, _ | .adt _, v, _ | .unsafeCell _, v, _ => by
    cases v <;> rfl

private theorem llbcBorrowsOutAtNested_eq_nil_of_hasMutBorrows_false_dag {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.hasMutBorrows = Bool.false → llbcBorrowsOutAtNested r τ v = []
  | .pair τ₀ τ₁, v, h => by
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    cases v with
    | pair v₀ v₁ =>
      simp [llbcBorrowsOutAtNested, llbcBorrowsOutAtNested_eq_nil_of_hasMutBorrows_false_dag h.1,
        llbcBorrowsOutAtNested_eq_nil_of_hasMutBorrows_false_dag h.2]
    | _ => rfl
  | .refMut _ _, _, h => by simp [Ty.hasMutBorrows] at h
  | .bool, v, _ | .int, v, _ | .unit, v, _ | .rawPtr _, v, _
  | .ref _ _, v, _ | .sum _ _, v, _ | .adt _, v, _ | .unsafeCell _, v, _ => by
    cases v <;> rfl

private theorem llbcBorrowsOutListAtNested_eq_nil_of_hasMutBorrows_false_dag {r : RegionVar} :
    ∀ {ps : List (Var × Ty)} {vs : List LLBC.Val},
      (∀ p ∈ ps, p.2.hasMutBorrows = Bool.false) →
      llbcBorrowsOutListAtNested r ps vs = []
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, v :: vs, hall => by
    simp only [llbcBorrowsOutListAtNested,
      llbcBorrowsOutAtNested_eq_nil_of_hasMutBorrows_false_dag (hall p (.head _)),
      llbcBorrowsOutListAtNested_eq_nil_of_hasMutBorrows_false_dag (fun q hq => hall q (.tail _ hq)),
      List.nil_append]

private theorem pipe_ext_filter_isPendingProjLoans
    {params : List (Var × Ty)} {A_ext A_out : RegionVar → List Val × List AbsProj}
    {P_ext P_out : RegionVar → List AbsProj} {paramVals : List Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
    (hb : InitParamsBundleDag params A_ext P_ext paramVals A_out P_out
      arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    (r : RegionVar) :
    (P_ext r ++ P_out r).filter AbsProj.isPendingProjLoans = P_ext r := by
  rw [hb.pipe_ext_eq r, hb.pipe_out_eq r, List.filter_append]
  have h1 : ((muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
      fun m => AbsProj.pendingProjLoans m.ℓ_ext m.τ [r]).filter AbsProj.isPendingProjLoans =
      (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
        fun m => AbsProj.pendingProjLoans m.ℓ_ext m.τ [r] := by
    rw [List.filter_eq_self]; intro p hp
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp; rfl
  have h2 : ((muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
      fun m => AbsProj.pendingProjBorrows m.ℓ_out m.τ [r]).filter AbsProj.isPendingProjLoans = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp; simp [AbsProj.isPendingProjLoans]
  rw [h1, h2, List.append_nil]

private theorem buildDagAbsList_congr_pipeProjs_dag (fd : FunDecl)
    (absIds pipeIds : List AbsId)
    (A_out_ret_main : RegionVar → List Val × List AbsProj)
    (A_ext : RegionVar → List Val × List AbsProj)
    (A_out_ret_pipe P_ext A_ext_pipe : RegionVar → List AbsProj)
    (pipeLinks : RegionVar → List InternalLink)
    (outlLinks : RegionVar × RegionVar → List InternalLink)
    (hpipe_ext : ∀ r ∈ fd.nestedInnerRegionsDag, A_ext_pipe r = P_ext r)
    (nps : Bool := Bool.false) :
    let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
      fd.outerRegionsOfInnerDag fd.outlives
    buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds
      fd.outerRegionsOfInnerDag fd.outlives
      (fun ρ => (pipeLinks ρ).flatMap InternalLink.pipeVals)
      (fun ρ => A_out_ret_pipe ρ ++ A_ext_pipe ρ ++ (pipeLinks ρ).flatMap (InternalLink.pipeProjs ρ))
      (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++
        (pipeLinks ρ).flatMap InternalLink.mainVals ++
        (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap InternalLink.mainVals) ++
        (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
          (fun rl => (outlLinks (ρ, rl)).flatMap InternalLink.pipeVals))
      (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++
        (pipeLinks ρ).flatMap (InternalLink.mainProjs ρ) ++
        (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap (InternalLink.mainProjs rs)) ++
        (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
          (fun rl => (outlLinks (ρ, rl)).flatMap (InternalLink.pipeProjs ρ)))
      (fun _ => []) (fun _ _ => []) (fun _ _ => []) nps =
    buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds
      fd.outerRegionsOfInnerDag fd.outlives
      (fun ρ => (pipeLinks ρ).flatMap InternalLink.pipeVals)
      (fun ρ => A_out_ret_pipe ρ ++ P_ext ρ ++ (pipeLinks ρ).flatMap (InternalLink.pipeProjs ρ))
      (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++
        (pipeLinks ρ).flatMap InternalLink.mainVals ++
        (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap InternalLink.mainVals) ++
        (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
          (fun rl => (outlLinks (ρ, rl)).flatMap InternalLink.pipeVals))
      (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++
        (pipeLinks ρ).flatMap (InternalLink.mainProjs ρ) ++
        (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap (InternalLink.mainProjs rs)) ++
        (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
          (fun rl => (outlLinks (ρ, rl)).flatMap (InternalLink.pipeProjs ρ)))
      (fun _ => []) (fun _ _ => []) (fun _ _ => []) nps := by
  intro outlChildren
  rw [buildDagAbsList_eq_flatMap_dag fd absIds pipeIds A_out_ret_main A_ext A_out_ret_pipe A_ext_pipe
    pipeLinks outlLinks nps,
    buildDagAbsList_eq_flatMap_dag fd absIds pipeIds A_out_ret_main A_ext A_out_ret_pipe P_ext
    pipeLinks outlLinks nps]
  have hgo : ∀ (rs : List RegionVar),
      (rs.flatMap fun r =>
        if fd.nestedInnerRegionsDag.contains r then
          [pipeRegAbsDag fd absIds pipeIds A_out_ret_pipe A_ext_pipe pipeLinks nps r,
           mainRegAbsDag fd absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks nps r]
        else [mainRegAbsDag fd absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks nps r]) =
      (rs.flatMap fun r =>
        if fd.nestedInnerRegionsDag.contains r then
          [pipeRegAbsDag fd absIds pipeIds A_out_ret_pipe P_ext pipeLinks nps r,
           mainRegAbsDag fd absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks nps r]
        else [mainRegAbsDag fd absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks nps r]) := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.flatMap_cons, ih]
      by_cases hc : fd.nestedInnerRegionsDag.contains r = Bool.true
      · have hpe := hpipe_ext r (List.contains_iff_mem.mp hc)
        simp only [hc, ↓reduceIte]
        congr 1; congr 1
        dsimp only [pipeRegAbsDag]
        rw [hpe]
      · have hnf := Bool.eq_false_iff.mpr hc
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
  exact hgo fd.regions

private theorem llbcDagRetMutProjSlotsAt_eq_nil_of_not_inner
    {regions : List RegionVar} {paramTys : List Ty} {retTy : Ty} {r : RegionVar}
    (hr_nni : r ∉ nestedInnerRegionsDagOf regions paramTys retTy) (hr_reg : r ∈ regions) :
    ∀ v, llbcDagRetMutProjSlotsAt r retTy v = [] := by
  have go_ty : ∀ (τ : Ty), (∀ ρ_in ∈ τ.collectNestedOuterRegionsDag r, False) →
      ∀ v, llbcDagParamMutSlotsAt r τ v = [] := by
    intro τ hno v
    induction τ generalizing v with
    | pair τ₀ τ₁ ih₀ ih₁ =>
      cases v with
      | pair v₀ v₁ =>
        simp only [llbcDagParamMutSlotsAt, List.append_eq_nil_iff]
        exact ⟨ih₀ (fun ρ hρ => hno ρ (by simp [Ty.collectNestedOuterRegionsDag, hρ])) v₀,
          ih₁ (fun ρ hρ => hno ρ (by simp [Ty.collectNestedOuterRegionsDag, hρ])) v₁⟩
      | _ => rfl
    | refMut ρ' τ_in =>
      cases v with
      | borrowMut _ _ =>
        dsimp only [llbcDagParamMutSlotsAt]
        by_cases hc : (ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r) = Bool.true
        · exfalso
          simp only [Bool.and_eq_true] at hc
          exact hno ρ' (by simp [Ty.collectNestedOuterRegionsDag, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2])
        · have hcf : (ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r) = Bool.false :=
            Bool.eq_false_iff.mpr hc
          simp [hcf]
      | _ => rfl
    | _ => cases v <;> rfl
  have hno_outer : outerRegionsOfInnerDagTys paramTys retTy r = [] := by
    cases hne : outerRegionsOfInnerDagTys paramTys retTy r with
    | nil => rfl
    | cons x xs =>
      exfalso
      apply hr_nni
      refine List.mem_filter.mpr ⟨hr_reg, ?_⟩
      have hne' : outerRegionsOfInnerDag (paramTys.map (fun τ => ("", τ))) retTy r = x :: xs := by
        simpa [outerRegionsOfInnerDag, outerRegionsOfInnerDagTys, List.flatMap_map] using hne
      simp [isNestedInnerRegionDag, hne']
  dsimp only [outerRegionsOfInnerDagTys] at hno_outer
  have hemp : (paramTys.flatMap (Ty.collectNestedOuterRegionsDag r) ++
      retTy.collectNestedOuterRegionsDag r) = [] := by
    cases hxs : (paramTys.flatMap (Ty.collectNestedOuterRegionsDag r) ++
        retTy.collectNestedOuterRegionsDag r) with
    | nil => rfl
    | cons x xs =>
      simp [outerRegionsOfInnerDag, List.flatMap_map, hxs] at hno_outer
      simp [List.eraseDups_cons] at hno_outer
  have hr_nil := (List.append_eq_nil_iff.mp hemp).2
  exact fun v => go_ty retTy (fun ρ hρ => by rw [hr_nil] at hρ; cases hρ) v

private theorem concreteChildEdgesIn_emp {GF : BundledGFunctors} (r : RegionVar) :
    ∀ (edges : List (RegionVar × Nat)),
      (edges.map Prod.snd).sum = 0 →
      (⊢@{IProp GF} concreteChildEdgesIn (fun _ _ _ => iprop(emp)) r edges [])
  | [], _ => by dsimp only [concreteChildEdgesIn]; ipureintro; trivial
  | (ρ, n) :: rest, hsum => by
    simp only [List.map_cons, List.sum_cons] at hsum
    have hn : n = 0 := by omega
    subst hn
    simp only [concreteChildEdgesIn, List.length_nil, Nat.le_refl, ↓reduceIte, List.drop_zero]
    isplitl []
    · ipureintro; trivial
    · iapply (concreteChildEdgesIn_emp r rest (by omega))

private theorem concreteChildEdgesOut_emp {GF : BundledGFunctors} (r : RegionVar) :
    ∀ (edges : List (RegionVar × Nat)),
      (edges.map Prod.snd).sum = 0 →
      (⊢@{IProp GF} concreteChildEdgesOut (fun _ _ _ => iprop(emp)) r edges [])
  | [], _ => by dsimp only [concreteChildEdgesOut]; ipureintro; trivial
  | (ρ, n) :: rest, hsum => by
    simp only [List.map_cons, List.sum_cons] at hsum
    have hn : n = 0 := by omega
    subst hn
    simp only [concreteChildEdgesOut, List.length_nil, Nat.le_refl, ↓reduceIte, List.drop_zero]
    isplitl []
    · ipureintro; trivial
    · iapply (concreteChildEdgesOut_emp r rest (by omega))

private theorem concreteAbsInterpDagPipeG_mono_pureShr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {pendingLoansIn : List (LLBC.Loan × Ty)}
    {outerParents : List (RegionVar × Nat)} {pendingBorrowsOut : List (LLBC.Loan × Ty)}
    {remTysLen : Nat} {v_back : BackClosure Eff} {pureShr targetPure : Bool}
    (hpure : targetPure = Bool.true → pureShr = Bool.true) :
    ConcreteAbsInterpDagPipeG (GF := GF) γt E resBor resLoan remAbs outerChildEdge
        remAbsShr outerChildEdgeShr r pendingLoansIn outerParents pendingBorrowsOut remTysLen v_back pureShr ⊢
      ConcreteAbsInterpDagPipeG γt E resBor resLoan remAbs outerChildEdge
        remAbsShr outerChildEdgeShr r pendingLoansIn outerParents pendingBorrowsOut remTysLen v_back targetPure := by
  dsimp only [ConcreteAbsInterpDagPipeG]
  iintro H
  isplit
  · iintro %ht Hpin_shr Hchild_shr
    ihave Hl := BI.and_elim_l $$ H
    ihave Hl1 := Hl $$ []
    · ipureintro; exact hpure ht
    ihave Hl2 := Hl1 $$ Hpin_shr Hchild_shr
    iexact Hl2
  · iintro %pipeIns %Φ_fail %Ψ %hlen Hwp Hpend Hchild Hchild_shr
    ihave Hr := BI.and_elim_r $$ H
    ihave Hr1 := Hr $$ %pipeIns %Φ_fail %Ψ []
    · ipureintro; exact hlen
    ihave Hr2 := Hr1 $$ Hwp Hpend Hchild Hchild_shr
    iexact Hr2

private theorem concreteAbsInterpDagMainG_mono_pureShr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {outlEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {outlEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {isInner : Bool}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {remPipeLen : Nat} {outlInEdges : List (RegionVar × Nat)}
    {borrowsOut : List (LLBC.Loan × Ty)} {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {nestOutTargets outlOutTargets : List (RegionVar × Nat)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {v_back : BackClosure Eff} {pureShr targetPure : Bool}
    (hpure : targetPure = Bool.true → pureShr = Bool.true) :
    ConcreteAbsInterpDagMainG (GF := GF) γt E resBor resLoan remAbs outerChildEdge outlEdge
        remAbsShr outerChildEdgeShr outlEdgeShr r isInner loansIn projMutIn projShrIn remPipeLen
        outlInEdges borrowsOut projMutOut projShrOut nestOutTargets outlOutTargets shrIn shrOut
        v_back pureShr ⊢
      ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs outerChildEdge outlEdge
        remAbsShr outerChildEdgeShr outlEdgeShr r isInner loansIn projMutIn projShrIn remPipeLen
        outlInEdges borrowsOut projMutOut projShrOut nestOutTargets outlOutTargets shrIn shrOut
        v_back targetPure := by
  dsimp only [ConcreteAbsInterpDagMainG]
  iintro H
  isplit
  · iintro %ht Hraw Hps Hrem Houtl
    ihave Hl := BI.and_elim_l $$ H
    ihave Hl1 := Hl $$ []
    · ipureintro; exact hpure ht
    ihave Hl2 := Hl1 $$ Hraw Hps Hrem Houtl
    iexact Hl2
  · iintro %mainIns %nestedIns %Φ_fail %Ψ %hlen Hwp Hmut Hpmut Hrem Hrem_shr Houtl_in Houtl_shr Hraw Hps
    ihave Hr := BI.and_elim_r $$ H
    ihave Hr1 := Hr $$ %mainIns %nestedIns %Φ_fail %Ψ []
    · ipureintro; exact hlen
    ihave Hr2 := Hr1 $$ Hwp Hmut Hpmut Hrem Hrem_shr Houtl_in Houtl_shr Hraw Hps
    iexact Hr2

private theorem concreteAbsInterpDagMainG_unitBack_of_noMut {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {outlEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {outlEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {projShrIn projShrOut : List (Ty × LLBC.Val)}
    {outlInEdges outlOutTargets : List (RegionVar × Nat)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {v_back : BackClosure Eff} {targetPure : Bool}
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true)
    (hin_sum : (outlInEdges.map Prod.snd).sum = 0)
    (hout_sum : (outlOutTargets.map Prod.snd).sum = 0) :
    ConcreteAbsInterpDagMainG (GF := GF) γt E resBor resLoan remAbs outerChildEdge outlEdge
        remAbsShr outerChildEdgeShr outlEdgeShr r Bool.false [] [] projShrIn 0
        outlInEdges [] [] projShrOut [] outlOutTargets shrIn shrOut
        v_back (LeanDev.ITree.Iris.pureShrM GF Eff) ⊢
      ConcreteAbsInterpDagMainG (GF := GF) (Eff := Eff) γt E resBor resLoan
        (fun _ _ => iprop(emp)) (fun _ _ _ => iprop(emp)) (fun _ _ _ => iprop(emp))
        remAbsShr outerChildEdgeShr outlEdgeShr r Bool.false [] [] projShrIn 0
        outlInEdges [] [] projShrOut [] outlOutTargets shrIn shrOut
        (unitBackITreeNested (Eff := Eff)) targetPure := by
  dsimp only [ConcreteAbsInterpDagMainG]
  iintro H
  isplit
  · iintro _ Hraw Hps Hrem Houtl
    ihave Hl := BI.and_elim_l $$ H
    ihave Hl1 := Hl $$ []
    · ipureintro; exact hpure
    ihave Hl2 := Hl1 $$ Hraw Hps Hrem Houtl
    iexact Hl2
  · iintro %mainIns %nestedIns %Φ_fail %Ψ %hlen Hwp Hmut _ _ _ _ Houtl_shr Hraw Hps
    have hmain_len0 : mainIns.length = 0 := by simpa [hin_sum] using hlen
    have hmain_nil : mainIns = [] := List.eq_nil_of_length_eq_zero hmain_len0
    subst hmain_nil
    cases nestedIns with
    | cons _ _ =>
      iexfalso
      irevert Hmut; simp only [List.length_nil, List.take_nil]; dsimp only [absMutLoanInputsNested]; iintro Hmut; iexact Hmut
    | nil =>
      ihave Hl := BI.and_elim_l $$ H
      ihave Hl1 := Hl $$ []
      · ipureintro; exact hpure
      ihave Hl2 := Hl1 $$ Hraw Hps [] Houtl_shr
      · simp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
      imod Hl2 with ⟨Hraw', Hps', Hnest_shr, Houtl_shr'⟩
      irevert Hwp
      dsimp only [unitBackITreeNested, LeanDev.ITree.Iris.wpMWithFail]
      rw [LeanDev.ITree.Iris.wpWithFail_ret]
      iintro HΨ_upd
      imod HΨ_upd with HΨ
      imodintro
      iexists []
      simp only [List.length_nil, List.take_nil, List.drop_nil, List.map_nil, List.sum_nil, Nat.add_zero]
      isplitl []; · ipureintro; simp [hout_sum]
      isplitl [HΨ]; · iexact HΨ
      isplitl []; · dsimp only [concreteAbsMutOutputsDag]; ipureintro; trivial
      isplitl []; · dsimp only [concreteProjMut]; ipureintro; trivial
      isplitl []; · dsimp only [absNestedLoanResiduals]; ipureintro; trivial
      isplitl []; · dsimp only [concreteChildEdgesOut]; ipureintro; trivial
      isplitl [Hnest_shr]; · iexact Hnest_shr
      isplitl []
      · iapply (concreteChildEdgesOut_emp r outlOutTargets hout_sum)
      isplitl [Houtl_shr']; · iexact Houtl_shr'
      isplitl [Hraw']; · iexact Hraw'
      · iexact Hps'

private theorem funSpecPreBodyNested_extract_dag {hlc : HasLC} {γt : LLBC.ThreadId}
    {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {prog : Prog} {fnEnv : FnEnv Eff}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hflat_f : i.fd.isStage1aFlatSig = Bool.false)
    (hnot1b : i.fd.isStage1bNested2Sig = Bool.false) :
    funSpecPreBodyNested γt E fnEnv i ⊢
      funSpecPreBodyNested γt E fnEnv i ∗
        ⌜i.arg_llbcs.length = i.fd.params.length ∧
          i.arg_hvs.length = i.fd.params.length ∧
          wellShapedDagSig i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy i.fd.outlives = Bool.true ∧
          List.Forall₂ (fun p v_hv => TyMatchesLLBCDag p.2 v_hv.1 v_hv.2)
            i.fd.params (i.arg_llbcs.zip i.arg_hvs) ∧
          ShrTokMatch i.shrArgs ((i.fd.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
            fun q => llbcShrLeavesDag q.1.2 q.2.1 q.2.2)⌝ := by
  dsimp only [funSpecPreBodyNested]
  iintro ⟨%f_sem, %⟨hfn, hll, hlh, hws_raw, htm_raw, hsm_raw⟩, Hown, Hshr, Hwp⟩
  have hws : wellShapedDagSig i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy i.fd.outlives = Bool.true := by
    simpa [hflat_f, hnot1b] using hws_raw
  have htm : List.Forall₂ (fun p v_hv => TyMatchesLLBCDag p.2 v_hv.1 v_hv.2)
      i.fd.params (i.arg_llbcs.zip i.arg_hvs) := by
    simpa [hflat_f, hnot1b] using htm_raw
  have hsm : ShrTokMatch i.shrArgs ((i.fd.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
      fun q => llbcShrLeavesDag q.1.2 q.2.1 q.2.2) := by
    simpa [hflat_f, hnot1b] using hsm_raw
  isplitl [Hown Hshr Hwp]
  · iexists f_sem
    isplitl []; · ipureintro; exact ⟨hfn, hll, hlh, hws_raw, htm_raw, hsm_raw⟩
    isplitl [Hown]; · iexact Hown
    isplitl [Hshr]; · iexact Hshr
    · iexact Hwp
  · ipureintro; exact ⟨hll, hlh, hws, htm, hsm⟩

private theorem initExternDag_vals_mem_allRegions_dag {Ω : State} :
    ∀ {τ : Ty} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      InitExternDag Ω τ A P → ∀ {r : RegionVar} {w : Val}, w ∈ (A r).1 → r ∈ τ.allRegions
  | _, _, _, .symbolic _, _, _, hw => by cases hw
  | _, _, _, .pair h₀ h₁ _ _, r, w, hw => by
    rcases List.mem_append.mp hw with h | h
    · exact List.mem_append_left _ (initExternDag_vals_mem_allRegions_dag h₀ h)
    · exact List.mem_append_right _ (initExternDag_vals_mem_allRegions_dag h₁ h)
  | _, _, _, .shared (ρ := ρ) _ _, r, w, hw => by
    by_cases h : r = ρ
    · subst h; simp [Ty.allRegions]
    · simp [beq_false_of_ne h] at hw
  | _, _, _, .sharedOpaque (ρ := ρ) _ _ _ _ _, r, w, hw => by
    by_cases h : r = ρ
    · subst h; simp [Ty.allRegions]
    · simp [beq_false_of_ne h] at hw
  | _, _, _, .sharedUnfold (ρ := ρ) _ _ _ hin _, r, w, hw => by
    simp only [Ty.allRegions, List.mem_cons]
    rcases List.mem_append.mp hw with hhd | htl
    · by_cases h : r = ρ
      · exact .inl h
      · simp [beq_false_of_ne h] at hhd
    · exact .inr (initExternDag_vals_mem_allRegions_dag hin htl)
  | _, _, _, .«mut» (ρ := ρ) _ _, r, w, hw => by
    by_cases h : r = ρ
    · subst h; simp [Ty.allRegions]
    · simp [beq_false_of_ne h] at hw
  | _, _, _, .refMutNested (ρ' := ρ') _ _ _ _ _ _, r, w, hw => by
    by_cases h : r = ρ'
    · subst h; simp [Ty.allRegions]
    · simp [beq_false_of_ne h] at hw
  | _, _, _, .symProj (τ := τ) _ _ _ _ _, r, w, hw => by
    by_cases h : τ.containsRegion r = Bool.true <;> simp [h] at hw

private theorem initExternDagList_vals_mem_allRegions_dag {Ω : State} :
    ∀ {τs : List Ty} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      InitExternDagList Ω τs A P →
      ∀ {r : RegionVar} {w : Val}, w ∈ (A r).1 → ∃ τ ∈ τs, r ∈ τ.allRegions
  | [], _, _, .nil, _, _, hw => by cases hw
  | _ :: _, _, _, .cons hh ht _ _, r, w, hw => by
    rcases List.mem_append.mp hw with h0 | h1
    · exact ⟨_, .head _, initExternDag_vals_mem_allRegions_dag hh h0⟩
    · obtain ⟨τ, hτ, hr⟩ := initExternDagList_vals_mem_allRegions_dag ht h1
      exact ⟨τ, .tail _ hτ, hr⟩

private theorem muts_map_ℓ_pl_perm_of_agree {R : List RegionVar} (hndR : R.Nodup)
    {ms₁ ms₂ : List InitMutLeaf}
    (h1 : ∀ m ∈ ms₁, m.ρ ∈ R) (h2 : ∀ m ∈ ms₂, m.ρ ∈ R)
    (heq : ∀ r, (ms₁.filter fun m => m.ρ == r).map (fun m => (m.ℓ_pl, m.τ)) =
      (ms₂.filter fun m => m.ρ == r).map (fun m => (m.ℓ_pl, m.τ))) :
    (ms₁.map InitMutLeaf.ℓ_pl).Perm (ms₂.map InitMutLeaf.ℓ_pl) := by
  have perm_split : ∀ (rs : List RegionVar) (ms : List InitMutLeaf), rs.Nodup →
      (∀ m ∈ ms, m.ρ ∈ rs) → ms.Perm (rs.flatMap fun r => ms.filter fun m => m.ρ == r) := by
    intro rs
    induction rs with
    | nil =>
      intro ms _ hcov
      cases ms with
      | nil => exact .nil
      | cons m _ => cases hcov m (.head _)
    | cons r rs ih =>
      intro ms hndr hcov
      obtain ⟨hnr, hndr'⟩ := List.nodup_cons.mp hndr
      have ih' := ih (ms.filter fun m => !(m.ρ == r)) hndr' (fun m hm => by
        obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hm
        rcases List.mem_cons.mp (hcov m hm1) with rfl | hm'
        · simp at hm2
        · exact hm')
      have hflt_eq : ∀ rs' : List RegionVar, (∀ r' ∈ rs', r' ≠ r) →
          (rs'.flatMap fun r' => (ms.filter fun m => !(m.ρ == r)).filter fun m => m.ρ == r') =
            rs'.flatMap fun r' => ms.filter fun m => m.ρ == r' := by
        intro rs' hrs'
        induction rs' with
        | nil => rfl
        | cons r' rt ihr =>
          simp only [List.flatMap_cons]
          congr 1
          · rw [List.filter_filter]
            refine List.filter_congr fun m _ => ?_
            have hne := hrs' r' (.head _)
            cases hc : (m.ρ == r') with
            | false => simp
            | true => simp [beq_iff_eq.mp hc, hne]
          · exact ihr fun q hq => hrs' q (.tail _ hq)
      rw [hflt_eq rs fun r' hr' heq' => hnr (heq' ▸ hr')] at ih'
      have hsplit_one : ∀ (p : InitMutLeaf → Bool) (xs : List InitMutLeaf),
          xs.Perm (xs.filter p ++ xs.filter fun x => !p x) := by
        intro p xs
        induction xs with
        | nil => exact .nil
        | cons x xs ixs =>
          by_cases hx : p x = Bool.true
          · simp only [List.filter_cons, hx, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
            exact ixs.cons x
          · have hxf := Bool.eq_false_iff.mpr hx
            simp only [List.filter_cons, hxf, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
            exact (ixs.cons x).trans List.perm_middle.symm
      exact (hsplit_one (fun m => m.ρ == r) ms).trans (List.Perm.append_left _ ih')
  have hp1 := (perm_split R ms₁ hndR h1).map InitMutLeaf.ℓ_pl
  have hp2 := (perm_split R ms₂ hndR h2).map InitMutLeaf.ℓ_pl
  have heq_map : (R.flatMap fun r => ms₁.filter fun m => m.ρ == r).map InitMutLeaf.ℓ_pl =
      (R.flatMap fun r => ms₂.filter fun m => m.ρ == r).map InitMutLeaf.ℓ_pl := by
    simp only [List.map_flatMap]
    congr 1; funext r
    have h1r := congrArg (List.map Prod.fst) (heq r)
    simpa [List.map_map, Function.comp_def] using h1r
  rw [heq_map] at hp1
  exact hp1.trans hp2.symm

end DagFinalHelpers

/-! ## Section 2: `mkDag_regions_extract` & `finalSymDag_exit_to_funSpecPostNested` -/

section DagFinalExtract

private theorem fd_nestedInnerRegionsDag_eq (fd : FunDecl) :
    fd.nestedInnerRegionsDag =
      nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy := by
  dsimp only [FunDecl.nestedInnerRegionsDag, nestedInnerRegionsDagOf]

private theorem fd_outerRegionsOfInnerDag_eq (fd : FunDecl) :
    fd.outerRegionsOfInnerDag =
      outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy := by
  funext r
  dsimp only [FunDecl.outerRegionsOfInnerDag, outerRegionsOfInnerDag, outerRegionsOfInnerDagTys]
  simp [List.flatMap_map, Function.comp_def]

private theorem projOutputDag_vals_mem_allRegions {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      ProjOutputDag Ω τ v A P → ∀ {r : RegionVar} {w : Val}, w ∈ (A r).1 → r ∈ τ.allRegions
  | _, _, _, _, .symbolic _ _, _, _, hw => by cases hw
  | _, _, _, _, .pair h₀ h₁ _, r, w, hw => by
    rcases List.mem_append.mp hw with hw0 | hw1
    · exact List.mem_append_left _ (projOutputDag_vals_mem_allRegions h₀ hw0)
    · exact List.mem_append_right _ (projOutputDag_vals_mem_allRegions h₁ hw1)
  | _, _, _, _, .shared (ρ := ρ) _ _ _ _ _, r, w, hw => by
    dsimp only at hw
    by_cases h : r = ρ
    · subst h; simp [Ty.allRegions]
    · have hf : (r == ρ) = Bool.false := beq_false_of_ne h
      simp [hf] at hw
  | _, _, _, _, .sharedUnfold (ρ := ρ) _ _ _ hin _, r, w, hw => by
    simp only [Ty.allRegions, List.mem_cons]
    rcases List.mem_append.mp hw with hhd | htl
    · by_cases h : r = ρ
      · exact .inl h
      · have hf : (r == ρ) = Bool.false := beq_false_of_ne h
        simp [hf] at hhd
    · exact .inr (projOutputDag_vals_mem_allRegions hin htl)
  | _, _, _, _, .mut (ρ := ρ) _ _ _, r, w, hw => by
    dsimp only at hw
    by_cases h : r = ρ
    · subst h; simp [Ty.allRegions]
    · have hf : (r == ρ) = Bool.false := beq_false_of_ne h
      simp [hf] at hw
  | _, _, _, _, .refMutNested (ρ' := ρ') _ _ _ _ _ _, r, w, hw => by
    dsimp only at hw
    by_cases h : r = ρ'
    · subst h; simp [Ty.allRegions]
    · have hf : (r == ρ') = Bool.false := beq_false_of_ne h
      simp [hf] at hw
  | _, _, _, _, .symProj (τ := τ) _ _ _ _ _, r, w, hw => by
    dsimp only at hw
    by_cases h : τ.containsRegion r = Bool.true <;> simp [h] at hw

private theorem outlivesChildrenFor_mem_regions
    {regions nestedInner : List RegionVar} {outerOf : RegionVar → List RegionVar}
    {outlives : List (RegionVar × RegionVar)} {r_long rs : RegionVar}
    (hrs : rs ∈ outlivesChildrenFor regions nestedInner outerOf outlives r_long) :
    rs ∈ regions := by
  dsimp only [outlivesChildrenFor] at hrs
  have hm := List.mem_eraseDups.mp hrs
  obtain ⟨⟨rl, rs'⟩, _, hf⟩ := List.mem_filterMap.mp hm
  by_cases hc : (rl == r_long && regions.contains rs' && rs' != r_long &&
      !(nestedInner.contains r_long && (outerOf r_long).contains rs')) = Bool.true
  · simp only [hc, ↓reduceIte, Option.some.injEq] at hf
    subst hf
    simp only [Bool.and_eq_true] at hc
    exact List.contains_iff_mem.mp hc.1.1.2
  · have hcf : (rl == r_long && regions.contains rs' && rs' != r_long &&
        !(nestedInner.contains r_long && (outerOf r_long).contains rs')) = Bool.false :=
      Bool.eq_false_iff.mpr hc
    rw [hcf] at hf
    simp at hf

private theorem ownAbsEntryNested_extract_qreq_dom_final {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)} :
    OwnAbsEntryNested (GF := GF) (Eff := Eff) γt M L S S_sym ρ ctx q_req f_out A
        extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A
        extraOuts extraIn extraShrOuts extraShrIn ∗
      ⌜∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true⌝ :=
  ownAbsEntryNested_extract_qreq_dom_static

private theorem edgeOutTysFor_eq_nil_of_all_empty_final {A : RegionAbs}
    (hall : ∀ p ∈ A.edgeOutTys, p.2 = []) (cid : AbsId) : A.edgeOutTysFor cid = [] := by
  dsimp only [RegionAbs.edgeOutTysFor]
  cases hf : A.edgeOutTys.find? (fun p => p.1 == cid) with
  | none => rfl
  | some p => exact hall p (List.mem_of_find?_eq_some hf)

private theorem dag_regions_split_bundle {hlc : HasLC} {GF : BundledGFunctors}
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
    {A_out_ret_main : RegionVar → List Val × List AbsProj}
    {A_out_ret_pipe : RegionVar → List AbsProj}
    {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts_ret : List RetMutLeaf} {shrs_ret : List RetShrLeaf} {symBs_ret : List FnRetSymBLeafDag}
    {pipeLinks : RegionVar → List InternalLink}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {A_sig : List RegionAbs} {v_out : Val} {Ω' Ω₁_st : State}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool : FracMap} {ls_pool : List Loan}
    (hret' : ProjOutputDag Ω' fd_sym.retTy v_out A_out_ret_main A_out_ret_pipe)
    (hlen_abs : absIds.length = fd_sym.regions.length)
    (hnodupReg : fd_sym.regions.Nodup)
    (hnodupAll : (absIds ++ pipeIds).Nodup)
    (hnoStaticReg : fd_sym.regions.contains staticRegion = Bool.false)
    (hb_ret : RetProjBundleDag L S S_sym fd_sym.retTy A_out_ret_main A_out_ret_pipe v_ret_llbc hv_ret
      (retShrEnvFold shrs_ret) FracMap.empty shrRets muts_ret shrs_ret symBs_ret)
    (hb_p : InitParamsBundleDag fd_sym.params A_ext P_ext paramVals A_out_params P_out_params
      arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    {noPureShr : Bool}
    (hA_sig : A_sig =
      let outlChildren := outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag
        fd_sym.outerRegionsOfInnerDag fd_sym.outlives
      buildDagAbsList fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds
        fd_sym.outerRegionsOfInnerDag fd_sym.outlives
        (fun ρ => (pipeLinks ρ).flatMap InternalLink.pipeVals)
        (fun ρ => A_out_ret_pipe ρ ++ P_ext ρ ++ (pipeLinks ρ).flatMap (InternalLink.pipeProjs ρ))
        (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++
          (pipeLinks ρ).flatMap InternalLink.mainVals ++
          (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap InternalLink.mainVals) ++
          (fd_sym.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun rl => (outlLinks (ρ, rl)).flatMap InternalLink.pipeVals))
        (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++
          (pipeLinks ρ).flatMap (InternalLink.mainProjs ρ) ++
          (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap (InternalLink.mainProjs rs)) ++
          (fd_sym.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun rl => (outlLinks (ρ, rl)).flatMap (InternalLink.pipeProjs ρ)))
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) noPureShr)
    (habs_nd : (A_sig.map RegionAbs.absId).Nodup)
    (hqt : ∀ ℓ q, shrExtFullFold paramShrs.flatten ℓ = some q →
      Ω₁_st.containsBorrowShrRes ℓ ∧
      ¬ Ω₁_st.containsLoanShr ℓ ∧
      optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ)) = some q)
    (hls_pool_nd : ls_pool.Nodup)
    (hls_pool_cov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hnd_ext : (paramShrs.flatten.map InitShrLeaf.ℓ_ext).Nodup)
    (hfout_dom : ∀ A ∈ A_sig, ∀ ℓ, (fracsAbsOut A.absId ℓ).isSome = A.containsTopBorrowShrRes ℓ)
    (hreq : ∀ ℓ, ∀ A ∈ A_sig, A.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsAbsReq A.absId ℓ)
        (optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ))))
    (hA_ret_mem : ∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 →
      ∃ A ∈ Ω₁_st.abs, .loanShr ℓ v ∈ A.vals) :
    OwnAbsListNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ fracsAbsReq fracsAbsOut A_sig
        (edgesExtraOuts edges) (edgesExtraIns edges)
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ∗
      shrTokBag γt L S f_pool ls_pool ⊢
      ⌜(∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs.flatten, e_i.ρ ≠ staticRegion → e_r.ℓ_ret ≠ e_i.ℓ_ext) ∧
        (∀ e ∈ paramShrs.flatten, e.ρ ≠ staticRegion → retShrFold shrs_ret e.ℓ_ext = none) ∧
        (∀ id_r r, (id_r, r) ∈ absIds.zip fd_sym.regions → ∀ e ∈ paramShrs.flatten, e.ρ = r →
          foldAbsFrac A_sig fracsAbsOut e.ℓ_ext = fracsAbsOut id_r e.ℓ_ext) ∧
        (∀ r_long ∈ fd_sym.regions,
          ∀ rs ∈ outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag
            fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long, rs ∈ fd_sym.regions) ∧
        (∀ r_long ∈ fd_sym.regions,
          (outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag
            fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long).Nodup)⌝ ∗
      ([∗list] p ∈ absIds.zip fd_sym.regions,
        ([∗list] A ∈ (if fd_sym.nestedInnerRegionsDag.contains p.2 then
            [pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe P_ext pipeLinks noPureShr p.2,
             mainRegAbsDag fd_sym absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks noPureShr p.2]
          else [mainRegAbsDag fd_sym absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks noPureShr p.2]),
          OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ (fracsAbsReq A.absId) (fracsAbsOut A.absId) A
            (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
            (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId)) ∗
        shrTokBag γt L S (regionPoolInFrac shrs_ret paramShrs.flatten fracsAbsReq f_pool p.2 p.1)
          (regionPoolInLs shrs_ret paramShrs.flatten p.2)) := by
  obtain ⟨hnd_abs, _, _⟩ := List.nodup_append.mp hnodupAll
  have hbuild_eq := buildDagAbsList_eq_flatMap_dag fd_sym absIds pipeIds
    A_out_ret_main A_ext A_out_ret_pipe P_ext pipeLinks outlLinks noPureShr
  have hA_main_mem : ∀ id_r r, (id_r, r) ∈ absIds.zip fd_sym.regions →
      ∃ A ∈ A_sig, A.absId = id_r ∧
        ∀ ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 → .loanShr ℓ v ∈ A.vals := by
    intro id_r r hzr
    have hr := (List.of_mem_zip hzr).2
    obtain ⟨k, hk, hzk⟩ := List.getElem_of_mem hzr
    have hk_r : k < fd_sym.regions.length := by simp [List.length_zip] at hk; omega
    have hk_a : k < absIds.length := by rw [hlen_abs]; exact hk_r
    rw [List.getElem_zip] at hzk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzk
    have hmem : mainRegAbsDag fd_sym absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks noPureShr
        (fd_sym.regions[k]'hk_r) ∈ A_sig := by
      rw [hA_sig, hbuild_eq]
      refine List.mem_flatMap.mpr ⟨fd_sym.regions[k]'hk_r, hr, ?_⟩
      by_cases hc : fd_sym.nestedInnerRegionsDag.contains (fd_sym.regions[k]'hk_r) = Bool.true
      · simp only [hc, ↓reduceIte]; exact .tail _ (.head _)
      · have hcf : fd_sym.nestedInnerRegionsDag.contains (fd_sym.regions[k]'hk_r) = Bool.false :=
          Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact .head _
    refine ⟨_, hmem, ?_, fun ℓ v hv => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hv)))⟩
    dsimp only [mainRegAbsDag]
    let _ := hret'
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
          ∃ w ∈ (A_out_ret_main r_b).1 ++ (A_ext r_b).1, w.containsTopBorrowShrRes ℓ = Bool.true) ∨
      (∀ ℓ, B.containsTopBorrowShrRes ℓ = Bool.false) := by
    intro B hB
    rw [hA_sig, hbuild_eq] at hB
    obtain ⟨r_b, hr_b, hBr⟩ := List.mem_flatMap.mp hB
    have hpipe_no_res : ∀ ℓ, (pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe P_ext
        pipeLinks noPureShr r_b).containsTopBorrowShrRes ℓ = Bool.false := by
      intro ℓ
      dsimp only [pipeRegAbsDag, RegionAbs.containsTopBorrowShrRes]
      rw [List.any_eq_false]
      intro w hw
      obtain ⟨l, _, hvl⟩ := List.mem_flatMap.mp hw
      cases l <;> simp [InternalLink.pipeVals] at hvl; cases hvl
      simp [Val.containsTopBorrowShrRes]
    obtain ⟨k, hk, hk_eq⟩ := List.getElem_of_mem hr_b
    have hk_a : k < absIds.length := by rw [hlen_abs]; exact hk
    have hzk : (absIds[k]'hk_a, r_b) ∈ absIds.zip fd_sym.regions := by
      rw [← hk_eq]; exact List.mem_iff_getElem.mpr ⟨k, by simp [List.length_zip, hlen_abs, hk], by simp [List.getElem_zip]⟩
    have hl : lookupDagAbsId? (absIds.zip fd_sym.regions) r_b = some (absIds[k]'hk_a) := by
      rw [← hk_eq]; exact lookupDagAbsId?_getElem hlen_abs hnodupReg hk
    by_cases hc : fd_sym.nestedInnerRegionsDag.contains r_b = Bool.true
    · simp only [hc, ↓reduceIte, List.mem_cons, List.not_mem_nil, _root_.or_false] at hBr
      rcases hBr with rfl | rfl
      · exact .inr hpipe_no_res
      · refine .inl ⟨absIds[k]'hk_a, r_b, hzk, ?_, fun ℓ hℓ => ?_⟩
        · dsimp only [mainRegAbsDag]; rw [hl]; rfl
        · dsimp only [mainRegAbsDag, RegionAbs.containsTopBorrowShrRes] at hℓ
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
    · have hcf : fd_sym.nestedInnerRegionsDag.contains r_b = Bool.false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hBr
      subst hBr
      refine .inl ⟨absIds[k]'hk_a, r_b, hzk, ?_, fun ℓ hℓ => ?_⟩
      · dsimp only [mainRegAbsDag]; rw [hl]; rfl
      · dsimp only [mainRegAbsDag, RegionAbs.containsTopBorrowShrRes] at hℓ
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
  have hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs.flatten, e_i.ρ ≠ staticRegion → e_r.ℓ_ret ≠ e_i.ℓ_ext := by
    intro e_r her e_i hei hne_i heq
    have hncls := (hqt e_i.ℓ_ext e_i.q.toShrFrac
      (shrExtFullFold_apply_uniq_ns hnd_ext e_i hei hne_i)).2.1
    have hw_m : Val.loanShr e_r.ℓ_ret e_r.v_in ∈ (A_out_ret_main e_r.ρ).1 :=
      (hb_ret.out_mem e_r.ρ (.loanShr e_r.ℓ_ret e_r.v_in)).mpr (.inl ⟨e_r, her, rfl, rfl⟩)
    obtain ⟨A, hA_m, hw_A⟩ := hA_ret_mem e_r.ρ e_r.ℓ_ret e_r.v_in hw_m
    apply hncls
    dsimp only [State.containsLoanShr]
    exact .inr ⟨A, hA_m, List.any_eq_true.mpr
      ⟨.loanShr e_r.ℓ_ret e_r.v_in, hw_A, by simp [Val.containsLoanShr, heq]⟩⟩
  obtain ⟨_, hrf_in, hfa_in⟩ := finalSymDag_absFrac_values hb_ret hnd_ext hext_shr_mem
    hlen_abs hnd_abs hnodupReg hnoStaticReg hdisj_ri habs_nd hfout_dom hB_shape
    (fun id_r r hz => let ⟨A, hA, hid, _⟩ := hA_main_mem id_r r hz; ⟨A, hA, hid⟩)
  have hws_outl_sub : ∀ r_long ∈ fd_sym.regions,
      ∀ rs ∈ outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag
        fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long, rs ∈ fd_sym.regions := fun _ _ rs hrs =>
    outlivesChildrenFor_mem_regions hrs
  have hnd_outl_in : ∀ r_long ∈ fd_sym.regions,
      (outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag
        fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long).Nodup := fun r_long _ =>
    outlivesChildrenFor_nodup _ _ _ _ r_long
  iintro ⟨Habs, Hpool⟩
  ihave Hpools := dag_shr_pool_split hls_pool_nd hls_pool_cov hb_ret hnd_ext hlen_abs hnd_abs
    hnodupReg hnoStaticReg habs_nd hA_main_mem hA_ret_mem hfout_dom hB_shape hext_shr_mem hreq hqt $$ Hpool
  have hmap_snd : (absIds.zip fd_sym.regions).map Prod.snd = fd_sym.regions :=
    List.map_snd_zip (Nat.le_of_eq hlen_abs.symm)
  have hmap_abs := BI.BigSepL.bigSepL_map (PROP := IProp GF) (l := absIds.zip fd_sym.regions) (f := Prod.snd)
    (Φ := fun _ r => [∗list] A ∈ (if fd_sym.nestedInnerRegionsDag.contains r then
        [pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe P_ext pipeLinks noPureShr r,
         mainRegAbsDag fd_sym absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks noPureShr r]
      else [mainRegAbsDag fd_sym absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks noPureShr r]),
      OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ (fracsAbsReq A.absId) (fracsAbsOut A.absId) A
        (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
        (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId))
  rw [hmap_snd] at hmap_abs
  ihave Habs' : [∗list] p ∈ absIds.zip fd_sym.regions,
      ([∗list] A ∈ (if fd_sym.nestedInnerRegionsDag.contains p.2 then
          [pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe P_ext pipeLinks noPureShr p.2,
           mainRegAbsDag fd_sym absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks noPureShr p.2]
        else [mainRegAbsDag fd_sym absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks noPureShr p.2]),
        OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ (fracsAbsReq A.absId) (fracsAbsOut A.absId) A
          (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
          (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId)) $$ [Habs]
  · irevert Habs; rw [hA_sig, hbuild_eq]
    unfold OwnAbsListNested
    rw [BI.BigSepL.bigSepL_flatMap, ← hmap_abs]
    iintro H; iexact H
  isplitl []
  · ipureintro; exact ⟨hdisj_ri, hrf_in, hfa_in, hws_outl_sub, hnd_outl_in⟩
  · iapply (bigSepL_sep_combine_dag _ _ (absIds.zip fd_sym.regions))
    isplitl [Habs']; · iexact Habs'
    · iexact Hpools

private theorem llbcLoansAt_static_hasBorrows_false :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.staticShapeOk = Bool.true →
      ∀ p ∈ llbcLoansAt staticRegion τ v, p.2.hasBorrows = Bool.false := by
  intro τ
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v hs p hp
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hs
    cases v with
    | pair v₀ v₁ => exact (List.mem_append.mp hp).elim (ih₀ hs.1 p) (ih₁ hs.2 p)
    | _ => cases hp
  | refMut ρ τ_in _ =>
    intro v hs p hp
    dsimp only [Ty.staticShapeOk] at hs
    cases v with
    | borrowMut ℓ _ =>
      dsimp only [llbcLoansAt] at hp
      by_cases hr : (ρ == staticRegion) = Bool.true
      · rw [hr] at hs hp
        simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hs
        simp only [↓reduceIte, List.mem_singleton] at hp
        subst hp; exact hs.1
      · have hrf : (ρ == staticRegion) = Bool.false := Bool.eq_false_iff.mpr hr
        rw [hrf] at hp; cases hp
    | _ => cases hp
  | _ => intro v _ _ hp; cases v <;> cases hp

private theorem mkDag_regions_extract {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₁ : SemEnv Eff} {ctx₁ : NestedResCtx GF}
    (hctx : UniversalNestedCtxWF ctx₁)
    {edges : List (HandoffEdge GF)} {fd_sym : FunDecl} {absIds pipeIds : List AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
    {A_out_ret_main : RegionVar → List Val × List AbsProj}
    {A_out_ret_pipe : RegionVar → List AbsProj}
    {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts_ret : List RetMutLeaf} {shrs_ret : List RetShrLeaf} {symBs_ret : List FnRetSymBLeafDag}
    {pipeLinks : RegionVar → List InternalLink}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {A_sig : List RegionAbs} {v_out : Val} {Ω' Ω₁_st : State}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool : FracMap} {ls_pool : List Loan}
    (hdag : ¬ (fd_sym.nestedInnerRegionsDag = [] ∧ fd_sym.outlives = []))
    (hwsDag : wellShapedDagSig fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy fd_sym.outlives = Bool.true)
    (hret' : ProjOutputDag Ω' fd_sym.retTy v_out A_out_ret_main A_out_ret_pipe)
    (hlen_abs : absIds.length = fd_sym.regions.length)
    (hlen_pipe : pipeIds.length = fd_sym.nestedInnerRegionsDag.length)
    (hnodupReg : fd_sym.regions.Nodup) (hnd_nest : fd_sym.nestedInnerRegionsDag.Nodup)
    (hnodupAll : (absIds ++ pipeIds).Nodup)
    (hnoStaticReg : fd_sym.regions.contains staticRegion = Bool.false)
    (hparamShape : (fd_sym.params.map Prod.snd).all Ty.staticShapeOk = Bool.true)
    (hlen_arg : fd_sym.params.length = arg_llbcs.length)
    (hlen_hvs : arg_hvs.length = fd_sym.params.length)
    (htm_ret : TyMatchesLLBCDag fd_sym.retTy v_ret_llbc hv_ret)
    (htm_args : List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) fd_sym.params (arg_llbcs.zip arg_hvs))
    (hext : InitExternDagList State.empty (fd_sym.params.map Prod.snd) A_ext P_ext)
    (hb_ret : RetProjBundleDag L S S_sym fd_sym.retTy A_out_ret_main A_out_ret_pipe v_ret_llbc hv_ret
      (retShrEnvFold shrs_ret) FracMap.empty shrRets muts_ret shrs_ret symBs_ret)
    (hb_p : InitParamsBundleDag fd_sym.params A_ext P_ext paramVals A_out_params P_out_params
      arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    (hnd_pl : (muts.map InitMutLeaf.ℓ_pl).Nodup)
    (hnd_ret_pl : (muts_ret.map fun m => L m.ℓ_ret).Nodup)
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
        (fun ρ => A_out_ret_pipe ρ ++ P_ext ρ ++ (pipeLinks ρ).flatMap (InternalLink.pipeProjs ρ))
        (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++
          (pipeLinks ρ).flatMap InternalLink.mainVals ++
          (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap InternalLink.mainVals) ++
          (fd_sym.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun rl => (outlLinks (ρ, rl)).flatMap InternalLink.pipeVals))
        (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++
          (pipeLinks ρ).flatMap (InternalLink.mainProjs ρ) ++
          (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap (InternalLink.mainProjs rs)) ++
          (fd_sym.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun rl => (outlLinks (ρ, rl)).flatMap (InternalLink.pipeProjs ρ)))
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee))
    (habs_nd : (A_sig.map RegionAbs.absId).Nodup)
    (hlinksValid : ∀ ρ ∈ fd_sym.nestedInnerRegionsDag, ∀ l ∈ pipeLinks ρ,
      fd_sym.hasNonStaticMutSignature = Bool.true ∨ (InternalLink.dataTy ρ l).isSome = Bool.true)
    (hlinkTys : ∀ ρ ∈ fd_sym.nestedInnerRegionsDag,
      (pipeLinks ρ).filterMap (InternalLink.dataTy ρ) = fd_sym.remSlotTysFor ρ)
    (houter_links : ∀ ρ, ρ ∉ fd_sym.nestedInnerRegionsDag → pipeLinks ρ = [])
    (hlinksOrder : ∀ ρ ∈ fd_sym.nestedInnerRegionsDag, InternalLink.mutBeforeSymProjDag (pipeLinks ρ) = Bool.true)
    (houtlLinksValid : ∀ r_long ∈ fd_sym.regions,
      ∀ r_short ∈ outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long,
        ∀ l ∈ outlLinks (r_short, r_long), (InternalLink.dataTy r_short l).isSome = Bool.true)
    (houtlLinkTys : ∀ r_long ∈ fd_sym.regions,
      ∀ r_short ∈ outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long,
        (outlLinks (r_short, r_long)).filterMap (InternalLink.dataTy r_short) = fd_sym.remEdgeSlotTysFor r_short r_long)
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
    (hnoMutRemEmpty : fd_sym.hasNonStaticMutSignature = Bool.false →
      fd_sym.remSlotTys = [] ∧ fd_sym.remEdgeSlotTys = [])
    (hedges : HandoffEdgesWF (fd_sym.finalSymState v_out A_sig) edges)
    (hchildTys : ∀ P ∈ A_sig,
      (ctx₁.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx₁.consumers P.absId ↔ ∃ C ∈ A_sig, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx₁.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      ctx₁.consumers P.absId = P.consumers)
    (hprojs_shr : ∀ A ∈ A_sig, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))
    (hS_sym_cov : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real)
    (hret_pmut : ∀ r hvs,
      (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc = [] ∨
        llbcDagRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc = []) →
      hvs.length =
        (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++
          llbcDagRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc).length →
      concreteProjMut (GF := GF) γt r
        (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++
          llbcDagRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc) hvs ⊢
        absProjMutInputs γt S_sym (A_out_ret_main r).2 hvs)
    (hret_pshr : ∀ r,
      rawShrTokBag (GF := GF) γt
          (shrTokAt r (symBs_ret.flatMap FnRetSymBLeafDag.shrRets)) ∗
        concreteProjShr γt r
          (adtShrSlotsAt r fd_sym.retTy v_ret_llbc ++
            llbcDagAdtShrSlotsAt r fd_sym.retTy v_ret_llbc) ⊢
        absProjShrInputs γt S_sym (A_out_ret_main r).2)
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
      Ω₁_st.containsBorrowShrRes ℓ ∧
      ¬ Ω₁_st.containsLoanShr ℓ ∧
      optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ)) = some q)
    (hls_pool_nd : ls_pool.Nodup)
    (hls_pool_cov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hnd_ext : (paramShrs.flatten.map InitShrLeaf.ℓ_ext).Nodup)
    (hfout_dom : ∀ A ∈ A_sig, ∀ ℓ, (fracsAbsOut A.absId ℓ).isSome = A.containsTopBorrowShrRes ℓ)
    (hreq : ∀ ℓ, ∀ A ∈ A_sig, A.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsAbsReq A.absId ℓ)
        (optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ))))
    (hA_ret_mem : ∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 →
      ∃ A ∈ Ω₁_st.abs, .loanShr ℓ v ∈ A.vals)
    (hnoPure : (!fd_sym.isPureShrCallee) = Bool.false)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true) :
    let Ω₁ := fd_sym.finalSymState v_out A_sig
    let nestedInnerDag := fd_sym.nestedInnerRegionsDag
    let outerOfDag := fd_sym.outerRegionsOfInnerDag
    let outlChildren := outlivesChildrenFor fd_sym.regions nestedInnerDag outerOfDag fd_sym.outlives
    OwnAbsListNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ fracsAbsReq fracsAbsOut A_sig
        (edgesExtraOuts edges) (edgesExtraIns edges)
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ∗
      shrTokBag γt L S f_pool ls_pool ⊢
      ∃ (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
        (backs : List (BackClosure Eff)),
        ⌜(∀ ℓ v shr, resBor ℓ v shr ⊢ resBor ℓ v shr ∗ resBor ℓ v shr) ∧
          backs.length = fd_sym.regions.length + nestedInnerDag.length ∧
          lookupBacksITree ρ₁ (A_sig.map RegionAbs.absId) = some backs ∧
          (adaptFinalBacksDag fd_sym Ω₁ (A_sig.map RegionAbs.absId) backs).length = backs.length⌝ ∗
        ([∗list] entry ∈ pairRegionsWithDagBacks fd_sym.regions nestedInnerDag
            (normalizeFinalBacksDag fd_sym
              (adaptFinalBacksDag fd_sym Ω₁ (A_sig.map RegionAbs.absId) backs)),
          let r := entry.1
          let outlInEdges := (outlChildren r).map
            (fun rs => (rs, (fd_sym.remEdgeSlotTysFor rs r).length))
          let nestOutTargets := (nestedInnerDag.filter (fun ρ_in => (outerOfDag ρ_in).contains r)).map
            (fun ρ_in => (ρ_in, (fd_sym.dagOuterEdgeDataTysAt r ρ_in).length))
          let outlOutTargets := (fd_sym.regions.filter (fun rl => (outlChildren rl).contains r)).map
            (fun rl => (rl, (fd_sym.remEdgeSlotTysFor r rl).length))
          if entry.2.1 then
            match entry.2.2 with
            | [b_pipe, b_main] =>
                let outerParents := ((outerOfDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).map
                  (fun ρ' => (ρ', (fd_sym.dagOuterEdgeDataTysAt ρ' r).length))
                iprop(ConcreteAbsInterpDagPipeG γt E
                  resBor (retResLoanPullback ctx₁ L muts_ret)
                  (dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks)
                  (retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                  (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                  (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                  r (llbcDagPendingLoansListAt r fd_sym.params arg_llbcs) outerParents
                  (llbcDagPendingBorrowsAt r fd_sym.retTy v_ret_llbc) (fd_sym.remSlotTysFor r).length
                  b_pipe (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature) ∗
                ConcreteAbsInterpDagMainG γt E
                  resBor (retResLoanPullback ctx₁ L muts_ret)
                  (dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks)
                  (retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                  (dagOutlEdge γt L S_sym ctx₁ edges fd_sym.regions absIds outlLinks)
                  (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                  (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                  (dagOutlEdgeShr ctx₁ edges fd_sym.regions absIds)
                  r Bool.true (llbcLoansAt r fd_sym.retTy v_ret_llbc)
                  (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++ llbcDagRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc)
                  (adtShrSlotsAt r fd_sym.retTy v_ret_llbc ++ llbcDagAdtShrSlotsAt r fd_sym.retTy v_ret_llbc)
                  (fd_sym.remSlotTysFor r).length outlInEdges
                  (llbcBorrowsOutListAtNested r fd_sym.params arg_llbcs)
                  (((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                    ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2))
                  ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++
                    llbcDagAdtShrSlotsAt r q.1.2 q.2)
                  nestOutTargets outlOutTargets (shrTokAt r shrRets) (shrTokAt r shrArgs)
                  b_main (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature))
            | _ => iprop(False)
          else
            match entry.2.2 with
            | [b_main] =>
                ConcreteAbsInterpDagMainG γt E
                  resBor (retResLoanPullback ctx₁ L muts_ret)
                  (dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks)
                  (retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                  (dagOutlEdge γt L S_sym ctx₁ edges fd_sym.regions absIds outlLinks)
                  (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                  (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                  (dagOutlEdgeShr ctx₁ edges fd_sym.regions absIds)
                  r Bool.false (llbcLoansAt r fd_sym.retTy v_ret_llbc)
                  (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc)
                  (adtShrSlotsAt r fd_sym.retTy v_ret_llbc)
                  0 outlInEdges
                  (llbcBorrowsOutListAtNested r fd_sym.params arg_llbcs)
                  ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
                  ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
                  nestOutTargets outlOutTargets (shrTokAt r shrRets) (shrTokAt r shrArgs)
                  b_main (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature)
            | _ => iprop(False)) := by
  intro Ω₁ nestedInnerDag outerOfDag outlChildren
  obtain ⟨hnd_abs, _, _⟩ := List.nodup_append.mp hnodupAll
  have hbuild_eq := buildDagAbsList_eq_flatMap_dag fd_sym absIds pipeIds
    A_out_ret_main A_ext A_out_ret_pipe P_ext pipeLinks outlLinks (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee)
  have hmap_snd : (absIds.zip fd_sym.regions).map Prod.snd = fd_sym.regions :=
    List.map_snd_zip (Nat.le_of_eq hlen_abs.symm)
  iintro ⟨Habs, Hpool⟩
  icases dag_regions_split_bundle hret' hlen_abs hnodupReg hnodupAll hnoStaticReg hb_ret hb_p hA_sig
    habs_nd hqt hls_pool_nd hls_pool_cov hnd_ext hfout_dom hreq hA_ret_mem $$ [Habs Hpool] with
    ⟨%⟨hdisj_ri, hrf_in, hfa_in, hws_outl_sub, hnd_outl_in⟩, Hcomb⟩
  · isplitl [Habs]; · iexact Habs
    · iexact Hpool
  have hpass1_gen :
      ∀ (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
        (_hpipe_fn : ∀ {r : RegionVar} (_hr : r ∈ fd_sym.regions)
          (_hni : fd_sym.nestedInnerRegionsDag.contains r = Bool.true),
          let id_p := (lookupDagAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) r).getD 0
          let outerParents := ((outerOfDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).map
            (fun ρ' => (ρ', (fd_sym.dagOuterEdgeDataTysAt ρ' r).length))
          OwnAbsEntryNested γt E L S S_sym ρ₁ ctx₁ FracMap.empty FracMap.empty
              (pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe P_ext pipeLinks (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) r)
              (edgesExtraOuts edges id_p) (edgesExtraIns edges id_p)
              (edgesExtraShrOuts edges id_p) (edgesExtraShrIns edges id_p) ⊢
            ∃ v_back, ⌜ρ₁.getBack id_p = some v_back⌝ ∗
              ConcreteAbsInterpDagPipeG γt E
                resBor (retResLoanPullback ctx₁ L muts_ret)
                (dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks)
                (retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                r (llbcDagPendingLoansListAt r fd_sym.params arg_llbcs) outerParents
                (llbcDagPendingBorrowsAt r fd_sym.retTy v_ret_llbc) (fd_sym.remSlotTysFor r).length
                (normalizeBackIn (fd_sym.pipeInDataTysDagAt r) fun ins => do
                  let outs ← v_back (List.take (fd_sym.pipeInPendLenDagAt r) ins)
                  return List.drop (fd_sym.remSlotTysFor r).length outs ++
                    List.take (fd_sym.remSlotTysFor r).length outs)
                (!(fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) && LeanDev.ITree.Iris.pureShrM GF Eff))
        (_hmain_fn : ∀ {r : RegionVar} (_hr : r ∈ fd_sym.regions),
          let id_p := (lookupDagAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) r).getD 0
          let id_m := (lookupDagAbsId? (absIds.zip fd_sym.regions) r).getD 0
          let isInner := fd_sym.nestedInnerRegionsDag.contains r
          let outlInRegs := outlChildren r
          let nestInners := fd_sym.nestedInnerRegionsDag.filter (fun ρ_in => (fd_sym.outerRegionsOfInnerDag ρ_in).contains r)
          let outlOutRegs := fd_sym.regions.filter (fun rl => (outlChildren rl).contains r)
          OwnAbsEntryNested γt E L S S_sym ρ₁ ctx₁ (fracsAbsReq id_m) (fracsAbsOut id_m)
              (mainRegAbsDag fd_sym absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) r)
              (edgesExtraOuts edges id_m) (edgesExtraIns edges id_m)
              (edgesExtraShrOuts edges id_m) (edgesExtraShrIns edges id_m) ∗
            shrTokBag γt L S (regionPoolInFrac shrs_ret paramShrs.flatten fracsAbsReq f_pool r id_m)
              (regionPoolInLs shrs_ret paramShrs.flatten r) ⊢
            ∃ v_back, ⌜ρ₁.getBack id_m = some v_back⌝ ∗
              ConcreteAbsInterpDagMainG γt E
                resBor (retResLoanPullback ctx₁ L muts_ret)
                (dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks)
                (retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                (dagOutlEdge γt L S_sym ctx₁ edges fd_sym.regions absIds outlLinks)
                (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                (dagOutlEdgeShr ctx₁ edges fd_sym.regions absIds)
                r isInner (llbcLoansAt r fd_sym.retTy v_ret_llbc)
                (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++ llbcDagRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc)
                (adtShrSlotsAt r fd_sym.retTy v_ret_llbc ++ llbcDagAdtShrSlotsAt r fd_sym.retTy v_ret_llbc)
                (if isInner then (fd_sym.remSlotTysFor r).length else 0)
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
                (nestInners.map fun ρ_in => (ρ_in, (fd_sym.dagOuterEdgeDataTysAt r ρ_in).length))
                (outlOutRegs.map fun rl => (rl, (fd_sym.remEdgeSlotTysFor r rl).length))
                (shrTokAt r shrRets) (shrTokAt r shrArgs)
                (normalizeBackIn (fd_sym.mainInDataTysDagAt r) fun ins => do
                  let outs ← v_back (permMainDagIn fd_sym Ω₁ (if isInner = Bool.true then some id_p else none) id_m r ins)
                  return permMainDagOut fd_sym Ω₁ id_m r ins outs)
                (!(fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) && LeanDev.ITree.Iris.pureShrM GF Eff)),
      ∀ (ps : List (AbsId × RegionVar)),
        (∀ p ∈ ps, p ∈ absIds.zip fd_sym.regions) →
        ([∗list] p ∈ ps,
          ([∗list] A ∈ (if fd_sym.nestedInnerRegionsDag.contains p.2 then
              [pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe P_ext pipeLinks (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) p.2,
               mainRegAbsDag fd_sym absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) p.2]
            else [mainRegAbsDag fd_sym absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) p.2]),
            OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ (fracsAbsReq A.absId) (fracsAbsOut A.absId) A
              (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
              (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId)) ∗
          shrTokBag γt L S (regionPoolInFrac shrs_ret paramShrs.flatten fracsAbsReq f_pool p.2 p.1)
            (regionPoolInLs shrs_ret paramShrs.flatten p.2)) ⊢
        ∃ (bs : List (BackClosure Eff)),
          ⌜bs.length = (ps.flatMap fun p => if nestedInnerDag.contains p.2 then [0, 1] else [0]).length ∧
            lookupBacksITree ρ₁ (ps.flatMap fun p =>
              if nestedInnerDag.contains p.2 then
                [(lookupDagAbsId? (pipeIds.zip nestedInnerDag) p.2).getD 0, p.1]
              else [p.1]) = some bs⌝ ∗
          ([∗list] entry ∈ pairRegionsWithDagBacks (ps.map Prod.snd) nestedInnerDag
              (((ps.flatMap fun p =>
                  if nestedInnerDag.contains p.2 then [fd_sym.pipeInDataTysDagAt p.2, fd_sym.mainInDataTysDagAt p.2]
                  else [fd_sym.mainInDataTysDagAt p.2]).zip
                (adaptWrapDag fd_sym Ω₁ pipeIds nestedInnerDag ps bs)).map
                fun (inTys, b) => normalizeBackIn inTys b),
            let r := entry.1
            let outlInEdges := (outlChildren r).map
              (fun rs => (rs, (fd_sym.remEdgeSlotTysFor rs r).length))
            let nestOutTargets := (nestedInnerDag.filter (fun ρ_in => (outerOfDag ρ_in).contains r)).map
              (fun ρ_in => (ρ_in, (fd_sym.dagOuterEdgeDataTysAt r ρ_in).length))
            let outlOutTargets := (fd_sym.regions.filter (fun rl => (outlChildren rl).contains r)).map
              (fun rl => (rl, (fd_sym.remEdgeSlotTysFor r rl).length))
            if entry.2.1 then
              match entry.2.2 with
              | [b_pipe, b_main] =>
                  let outerParents := ((outerOfDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).map
                    (fun ρ' => (ρ', (fd_sym.dagOuterEdgeDataTysAt ρ' r).length))
                  iprop(ConcreteAbsInterpDagPipeG γt E
                    resBor (retResLoanPullback ctx₁ L muts_ret)
                    (dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks)
                    (retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                    (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                    (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                    r (llbcDagPendingLoansListAt r fd_sym.params arg_llbcs) outerParents
                    (llbcDagPendingBorrowsAt r fd_sym.retTy v_ret_llbc) (fd_sym.remSlotTysFor r).length
                    b_pipe (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature) ∗
                  ConcreteAbsInterpDagMainG γt E
                    resBor (retResLoanPullback ctx₁ L muts_ret)
                    (dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks)
                    (retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                    (dagOutlEdge γt L S_sym ctx₁ edges fd_sym.regions absIds outlLinks)
                    (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                    (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                    (dagOutlEdgeShr ctx₁ edges fd_sym.regions absIds)
                    r Bool.true (llbcLoansAt r fd_sym.retTy v_ret_llbc)
                    (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++ llbcDagRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc)
                    (adtShrSlotsAt r fd_sym.retTy v_ret_llbc ++ llbcDagAdtShrSlotsAt r fd_sym.retTy v_ret_llbc)
                    (fd_sym.remSlotTysFor r).length outlInEdges
                    (llbcBorrowsOutListAtNested r fd_sym.params arg_llbcs)
                    (((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                      ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2))
                    ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++
                      llbcDagAdtShrSlotsAt r q.1.2 q.2)
                    nestOutTargets outlOutTargets (shrTokAt r shrRets) (shrTokAt r shrArgs)
                    b_main (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature))
              | _ => iprop(False)
            else
              match entry.2.2 with
              | [b_main] =>
                  ConcreteAbsInterpDagMainG γt E
                    resBor (retResLoanPullback ctx₁ L muts_ret)
                    (dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks)
                    (retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                    (dagOutlEdge γt L S_sym ctx₁ edges fd_sym.regions absIds outlLinks)
                    (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                    (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                    (dagOutlEdgeShr ctx₁ edges fd_sym.regions absIds)
                    r Bool.false (llbcLoansAt r fd_sym.retTy v_ret_llbc)
                    (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc)
                    (adtShrSlotsAt r fd_sym.retTy v_ret_llbc)
                    0 outlInEdges
                    (llbcBorrowsOutListAtNested r fd_sym.params arg_llbcs)
                    ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
                    ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
                    nestOutTargets outlOutTargets (shrTokAt r shrRets) (shrTokAt r shrArgs)
                    b_main (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature)
              | _ => iprop(False)) := by
    intro resBor hpipe_fn hmain_fn ps hps
    induction ps with
    | nil =>
      iintro _
      iexists []
      isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
      · rw [List.map_nil, List.flatMap_nil, List.zip_nil_left, List.map_nil]
        simp only [pairRegionsWithDagBacks]
        iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    | cons hd tl ih =>
      rcases hd with ⟨id_m, r⟩
      have hz_mem : (id_m, r) ∈ absIds.zip fd_sym.regions := hps (id_m, r) (.head _)
      have hr : r ∈ fd_sym.regions := (List.of_mem_zip hz_mem).2
      have hid_m_eq : (lookupDagAbsId? (absIds.zip fd_sym.regions) r).getD 0 = id_m := by
        obtain ⟨k, hk, hzk⟩ := List.getElem_of_mem hz_mem
        have hk_r : k < fd_sym.regions.length := by simp [List.length_zip] at hk; omega
        rw [List.getElem_zip] at hzk
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzk
        rw [lookupDagAbsId?_getElem hlen_abs hnodupReg hk_r]; rfl
      have houtl_in_eq :
          (outlChildren r).map (fun rs => (rs, (outlLinks (rs, r)).length)) =
          (outlChildren r).map (fun rs => (rs, (fd_sym.remEdgeSlotTysFor rs r).length)) := by
        refine List.map_congr_left fun rs hrs => ?_
        congr 1
        exact outlLink_length_eq_remEdgeSlotTysFor (houtlLinksValid r hr rs hrs) (houtlLinkTys r hr rs hrs)
      iintro Hcons
      icases BI.BigSepL.bigSepL_cons.mp $$ Hcons with ⟨⟨Habs_hd, Hpool_hd⟩, Htl⟩
      icases ih (fun p hp => hps p (.tail _ hp)) $$ Htl with ⟨%bs_tl, %⟨hbs_len, hlook_tl⟩, Htl_res⟩
      by_cases hni : fd_sym.nestedInnerRegionsDag.contains r = Bool.true
      · have hr_ni : r ∈ fd_sym.nestedInnerRegionsDag := List.contains_iff_mem.mp hni
        let id_p := (lookupDagAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) r).getD 0
        have hpipe_mem : pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe P_ext pipeLinks (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) r ∈ A_sig := by
          rw [hA_sig, hbuild_eq]
          refine List.mem_flatMap.mpr ⟨r, hr, ?_⟩
          simp only [hni, ↓reduceIte]; exact .head _
        have hpipe_no_res : ∀ ℓ, (pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe P_ext
            pipeLinks (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) r).containsTopBorrowShrRes ℓ = Bool.false := by
          intro ℓ
          dsimp only [pipeRegAbsDag, RegionAbs.containsTopBorrowShrRes]
          rw [List.any_eq_false]; intro w hw
          obtain ⟨l, _, hvl⟩ := List.mem_flatMap.mp hw
          cases l <;> simp [InternalLink.pipeVals] at hvl; cases hvl
          simp [Val.containsTopBorrowShrRes]
        have hpipe_no_loan : ∀ ℓ, (pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe P_ext
            pipeLinks (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) r).containsLoanShr ℓ = Bool.false := by
          intro ℓ
          dsimp only [pipeRegAbsDag, RegionAbs.containsLoanShr]
          rw [List.any_eq_false]; intro w hw
          obtain ⟨l, _, hvl⟩ := List.mem_flatMap.mp hw
          cases l <;> simp [InternalLink.pipeVals] at hvl; cases hvl
          simp [Val.containsLoanShr]
        have hpipe_fo_emp : fracsAbsOut (pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe P_ext pipeLinks (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) r).absId =
            FracMap.empty := by
          funext ℓ
          have hd := hfout_dom _ hpipe_mem ℓ
          rw [hpipe_no_res ℓ] at hd
          cases hf : fracsAbsOut (pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe P_ext pipeLinks (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) r).absId ℓ with
          | none => rfl
          | some _ => rw [hf] at hd; cases hd
        irevert Habs_hd
        simp only [hni, ↓reduceIte]
        iintro Habs_hd
        icases BI.BigSepL.bigSepL_cons.mp $$ Habs_hd with ⟨Hpipe_entry, Htail_hd⟩
        icases BI.BigSepL.bigSepL_cons.mp $$ Htail_hd with ⟨Hmain_entry, _⟩
        icases ownAbsEntryNested_extract_qreq_dom_final $$ Hpipe_entry with ⟨Hpipe_entry, %hpipe_qdom⟩
        have hpipe_fr_emp : fracsAbsReq (pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe P_ext pipeLinks (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) r).absId =
            FracMap.empty := by
          funext ℓ
          have hd := hpipe_qdom ℓ
          cases hf : fracsAbsReq (pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe P_ext pipeLinks (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) r).absId ℓ with
          | none => rfl
          | some q =>
            have hfalse := hd (by rw [hf]; rfl)
            rw [hpipe_no_loan ℓ] at hfalse; cases hfalse
        have hpipe_id_eq : (pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe P_ext pipeLinks (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) r).absId = id_p := rfl
        have hmain_id_eq : (mainRegAbsDag fd_sym absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) r).absId =
            (lookupDagAbsId? (absIds.zip fd_sym.regions) r).getD 0 := rfl
        icases (hpipe_fn hr hni) $$ [Hpipe_entry] with ⟨%b_p, %hb_p_get, Hpipe_c⟩
        · irevert Hpipe_entry; rw [hpipe_fr_emp, hpipe_fo_emp, hpipe_id_eq]; iintro H; iexact H
        icases (hmain_fn hr) $$ [Hmain_entry Hpool_hd] with ⟨%b_m, %hb_m_get, Hmain_c⟩
        · isplitl [Hmain_entry]
          · irevert Hmain_entry; rw [hmain_id_eq]; iintro H; iexact H
          · irevert Hpool_hd; rw [← hid_m_eq]; iintro H; iexact H
        rw [hid_m_eq] at hb_m_get
        irevert Hpipe_c Hmain_c
        rw [hid_m_eq, hni, houtl_in_eq]
        simp only [↓reduceIte]
        iintro Hpipe_c Hmain_c
        ihave Hpipe_c' := concreteAbsInterpDagPipeG_mono_pureShr
          (targetPure := !fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature)
          (fun ht => by
            have hns := ((Bool.and_eq_true _ _).mp ht).2
            cases hm : fd_sym.hasNonStaticMutSignature
            · rw [hnoPure, hpure]; rfl
            · rw [hm] at hns; cases hns) $$ Hpipe_c
        ihave Hmain_c' := concreteAbsInterpDagMainG_mono_pureShr
          (targetPure := !fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature)
          (fun ht => by
            have hns := ((Bool.and_eq_true _ _).mp ht).2
            cases hm : fd_sym.hasNonStaticMutSignature
            · rw [hnoPure, hpure]; rfl
            · rw [hm] at hns; cases hns) $$ Hmain_c
        iexists (b_p :: b_m :: bs_tl)
        isplitl []
        · ipureintro
          refine ⟨?_, ?_⟩
          · dsimp only [nestedInnerDag]
            simp only [List.length_cons, List.flatMap_cons, hni, ↓reduceIte, List.cons_append, List.nil_append]
            rw [hbs_len]
          · dsimp only [nestedInnerDag]
            simp only [List.flatMap_cons, hni, ↓reduceIte, List.cons_append, List.nil_append]
            rw [lookupBacksITree_eq_some_iff_dag] at hlook_tl ⊢
            exact .cons hb_p_get (.cons hb_m_get hlook_tl)
        · dsimp only [adaptWrapDag, nestedInnerDag]
          simp only [List.map_cons, List.flatMap_cons, hni, ↓reduceIte, List.cons_append,
            List.nil_append, List.zip_cons_cons, pairRegionsWithDagBacks]
          iapply BI.BigSepL.bigSepL_cons.mpr
          dsimp only
          simp only [↓reduceIte]
          isplitl [Hpipe_c' Hmain_c']
          · isplitl [Hpipe_c']; · iexact Hpipe_c'
            · irevert Hmain_c'
              dsimp only [outerOfDag, nestedInnerDag]
              rw [flatMap_append_eq_of_noMix_dag fd_sym arg_llbcs arg_hvs hdag hwsDag hlen_arg hlen_hvs
                htm_args hr_ni]
              iintro Hmain_c'; iexact Hmain_c'
          · iexact Htl_res
      · have hnf : fd_sym.nestedInnerRegionsDag.contains r = Bool.false := Bool.eq_false_iff.mpr hni
        have hr_nni : r ∉ nestedInnerRegionsDagOf fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy := by
          rw [← fd_nestedInnerRegionsDag_eq]
          exact fun hm => hni (List.contains_iff_mem.mpr hm)
        irevert Habs_hd
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        iintro Habs_hd
        icases BI.BigSepL.bigSepL_cons.mp $$ Habs_hd with ⟨Hmain_entry, _⟩
        have hmain_id_eq : (mainRegAbsDag fd_sym absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) r).absId =
            (lookupDagAbsId? (absIds.zip fd_sym.regions) r).getD 0 := rfl
        icases (hmain_fn hr) $$ [Hmain_entry Hpool_hd] with ⟨%b_m, %hb_m_get, Hmain_c⟩
        · isplitl [Hmain_entry]
          · irevert Hmain_entry; rw [hmain_id_eq]; iintro H; iexact H
          · irevert Hpool_hd; rw [← hid_m_eq]; iintro H; iexact H
        rw [hid_m_eq] at hb_m_get
        have hret_pmut_nil := llbcDagRetMutProjSlotsAt_eq_nil_of_not_inner hr_nni hr v_ret_llbc
        have hret_pshr_nil := (llbcDagAdtShrSlotsAt_eq_nil_of_not_inner hr hr_nni).2 v_ret_llbc
        irevert Hmain_c
        rw [hid_m_eq, hnf, houtl_in_eq, hret_pmut_nil, hret_pshr_nil]
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
        iintro Hmain_c
        ihave Hmain_c' := concreteAbsInterpDagMainG_mono_pureShr
          (targetPure := !fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature)
          (fun ht => by
            have hns := ((Bool.and_eq_true _ _).mp ht).2
            cases hm : fd_sym.hasNonStaticMutSignature
            · rw [hnoPure, hpure]; rfl
            · rw [hm] at hns; cases hns) $$ Hmain_c
        iexists (b_m :: bs_tl)
        isplitl []
        · ipureintro
          refine ⟨?_, ?_⟩
          · dsimp only [nestedInnerDag]
            simp only [List.length_cons, List.flatMap_cons, hnf, Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append]
            rw [hbs_len]
          · dsimp only [nestedInnerDag]
            simp only [List.flatMap_cons, hnf, Bool.false_eq_true, ↓reduceIte, List.cons_append,
              List.nil_append]
            rw [lookupBacksITree_eq_some_iff_dag] at hlook_tl ⊢
            exact .cons hb_m_get hlook_tl
        · dsimp only [adaptWrapDag, nestedInnerDag]
          simp only [List.map_cons, List.flatMap_cons, hnf, Bool.false_eq_true, ↓reduceIte,
            List.cons_append, List.nil_append, List.zip_cons_cons, pairRegionsWithDagBacks]
          iapply BI.BigSepL.bigSepL_cons.mpr
          dsimp only
          simp only [Bool.false_eq_true, ↓reduceIte]
          isplitl [Hmain_c']
          · irevert Hmain_c'
            dsimp only [outerOfDag, nestedInnerDag]
            iintro Hmain_c'; iexact Hmain_c'
          · iexact Htl_res
  have hA_len : A_sig.length = fd_sym.regions.length + fd_sym.nestedInnerRegionsDag.length := by
    rw [hA_sig]
    exact buildDagAbsList_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnodupReg hnd_nest fd_sym.nestedInnerRegionsDag_sub
  have hA_match : ∀ C ∈ A_sig, ∀ w ∈ C.waitsOn, ∃ P ∈ A_sig, P.absId = w ∧ C.absId ∈ P.consumers := by
    rw [hA_sig]
    exact (buildDagAbsList_consumers_match_waitsOn hlen_abs hlen_pipe hnodupAll hnodupReg hnd_nest
      fd_sym.nestedInnerRegionsDag_sub).2.1
  ihave Hpass1_res := hpass1_gen _
    (fun {r} hr hni => by
      have hr_ni : r ∈ fd_sym.nestedInnerRegionsDag := List.contains_iff_mem.mp hni
      let id_p := (lookupDagAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) r).getD 0
      let id_m := (lookupDagAbsId? (absIds.zip fd_sym.regions) r).getD 0
      let outerParents := ((outerOfDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).map
        (fun ρ' => (ρ', (fd_sym.dagOuterEdgeDataTysAt ρ' r).length))
      let pipe_r := pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe P_ext pipeLinks (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) r
      have hpipe_mem : pipe_r ∈ A_sig := by
        rw [hA_sig, hbuild_eq]
        refine List.mem_flatMap.mpr ⟨r, hr, ?_⟩
        simp only [hni, ↓reduceIte]; exact .head _
      have hcons_p : ctx₁.consumers id_p = [id_m] := by
        have hc := (hchildTys pipe_r hpipe_mem).2.2.2
        dsimp only [pipe_r, pipeRegAbsDag, RegionAbs.consumers] at hc
        exact hc
      have hnRem : (fd_sym.remSlotTysFor r).length = ((pipeLinks r).filterMap (InternalLink.dataTy r)).length := by
        rw [hlinkTys r hr_ni]
      have hL_eq : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.ℓ_pl = L m.ℓ_ext := fun m hm hnest_m => by
        have hne_m : m.ρ ≠ staticRegion := by
          intro hst
          have hbor_m : m.τ.hasBorrows = Bool.true := ((Bool.and_eq_true _ _).mp hnest_m).1
          have hm_in : (m.ℓ_pl, m.τ) ∈ (fd_sym.params.zip arg_llbcs).flatMap
              (fun q => llbcLoansAt staticRegion q.1.2 q.2) := by
            rw [hb_p.mut_llbc staticRegion]
            exact List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, beq_iff_eq.mpr hst⟩, rfl⟩
          obtain ⟨q, hq_z, hq_ll⟩ := List.mem_flatMap.mp hm_in
          have hq_shape : q.1.2.staticShapeOk = Bool.true :=
            List.all_eq_true.mp hparamShape q.1.2 (List.mem_map_of_mem (List.of_mem_zip hq_z).1)
          have hnb := llbcLoansAt_static_hasBorrows_false hq_shape (m.ℓ_pl, m.τ) hq_ll
          rw [hbor_m] at hnb; cases hnb
        exact (hL_ext m.ℓ_ext m.ℓ_pl (hmap_m_ext m hm hne_m)).symm
      have hfm_eq := filterMap_lookupDagAbsId?_eq_map hlen_abs hnodupReg
        (rs := (fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ'))
        (fun _ hx => List.contains_iff_mem.mp (List.mem_filter.mp hx).2)
      have hwaits_perm :
          (outerParents.map fun p => (lookupDagAbsId? (absIds.zip fd_sym.regions) p.1).getD 0).Perm
            (((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).filterMap
              (lookupDagAbsId? (absIds.zip fd_sym.regions))) := by
        dsimp only [outerParents, outerOfDag]
        rw [List.map_map, Function.comp_def]
        erw [hfm_eq]; rfl
      have hnd_op : (outerParents.map fun p => (lookupDagAbsId? (absIds.zip fd_sym.regions) p.1).getD 0).Nodup := by
        dsimp only [outerParents, outerOfDag]
        rw [List.map_map, Function.comp_def]
        have hfm_eq' : ((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).filterMap
            (lookupDagAbsId? (absIds.zip fd_sym.regions)) =
            ((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).map
              (fun x => (lookupDagAbsId? (absIds.zip fd_sym.regions) x).getD 0) := hfm_eq
        rw [← hfm_eq']
        have hnd_o : (fd_sym.outerRegionsOfInnerDag r).Nodup := by
          rw [fd_outerRegionsOfInnerDag_eq]; exact outerRegionsOfInnerDag_nodup _ _ r
        have hnd_flt : ((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).Nodup :=
          hnd_o.sublist List.filter_sublist
        have hnd_fm : ∀ {α β : Type _} (f : α → Option β) (l : List α), l.Nodup →
            (∀ a b y, a ∈ l → b ∈ l → f a = some y → f b = some y → a = b) →
            (l.filterMap f).Nodup := by
          intro α β f l hnd hinj
          induction l with
          | nil => exact .nil
          | cons a l ih =>
            cases hfa : f a with
            | none =>
              simp only [List.filterMap_cons, hfa]
              exact ih (List.nodup_cons.mp hnd).2 fun x y z hx hy => hinj x y z (.tail _ hx) (.tail _ hy)
            | some y =>
              simp only [List.filterMap_cons, hfa, List.nodup_cons]
              refine ⟨fun hy => ?_,
                ih (List.nodup_cons.mp hnd).2 fun x y z hx hy => hinj x y z (.tail _ hx) (.tail _ hy)⟩
              obtain ⟨b, hb, hfb⟩ := List.mem_filterMap.mp hy
              exact (List.nodup_cons.mp hnd).1 (hinj a b y (.head _) (.tail _ hb) hfa hfb ▸ hb)
        refine hnd_fm _ _ hnd_flt fun a b id_y ha hb hfa hfb => ?_
        have ha_r := List.contains_iff_mem.mp (List.mem_filter.mp ha).2
        have hb_r := List.contains_iff_mem.mp (List.mem_filter.mp hb).2
        obtain ⟨ka, hka, hka_eq⟩ := List.getElem_of_mem ha_r
        obtain ⟨kb, hkb, hkb_eq⟩ := List.getElem_of_mem hb_r
        have hka_a : ka < absIds.length := by rw [hlen_abs]; exact hka
        have hkb_a : kb < absIds.length := by rw [hlen_abs]; exact hkb
        have hga := lookupDagAbsId?_getElem hlen_abs hnodupReg hka
        have hgb := lookupDagAbsId?_getElem hlen_abs hnodupReg hkb
        rw [hka_eq] at hga; rw [hkb_eq] at hgb
        rw [hga] at hfa; rw [hgb] at hfb
        have hk_eq : ka = kb := (hnd_abs.getElem_inj).mp (Option.some.inj (hfa.trans hfb.symm))
        subst hk_eq; exact hka_eq.symm.trans hkb_eq
      have hcov_in : ∀ e ∈ edges, e.consId = id_p →
          e.prodId ∈ outerParents.map fun p => (lookupDagAbsId? (absIds.zip fd_sym.regions) p.1).getD 0 := by
        intro e he hce
        obtain ⟨C, hC_m, hC_id, hC_w⟩ := (hedges e he).2
        rw [fd_sym.finalSymState_abs] at hC_m
        have heq_C : C = pipe_r := by
          have h1 := list_find?_unique_key RegionAbs.absId habs_nd hC_m
          have h2 := list_find?_unique_key RegionAbs.absId habs_nd hpipe_mem
          rw [show pipe_r.absId = id_p from rfl] at h2
          rw [← hce, ← hC_id] at h2
          exact Option.some.inj (h1.symm.trans h2)
        subst heq_C
        dsimp only [pipe_r, pipeRegAbsDag] at hC_w
        exact hwaits_perm.symm.subset hC_w
      have hchild_nil : ∀ cid ∈ (((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).filterMap
          (lookupDagAbsId? (absIds.zip fd_sym.regions))), ctx₁.edgeChildTys cid id_p = [] := by
        intro cid hcid
        have hcid_waits : cid ∈ pipe_r.waitsOn := hcid
        obtain ⟨P, hP_m, hP_id, _⟩ := hA_match pipe_r hpipe_mem cid hcid_waits
        rw [← hP_id, (hchildTys P hP_m).2.2.1 id_p]
        refine edgeOutTysFor_eq_nil_of_all_empty_final (fun p hp => ?_) id_p
        rw [hA_sig, hbuild_eq] at hP_m
        obtain ⟨r', _, hPr⟩ := List.mem_flatMap.mp hP_m
        by_cases hc' : fd_sym.nestedInnerRegionsDag.contains r' = Bool.true
        · simp only [hc', ↓reduceIte, List.mem_cons, List.not_mem_nil, _root_.or_false] at hPr
          rcases hPr with rfl | rfl
          · dsimp only [pipeRegAbsDag] at hp; exact (Prod.mk.inj (List.mem_singleton.mp hp)).2
          · dsimp only [mainRegAbsDag] at hp
            rcases List.mem_append.mp hp with h1 | h2
            · obtain ⟨_, _, hm⟩ := List.mem_filterMap.mp h1
              obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm; rfl
            · obtain ⟨_, _, hm⟩ := List.mem_filterMap.mp h2
              obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm; rfl
        · simp only [Bool.eq_false_iff.mpr hc', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hPr
          subst hPr; dsimp only [mainRegAbsDag] at hp
          rcases List.mem_append.mp hp with h1 | h2
          · obtain ⟨_, _, hm⟩ := List.mem_filterMap.mp h1
            obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm; rfl
          · obtain ⟨_, _, hm⟩ := List.mem_filterMap.mp h2
            obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm; rfl
      have hpipe_child_nil : ctx₁.childTys id_p = [] := by
        dsimp only [NestedResCtx.childTys]
        rw [List.flatMap_eq_nil_iff]
        intro cid _
        have he := (hchildTys pipe_r hpipe_mem).2.2.1 cid
        dsimp only [pipe_r, pipeRegAbsDag] at he
        rw [he]
        exact edgeOutTysFor_eq_nil_of_all_empty_final (fun p hp => (Prod.mk.inj (List.mem_singleton.mp hp)).2) cid
      exact dag_pipe_extract_one hctx rfl rfl hcons_p hnd_pl hnd_ret_pl (hlinksOrder r hr_ni)
        (hb_ret.pipe_projs_eq r) (hb_ret.pipe_llbc_eq r) (hb_p.pipe_ext_eq r)
        (llbcDagPendingLoansListAt_eq_of_initParamsBundleDag hext hlen_arg.symm htm_args hb_p r)
        (llbcDagPendingLoansListAt_filterMap_giveBackDataTyDag hlen_arg hlen_hvs htm_args)
        (by rw [hlinkTys r hr_ni])
        (outerParents_sum_eq_pendingBorrows_dag fd_sym r hdag hwsDag hr_ni htm_ret)
        hL_eq hnd_op hwaits_perm hcov_in hchild_nil hpipe_child_nil
        (ne_staticRegion_of_mem_regions hnoStaticReg hr)
        (noPureShr := fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee))
    (fun {r} hr => dag_main_extract_one hctx hwsDag hret' hlen_abs hlen_pipe hnodupReg hnd_nest hnodupAll hnoStaticReg
      hlen_arg hlen_hvs htm_ret htm_args hb_ret hb_p hnd_pl hL_ext hS_ext hmap_m_ext hmap_s_ext
      (noPureShr := fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) hA_sig
      habs_nd hlinksValid hlinkTys houter_links hlinksOrder houtlLinksValid houtlLinkTys
      houtlLinksOrder houtlOutLinksOrder houtlInLinksOrder hws_outl_sub hnd_outl_in hedges
      hchildTys hprojs_shr hS_sym_cov hret_pmut hret_pshr hpmut_ext hpshr_ext
      (fun ℓ q hq => (hqt ℓ q hq).2.2) hdisj_ri
      hrf_in hfa_in rfl hnoMutRemEmpty hr)
    (absIds.zip fd_sym.regions) (fun _ h => h) $$ Hcomb
  icases Hpass1_res with ⟨%backs, %⟨hbacks_wrap_len, hlook⟩, Hbacks_res⟩
  have hids_eq : (A_sig.map RegionAbs.absId) = (absIds.zip fd_sym.regions).flatMap fun p =>
      if nestedInnerDag.contains p.2 then [(lookupDagAbsId? (pipeIds.zip nestedInnerDag) p.2).getD 0, p.1]
      else [p.1] := by
    rw [hA_sig, hbuild_eq, List.map_flatMap, list_zip_flatMap_eq_dag absIds fd_sym.regions hlen_abs]
    change (List.map _ _).flatten = (List.map _ _).flatten
    congr 1; apply List.map_congr_left
    intro ⟨id_m, r⟩ hz
    obtain ⟨k, hk, hzk⟩ := List.getElem_of_mem hz
    have hk_r : k < fd_sym.regions.length := by simp [List.length_zip, hlen_abs] at hk; omega
    rw [List.getElem_zip] at hzk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzk
    have hid_eq : (lookupDagAbsId? (absIds.zip fd_sym.regions) (fd_sym.regions[k]'hk_r)).getD 0 =
        absIds[k]'(by rw [hlen_abs]; exact hk_r) := by
      rw [lookupDagAbsId?_getElem hlen_abs hnodupReg hk_r]; rfl
    by_cases hni : nestedInnerDag.contains (fd_sym.regions[k]'hk_r) = Bool.true
    · rw [show fd_sym.nestedInnerRegionsDag.contains (fd_sym.regions[k]'hk_r) = Bool.true from hni]
      simp only [↓reduceIte, List.map_cons, List.map_nil]
      exact congrArg (fun x => [_, x]) hid_eq
    · have hnf : nestedInnerDag.contains (fd_sym.regions[k]'hk_r) = Bool.false := Bool.eq_false_iff.mpr hni
      rw [show fd_sym.nestedInnerRegionsDag.contains (fd_sym.regions[k]'hk_r) = Bool.false from hnf]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
      exact congrArg (fun x => [x]) hid_eq
  have hlook' : lookupBacksITree ρ₁ (A_sig.map RegionAbs.absId) = some backs := by
    rw [hids_eq]; exact hlook
  have hfa_backs := (lookupBacksITree_eq_some_iff_dag).mp hlook'
  have hlen_ids : (A_sig.map RegionAbs.absId).length = fd_sym.regions.length + nestedInnerDag.length :=
    (congrArg List.length (by rfl : A_sig.map RegionAbs.absId = A_sig.map RegionAbs.absId)).trans
      (by rw [List.length_map]; exact hA_len)
  have hbacks_len : backs.length = fd_sym.regions.length + nestedInnerDag.length :=
    hfa_backs.length_eq.symm.trans hlen_ids
  have hd_tys_eq : fd_sym.dagBackInDataTysList = ((absIds.zip fd_sym.regions).flatMap fun p =>
      if nestedInnerDag.contains p.2 then [fd_sym.pipeInDataTysDagAt p.2, fd_sym.mainInDataTysDagAt p.2]
      else [fd_sym.mainInDataTysDagAt p.2]) := by
    dsimp only [FunDecl.dagBackInDataTysList]
    exact list_zip_flatMap_eq_dag absIds fd_sym.regions hlen_abs _
  have hdag_b : (fd_sym.nestedInnerRegionsDag.isEmpty && fd_sym.outlives.isEmpty) = Bool.false := by
    cases h1 : fd_sym.nestedInnerRegionsDag <;> cases h2 : fd_sym.outlives
    · exact absurd ⟨h1, h2⟩ hdag
    · simp
    · simp
    · simp
  have hwrap_eq : adaptWrapDag fd_sym Ω₁ pipeIds nestedInnerDag (absIds.zip fd_sym.regions) backs =
      adaptFinalBacksDag fd_sym Ω₁ (A_sig.map RegionAbs.absId) backs := by
    dsimp only [adaptFinalBacksDag]
    rw [hdag_b]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hid_map := adaptWrapDag_eq_adaptFinalBacksDagAux fd_sym Ω₁ pipeIds (absIds.zip fd_sym.regions)
      backs hbacks_wrap_len
    rwa [hmap_snd, ← hids_eq] at hid_map
  have hadapt_len : (adaptFinalBacksDag fd_sym Ω₁ (A_sig.map RegionAbs.absId) backs).length = backs.length := by
    rw [← hwrap_eq]
    exact adaptWrapDag_length fd_sym Ω₁ pipeIds nestedInnerDag (absIds.zip fd_sym.regions) backs hbacks_wrap_len
  have hnorm_eq : normalizeFinalBacksDag fd_sym
        (adaptFinalBacksDag fd_sym Ω₁ (A_sig.map RegionAbs.absId) backs) =
      (((absIds.zip fd_sym.regions).flatMap fun p =>
          if nestedInnerDag.contains p.2 then [fd_sym.pipeInDataTysDagAt p.2, fd_sym.mainInDataTysDagAt p.2]
          else [fd_sym.mainInDataTysDagAt p.2]).zip
        (adaptWrapDag fd_sym Ω₁ pipeIds nestedInnerDag (absIds.zip fd_sym.regions) backs)).map
        fun (inTys, b) => normalizeBackIn inTys b := by
    dsimp only [normalizeFinalBacksDag]
    have hlen_in := dagBackInDataTysList_len_dag fd_sym hnodupReg hnd_nest
    have hlen_eq_b : (adaptFinalBacksDag fd_sym Ω₁ (A_sig.map RegionAbs.absId) backs).length =
        fd_sym.dagBackInDataTysList.length :=
      hadapt_len.trans (hbacks_len.trans hlen_in.symm)
    rw [show (if (adaptFinalBacksDag fd_sym Ω₁ (A_sig.map RegionAbs.absId) backs).length =
          fd_sym.dagBackInDataTysList.length then
        (fd_sym.dagBackInDataTysList.zip (adaptFinalBacksDag fd_sym Ω₁ (A_sig.map RegionAbs.absId) backs)).map
          (fun x => normalizeBackIn x.1 x.2)
        else adaptFinalBacksDag fd_sym Ω₁ (A_sig.map RegionAbs.absId) backs) =
        (fd_sym.dagBackInDataTysList.zip (adaptFinalBacksDag fd_sym Ω₁ (A_sig.map RegionAbs.absId) backs)).map
          (fun x => normalizeBackIn x.1 x.2) from by
      rw [hlen_eq_b]; simp only [↓reduceIte], hd_tys_eq, hwrap_eq]
  iexists _, backs
  isplitl []
  · ipureintro
    exact ⟨initResBorPullbackDag_dup hctx muts, hbacks_len, hlook', hadapt_len⟩
  · irevert Hbacks_res
    rw [hmap_snd, ← hnorm_eq]
    iintro Hbacks_res; iexact Hbacks_res

private theorem mkDag_regions_extract_noMut {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₁ : SemEnv Eff} {ctx₁ : NestedResCtx GF}
    (hctx : UniversalNestedCtxWF ctx₁)
    {edges : List (HandoffEdge GF)} {fd_sym : FunDecl} {absIds pipeIds : List AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
    {A_out_ret_main : RegionVar → List Val × List AbsProj}
    {A_out_ret_pipe : RegionVar → List AbsProj}
    {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts_ret : List RetMutLeaf} {shrs_ret : List RetShrLeaf} {symBs_ret : List FnRetSymBLeafDag}
    {pipeLinks : RegionVar → List InternalLink}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {A_sig : List RegionAbs} {v_out : Val} {Ω' Ω₁_st : State}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool : FracMap} {ls_pool : List Loan}
    (hm : fd_sym.hasNonStaticMutSignature = Bool.false)
    (hwsDag : wellShapedDagSig fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy fd_sym.outlives = Bool.true)
    (hret' : ProjOutputDag Ω' fd_sym.retTy v_out A_out_ret_main A_out_ret_pipe)
    (hlen_abs : absIds.length = fd_sym.regions.length)
    (hlen_pipe : pipeIds.length = fd_sym.nestedInnerRegionsDag.length)
    (hnodupReg : fd_sym.regions.Nodup) (hnd_nest : fd_sym.nestedInnerRegionsDag.Nodup)
    (hnodupAll : (absIds ++ pipeIds).Nodup)
    (hnoStaticReg : fd_sym.regions.contains staticRegion = Bool.false)
    (hparamShape : (fd_sym.params.map Prod.snd).all Ty.staticShapeOk = Bool.true)
    (hretShape : fd_sym.retTy.staticShapeOk = Bool.true)
    (hlen_arg : fd_sym.params.length = arg_llbcs.length)
    (hlen_hvs : arg_hvs.length = fd_sym.params.length)
    (htm_ret : TyMatchesLLBCDag fd_sym.retTy v_ret_llbc hv_ret)
    (htm_args : List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) fd_sym.params (arg_llbcs.zip arg_hvs))
    (hb_ret : RetProjBundleDag L S S_sym fd_sym.retTy A_out_ret_main A_out_ret_pipe v_ret_llbc hv_ret
      (retShrEnvFold shrs_ret) FracMap.empty shrRets muts_ret shrs_ret symBs_ret)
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
        (fun ρ => A_out_ret_pipe ρ ++ P_ext ρ ++ (pipeLinks ρ).flatMap (InternalLink.pipeProjs ρ))
        (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++
          (pipeLinks ρ).flatMap InternalLink.mainVals ++
          (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap InternalLink.mainVals) ++
          (fd_sym.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun rl => (outlLinks (ρ, rl)).flatMap InternalLink.pipeVals))
        (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++
          (pipeLinks ρ).flatMap (InternalLink.mainProjs ρ) ++
          (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap (InternalLink.mainProjs rs)) ++
          (fd_sym.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun rl => (outlLinks (ρ, rl)).flatMap (InternalLink.pipeProjs ρ)))
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) Bool.false)
    (habs_nd : (A_sig.map RegionAbs.absId).Nodup)
    (hlinksValid : ∀ ρ ∈ fd_sym.nestedInnerRegionsDag, ∀ l ∈ pipeLinks ρ,
      fd_sym.hasNonStaticMutSignature = Bool.true ∨ (InternalLink.dataTy ρ l).isSome = Bool.true)
    (hlinkTys : ∀ ρ ∈ fd_sym.nestedInnerRegionsDag,
      (pipeLinks ρ).filterMap (InternalLink.dataTy ρ) = fd_sym.remSlotTysFor ρ)
    (houter_links : ∀ ρ, ρ ∉ fd_sym.nestedInnerRegionsDag → pipeLinks ρ = [])
    (hlinksOrder : ∀ ρ ∈ fd_sym.nestedInnerRegionsDag, InternalLink.mutBeforeSymProjDag (pipeLinks ρ) = Bool.true)
    (houtlLinksValid : ∀ r_long ∈ fd_sym.regions,
      ∀ r_short ∈ outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long,
        ∀ l ∈ outlLinks (r_short, r_long), (InternalLink.dataTy r_short l).isSome = Bool.true)
    (houtlLinkTys : ∀ r_long ∈ fd_sym.regions,
      ∀ r_short ∈ outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long,
        (outlLinks (r_short, r_long)).filterMap (InternalLink.dataTy r_short) = fd_sym.remEdgeSlotTysFor r_short r_long)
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
    (hnoMutRemEmpty : fd_sym.hasNonStaticMutSignature = Bool.false →
      fd_sym.remSlotTys = [] ∧ fd_sym.remEdgeSlotTys = [])
    (hedges : HandoffEdgesWF (fd_sym.finalSymState v_out A_sig) edges)
    (hchildTys : ∀ P ∈ A_sig,
      (ctx₁.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx₁.consumers P.absId ↔ ∃ C ∈ A_sig, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx₁.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      ctx₁.consumers P.absId = P.consumers)
    (hprojs_shr : ∀ A ∈ A_sig, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))
    (hS_sym_cov : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real)
    (hret_pmut : ∀ r hvs,
      (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc = [] ∨
        llbcDagRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc = []) →
      hvs.length =
        (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++
          llbcDagRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc).length →
      concreteProjMut (GF := GF) γt r
        (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++
          llbcDagRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc) hvs ⊢
        absProjMutInputs γt S_sym (A_out_ret_main r).2 hvs)
    (hret_pshr : ∀ r,
      rawShrTokBag (GF := GF) γt
          (shrTokAt r (symBs_ret.flatMap FnRetSymBLeafDag.shrRets)) ∗
        concreteProjShr γt r
          (adtShrSlotsAt r fd_sym.retTy v_ret_llbc ++
            llbcDagAdtShrSlotsAt r fd_sym.retTy v_ret_llbc) ⊢
        absProjShrInputs γt S_sym (A_out_ret_main r).2)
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
      Ω₁_st.containsBorrowShrRes ℓ ∧
      ¬ Ω₁_st.containsLoanShr ℓ ∧
      optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ)) = some q)
    (hls_pool_nd : ls_pool.Nodup)
    (hls_pool_cov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hnd_ext : (paramShrs.flatten.map InitShrLeaf.ℓ_ext).Nodup)
    (hfout_dom : ∀ A ∈ A_sig, ∀ ℓ, (fracsAbsOut A.absId ℓ).isSome = A.containsTopBorrowShrRes ℓ)
    (hreq : ∀ ℓ, ∀ A ∈ A_sig, A.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsAbsReq A.absId ℓ)
        (optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ))))
    (hA_ret_mem : ∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 →
      ∃ A ∈ Ω₁_st.abs, .loanShr ℓ v ∈ A.vals)
    (hnoPure : (!fd_sym.isPureShrCallee) = Bool.false)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true) :
    let nestedInnerDag := fd_sym.nestedInnerRegionsDag
    let outerOfDag := fd_sym.outerRegionsOfInnerDag
    let outlChildren := outlivesChildrenFor fd_sym.regions nestedInnerDag outerOfDag fd_sym.outlives
    OwnAbsListNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ fracsAbsReq fracsAbsOut A_sig
        (edgesExtraOuts edges) (edgesExtraIns edges)
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ∗
      shrTokBag γt L S f_pool ls_pool ⊢
      ∃ (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
        (remAbs : RegionVar → List DataVal → IProp GF)
        (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
        (outlEdge : RegionVar → RegionVar → List DataVal → IProp GF),
        ⌜∀ ℓ v shr, resBor ℓ v shr ⊢ resBor ℓ v shr ∗ resBor ℓ v shr⌝ ∗
        ([∗list] entry ∈ pairRegionsWithDagBacks fd_sym.regions nestedInnerDag
            (fd_sym.regions.flatMap fun r =>
              if nestedInnerDag.contains r then
                [unitBackITreeNested (Eff := Eff), unitBackITreeNested (Eff := Eff)]
              else [unitBackITreeNested (Eff := Eff)]),
          let r := entry.1
          let outlInEdges := (outlChildren r).map
            (fun rs => (rs, (fd_sym.remEdgeSlotTysFor rs r).length))
          let nestOutTargets := (nestedInnerDag.filter (fun ρ_in => (outerOfDag ρ_in).contains r)).map
            (fun ρ_in => (ρ_in, (fd_sym.dagOuterEdgeDataTysAt r ρ_in).length))
          let outlOutTargets := (fd_sym.regions.filter (fun rl => (outlChildren rl).contains r)).map
            (fun rl => (rl, (fd_sym.remEdgeSlotTysFor r rl).length))
          if entry.2.1 then
            match entry.2.2 with
            | [b_pipe, b_main] =>
                let outerParents := ((outerOfDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).map
                  (fun ρ' => (ρ', (fd_sym.dagOuterEdgeDataTysAt ρ' r).length))
                iprop(ConcreteAbsInterpDagPipeG γt E
                  resBor (retResLoanPullback ctx₁ L muts_ret) remAbs outerChildEdge
                  (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                  (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                  r (llbcDagPendingLoansListAt r fd_sym.params arg_llbcs) outerParents
                  (llbcDagPendingBorrowsAt r fd_sym.retTy v_ret_llbc) (fd_sym.remSlotTysFor r).length
                  b_pipe (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature) ∗
                ConcreteAbsInterpDagMainG γt E
                  resBor (retResLoanPullback ctx₁ L muts_ret) remAbs outerChildEdge outlEdge
                  (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                  (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                  (dagOutlEdgeShr ctx₁ edges fd_sym.regions absIds)
                  r Bool.true (llbcLoansAt r fd_sym.retTy v_ret_llbc)
                  (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++ llbcDagRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc)
                  (adtShrSlotsAt r fd_sym.retTy v_ret_llbc ++ llbcDagAdtShrSlotsAt r fd_sym.retTy v_ret_llbc)
                  (fd_sym.remSlotTysFor r).length outlInEdges
                  (llbcBorrowsOutListAtNested r fd_sym.params arg_llbcs)
                  (((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                    ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2))
                  ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++
                    llbcDagAdtShrSlotsAt r q.1.2 q.2)
                  nestOutTargets outlOutTargets (shrTokAt r shrRets) (shrTokAt r shrArgs)
                  b_main (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature))
            | _ => iprop(False)
          else
            match entry.2.2 with
            | [b_main] =>
                ConcreteAbsInterpDagMainG γt E
                  resBor (retResLoanPullback ctx₁ L muts_ret) remAbs outerChildEdge outlEdge
                  (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                  (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
                  (dagOutlEdgeShr ctx₁ edges fd_sym.regions absIds)
                  r Bool.false (llbcLoansAt r fd_sym.retTy v_ret_llbc)
                  (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc)
                  (adtShrSlotsAt r fd_sym.retTy v_ret_llbc)
                  0 outlInEdges
                  (llbcBorrowsOutListAtNested r fd_sym.params arg_llbcs)
                  ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
                  ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
                  nestOutTargets outlOutTargets (shrTokAt r shrRets) (shrTokAt r shrArgs)
                  b_main (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature)
            | _ => iprop(False)) := by
  intro nestedInnerDag outerOfDag outlChildren
  let Ω₁ := fd_sym.finalSymState v_out A_sig
  have hnest_nil : fd_sym.nestedInnerRegionsDag = [] :=
    nestedInnerRegionsDag_eq_nil_of_hasNonStaticMutSignature_false fd_sym hm hparamShape hretShape
  have hrem_edge_nil : ∀ rs rl, fd_sym.remEdgeSlotTysFor rs rl = [] := fun rs rl =>
    FunDecl.remEdgeSlotTysFor_nil fd_sym (hnoMutRemEmpty hm).2 (hnoMutRemEmpty hm).1 rs rl
  obtain ⟨_, hp_no, hr_no⟩ := (FunDecl.hasNonStaticMutSignature_eq_false_iff fd_sym).mp hm
  have hp_no_all : ∀ p ∈ fd_sym.params, p.2.hasNonStaticMutBorrows = Bool.false := fun p hp => by
    have ha := List.any_eq_false.mp hp_no p hp
    exact Bool.eq_false_iff.mpr ha
  iintro ⟨Habs, Hpool⟩
  icases dag_regions_split_bundle hret' hlen_abs hnodupReg hnodupAll hnoStaticReg hb_ret hb_p hA_sig
    habs_nd hqt hls_pool_nd hls_pool_cov hnd_ext hfout_dom hreq hA_ret_mem $$ [Habs Hpool] with
    ⟨%⟨hdisj_ri, hrf_in, hfa_in, hws_outl_sub, hnd_outl_in⟩, Hcomb⟩
  · isplitl [Habs]; · iexact Habs
    · iexact Hpool
  have hpass_gen : ∀ (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
      (_hmain_fn : ∀ {r : RegionVar} (_hr : r ∈ fd_sym.regions),
        let id_p := (lookupDagAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) r).getD 0
        let id_m := (lookupDagAbsId? (absIds.zip fd_sym.regions) r).getD 0
        let isInner := fd_sym.nestedInnerRegionsDag.contains r
        let outlInRegs := outlChildren r
        let nestInners := fd_sym.nestedInnerRegionsDag.filter (fun ρ_in => (fd_sym.outerRegionsOfInnerDag ρ_in).contains r)
        let outlOutRegs := fd_sym.regions.filter (fun rl => (outlChildren rl).contains r)
        OwnAbsEntryNested γt E L S S_sym ρ₁ ctx₁ (fracsAbsReq id_m) (fracsAbsOut id_m)
            (mainRegAbsDag fd_sym absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks Bool.false r)
            (edgesExtraOuts edges id_m) (edgesExtraIns edges id_m)
            (edgesExtraShrOuts edges id_m) (edgesExtraShrIns edges id_m) ∗
          shrTokBag γt L S (regionPoolInFrac shrs_ret paramShrs.flatten fracsAbsReq f_pool r id_m)
            (regionPoolInLs shrs_ret paramShrs.flatten r) ⊢
          ∃ v_back, ⌜ρ₁.getBack id_m = some v_back⌝ ∗
            ConcreteAbsInterpDagMainG γt E
              resBor (retResLoanPullback ctx₁ L muts_ret)
              (dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks)
              (retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
              (dagOutlEdge γt L S_sym ctx₁ edges fd_sym.regions absIds outlLinks)
              (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
              (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
              (dagOutlEdgeShr ctx₁ edges fd_sym.regions absIds)
              r isInner (llbcLoansAt r fd_sym.retTy v_ret_llbc)
              (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++ llbcDagRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc)
              (adtShrSlotsAt r fd_sym.retTy v_ret_llbc ++ llbcDagAdtShrSlotsAt r fd_sym.retTy v_ret_llbc)
              (if isInner then (fd_sym.remSlotTysFor r).length else 0)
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
              (nestInners.map fun ρ_in => (ρ_in, (fd_sym.dagOuterEdgeDataTysAt r ρ_in).length))
              (outlOutRegs.map fun rl => (rl, (fd_sym.remEdgeSlotTysFor r rl).length))
              (shrTokAt r shrRets) (shrTokAt r shrArgs)
              (normalizeBackIn (fd_sym.mainInDataTysDagAt r) fun ins => do
                let outs ← v_back (permMainDagIn fd_sym Ω₁ (if isInner = Bool.true then some id_p else none) id_m r ins)
                return permMainDagOut fd_sym Ω₁ id_m r ins outs)
              (LeanDev.ITree.Iris.pureShrM GF Eff)),
      ∀ (ps : List (AbsId × RegionVar)),
        (∀ p ∈ ps, p ∈ absIds.zip fd_sym.regions) →
        ([∗list] p ∈ ps,
          ([∗list] A ∈ (if fd_sym.nestedInnerRegionsDag.contains p.2 then
              [pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe P_ext pipeLinks Bool.false p.2,
               mainRegAbsDag fd_sym absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks Bool.false p.2]
            else [mainRegAbsDag fd_sym absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks Bool.false p.2]),
            OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ (fracsAbsReq A.absId) (fracsAbsOut A.absId) A
              (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
              (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId)) ∗
          shrTokBag γt L S (regionPoolInFrac shrs_ret paramShrs.flatten fracsAbsReq f_pool p.2 p.1)
            (regionPoolInLs shrs_ret paramShrs.flatten p.2)) ⊢
        ([∗list] r ∈ ps.map Prod.snd,
          let outlInEdges := (outlChildren r).map
            (fun rs => (rs, (fd_sym.remEdgeSlotTysFor rs r).length))
          let outlOutTargets := (fd_sym.regions.filter (fun rl => (outlChildren rl).contains r)).map
            (fun rl => (rl, (fd_sym.remEdgeSlotTysFor r rl).length))
          ConcreteAbsInterpDagMainG γt E
            resBor (retResLoanPullback ctx₁ L muts_ret)
            (fun _ _ => iprop(emp)) (fun _ _ _ => iprop(emp)) (fun _ _ _ => iprop(emp))
            (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
            (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
            (dagOutlEdgeShr ctx₁ edges fd_sym.regions absIds)
            r Bool.false (llbcLoansAt r fd_sym.retTy v_ret_llbc)
            (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc)
            (adtShrSlotsAt r fd_sym.retTy v_ret_llbc)
            0 outlInEdges
            (llbcBorrowsOutListAtNested r fd_sym.params arg_llbcs)
            ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
            ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
            [] outlOutTargets (shrTokAt r shrRets) (shrTokAt r shrArgs)
            (unitBackITreeNested (Eff := Eff)) (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature)) := by
    intro resBor hmain_fn ps hps
    induction ps with
    | nil =>
      iintro _
      simp only [List.map_nil]
      iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    | cons hd tl ih =>
      rcases hd with ⟨id_m, r⟩
      have hz_mem : (id_m, r) ∈ absIds.zip fd_sym.regions := hps (id_m, r) (.head _)
      have hr : r ∈ fd_sym.regions := (List.of_mem_zip hz_mem).2
      have hid_m_eq : (lookupDagAbsId? (absIds.zip fd_sym.regions) r).getD 0 = id_m := by
        obtain ⟨k, hk, hzk⟩ := List.getElem_of_mem hz_mem
        have hk_r : k < fd_sym.regions.length := by simp [List.length_zip] at hk; omega
        rw [List.getElem_zip] at hzk
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzk
        rw [lookupDagAbsId?_getElem hlen_abs hnodupReg hk_r]; rfl
      have hnf : fd_sym.nestedInnerRegionsDag.contains r = Bool.false := by simp [hnest_nil]
      have hr_nni : r ∉ nestedInnerRegionsDagOf fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy := by
        rw [← fd_nestedInnerRegionsDag_eq, hnest_nil]; exact fun hm => by cases hm
      have houtl_in_eq :
          (outlChildren r).map (fun rs => (rs, (outlLinks (rs, r)).length)) =
          (outlChildren r).map (fun rs => (rs, (fd_sym.remEdgeSlotTysFor rs r).length)) :=
        List.map_congr_left fun rs hrs => congrArg (rs, ·)
          (outlLink_length_eq_remEdgeSlotTysFor (houtlLinksValid r hr rs hrs) (houtlLinkTys r hr rs hrs))
      have hin_sum : (((outlChildren r).map fun rs =>
          (rs, (fd_sym.remEdgeSlotTysFor rs r).length)).map Prod.snd).sum = 0 := by
        rw [List.map_map, Function.comp_def]
        induction (outlChildren r) with
        | nil => rfl
        | cons rs rest ihs => simp [hrem_edge_nil rs r, ihs]
      have hout_sum : (((fd_sym.regions.filter (fun rl => (outlChildren rl).contains r)).map
          fun rl => (rl, (fd_sym.remEdgeSlotTysFor r rl).length)).map Prod.snd).sum = 0 := by
        rw [List.map_map, Function.comp_def]
        induction (fd_sym.regions.filter (fun rl => (outlChildren rl).contains r)) with
        | nil => rfl
        | cons rl rest ihl => simp [hrem_edge_nil r rl, ihl]
      have hne_r : r ≠ staticRegion := ne_staticRegion_of_mem_regions hnoStaticReg hr
      have hret_loans_nil : llbcLoansAt r fd_sym.retTy v_ret_llbc = [] :=
        llbcLoansAt_eq_nil_of_hasNonStaticMutBorrows_false hne_r v_ret_llbc hr_no
      have hret_pmut_nil : llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc = [] :=
        llbcMutProjSlotsAt_eq_nil_of_hasNonStaticMutBorrows_false v_ret_llbc hretShape hr_no
      have hret_dpmut_nil := llbcDagRetMutProjSlotsAt_eq_nil_of_not_inner hr_nni hr v_ret_llbc
      have hret_pshr_nil := (llbcDagAdtShrSlotsAt_eq_nil_of_not_inner hr hr_nni).2 v_ret_llbc
      have hp_bor_nil : llbcBorrowsOutListAtNested r fd_sym.params arg_llbcs = [] :=
        llbcBorrowsOutListAtNested_eq_nil_of_hasNonStaticMutBorrows_false hne_r hp_no_all
      have hp_pmut_nil : ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro q hq
        exact llbcMutProjSlotsAt_eq_nil_of_hasNonStaticMutBorrows_false q.2
          (List.all_eq_true.mp hparamShape q.1.2 (List.mem_map_of_mem (List.of_mem_zip hq).1))
          (hp_no_all q.1 (List.of_mem_zip hq).1)
      iintro Hcons
      icases BI.BigSepL.bigSepL_cons.mp $$ Hcons with ⟨⟨Habs_hd, Hpool_hd⟩, Htl⟩
      icases ih (fun p hp => hps p (.tail _ hp)) $$ Htl with Htl_res
      irevert Habs_hd
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      iintro Habs_hd
      icases BI.BigSepL.bigSepL_cons.mp $$ Habs_hd with ⟨Hmain_entry, _⟩
      have hmain_id_eq : (mainRegAbsDag fd_sym absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks Bool.false r).absId =
          (lookupDagAbsId? (absIds.zip fd_sym.regions) r).getD 0 := rfl
      icases (hmain_fn hr) $$ [Hmain_entry Hpool_hd] with ⟨%b_m, _, Hmain_c⟩
      · isplitl [Hmain_entry]
        · irevert Hmain_entry; rw [hmain_id_eq]; iintro H; iexact H
        · irevert Hpool_hd; rw [← hid_m_eq]; iintro H; iexact H
      irevert Hmain_c
      rw [hnf, houtl_in_eq, hret_dpmut_nil, hret_pshr_nil]
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      have hnest_filt_nil : (fd_sym.nestedInnerRegionsDag.filter (fun ρ_in =>
          (fd_sym.outerRegionsOfInnerDag ρ_in).contains r)).map
          (fun ρ_in => (ρ_in, (fd_sym.dagOuterEdgeDataTysAt r ρ_in).length)) = [] := by
        simp [hnest_nil]
      rw [hnest_filt_nil, hret_loans_nil, hret_pmut_nil, hp_bor_nil, hp_pmut_nil]
      iintro Hmain_c
      ihave Hmain_unit := concreteAbsInterpDagMainG_unitBack_of_noMut
        (targetPure := !fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature) hpure hin_sum hout_sum $$ Hmain_c
      simp only [List.map_cons]
      iapply BI.BigSepL.bigSepL_cons.mpr
      isplitl [Hmain_unit]
      · irevert Hmain_unit; rw [hret_loans_nil, hret_pmut_nil, hp_bor_nil, hp_pmut_nil]
        iintro H; iexact H
      · iexact Htl_res
  ihave Hres := hpass_gen _
    (fun {r} hr => dag_main_extract_one hctx hwsDag hret' hlen_abs hlen_pipe hnodupReg hnd_nest hnodupAll hnoStaticReg
      hlen_arg hlen_hvs htm_ret htm_args hb_ret hb_p hnd_pl hL_ext hS_ext hmap_m_ext hmap_s_ext hA_sig
      habs_nd hlinksValid hlinkTys houter_links hlinksOrder houtlLinksValid houtlLinkTys
      houtlLinksOrder houtlOutLinksOrder houtlInLinksOrder hws_outl_sub hnd_outl_in hedges
      hchildTys hprojs_shr hS_sym_cov hret_pmut hret_pshr hpmut_ext hpshr_ext
      (fun ℓ q hq => (hqt ℓ q hq).2.2) hdisj_ri
      hrf_in hfa_in (by rw [hm, hnoPure]) hnoMutRemEmpty hr)
    (absIds.zip fd_sym.regions) (fun _ h => h) $$ Hcomb
  have hmap_snd : (absIds.zip fd_sym.regions).map Prod.snd = fd_sym.regions :=
    List.map_snd_zip (Nat.le_of_eq hlen_abs.symm)
  irevert Hres
  rw [hmap_snd]
  iintro Hres
  have hpair_eq : pairRegionsWithDagBacks fd_sym.regions nestedInnerDag
      (fd_sym.regions.flatMap fun r =>
        if nestedInnerDag.contains r then
          [unitBackITreeNested (Eff := Eff), unitBackITreeNested (Eff := Eff)]
        else [unitBackITreeNested (Eff := Eff)]) =
      fd_sym.regions.map (fun r => (r, Bool.false, [unitBackITreeNested (Eff := Eff)])) := by
    have h1 : (fd_sym.regions.flatMap fun r =>
        if nestedInnerDag.contains r then
          [unitBackITreeNested (Eff := Eff), unitBackITreeNested (Eff := Eff)]
        else [unitBackITreeNested (Eff := Eff)]) =
        fd_sym.regions.flatMap (fun _ => [unitBackITreeNested (Eff := Eff)]) := by
      dsimp only [nestedInnerDag]
      simp [hnest_nil]
    rw [h1]
    have h2 : pairRegionsWithDagBacks fd_sym.regions nestedInnerDag
        (fd_sym.regions.flatMap (fun _ => [unitBackITreeNested (Eff := Eff)])) =
        pairRegionsWithDagBacks fd_sym.regions []
          (fd_sym.regions.flatMap (fun _ => [unitBackITreeNested (Eff := Eff)])) := by
      dsimp only [nestedInnerDag]; rw [hnest_nil]
    rw [h2]
    exact pairRegionsWithDagBacks_map_unitBack fd_sym.regions
  iexists _,
    (fun _ _ => iprop(emp)), (fun _ _ _ => iprop(emp)), (fun _ _ _ => iprop(emp))
  isplitl []
  · ipureintro; exact initResBorPullbackDag_dup hctx muts
  · irevert Hres
    rw [hpair_eq, BI.BigSepL.bigSepL_map (f := fun r => (r, Bool.false, [unitBackITreeNested (Eff := Eff)]))]
    dsimp only [nestedInnerDag]
    simp only [hnest_nil, List.filter_nil, List.map_nil, Bool.false_eq_true, ↓reduceIte]
    iintro H; iexact H

theorem finalSymDag_exit_to_funSpecPostNested {hlc : HasLC} {γt : LLBC.ThreadId}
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
    {paramVals : List Val} {A_in : List RegionAbs} {Ω₀ Ω' Ω₁ : State}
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
    (hfinal : FinalSymDag fd.toSymbolicFunDecl absIds A_ext Ω₀ Ω' Ω₁)
    {k_ret : ContITree Eff (FnOutcome Eff)}
    (hsrel : StateRelITree Ω' Ω₁
      (finalContDagITree fd.toSymbolicFunDecl ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁) k_ret)
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
    (hb : InitParamsBundleDag fd.toSymbolicFunDecl.params A_ext P_ext paramVals
      A_out_params P_out_params i.arg_llbcs i.arg_hvs i.shrArgs muts paramShrs syms symBs)
    (hmut_pl_nodup : (muts.map InitMutLeaf.ℓ_pl).Nodup)
    (hL_ext : ∀ ℓ ℓ_pl, initLoanExt muts paramShrs.flatten ℓ = some ℓ_pl → ℓ_pl = ℓ_pl)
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
    (hb_len : paramBlocks.length = fd.decl.params.length)
    (hl_loc_len : localBlocks'.length = fd.decl.locals.length)
    {ctx : NestedResCtx GF} {ρ' : SemEnv Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    (hrwf : NestedReorgBaseWF Ω' ρ') (hctx : CtxWF ctx)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true) :
    ⊢@{IProp GF}
      OwnStateNestedBaseFrameAt γt E (entryBMap fd.toSymbolicFunDecl paramBlocks localBlocks' retBlock)
        (shrExtFullFold paramShrs.flatten) (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten)
        ctx Ω' ρ' (initExtSymCtxDag symBs) -∗
      LeanDev.ITree.Iris.wpMWithFail E i.Φ_fail (k_ret ρ') i.Ψ_itree -∗
      LLBC.Iris.LWP γt
        (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.decl.retTy.sizeof
          (PL.Iris.Expr.val (PL.Iris.RtVal.eff PL.Iris.Effect.ret)))
        st E (funSpecPostNested γt E i) := by
  let _ := hL_ext
  let fd_sym := fd.toSymbolicFunDecl
  have hnoPure : (!fd_sym.isPureShrCallee) = Bool.false := rfl
  have hnoStaticReg : fd_sym.regions.contains staticRegion = Bool.false :=
    fd_sym.regionsStaticWF_not_contains_static hwf_reg
  have hparamShape : (fd_sym.params.map Prod.snd).all Ty.staticShapeOk = Bool.true :=
    regionsStaticWF_params_staticShapeOk_all hwf_reg
  have hregs_r_all : ∀ ρ ∈ fd_sym.retTy.allRegions, ρ ∈ staticRegion :: fd_sym.regions :=
    regionsStaticWF_ret_allRegions hwf_reg
  have hnd_nest : fd_sym.nestedInnerRegionsDag.Nodup := hnodupReg.sublist List.filter_sublist
  have hfinal' : FinalSymDag fd.toSymbolicFunDecl absIds A_ext Ω₀ Ω' Ω₁ := hfinal
  cases hfinal' with
  | @mk pipeIds A_ext_pipe v_out A_out_ret_main A_out_ret_pipe pipeLinks outlLinks A_sig staticId_f
      _ _ hlenPipe hnodupAll hpipe₀ _ hret'
      hlinksValid hlinkTys houter_links hlinksOrder
      houtlLinksValid houtlLinkTys _ houtlLinksOrder houtlOutLinksOrder houtlInLinksOrder
      hnoMutRemEmpty hA_sig_eq hstaticDisj_f _ hretShape =>
    have hpipe_eq_res := pipeIds_eq_of_hpipe0_dag hlenAbs hlenPipe_i hlenPipe hnodupReg hnd_nest
      hnodupAll hnoStaticReg hA_in hΩ₀ hpipe₀
    have hpipeIds_eq : pipeIds = pipeIds_i := hpipe_eq_res.1
    have hA_ext_pipe_eq : ∀ r ∈ fd_sym.nestedInnerRegionsDag, A_ext_pipe r = P_ext r := fun r hr => by
      rw [hpipe_eq_res.2 r hr, pipe_ext_filter_isPendingProjLoans hb r]
    let A_sig_main_of (nps : Bool) :=
      let outlChildren := outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag
        fd_sym.outerRegionsOfInnerDag fd_sym.outlives
      buildDagAbsList fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds
        fd_sym.outerRegionsOfInnerDag fd_sym.outlives
        (fun ρ => (pipeLinks ρ).flatMap InternalLink.pipeVals)
        (fun ρ => A_out_ret_pipe ρ ++ P_ext ρ ++ (pipeLinks ρ).flatMap (InternalLink.pipeProjs ρ))
        (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++
          (pipeLinks ρ).flatMap InternalLink.mainVals ++
          (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap InternalLink.mainVals) ++
          (fd_sym.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun rl => (outlLinks (ρ, rl)).flatMap InternalLink.pipeVals))
        (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++
          (pipeLinks ρ).flatMap (InternalLink.mainProjs ρ) ++
          (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap (InternalLink.mainProjs rs)) ++
          (fd_sym.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun rl => (outlLinks (ρ, rl)).flatMap (InternalLink.pipeProjs ρ)))
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) nps
    let A_sig_main := A_sig_main_of (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee)
    have hA_sig_main_def : A_sig_main = A_sig_main_of (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) := rfl
    have hA_sig : A_sig = A_sig_main ++ mkStaticOutAbs staticId_f (A_out_ret_main staticRegion).1 := by
      rw [hA_sig_eq]
      exact congrArg (· ++ mkStaticOutAbs staticId_f (A_out_ret_main staticRegion).1)
        (buildDagAbsList_congr_pipeProjs_dag fd_sym absIds pipeIds A_out_ret_main A_ext
          A_out_ret_pipe P_ext A_ext_pipe pipeLinks outlLinks hA_ext_pipe_eq
          (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee))
    have hA_spec := FinalSymDag.mk_abs_spec hlenAbs hlenPipe hnodupAll hnodupReg hwsDag
      hstaticDisj_f hnoStaticReg hA_sig_eq
    have habs_nd : (A_sig.map RegionAbs.absId).Nodup := hA_spec.2.1
    have habs_main_nd : (A_sig_main.map RegionAbs.absId).Nodup :=
      (List.nodup_append.mp (by rwa [hA_sig, List.map_append] at habs_nd)).1
    have hmem_ids_main : ∀ A ∈ A_sig_main, A.absId ∈ absIds ++ pipeIds := by
      intro A hA
      rcases buildDagAbsList_mem_cases hA with ⟨r_p, _, hni_p, rfl⟩ | ⟨r_m, hr_m, rfl⟩
      · obtain ⟨id_p, hm_p, hl_p⟩ := lookupDagAbsId?_mem hlenPipe hnd_nest hni_p
        dsimp only; rw [hl_p]; exact List.mem_append_right _ hm_p
      · obtain ⟨id_m, hm_m, hl_m⟩ := lookupDagAbsId?_mem hlenAbs hnodupReg hr_m
        dsimp only; rw [hl_m]; exact List.mem_append_left _ hm_m
    have hstatic_not_ids : staticId_f ∉ A_sig_main.map RegionAbs.absId := by
      intro hm; obtain ⟨A, hA, heq⟩ := List.mem_map.mp hm
      exact hstaticDisj_f (heq ▸ hmem_ids_main A hA)
    have hwaits_disj_f : ∀ C ∈ A_sig_main, staticId_f ∉ C.waitsOn := by
      intro C hC hw
      obtain ⟨P, hP, hPid, _⟩ := (buildDagAbsList_consumers_match_waitsOn hlenAbs hlenPipe hnodupAll
        hnodupReg hnd_nest fd_sym.nestedInnerRegionsDag_sub).2.1 C hC staticId_f hw
      exact hstaticDisj_f (hPid ▸ hmem_ids_main P hP)
    have hbuild_eq := buildDagAbsList_eq_flatMap_dag fd_sym absIds pipeIds
      A_out_ret_main A_ext A_out_ret_pipe P_ext pipeLinks outlLinks (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee)
    have hA_ret_mem : ∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 →
        ∃ A ∈ A_sig, .loanShr ℓ v ∈ A.vals := by
      intro r ℓ v hw
      rcases List.mem_cons.mp (hregs_r_all r (projOutputDag_vals_mem_allRegions hret' hw)) with rfl | hr
      · rw [hA_sig]
        have hne_nil : ((A_out_ret_main staticRegion).1.isEmpty) = Bool.false :=
          Bool.eq_false_iff.mpr fun he => by rw [List.isEmpty_iff.mp he] at hw; cases hw
        refine ⟨{ absId := staticId_f, regions := [staticRegion], vals := (A_out_ret_main staticRegion).1, projs := [] },
          List.mem_append_right _ ?_, hw⟩
        dsimp only [mkStaticOutAbs]; rw [hne_nil]; exact .head _
      · have hmem : mainRegAbsDag fd_sym absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks
            (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) r ∈ A_sig_main := by
          dsimp only [A_sig_main, A_sig_main_of]; rw [hbuild_eq]
          refine List.mem_flatMap.mpr ⟨r, hr, ?_⟩
          by_cases hc : fd_sym.nestedInnerRegionsDag.contains r = Bool.true
          · simp only [hc, ↓reduceIte]; exact .tail _ (.head _)
          · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]; exact .head _
        exact ⟨_, by rw [hA_sig]; exact List.mem_append_left _ hmem,
          List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hw)))⟩
    have hA_ret_mem_st : ∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 →
        ∃ A ∈ (fd_sym.finalSymState v_out A_sig).abs, .loanShr ℓ v ∈ A.vals := by
      intro r ℓ v hw
      rw [FunDecl.finalSymState_abs]; exact hA_ret_mem r ℓ v hw
    have hregs_r' : ∀ r, (A_out_ret_main r).1 ≠ [] → r ∈ staticRegion :: fd_sym.regions := fun r hne_r => by
      obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne_r
      exact hregs_r_all r (projOutputDag_vals_mem_allRegions hret' hw)
    have hmap_ids_eq : ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) = A_sig_main.map RegionAbs.absId := by
      dsimp only [A_sig_main, A_sig_main_of]
      rw [hΩ₀, FunDecl.initSymState_abs, hA_in,
        filter_not_isStatic_append_mkStaticOutAbs _ _ (filter_not_isStatic_buildDagAbsList hnoStaticReg),
        hpipeIds_eq]
      exact buildDagAbsList_map_absId_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hdisjExt_m : ∀ m ∈ muts, m.ρ ≠ staticRegion → initLoanExt muts paramShrs.flatten m.ℓ_ext = some m.ℓ_pl := by
      intro m hm hne_m
      dsimp only [initLoanExt]
      simp only [list_find?_filter_key_unique (fun x : InitMutLeaf => x.ρ != staticRegion) InitMutLeaf.ℓ_ext
        hb.muts_ext_nodup hm, bne_iff_ne.mpr hne_m, ↓reduceIte]
    have hdisjExt_s : ∀ e ∈ paramShrs.flatten, e.ρ ≠ staticRegion →
        initLoanExt muts paramShrs.flatten e.ℓ_ext = some e.ℓ_pl ∧
        initShrExt paramShrs.flatten e.ℓ_ext = some (e.u_pl, e.hv) := by
      intro e he hne_e
      have hm_none : muts.find? (fun m => m.ρ != staticRegion && m.ℓ_ext == e.ℓ_ext) = none :=
        list_find?_filter_eq_none_of_find?_none _ _
          (List.find?_eq_none.mpr fun m hm hbeq => hb.ext_mut_shr_disj m hm e he (beq_iff_eq.mp hbeq))
      refine ⟨?_, ?_⟩
      · dsimp only [initLoanExt]
        rw [hm_none]
        simp only [list_find?_filter_key_unique (fun x : InitShrLeaf => x.ρ != staticRegion) InitShrLeaf.ℓ_ext
          hb.shrs_ext_nodup he, bne_iff_ne.mpr hne_e, ↓reduceIte]
        rfl
      · dsimp only [initShrExt]
        simp only [list_find?_filter_key_unique (fun x : InitShrLeaf => x.ρ != staticRegion) InitShrLeaf.ℓ_ext
          hb.shrs_ext_nodup he, bne_iff_ne.mpr hne_e, ↓reduceIte]
        rfl
    iintro Hframe Hwp_ret
    imod (hstateRel hsub hsrel hrwf hctx) $$ Hframe Hwp_ret with
      ⟨%ρ₁, %ctx₁, %⟨hrwf₁, hctx₁⟩, Hframe₁, Hwp₁⟩
    have hctx₁_wf := hctx_univ ctx₁ hctx₁
    imod (finalSymDag_env_ret_extract hnodupVars hfinal hret' hA_ret_mem
      hb.symBs_ext_nodup hb_len hl_loc_len hrwf₁) $$ Hframe₁ with
      ⟨%bvs, %v_ret_llbc, %hv_ret, %L, %S, %S_sym, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool,
        %edges, %shrRets, %muts_ret, %shrs_ret, %symBs_ret,
        %⟨hbvs_fst, hS_sym_cov, hret_b, hls_pool_nd, hls_pool_cov, hreq, hqt,
          hL_ext, hS_ext, hedges, hfout_dom, hret_cond, hret_pmut, hret_pshr, hchildTys, hprojs_shr⟩,
        Hbvs, Hret_pt, Hraw_ret, Hpool, Habs⟩
    have hA_own_eq : OwnAbsListNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ fracsAbsReq fracsAbsOut A_sig
        (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) =
      OwnAbsListNested γt E L S S_sym ρ₁ ctx₁ fracsAbsReq fracsAbsOut
        (A_sig_main ++ mkStaticOutAbs staticId_f (A_out_ret_main staticRegion).1)
        (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) := by
      rw [hA_sig]
    irevert Habs; rw [hA_own_eq]; iintro Habs_app
    ihave Habs_main := ownAbsListNested_drop_mkStaticOutAbs A_sig_main staticId_f (A_out_ret_main staticRegion).1 $$ Habs_app
    have hmem_main_of : ∀ {A : RegionAbs}, A ∈ A_sig_main → A ∈ A_sig := fun hA => by
      rw [hA_sig]; exact List.mem_append_left _ hA
    have hmem_stat_of : ∀ {B : RegionAbs}, B ∈ mkStaticOutAbs staticId_f (A_out_ret_main staticRegion).1 → B ∈ A_sig := fun hB => by
      rw [hA_sig]; exact List.mem_append_right _ hB
    have hfold_eq : foldAbsFrac A_sig fracsAbsOut = foldAbsFrac A_sig_main fracsAbsOut := by
      rw [hA_sig]
      refine foldAbsFrac_append_mkStaticOutAbs fun B hB ℓ => ?_
      have hwf_B := (mkStaticOutAbs_staticWF (hret'.staticRegion_spec hretShape).2.2 B hB).2
      have hd := hfout_dom B (hmem_stat_of hB) ℓ
      rw [containsTopBorrowShrRes_false_of_staticWF hwf_B ℓ] at hd
      cases hf : fracsAbsOut B.absId ℓ with
      | none => rfl
      | some _ => rw [hf] at hd; cases hd
    have hedges_main : HandoffEdgesWF (fd_sym.finalSymState v_out A_sig_main) edges := by
      have hedges' := hedges
      rw [hA_sig] at hedges'
      exact handoffEdgesWF_drop_mkStaticOutAbs hwaits_disj_f hedges'
    have hchildTys_main := consumers_wf_drop_mkStaticOutAbs (As := A_sig_main)
      (staticId := staticId_f) (vals := (A_out_ret_main staticRegion).1)
      (by rw [← hA_sig]; exact hchildTys)
    have hprojs_shr_main : ∀ A ∈ A_sig_main, ∀ p ∈ A.projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) :=
      fun A hA => hprojs_shr A (hmem_main_of hA)
    have hfout_dom_main : ∀ A ∈ A_sig_main, ∀ ℓ, (fracsAbsOut A.absId ℓ).isSome = A.containsTopBorrowShrRes ℓ :=
      fun A hA => hfout_dom A (hmem_main_of hA)
    have hreq_main : ∀ ℓ, ∀ A ∈ A_sig_main, A.containsLoanShr ℓ = Bool.true →
        optQpLe (fracsAbsReq A.absId ℓ)
          (optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig_main fracsAbsOut ℓ))) := by
      intro ℓ A hA hc
      rw [← hfold_eq]
      exact hreq ℓ A (hmem_main_of hA) hc
    have hqt_main : ∀ ℓ q, shrExtFullFold paramShrs.flatten ℓ = some q →
        (fd_sym.finalSymState v_out A_sig).containsBorrowShrRes ℓ ∧
        ¬ (fd_sym.finalSymState v_out A_sig).containsLoanShr ℓ ∧
        optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig_main fracsAbsOut ℓ)) = some q := by
      intro ℓ q hq
      rw [← hfold_eq]
      exact hqt ℓ q hq
    have hret_sz_eq : fd_sym.retTy.sizeof = fd.decl.retTy.sizeof := by
      dsimp only [fd_sym, SafeFunDecl.toSymbolicFunDecl, toSymbolicFunDecl]
      have h1 := sizeof_toLLBCTy (toSymbolicTy fd.decl.retTy)
      rw [toLLBCTy_toSymbolicTy_eq_ns fd.decl.retTy] at h1
      exact h1.symm
    iapply (LLBC.Iris.lwp_callWrap_llbc_ret bvs hbvs_fst hret_b.ty_match.hasOuterLoan_false
      (hret_b.ty_match.sizeof_eq.trans hret_sz_eq)) $$ Hbvs Hret_pt
    iintro !> %vs_ret %hlen_vs_ret Hown_ret
    icases (muts_ret_nodup_of_ownVal_dag (nodup_static_cons_regions hnodupReg hnoStaticReg) hret' hret_b hregs_r')
      $$ Hown_ret with ⟨Hown_ret, %hnd_ret_pl⟩
    have hflat_f : fd.toSymbolicFunDecl.isStage1aFlatSig = Bool.false := by
      dsimp only [FunDecl.isStage1aFlatSig]
      rw [Bool.and_eq_false_iff]
      cases h1 : (nestedInnerRegionsDagOf fd.toSymbolicFunDecl.regions
          (fd.toSymbolicFunDecl.params.map Prod.snd) fd.toSymbolicFunDecl.retTy) with
      | nil =>
        right
        cases h2 : fd.toSymbolicFunDecl.outlives with
        | nil => exact absurd ⟨h1, h2⟩ hdag
        | cons _ _ => rfl
      | cons _ _ => left; rfl
    unfold funSpecPostNested; dsimp only []; rw [hi_fd, hflat_f, hnot1b]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hm : fd_sym.hasNonStaticMutSignature = Bool.true
    · icases (mkDag_regions_extract hctx₁_wf hdag hwsDag hret' hlenAbs hlenPipe hnodupReg hnd_nest
          hnodupAll hnoStaticReg hparamShape hlen_llbcs hlen_hvs hret_b.ty_match htm_args hext hret_b hb
          hmut_pl_nodup hnd_ret_pl hL_ext hS_ext hdisjExt_m hdisjExt_s hA_sig_main_def habs_main_nd
          hlinksValid hlinkTys houter_links hlinksOrder houtlLinksValid houtlLinkTys houtlLinksOrder
          houtlOutLinksOrder houtlInLinksOrder hnoMutRemEmpty hedges_main hchildTys_main hprojs_shr_main
          hS_sym_cov hret_pmut hret_pshr hpmut_ext hpshr_ext hqt_main hls_pool_nd hls_pool_cov
          hb.shrs_ext_nodup hfout_dom_main hreq_main hA_ret_mem_st hnoPure hpure) $$
          [Habs_main Hpool] with ⟨%resBor, %backs, %⟨hbor_dup, hbacks_len, hlook, hadapt_len⟩, Hconcs⟩
      · isplitl [Habs_main]; · iexact Habs_main
        · iexact Hpool
      have hlook_orig : lookupBacksITree ρ₁ ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) = some backs := by
        rwa [hmap_ids_eq]
      have hwp_eq := wpWithFail_finalContDagITree (LeanDev.ITree.Iris.HasMagicSpecs.mspecs (GF := GF) (E := Eff))
        E i.Φ_fail fd_sym ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) (fd_sym.finalSymState v_out A_sig) ρ₁
        hret_cond (backs := backs) (by rw [hm]; exact hlook_orig) i.Ψ_itree
      irevert Hwp₁
      dsimp only [LeanDev.ITree.Iris.wpMWithFail]
      rw [hwp_eq]
      iintro HΨ
      let backs_adapt := adaptFinalBacksDag fd_sym (fd_sym.finalSymState v_out A_sig)
        ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) backs
      have hbacks_adapt_eq : backs_adapt =
          adaptFinalBacksDag fd_sym (fd_sym.finalSymState v_out A_sig_main)
            (A_sig_main.map RegionAbs.absId) backs := by
        dsimp only [backs_adapt]
        rw [hmap_ids_eq, hA_sig,
          adaptFinalBacksDag_append_mkStaticOutAbs fd_sym v_out A_sig_main staticId_f _ _ hstatic_not_ids backs]
      have hnorm_len : (normalizeFinalBacksDag fd_sym backs_adapt).length =
          fd_sym.regions.length + fd_sym.nestedInnerRegionsDag.length := by
        have hlen_in := dagBackInDataTysList_len_dag fd_sym hnodupReg hnd_nest
        have hlen_ad : backs_adapt.length = fd_sym.dagBackInDataTysList.length := by
          rw [hbacks_adapt_eq, hadapt_len, hbacks_len, hlen_in]
        dsimp only [normalizeFinalBacksDag]
        rw [hlen_ad]; simp only [↓reduceIte, List.length_map, List.length_zip, hlen_in]
        omega
      iexists v_ret_llbc, hv_ret, (normalizeFinalBacksDag fd_sym backs_adapt), shrRets,
        resBor, (retResLoanPullback ctx₁ L muts_ret),
        (dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks),
        (retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds),
        (dagOutlEdge γt L S_sym ctx₁ edges fd_sym.regions absIds outlLinks),
        (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds),
        (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds),
        (dagOutlEdgeShr ctx₁ edges fd_sym.regions absIds)
      isplitl []
      · ipureintro
        refine ⟨hlen_vs_ret.trans hret_sz_eq.symm, hret_b.ty_match.isLLBC,
          hret_b.ty_match.hasOuterLoan_false, hret_b.ty_match.sizeof_eq, hret_b.ty_match, ?_,
          hret_b.shr_match, retResLoanPullback_indep hctx₁_wf.hresLoan_indep, hbor_dup,
          retResLoanPullback_dup hctx₁_wf.hresLoan_dup⟩
        rw [hm, hnorm_len, ← fd_nestedInnerRegionsDag_eq]; rfl
      isplitl [Hown_ret]; · iexact Hown_ret
      isplitl [Hraw_ret]; · iexact Hraw_ret
      isplitl [HΨ]; · rw [hm]; simp only [↓reduceIte]; iexact HΨ
      · irevert Hconcs
        rw [hm, ← hbacks_adapt_eq, ← fd_nestedInnerRegionsDag_eq, ← fd_outerRegionsOfInnerDag_eq]
        simp only [↓reduceIte]
        dsimp only [fd_sym]
        iintro H
        iapply (BI.BigSepL.bigSepL_mono ?_)
        rotate_left 1
        · iexact H
        · intro k entry _
          by_cases he : entry.2.1 = Bool.true
          · simp only [he, ↓reduceIte]
            cases entry.2.2 with
            | nil => exact .rfl
            | cons b_pipe bs' =>
              cases bs' with
              | nil => exact .rfl
              | cons b_main bs'' =>
                cases bs'' with
                | cons _ _ => exact .rfl
                | nil =>
                  dsimp only
                  iintro ⟨Hp, Hm⟩
                  isplitl [Hp]; · iexact Hp
                  · iexact Hm
          · have hef := Bool.eq_false_iff.mpr he
            simp only [hef, Bool.false_eq_true, ↓reduceIte]
            cases entry.2.2 with
            | nil => exact .rfl
            | cons b_main bs' =>
              cases bs' with
              | cons _ _ => exact .rfl
              | nil => dsimp only; iintro Hm; iexact Hm
    · have hmf : fd_sym.hasNonStaticMutSignature = Bool.false := Bool.eq_false_iff.mpr hm
      have hnps_f : (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) = Bool.false := by
        rw [hmf, hnoPure]
      have hA_sig_f : A_sig_main = A_sig_main_of Bool.false := congrArg A_sig_main_of hnps_f
      icases (mkDag_regions_extract_noMut hctx₁_wf hmf hwsDag hret' hlenAbs hlenPipe hnodupReg hnd_nest
          hnodupAll hnoStaticReg hparamShape hretShape hlen_llbcs hlen_hvs hret_b.ty_match htm_args
          hret_b hb hmut_pl_nodup hL_ext hS_ext hdisjExt_m hdisjExt_s hA_sig_f habs_main_nd
          hlinksValid hlinkTys houter_links hlinksOrder houtlLinksValid houtlLinkTys houtlLinksOrder
          houtlOutLinksOrder houtlInLinksOrder hnoMutRemEmpty hedges_main hchildTys_main hprojs_shr_main
          hS_sym_cov hret_pmut hret_pshr hpmut_ext hpshr_ext hqt_main hls_pool_nd hls_pool_cov
          hb.shrs_ext_nodup hfout_dom_main hreq_main hA_ret_mem_st hnoPure hpure) $$
          [Habs_main Hpool] with ⟨%resBor, %remAbs, %outerChildEdge, %outlEdge, %hbor_dup, Hconcs⟩
      · isplitl [Habs_main]; · iexact Habs_main
        · iexact Hpool
      have hwp_eq := wpWithFail_finalContDagITree (LeanDev.ITree.Iris.HasMagicSpecs.mspecs (GF := GF) (E := Eff))
        E i.Φ_fail fd_sym ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) (fd_sym.finalSymState v_out A_sig) ρ₁
        hret_cond (backs := []) (by simp [hmf]) i.Ψ_itree
      have hnorm_nil : normalizeFinalBacksDag fd_sym
          (adaptFinalBacksDag fd_sym (fd_sym.finalSymState v_out A_sig)
            ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) ([] : List (BackClosure Eff))) = [] := by
        have ha : adaptFinalBacksDag fd_sym (fd_sym.finalSymState v_out A_sig)
            ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) [] = ([] : List (BackClosure Eff)) := by
          dsimp only [adaptFinalBacksDag]
          split
          · rfl
          · cases fd_sym.regions with
            | nil => rfl
            | cons r rs =>
              dsimp only [adaptFinalBacksDagAux]
              split
              · cases (Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId with
                | nil => rfl
                | cons _ tl => cases tl <;> rfl
              · cases (Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId <;> rfl
        rw [ha]; dsimp only [normalizeFinalBacksDag]
        split <;> simp
      irevert Hwp₁
      dsimp only [LeanDev.ITree.Iris.wpMWithFail]
      rw [hwp_eq, hnorm_nil]
      iintro HΨ
      iexists v_ret_llbc, hv_ret, [], shrRets, resBor, (retResLoanPullback ctx₁ L muts_ret),
        remAbs, outerChildEdge, outlEdge,
        (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds),
        (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds),
        (dagOutlEdgeShr ctx₁ edges fd_sym.regions absIds)
      isplitl []
      · ipureintro
        refine ⟨hlen_vs_ret.trans hret_sz_eq.symm, hret_b.ty_match.isLLBC,
          hret_b.ty_match.hasOuterLoan_false, hret_b.ty_match.sizeof_eq, hret_b.ty_match, ?_,
          hret_b.shr_match, retResLoanPullback_indep hctx₁_wf.hresLoan_indep, hbor_dup,
          retResLoanPullback_dup hctx₁_wf.hresLoan_dup⟩
        rw [hmf]; rfl
      isplitl [Hown_ret]; · iexact Hown_ret
      isplitl [Hraw_ret]; · iexact Hraw_ret
      isplitl [HΨ]; · rw [hmf]; simp only [Bool.false_eq_true, ↓reduceIte]; iexact HΨ
      · irevert Hconcs
        rw [hmf, ← fd_nestedInnerRegionsDag_eq, ← fd_outerRegionsOfInnerDag_eq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [fd_sym]
        iintro H
        iapply (BI.BigSepL.bigSepL_mono ?_)
        rotate_left 1
        · iexact H
        · intro k entry _
          by_cases he : entry.2.1 = Bool.true
          · simp only [he, ↓reduceIte]
            cases entry.2.2 with
            | nil => exact .rfl
            | cons b_pipe bs' =>
              cases bs' with
              | nil => exact .rfl
              | cons b_main bs'' =>
                cases bs'' with
                | cons _ _ => exact .rfl
                | nil =>
                  dsimp only
                  iintro ⟨Hp, Hm⟩
                  isplitl [Hp]; · iexact Hp
                  · iexact Hm
          · have hef := Bool.eq_false_iff.mpr he
            simp only [hef, Bool.false_eq_true, ↓reduceIte]
            cases entry.2.2 with
            | nil => exact .rfl
            | cons b_main bs' =>
              cases bs' with
              | cons _ _ => exact .rfl
              | nil => dsimp only; iintro Hm; iexact Hm

end DagFinalExtract

/-! ## Section 3: Top-Level Stage 2b Function Body Soundness (`fn_body_sound_sym_dag`) -/

section DagFinalTopLevel

/-- Top-level Stage 2b soundness for general DAG functions (`BorrowChecksSemDag`),
    parameterized over any statement-hook invariant `CtxWF` refining `UniversalNestedCtxWF`. -/
theorem fn_body_sound_sym_dag_gen {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {CtxWF : NestedResCtx GF → Prop}
    {prog : Prog}
    (hooks : StmtNestedHooks GF Eff CtxWF prog)
    (hctx_univ : ∀ ctx, CtxWF ctx → UniversalNestedCtxWF ctx)
    (hctx_init : ∀ {ctx : NestedResCtx GF},
      UniversalNestedCtxWF ctx →
      ctx.remAbs = (fun _ _ _ => iprop(emp)) →
      ctx.remAbsShr = (fun _ _ => iprop(emp)) →
      ctx.edgeChildTys = (fun _ _ => []) →
      ctx.loanChildSlot? = (fun _ => none) → CtxWF ctx)
    {fnEnv : FnEnv Eff} {fd : SafeFunDecl} {f_sem : FnSem Eff}
    (hregs_prog : ∀ fn fd', prog.findFun? fn = some fd' → fd'.regions.Nodup)
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = fd.toSymbolicFunDecl) (hfind_sem : fnEnv i.fnName = some f_sem)
    (hnot1b : fd.toSymbolicFunDecl.isStage1bNested2Sig = Bool.false)
    (hbc : BorrowChecksSemDag prog fnEnv fd.toSymbolicFunDecl f_sem)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true) :
    ⊢@{IProp GF}
      □ ProgFnSpecsNested γt st E prog fnEnv -∗
      funSpecPreBodyNested γt E fnEnv i -∗
      ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
        ⌜paramBlocks.length = i.arg_pls.length ∧
         localBlocks'.length = (PL.compileFunDecl fd.decl).locals.length ∧
         ∀ x : PL.Var, calleeEnv x = PL.lookupVarBlock
           ((PL.compileFunDecl fd.decl).params.zip paramBlocks ++
             ((PL.compileFunDecl fd.decl).retVar, retBlock) ::
               ((PL.compileFunDecl fd.decl).locals.map Prod.fst).zip localBlocks') x⌝ -∗
        (retBlock ↦sz fd.decl.retTy.sizeof) -∗
        (⟨retBlock, 0⟩ ↦slice List.replicate fd.decl.retTy.sizeof PL.Cell.bot) -∗
        PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
          localBlocks'.zip ((PL.compileFunDecl fd.decl).locals.map fun p => List.replicate p.2 PL.Cell.bot)) -∗
        LLBC.Iris.LWP γt
          (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.decl.retTy.sizeof
            (PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd.decl).body))
          st E (funSpecPostNested γt E i) := by
  obtain ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen_SK,
    hwf_reg, hsem_eq, hexit⟩ := hbc
  let fd_sym := fd.toSymbolicFunDecl
  have hnodupReg : fd_sym.regions.Nodup := by
    have h1 := hregs_prog i.fnName i.fd i.hfd
    rwa [hi_fd] at h1
  have hnoStaticReg : fd_sym.regions.contains staticRegion = Bool.false :=
    fd_sym.regionsStaticWF_not_contains_static hwf_reg
  have hregs_p_ns : ∀ p ∈ fd_sym.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd_sym.regions :=
    fd_sym.regionsStaticWF_params_nonStaticRegions hwf_reg
  have hregs_p_all : ∀ p ∈ fd_sym.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ staticRegion :: fd_sym.regions :=
    regionsStaticWF_params_allRegions hwf_reg
  have hparamShape : (fd_sym.params.map Prod.snd).all Ty.staticShapeOk = Bool.true :=
    regionsStaticWF_params_staticShapeOk_all hwf_reg
  have hndR_all : (staticRegion :: fd_sym.regions).Nodup :=
    nodup_static_cons_regions hnodupReg hnoStaticReg
  cases hinit with
  | @mk pipeIds_i A_out_params P_ext P_out_params _ A_in staticId_i
      hdag hself hlenAbs hlenPipe_i hnodupAll_i
      hext hparams hdisjExtParams hdisjExtParamsSym hA_in hnodupVars hnodupReg_s hwsDag
      hstaticDisj_i _ _ =>
    let Ω₀_s := fd_sym.initSymState paramVals A_in
    have hΩ₀ : Ω₀_s = fd_sym.initSymState paramVals A_in := rfl
    iintro #Hspecs Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock %⟨hb_len, hl_loc_len, henv⟩ Hret_sz Hret_sl Hblks
    have hb_len_f : paramBlocks.length = fd.decl.params.length := by
      rw [hb_len, i.hlen_pls, hi_fd]; simp [SafeFunDecl.toSymbolicFunDecl, toSymbolicFunDecl]
    have hl_loc_len_f : localBlocks'.length = fd.decl.locals.length := by
      rw [hl_loc_len]; simp [PL.compileFunDecl]
    have hflat_i : i.fd.isStage1aFlatSig = Bool.false := by
      rw [hi_fd]
      dsimp only [FunDecl.isStage1aFlatSig]
      rw [Bool.and_eq_false_iff]
      cases h1 : (nestedInnerRegionsDagOf fd.toSymbolicFunDecl.regions
          (fd.toSymbolicFunDecl.params.map Prod.snd) fd.toSymbolicFunDecl.retTy) with
      | nil =>
        right
        cases h2 : fd.toSymbolicFunDecl.outlives with
        | nil => exact absurd ⟨h1, h2⟩ hdag
        | cons _ _ => rfl
      | cons _ _ => left; rfl
    have hnot1b_i : i.fd.isStage1bNested2Sig = Bool.false := by
      rw [hi_fd]; exact hnot1b
    icases funSpecPreBodyNested_extract_dag hflat_i hnot1b_i $$ Hpre with
      ⟨Hpre, %⟨hll_i, hlh_i, _, htm_i, hsm_i⟩⟩
    have hlen_llbcs : fd_sym.params.length = i.arg_llbcs.length := by
      dsimp only [fd_sym]; rw [← hi_fd, hll_i]
    have hlen_hvs : i.arg_hvs.length = fd_sym.params.length := by
      dsimp only [fd_sym]; rw [← hi_fd, hlh_i]
    have htm_f : List.Forall₂ (fun p v_hv => TyMatchesLLBCDag p.2 v_hv.1 v_hv.2)
        fd_sym.params (i.arg_llbcs.zip i.arg_hvs) := by
      dsimp only [fd_sym]; rwa [← hi_fd]
    have hsm_f : ShrTokMatch i.shrArgs ((fd_sym.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
        fun q => llbcShrLeavesDag q.1.2 q.2.1 q.2.2) := by
      dsimp only [fd_sym]; rwa [← hi_fd]
    have hfacts := wellShapedDagSig_params_facts hdag hwsDag hparamShape hregs_p_ns
    obtain ⟨muts₀, paramShrs₀, syms₀, symBs₀, hb₀, _, _, _⟩ :=
      InitParamsBundleDag.exists_of_projOutputDagList (GF := GF) (γt := γt)
        hext hparams hlen_llbcs.symm hlen_hvs hfacts htm_f hsm_f
    have hmut_regs₀ : ∀ m ∈ muts₀, m.ρ ∈ staticRegion :: fd_sym.regions := fun m hm => by
      have hme := (hb₀.ext_mem m.ρ (.borrowMut m.ℓ_ext (.ignored m.τ))).mpr (.inr ⟨m, hm, rfl, rfl⟩)
      obtain ⟨τ, hτ, hr⟩ := initExternDagList_vals_mem_allRegions_dag hext hme
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
      exact hregs_p_all p hp m.ρ hr
    have hsem_eq' : ∀ args : EraseTuple (fd_sym.params.map Prod.snd),
        f_sem (toDataTuple (fd_sym.params.map Prod.snd) args) =
          initSymWrapITree fd_sym (A_in.map RegionAbs.absId) paramVals A_in e_body
            (toDataTuple (fd_sym.params.map Prod.snd) args) := by
      intro args
      have h1 := hsem_eq args
      rwa [FunDecl.initSymState_abs] at h1
    ihave ⟨Hpre, %hmut_pl_nodup₀⟩ :
        funSpecPreBodyNested γt E fnEnv i ∗ ⌜(muts₀.map InitMutLeaf.ℓ_pl).Nodup⌝ $$ [Hpre]
    · irevert Hpre; dsimp only [funSpecPreBodyNested]
      iintro ⟨%f_sem', %⟨hfn', hll', hlh', hws', htm', hsm'⟩, Hown, Hshr, Hwp⟩
      have hlen_pl_eq : i.arg_pls.length = fd_sym.params.length := by
        rw [i.hlen_pls, hi_fd]
      icases (muts_pl_nodup_of_ownVal_dag (γt := γt) hndR_all hlen_pl_eq hlen_llbcs.symm htm_f
          hb₀.mut_llbc hmut_regs₀) $$ Hown with ⟨Hown, %hnd₀⟩
      isplitl [Hown Hshr Hwp]
      · iexists f_sem'
        isplitl []; · ipureintro; exact ⟨hfn', hll', hlh', hws', htm', hsm'⟩
        isplitl [Hown]; · iexact Hown
        isplitl [Hshr]; · iexact Hshr
        · iexact Hwp
      · ipureintro; exact hnd₀
    iapply LLBC.Iris.LUpd_lwp
    imod (initSymDag_entry_sound hi_fd hfind_sem hdag hnot1b hself hlenAbs hlenPipe_i hnodupAll_i
      hext hparams hdisjExtParams hdisjExtParamsSym hA_in hnodupVars hnodupReg_s
      hstaticDisj_i hnoStaticReg hparamShape hregs_p_ns
      hsem_eq' hb_len hl_loc_len henv) $$ Hpre Hret_sz Hret_sl Hblks with
      ⟨%muts, %paramShrs, %syms, %symBs, %ctx₀, %ρ₀,
        %⟨hb, _, _, hpmut_ext, hpshr_ext, henv_bmap, hrwf₀, hctx₀_rem, hctx₀_remShr, hctx₀_ct, hctx₀_lcs, hctx₀_wf⟩,
        Hframe₀, Hwp₀⟩
    iapply LLBC.Iris.LUpd_intro
    have hmut_regs : ∀ m ∈ muts, m.ρ ∈ staticRegion :: fd_sym.regions := fun m hm => by
      have hme := (hb.ext_mem m.ρ (.borrowMut m.ℓ_ext (.ignored m.τ))).mpr (.inr ⟨m, hm, rfl, rfl⟩)
      obtain ⟨τ, hτ, hr⟩ := initExternDagList_vals_mem_allRegions_dag hext hme
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
      exact hregs_p_all p hp m.ρ hr
    have hmut_pl_nodup : (muts.map InitMutLeaf.ℓ_pl).Nodup := by
      have hp := muts_map_ℓ_pl_perm_of_agree hndR_all hmut_regs hmut_regs₀ fun r =>
        (hb.mut_llbc r).symm.trans (hb₀.mut_llbc r)
      exact hp.nodup_iff.mpr hmut_pl_nodup₀
    have hctx₀ : CtxWF ctx₀ := hctx_init hctx₀_wf hctx₀_rem hctx₀_remShr hctx₀_ct hctx₀_lcs
    have hbody_eq : PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd.decl).body =
        LLBC.Iris.toRuntimeStmt calleeEnv (ofSymbolicStmt fd_sym.body) := by
      dsimp only [fd_sym, SafeFunDecl.toSymbolicFunDecl, toSymbolicFunDecl]
      rw [ofSymbolicStmt_toSymbolicStmt fd.decl.body]; rfl
    rw [hbody_eq]
    rw [← show (PL.Iris.EctxItem.callWrap (paramBlocks ++ localBlocks') retBlock fd.decl.retTy.sizeof).fillItem
        (LLBC.Iris.toRuntimeStmt calleeEnv (ofSymbolicStmt fd_sym.body)) =
        PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.decl.retTy.sizeof
          (LLBC.Iris.toRuntimeStmt calleeEnv (ofSymbolicStmt fd_sym.body)) from rfl]
    iapply (LLBC.Iris.lwp_bind_fillItem (PL.Iris.EctxItem.callWrap (paramBlocks ++ localBlocks') retBlock fd.decl.retTy.sizeof))
    iapply (LLBC.Iris.lwp_mono (Φ := BranchPostNested CtxWF γt E
        (entryBMap fd_sym paramBlocks localBlocks' retBlock)
        (shrExtFullFold paramShrs.flatten)
        (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) (initExtSymCtxDag symBs)
        S K i.Φ_fail i.Ψ_itree))
    · intro w
      dsimp only [PL.Iris.EctxItem.fillItem, BranchPostNested]
      iintro Hbr
      icases Hbr with (⟨%hw, Habort⟩ | ⟨%idx, %hi, %hk, %ρ', %ctx', %⟨hw_eq, hrwf', hctx'⟩, Hfr, Hwp⟩)
      · subst hw
        iapply LLBC.Iris.lwp_callWrap_abort
        iintro !>
        dsimp only [funSpecPostNested]
        imodintro
        iexact Habort
      · have hk_sub : (K[idx]'hk) ρ' = (K[idx]'(hlen_SK ▸ hi)) ρ' := rfl
        irevert Hwp; rw [hk_sub]; iintro Hwp
        rcases hexit idx hi with ⟨Ω', Ω₁_p, hs_eq, hfinal_p, hsrel⟩ | ⟨Ω', Ω₁, hs_eq, hfinal, hsrel⟩
        · have hw_p : w = .eff .panic := by rw [hw_eq, hs_eq]; rfl
          subst hw_p
          have hs_snd : (S[idx]'hi).2 = Ω' := congrArg Prod.snd hs_eq
          irevert Hfr; rw [hs_snd]; iintro Hfr
          have hrwf'' : NestedReorgBaseWF Ω' ρ' := hs_snd ▸ hrwf'
          iapply (finalSymDagPanic_exit_to_funSpecPostNested hooks.stateRel hctx_univ hi_fd hnot1b
            hlen_llbcs hlen_hvs htm_f hnodupVars hnodupReg hwf_reg hwsDag hdag hlenAbs hlenPipe_i
            hext hA_in hΩ₀ hfinal_p hsrel hb hmut_pl_nodup
            hpmut_ext hpshr_ext hsub hrwf'' hctx' hpure) $$ Hfr Hwp
        · have hw_ret : w = .eff .ret := by rw [hw_eq, hs_eq]; rfl
          subst hw_ret
          have hs_snd : (S[idx]'hi).2 = Ω' := congrArg Prod.snd hs_eq
          irevert Hfr; rw [hs_snd]; iintro Hfr
          have hrwf'' : NestedReorgBaseWF Ω' ρ' := hs_snd ▸ hrwf'
          iapply (finalSymDag_exit_to_funSpecPostNested hooks.stateRel hctx_univ hi_fd hnot1b
            hlen_llbcs hlen_hvs htm_f hnodupVars hnodupReg hwf_reg hwsDag hdag hlenAbs hlenPipe_i
            hext hA_in hΩ₀ hfinal hsrel hb hmut_pl_nodup (fun _ _ _ => rfl)
            hpmut_ext hpshr_ext hb_len_f hl_loc_len_f hsub hrwf'' hctx' hpure) $$ Hfr Hwp
    have Hstmt := stmt_sound_nested (γt := γt) (st := st) (qTargets := shrExtFullFold paramShrs.flatten)
      (L_ext := initLoanExt muts paramShrs.flatten) (S_ext := initShrExt paramShrs.flatten)
      (S_sym_ext := initExtSymCtxDag symBs)
      hsub hregs_prog henv_bmap hooks heval
    dsimp only [StmtGoalNested] at Hstmt
    iapply Hstmt $$ [] %ρ₀ %ctx₀ %i.Φ_fail %i.Ψ_itree %⟨hrwf₀, hctx₀⟩ Hframe₀ Hwp₀
    · iexact Hspecs

/-- Top-level Stage 2b soundness for general DAG functions (`BorrowChecksSemDag`),
    instantiated directly at `UniversalNestedCtxWF`. -/
theorem fn_body_sound_sym_dag {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {prog : Prog}
    (hooks : StmtNestedHooks GF Eff UniversalNestedCtxWF prog)
    {fnEnv : FnEnv Eff} {fd : SafeFunDecl} {f_sem : FnSem Eff}
    (hregs_prog : ∀ fn fd', prog.findFun? fn = some fd' → fd'.regions.Nodup)
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = fd.toSymbolicFunDecl) (hfind_sem : fnEnv i.fnName = some f_sem)
    (hnot1b : fd.toSymbolicFunDecl.isStage1bNested2Sig = Bool.false)
    (hbc : BorrowChecksSemDag prog fnEnv fd.toSymbolicFunDecl f_sem)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true) :
    ⊢@{IProp GF}
      □ ProgFnSpecsNested γt st E prog fnEnv -∗
      funSpecPreBodyNested γt E fnEnv i -∗
      ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
        ⌜paramBlocks.length = i.arg_pls.length ∧
         localBlocks'.length = (PL.compileFunDecl fd.decl).locals.length ∧
         ∀ x : PL.Var, calleeEnv x = PL.lookupVarBlock
           ((PL.compileFunDecl fd.decl).params.zip paramBlocks ++
             ((PL.compileFunDecl fd.decl).retVar, retBlock) ::
               ((PL.compileFunDecl fd.decl).locals.map Prod.fst).zip localBlocks') x⌝ -∗
        (retBlock ↦sz fd.decl.retTy.sizeof) -∗
        (⟨retBlock, 0⟩ ↦slice List.replicate fd.decl.retTy.sizeof PL.Cell.bot) -∗
        PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
          localBlocks'.zip ((PL.compileFunDecl fd.decl).locals.map fun p => List.replicate p.2 PL.Cell.bot)) -∗
        LLBC.Iris.LWP γt
          (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.decl.retTy.sizeof
            (PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd.decl).body))
          st E (funSpecPostNested γt E i) :=
  fn_body_sound_sym_dag_gen hsub hooks (fun _ h => h) (fun h _ _ _ _ => h)
    hregs_prog hi_fd hfind_sem hnot1b hbc hpure

end DagFinalTopLevel

end LeanDev.LLBCSharp.IrisWP

