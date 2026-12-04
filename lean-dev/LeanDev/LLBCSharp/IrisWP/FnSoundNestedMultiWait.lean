import LeanDev.LLBCSharp.IrisWP.FnSoundNestedGuards

/-!
# Stage 1b Multi-Waiter Outer Duplication Helpers (`FnSoundNestedMultiWait`)

Provides the pure waiter-count and Iris duplication lemmas needed to drop the `innerPerOuterLe1`
exit guard when multiple inner regions wait on a single duplicable outer region `ρ_out`:
1. `buildNestedAbsList_waiters_countP` (and `State.removeAbs` corollary): exact count of waiters of
   `id_out` in `buildNestedAbsList` equals `(nestedInner.filter fun ρ_in => (outerOf ρ_in).contains ρ_out).length`.
2. `OwnStateNested.multiWait_dup_pure` and `OwnStateNestedBaseFrameAt.multiWait_dup_pure`: extract
   duplicability of `ctx.remAbs A.absId` when waiter `countP > 1`.
3. `bigSepL_copies_of_dup_gen` and `bigSepL_copies_of_dup`: duplicate `P vs` across an arbitrary list.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Pure `buildNestedAbsList` Waiter Counting -/

private theorem lookupRegionAbsId?_eq_some_mem :
    ∀ {pairs : List (AbsId × RegionVar)} {r : RegionVar} {id : AbsId},
      lookupRegionAbsId? pairs r = some id → (id, r) ∈ pairs
  | [], _, _, h => by simp [lookupRegionAbsId?] at h
  | (a, r') :: rest, r, id, h => by
    simp only [lookupRegionAbsId?, List.findSome?_cons] at h
    by_cases heq : (r' == r) = Bool.true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      have hr : r' = r := beq_iff_eq.mp heq
      subst h hr
      exact List.mem_cons_self
    · have hnf : (r' == r) = Bool.false := Bool.eq_false_iff.mpr heq
      simp only [hnf, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (lookupRegionAbsId?_eq_some_mem h)

private theorem lookupRegionAbsId?_zip_exists :
    ∀ {ids : List AbsId} {rs : List RegionVar} {r : RegionVar},
      ids.length = rs.length → r ∈ rs →
        ∃ id, lookupRegionAbsId? (ids.zip rs) r = some id ∧ id ∈ ids
  | _, [], _, _, hr => by cases hr
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | a :: ids, r' :: rs, r, hlen, hr => by
    simp only [lookupRegionAbsId?, List.zip_cons_cons, List.findSome?_cons]
    by_cases heq : (r' == r) = Bool.true
    · simp only [heq, ↓reduceIte]
      exact ⟨a, rfl, List.mem_cons_self⟩
    · have hnf : (r' == r) = Bool.false := Bool.eq_false_iff.mpr heq
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hr with rfl | hr'
      · simp at heq
      · obtain ⟨id, hlu, hmem⟩ := lookupRegionAbsId?_zip_exists (Nat.succ.inj hlen) hr'
        exact ⟨id, by simpa [lookupRegionAbsId?] using hlu, List.mem_cons_of_mem _ hmem⟩

private theorem mem_zip_right_eq_of_nodup_left :
    ∀ {ids : List AbsId} {rs : List RegionVar} {id : AbsId} {r₁ r₂ : RegionVar},
      ids.Nodup → (id, r₁) ∈ ids.zip rs → (id, r₂) ∈ ids.zip rs → r₁ = r₂
  | [], _, _, _, _, _, h₁, _ => by cases h₁
  | _ :: _, [], _, _, _, _, h₁, _ => by cases h₁
  | _ :: ids, _ :: rs, id, r₁, r₂, hnd, h₁, h₂ => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | h₁' <;> rcases h₂ with ⟨hid, rfl⟩ | h₂'
    · rfl
    · exact False.elim (hnot (List.of_mem_zip h₂').1)
    · subst hid; exact False.elim (hnot (List.of_mem_zip h₁').1)
    · exact mem_zip_right_eq_of_nodup_left hnd' h₁' h₂'

private theorem countP_filter_eq {α : Type _} (p q : α → Bool) :
    ∀ xs : List α, (xs.filter p).countP q = xs.countP (fun x => p x && q x)
  | [] => rfl
  | x :: xs => by
    cases hp : p x <;> cases hq : q x <;>
      simp [hp, hq, countP_filter_eq p q xs]

private theorem countP_flatMap {α β : Type _} (f : α → List β) (p : β → Bool) :
    ∀ xs : List α, (xs.flatMap f).countP p = (xs.map fun x => (f x).countP p).sum
  | [] => rfl
  | x :: xs => by
    simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons,
      countP_flatMap f p xs]

private theorem sum_map_ite_one_zero {α : Type _} (p : α → Bool) :
    ∀ xs : List α, (xs.map fun x => if p x = Bool.true then 1 else 0).sum = (xs.filter p).length
  | [] => rfl
  | x :: xs => by
    cases hp : p x <;> simp [hp, sum_map_ite_one_zero p xs, Nat.add_comm]

theorem buildNestedAbsList_waiters_countP
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {pv : RegionVar → List Val} {pp : RegionVar → List AbsProj}
    {mv : RegionVar → List Val} {mp : RegionVar → List AbsProj}
    {pipeChildTys mainChildTys : RegionVar → List DataTy}
    (hlen : absIds.length = regions.length)
    (hlenP : pipeIds.length = nestedInner.length)
    (hnd : (absIds ++ pipeIds).Nodup)
    (hndR : regions.Nodup)
    (hnd_ni : nestedInner.Nodup)
    (hsub_ni : ∀ ρ ∈ nestedInner, ρ ∈ regions)
    (_houterSub : ∀ ρ ∈ nestedInner, ∀ r ∈ outerOf ρ, r ∈ regions)
    {ρ_out : RegionVar} (hρ_out : ρ_out ∈ regions) (_hρ_out_ni : ρ_out ∉ nestedInner) :
    let A_sig := buildNestedAbsList regions nestedInner absIds pipeIds outerOf pv pp mv mp
      pipeChildTys mainChildTys
    let id_out := (lookupRegionAbsId? (absIds.zip regions) ρ_out).getD 0
    (A_sig.filter (·.absId != id_out)).countP (fun C => C.waitsOn.contains id_out) =
      (nestedInner.filter fun ρ_in => (outerOf ρ_in).contains ρ_out).length := by
  obtain ⟨hnd_abs, _, hdisj_ap⟩ := List.nodup_append.mp hnd
  obtain ⟨id_out_val, hid_out_some, hid_out_mem⟩ := lookupRegionAbsId?_zip_exists hlen hρ_out
  have hid_out_eq : (lookupRegionAbsId? (absIds.zip regions) ρ_out).getD 0 = id_out_val := by
    rw [hid_out_some]; rfl
  have hid_out_mem_zip : (id_out_val, ρ_out) ∈ absIds.zip regions :=
    lookupRegionAbsId?_eq_some_mem hid_out_some
  dsimp only
  rw [hid_out_eq, countP_filter_eq]
  dsimp only [buildNestedAbsList]
  rw [countP_flatMap]
  refine Eq.trans (b := (regions.map fun ρ =>
    if (nestedInner.contains ρ && (outerOf ρ).contains ρ_out) = Bool.true then 1 else 0).sum) ?_ ?_
  · congr 1
    refine List.map_congr_left fun ρ _ => ?_
    by_cases hni : nestedInner.contains ρ = Bool.true
    · have hρ_ni : ρ ∈ nestedInner := List.contains_iff_mem.mp hni
      obtain ⟨id_p, hid_p_some, hid_p_mem⟩ := lookupRegionAbsId?_zip_exists hlenP hρ_ni
      have hne_p : id_p ≠ id_out_val := fun h =>
        hdisj_ap id_out_val hid_out_mem id_p hid_p_mem h.symm
      have hwaits_mem :
          id_out_val ∈ (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip regions)) ↔
            ρ_out ∈ outerOf ρ := by
        simp only [List.mem_filterMap]
        constructor
        · rintro ⟨r, hr_mem, hlu⟩
          have hr_eq : r = ρ_out := mem_zip_right_eq_of_nodup_left hnd_abs
            (lookupRegionAbsId?_eq_some_mem hlu) hid_out_mem_zip
          exact hr_eq ▸ hr_mem
        · intro hr_mem
          exact ⟨ρ_out, hr_mem, hid_out_some⟩
      simp only [hni, ↓reduceIte, hid_p_some, Option.getD_some, List.countP_cons, List.countP_nil,
        List.contains_eq_mem]
      simp [hne_p, hne_p.symm, hwaits_mem]
    · have hρ_nmem : ρ ∉ nestedInner := fun h => hni (List.contains_iff_mem.mpr h)
      simp [hρ_nmem]
  · rw [sum_map_ite_one_zero]
    have hperm : (regions.filter fun ρ => nestedInner.contains ρ).Perm nestedInner := by
      refine (List.perm_ext_iff_of_nodup (hndR.filter _) hnd_ni).mpr fun r => ?_
      simp only [List.mem_filter, List.contains_iff_mem]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hsub_ni r h, h⟩⟩
    have hfilt_eq :
        regions.filter (fun ρ => nestedInner.contains ρ && (outerOf ρ).contains ρ_out) =
          (regions.filter fun ρ => nestedInner.contains ρ).filter
            (fun ρ => (outerOf ρ).contains ρ_out) := by
      rw [List.filter_filter]
      congr 1; funext ρ; exact Bool.and_comm _ _
    rw [hfilt_eq]
    exact (hperm.filter _).length_eq

theorem buildNestedAbsList_removeAbs_waiters_countP
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {pv : RegionVar → List Val} {pp : RegionVar → List AbsProj}
    {mv : RegionVar → List Val} {mp : RegionVar → List AbsProj}
    {pipeChildTys mainChildTys : RegionVar → List DataTy}
    {Ω : State}
    (habs : Ω.abs = buildNestedAbsList regions nestedInner absIds pipeIds outerOf pv pp mv mp
      pipeChildTys mainChildTys)
    (hlen : absIds.length = regions.length)
    (hlenP : pipeIds.length = nestedInner.length)
    (hnd : (absIds ++ pipeIds).Nodup)
    (hndR : regions.Nodup)
    (hnd_ni : nestedInner.Nodup)
    (hsub_ni : ∀ ρ ∈ nestedInner, ρ ∈ regions)
    (_houterSub : ∀ ρ ∈ nestedInner, ∀ r ∈ outerOf ρ, r ∈ regions)
    {ρ_out : RegionVar} (hρ_out : ρ_out ∈ regions) (hρ_out_ni : ρ_out ∉ nestedInner) :
    let id_out := (lookupRegionAbsId? (absIds.zip regions) ρ_out).getD 0
    (Ω.removeAbs id_out).abs.countP (fun C => C.waitsOn.contains id_out) =
      (nestedInner.filter fun ρ_in => (outerOf ρ_in).contains ρ_out).length := by
  dsimp only [State.removeAbs]
  rw [habs]
  exact buildNestedAbsList_waiters_countP hlen hlenP hnd hndR hnd_ni hsub_ni _houterSub hρ_out hρ_out_ni

/-! ## Section 2: `OwnStateNested` Multi-Waiter Duplicability Extraction -/

section MultiWaitIris

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

theorem OwnStateNested.multiWait_dup_pure
    {γt : LLBC.ThreadId} {M : CoPset} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff}
    {A : RegionAbs} (hA : A ∈ Ω.abs)
    (hgt : 1 < (Ω.removeAbs A.absId).abs.countP fun C => C.waitsOn.contains A.absId) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
      fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ⌜∀ vs, ctx.remAbs A.absId vs ⊢ ctx.remAbs A.absId vs ∗ ctx.remAbs A.absId vs⌝ ∗
      OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  dsimp only [OwnStateNested]
  iintro ⟨%edges, ⟨%hpure, %hwf⟩, Henv, Habs, Hshr, Hsym⟩
  have hdup : ∀ vs, ctx.remAbs A.absId vs ⊢ ctx.remAbs A.absId vs ∗ ctx.remAbs A.absId vs := by
    rcases hpure.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 A hA with h | hle
    · exact h
    · exact False.elim (Nat.not_lt.mpr hle hgt)
  isplitl []; · ipureintro; exact hdup
  iexists edges
  isplitl []; · ipureintro; exact ⟨hpure, hwf⟩
  iframe Henv Habs Hshr Hsym

theorem OwnStateNestedBaseFrameAt.multiWait_dup_pure
    {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {ctx : NestedResCtx GF} {Ω : State} {ρ : SemEnv Eff} {S_sym_ext : SymCtx}
    {A : RegionAbs} (hA : A ∈ Ω.abs)
    (hgt : 1 < (Ω.removeAbs A.absId).abs.countP fun C => C.waitsOn.contains A.absId) :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext ⊢
      ⌜∀ vs, ctx.remAbs A.absId vs ⊢ ctx.remAbs A.absId vs ∗ ctx.remAbs A.absId vs⌝ ∗
      OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext := by
  dsimp only [OwnStateNestedBaseFrameAt]
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut,
    %f_pool, %ls_pool, %hpin, Hown⟩
  icases (OwnStateNested.multiWait_dup_pure hA hgt) $$ Hown with ⟨%hdup, Hown'⟩
  isplitl []; · ipureintro; exact hdup
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsAbsReq, fracsAbsOut, f_pool, ls_pool
  isplitl []; · ipureintro; exact hpin
  iexact Hown'

/-! ## Section 3: Arbitrary-List Duplication Under `[∗list]` -/

theorem bigSepL_copies_of_dup_gen {α β : Type _}
    {P : β → IProp GF} (hdup : ∀ vs, P vs ⊢ P vs ∗ P vs) (vs : β) :
    ∀ l : List α, P vs ⊢ [∗list] _x ∈ l, P vs
  | [] => by
    iintro _
    iapply BI.BigSepL.bigSepL_nil.mpr
    ipureintro; trivial
  | _ :: l => by
    iintro H
    icases hdup vs $$ H with ⟨H₁, H₂⟩
    iapply BI.BigSepL.bigSepL_cons.mpr
    isplitl [H₁]
    · iexact H₁
    · iapply bigSepL_copies_of_dup_gen hdup vs l
      iexact H₂

theorem bigSepL_copies_of_dup {α : Type _}
    {P : List DataVal → IProp GF} (hdup : ∀ vs, P vs ⊢ P vs ∗ P vs) :
    ∀ l : List α, P [] ⊢ [∗list] _x ∈ l, P [] :=
  bigSepL_copies_of_dup_gen hdup []

end MultiWaitIris

end LeanDev.LLBCSharp.IrisWP
