import LeanDev.LLBCSharp.IrisWP.OwnState

/-!
# Stage 1a Symbolic Projector & Abstraction Lemmas (`OwnStateProj`)

Split out of `OwnState.lean` for fast incremental compilation:
`substSymB`, `keyPres`, `releaseProj`, `expandSym*`, `projHeld`, and `merge_projCancel` lemmas.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris

section AbsProjModel

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-! ### Stage 1a Section 2 Lemmas: `symCtx`, `projHeld`, `substSymB`, `keyPres`, `releaseProj`, `expandSym`, & `merge_projCancel` -/

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem lookupSlotDataVal_append_left (extra rem : List ((SlotKey × DataTy) × DataVal))
    (p : SlotKey × DataTy) (hnone : ∀ e ∈ extra, e.1 ≠ p) :
    lookupSlotDataVal (extra ++ rem) p = lookupSlotDataVal rem p := by
  induction extra with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only [List.cons_append, lookupSlotDataVal, List.findSome?_cons]
    have hne : (hd.1 == p) = Bool.false := beq_false_of_ne (hnone hd List.mem_cons_self)
    rw [hne]
    exact ih (fun e he => hnone e (List.mem_cons_of_mem _ he))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem map_lookupSlotDataVal_pfx_zip_append :
    ∀ (pfx : List ((SlotKey × DataTy) × DataVal))
      (xs : List (SlotKey × DataTy)) (vs : List DataVal)
      (tail : List ((SlotKey × DataTy) × DataVal)),
      (∀ x ∈ xs, ∀ q ∈ pfx, q.1 ≠ x) →
      xs.Nodup →
      vs.length = xs.length →
      xs.map (lookupSlotDataVal (pfx ++ xs.zip vs ++ tail)) = vs
  | _, [], vs, _, _, _, hlen => by
    cases vs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | pfx, x :: xs, v :: vs, tail, hdisj, hnd, hlen => by
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons]
    congr 1
    · rw [List.append_assoc, lookupSlotDataVal_append_left _ _ _
        (fun e he => hdisj x List.mem_cons_self e he)]
      simp [lookupSlotDataVal]
    · have hih := map_lookupSlotDataVal_pfx_zip_append (pfx ++ [(x, v)]) xs vs tail
        (fun y hy q hq => by
          rcases List.mem_append.mp hq with hq' | hq'
          · exact hdisj y (List.mem_cons_of_mem _ hy) q hq'
          · simp only [List.mem_singleton] at hq'; subst hq'
            exact fun hxy => hnd.1 (by dsimp only at hxy; rw [hxy]; exact hy))
        hnd.2 (Nat.succ.inj hlen)
      simpa [List.append_assoc] using hih
  | _, _ :: _, [], _, _, _, hlen => by simp at hlen

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem list_map_lookupSlotDataVal_insert {pre suf : List (SlotKey × DataTy)}
    {k : SlotKey × DataTy} {dv : DataVal} {rem : List DataVal}
    (hnot : k ∉ pre ++ suf) (hnd : (pre ++ suf).Nodup)
    (hlen : rem.length = (pre ++ suf).length) :
    (pre ++ [k] ++ suf).map (lookupSlotDataVal ((k, dv) :: (pre ++ suf).zip rem)) =
      rem.take pre.length ++ [dv] ++ rem.drop pre.length := by
  let rx := rem.take pre.length
  let ry := rem.drop pre.length
  have hlen_le : pre.length ≤ rem.length := by
    rw [hlen, List.length_append]; exact Nat.le_add_right _ _
  have hrx : rx.length = pre.length := List.length_take_of_le hlen_le
  have hry : ry.length = suf.length := by
    rw [List.length_drop, hlen, List.length_append, Nat.add_sub_cancel_left]
  have hrem_split : rem = rx ++ ry := (List.take_append_drop pre.length rem).symm
  have hzip_split : (pre ++ suf).zip rem = pre.zip rx ++ suf.zip ry := by
    rw [hrem_split, List.zip_append hrx.symm]
  have hnd_split := List.nodup_append.mp hnd
  have hpre_map :
      pre.map (lookupSlotDataVal ((k, dv) :: (pre ++ suf).zip rem)) = rx := by
    rw [hzip_split]
    have hdisj : ∀ x ∈ pre, ∀ q ∈ ([(k, dv)] : List ((SlotKey × DataTy) × DataVal)), q.1 ≠ x :=
      fun x hx q hq heq => by
        simp only [List.mem_singleton] at hq; subst hq
        dsimp only at heq; exact hnot (heq ▸ List.mem_append_left _ hx)
    simpa [List.cons_append, List.append_assoc] using
      map_lookupSlotDataVal_pfx_zip_append [(k, dv)] pre rx (suf.zip ry) hdisj hnd_split.1 hrx
  have hsuf_map :
      suf.map (lookupSlotDataVal ((k, dv) :: (pre ++ suf).zip rem)) = ry := by
    rw [hzip_split]
    have hdisj : ∀ x ∈ suf, ∀ q ∈ ((k, dv) :: pre.zip rx), q.1 ≠ x := fun x hx q hq heq => by
      rcases List.mem_cons.mp hq with rfl | hqp
      · dsimp only at heq; exact hnot (heq ▸ List.mem_append_right _ hx)
      · have hqmem := List.of_mem_zip hqp
        exact hnd_split.2.2 q.1 hqmem.1 x hx heq
    simpa [List.cons_append, List.append_assoc] using
      map_lookupSlotDataVal_pfx_zip_append ((k, dv) :: pre.zip rx) suf ry [] hdisj hnd_split.2.1 hry
  have hk_map : lookupSlotDataVal ((k, dv) :: (pre ++ suf).zip rem) k = dv := by
    simp [lookupSlotDataVal, List.findSome?]
  rw [List.map_append, List.map_append, List.map_singleton, hpre_map, hk_map, hsuf_map]

theorem activeLoanMutTys_substSymB (σ_new σ_old : LLBCSharp.SymId) (v : LLBCSharp.Val) :
    activeLoanMutTys (v.substSymB σ_new σ_old) = activeLoanMutTys v := by
  induction v <;> simp [LLBCSharp.Val.substSymB, activeLoanMutTys, *]

theorem activeBorrowMutTys_substSymB (σ_new σ_old : LLBCSharp.SymId) (v : LLBCSharp.Val) :
    activeBorrowMutTys (v.substSymB σ_new σ_old) = activeBorrowMutTys v := by
  induction v with
  | borrowMut ℓ v ih =>
    simp [LLBCSharp.Val.substSymB, activeBorrowMutTys, LLBCSharp.Val.ty_substSymB]
  | _ => simp [LLBCSharp.Val.substSymB, activeBorrowMutTys, *]

theorem regionAbsLoanMutTys_substSymB (σ_new σ_old : LLBCSharp.SymId) (A : RegionAbs) :
    regionAbsLoanMutTys (A.substSymB σ_new σ_old) = regionAbsLoanMutTys A := by
  simp only [regionAbsLoanMutTys, LLBCSharp.RegionAbs.substSymB, List.flatMap_map]
  congr 1; funext v; exact activeLoanMutTys_substSymB σ_new σ_old v

theorem regionAbsBorrowMutTys_substSymB (σ_new σ_old : LLBCSharp.SymId) (A : RegionAbs) :
    regionAbsBorrowMutTys (A.substSymB σ_new σ_old) = regionAbsBorrowMutTys A := by
  simp only [regionAbsBorrowMutTys, LLBCSharp.RegionAbs.substSymB, List.flatMap_map]
  congr 1; funext v; exact activeBorrowMutTys_substSymB σ_new σ_old v

theorem valContainsBorrowShrRes_substSymB (σ_new σ_old : LLBCSharp.SymId) (ℓ : LLBCSharp.Loan)
    (v : LLBCSharp.Val) :
    (v.substSymB σ_new σ_old).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ := by
  induction v <;> simp [LLBCSharp.Val.substSymB, LLBCSharp.Val.containsBorrowShrRes, *]

theorem regionAbs_containsBorrowShrRes_substSymB (σ_new σ_old : LLBCSharp.SymId)
    (ℓ : LLBCSharp.Loan) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ := by
  simp only [LLBCSharp.RegionAbs.containsBorrowShrRes, LLBCSharp.RegionAbs.substSymB,
    List.any_map]
  congr 1; funext v; exact valContainsBorrowShrRes_substSymB σ_new σ_old ℓ v

theorem RegionAbs.numInSlots_substSymB (σ_new σ_old : LLBCSharp.SymId) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).numInSlots = A.numInSlots := by
  rw [RegionAbs.numInSlots_eq, RegionAbs.numInSlots_eq, ← regionAbsLoanMutTys_length,
    ← regionAbsLoanMutTys_length, regionAbsLoanMutTys_substSymB]
  congr 1
  dsimp only [LLBCSharp.RegionAbs.substSymB]
  induction A.projs with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | projLoans σ τ R =>
      simp only [List.map_cons, LLBCSharp.AbsProj.substSymB, List.filterMap_cons,
        LLBCSharp.AbsProj.projLoansSlotData?]
      cases hgb : giveBackDataTy? R τ with
      | none => simp only [Option.map_none]; exact ih
      | some dty => simp only [Option.map_some, List.length_cons, ih]
    | projBorrows _ _ _
    | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp only [List.map_cons, LLBCSharp.AbsProj.substSymB, List.filterMap_cons,
        LLBCSharp.AbsProj.projLoansSlotData?]
      exact ih

theorem RegionAbs.numOutSlots_substSymB (σ_new σ_old : LLBCSharp.SymId) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).numOutSlots = A.numOutSlots := by
  rw [RegionAbs.numOutSlots_eq, RegionAbs.numOutSlots_eq, ← regionAbsBorrowMutTys_length,
    ← regionAbsBorrowMutTys_length, regionAbsBorrowMutTys_substSymB]
  congr 1
  dsimp only [LLBCSharp.RegionAbs.substSymB]
  induction A.projs with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | projBorrows σ τ R =>
      simp only [List.map_cons, LLBCSharp.AbsProj.substSymB, List.filterMap_cons,
        LLBCSharp.AbsProj.projBorrowsSlotData?]
      cases hgb : giveBackDataTy? R τ with
      | none => simp only [Option.map_none]; exact ih
      | some dty => simp only [Option.map_some, List.length_cons, ih]
    | projLoans _ _ _
    | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp only [List.map_cons, LLBCSharp.AbsProj.substSymB, List.filterMap_cons,
        LLBCSharp.AbsProj.projBorrowsSlotData?]
      exact ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjMutInputs_insert_empty {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : LLBCSharp.SymId} {τ' : LLBCSharp.Ty} {R' : List LLBCSharp.RegionVar}
    (hnone : giveBackDataTy? R' τ' = none) :
    ∀ (pre suf : List LLBCSharp.AbsProj) (hvs : List DataVal),
      absProjMutInputs (GF := GF) γt S_sym (pre ++ [.projLoans σ τ' R'] ++ suf) hvs =
      absProjMutInputs γt S_sym (pre ++ suf) hvs
  | [], suf, hvs => by dsimp only [List.nil_append, List.singleton_append, absProjMutInputs]; rw [hnone]
  | .projBorrows _ _ _ :: qs, suf, hvs =>
    absProjMutInputs_insert_empty hnone qs suf hvs
  | .pendingProjLoans _ _ _ :: qs, suf, hvs
  | .pendingProjBorrows _ _ _ :: qs, suf, hvs =>
    absProjMutInputs_insert_empty hnone qs suf hvs
  | .projLoans s t r :: qs, suf, hvs => by
    dsimp only [List.cons_append, absProjMutInputs]
    cases giveBackDataTy? r t with
    | none => dsimp only; exact absProjMutInputs_insert_empty hnone qs suf hvs
    | some _ =>
      dsimp only
      cases hvs with
      | nil => rfl
      | cons hv hvs' => dsimp only; rw [absProjMutInputs_insert_empty hnone qs suf hvs']

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem lookupSlotDataVal_of_mem_nodup :
    ∀ {table : List ((SlotKey × DataTy) × DataVal)} {k : SlotKey × DataTy} {dv : DataVal},
      (table.map Prod.fst).Nodup →
      (k, dv) ∈ table →
      lookupSlotDataVal table k = dv
  | [], _, _, _, hm => by cases hm
  | (q, w) :: rest, k, dv, hnd, hm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    dsimp only [lookupSlotDataVal, List.findSome?_cons]
    by_cases hqk : q = k
    · subst hqk
      simp only [beq_self_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hm with heq | hm_rest
      · cases heq; rfl
      · exfalso; exact hnd.1 (List.mem_map.mpr ⟨(q, dv), hm_rest, rfl⟩)
    · have hbf : (q == k) = Bool.false := beq_false_of_ne hqk
      rw [hbf]
      rcases List.mem_cons.mp hm with heq | hm_rest
      · cases heq; exact absurd rfl hqk
      · exact lookupSlotDataVal_of_mem_nodup hnd.2 hm_rest

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjShrOutputs_flatMap_eq_of_projLoans_only {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx}
    {f : LLBCSharp.AbsProj → List LLBCSharp.AbsProj}
    {ps : List LLBCSharp.AbsProj}
    (hloans : ∀ σ τ R, LLBCSharp.AbsProj.projLoans σ τ R ∈ ps →
      ∀ q ∈ f (.projLoans σ τ R), q.isProjBorrows = Bool.false)
    (hpb : ∀ σ τ R, LLBCSharp.AbsProj.projBorrows σ τ R ∈ ps →
      f (.projBorrows σ τ R) = [.projBorrows σ τ R] ∧ S₁ σ = S₀ σ)
    (hpending : ∀ p ∈ ps, p.isPending = Bool.true → f p = [p] := by
      intro p _ hp
      cases p with
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact rfl
      | projLoans _ _ _ | projBorrows _ _ _ =>
        dsimp [LLBCSharp.AbsProj.isPending, LLBCSharp.AbsProj.isPendingProjLoans,
          LLBCSharp.AbsProj.isPendingProjBorrows] at hp
        cases hp) :
    absProjShrOutputs (GF := GF) γt S₀ ps = absProjShrOutputs γt S₁ (ps.flatMap f) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have ih' := ih
      (fun s t r hm => hloans s t r (List.mem_cons_of_mem _ hm))
      (fun s t r hm => hpb s t r (List.mem_cons_of_mem _ hm))
      (fun q hq hp => hpending q (List.mem_cons_of_mem _ hq) hp)
    cases p with
    | projBorrows σ τ R =>
      obtain ⟨hf, hS⟩ := hpb σ τ R List.mem_cons_self
      rw [List.flatMap_cons, hf, List.singleton_append]
      dsimp only [absProjShrOutputs]
      rw [projShrAtom_congr_symCtx hS, ih']
    | pendingProjLoans ℓ τ R =>
      rw [List.flatMap_cons, hpending (.pendingProjLoans ℓ τ R) List.mem_cons_self rfl, List.singleton_append]
      exact ih'
    | pendingProjBorrows ℓ τ R =>
      rw [List.flatMap_cons, hpending (.pendingProjBorrows ℓ τ R) List.mem_cons_self rfl, List.singleton_append]
      exact ih'
    | projLoans σ τ R =>
      have hno := hloans σ τ R List.mem_cons_self
      rw [List.flatMap_cons]
      have heq_f : absProjShrOutputs (GF := GF) γt S₁ (f (.projLoans σ τ R) ++ ps.flatMap f) =
          absProjShrOutputs γt S₁ (ps.flatMap f) := by
        generalize f (.projLoans σ τ R) = qs at hno
        induction qs with
        | nil => rfl
        | cons q qs ihq =>
          cases q with
          | projBorrows _ _ _ => simp [LLBCSharp.AbsProj.isProjBorrows] at hno
          | projLoans _ _ _
          | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
            exact ihq (fun u hu => hno u (List.mem_cons_of_mem _ hu))
      rw [heq_f]; exact ih'

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absProjMutOutputs_flatMap_eq_of_projLoans_only {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx}
    {f : LLBCSharp.AbsProj → List LLBCSharp.AbsProj}
    {ps : List LLBCSharp.AbsProj} {hvs : List DataVal}
    (hloans : ∀ σ τ R, LLBCSharp.AbsProj.projLoans σ τ R ∈ ps →
      ∀ q ∈ f (.projLoans σ τ R), q.isProjBorrows = Bool.false)
    (hpb : ∀ σ τ R, LLBCSharp.AbsProj.projBorrows σ τ R ∈ ps →
      f (.projBorrows σ τ R) = [.projBorrows σ τ R] ∧ S₁ σ = S₀ σ)
    (hpending : ∀ p ∈ ps, p.isPending = Bool.true → f p = [p] := by
      intro p _ hp
      cases p with
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact rfl
      | projLoans _ _ _ | projBorrows _ _ _ =>
        dsimp [LLBCSharp.AbsProj.isPending, LLBCSharp.AbsProj.isPendingProjLoans,
          LLBCSharp.AbsProj.isPendingProjBorrows] at hp
        cases hp) :
    absProjMutOutputs (GF := GF) γt S₀ ps hvs = absProjMutOutputs γt S₁ (ps.flatMap f) hvs := by
  induction ps generalizing hvs with
  | nil => cases hvs <;> rfl
  | cons p ps ih =>
    have ih' : ∀ hvs', absProjMutOutputs (GF := GF) γt S₀ ps hvs' =
        absProjMutOutputs γt S₁ (ps.flatMap f) hvs' := fun hvs' => ih
      (fun s t r hm => hloans s t r (List.mem_cons_of_mem _ hm))
      (fun s t r hm => hpb s t r (List.mem_cons_of_mem _ hm))
      (fun q hq hp => hpending q (List.mem_cons_of_mem _ hq) hp)
    cases p with
    | projBorrows σ τ R =>
      obtain ⟨hf, hS⟩ := hpb σ τ R List.mem_cons_self
      rw [List.flatMap_cons, hf, List.singleton_append]
      dsimp only [absProjMutOutputs]
      cases hgb : giveBackDataTy? R τ with
      | none => dsimp only; exact ih' hvs
      | some _ =>
        dsimp only
        cases hvs with
        | nil => rfl
        | cons hv hvs' => dsimp only [projMutAtom]; rw [hS, ih' hvs']
    | pendingProjLoans ℓ τ R =>
      rw [List.flatMap_cons, hpending (.pendingProjLoans ℓ τ R) List.mem_cons_self rfl, List.singleton_append]
      exact ih' hvs
    | pendingProjBorrows ℓ τ R =>
      rw [List.flatMap_cons, hpending (.pendingProjBorrows ℓ τ R) List.mem_cons_self rfl, List.singleton_append]
      exact ih' hvs
    | projLoans σ τ R =>
      have hno := hloans σ τ R List.mem_cons_self
      rw [List.flatMap_cons]
      have heq_f : absProjMutOutputs (GF := GF) γt S₁ (f (.projLoans σ τ R) ++ ps.flatMap f) hvs =
          absProjMutOutputs γt S₁ (ps.flatMap f) hvs := by
        generalize f (.projLoans σ τ R) = qs at hno
        induction qs with
        | nil => rfl
        | cons q qs ihq =>
          cases q with
          | projBorrows _ _ _ => simp [LLBCSharp.AbsProj.isProjBorrows] at hno
          | projLoans _ _ _
          | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
            exact ihq (fun u hu => hno u (List.mem_cons_of_mem _ hu))
      rw [heq_f]; exact ih' hvs

theorem filterMap_projBorrows_flatMap_eq_of_projLoans_only
    {f : LLBCSharp.AbsProj → List LLBCSharp.AbsProj}
    {ps : List LLBCSharp.AbsProj}
    (hloans : ∀ σ τ R, LLBCSharp.AbsProj.projLoans σ τ R ∈ ps →
      ∀ q ∈ f (.projLoans σ τ R), q.isProjBorrows = Bool.false)
    (hpb : ∀ σ τ R, LLBCSharp.AbsProj.projBorrows σ τ R ∈ ps →
      f (.projBorrows σ τ R) = [.projBorrows σ τ R])
    (hpending : ∀ p ∈ ps, p.isPending = Bool.true → f p = [p] := by
      intro p _ hp
      cases p with
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact rfl
      | projLoans _ _ _ | projBorrows _ _ _ =>
        dsimp [LLBCSharp.AbsProj.isPending, LLBCSharp.AbsProj.isPendingProjLoans,
          LLBCSharp.AbsProj.isPendingProjBorrows] at hp
        cases hp) :
    (ps.flatMap f).filterMap LLBCSharp.AbsProj.projBorrowsSlotData? =
      ps.filterMap LLBCSharp.AbsProj.projBorrowsSlotData? := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have ih' := ih
      (fun s t r hm => hloans s t r (List.mem_cons_of_mem _ hm))
      (fun s t r hm => hpb s t r (List.mem_cons_of_mem _ hm))
      (fun q hq hp => hpending q (List.mem_cons_of_mem _ hq) hp)
    cases p with
    | projBorrows σ τ R =>
      rw [List.flatMap_cons, hpb σ τ R List.mem_cons_self, List.singleton_append]
      simp only [List.filterMap_cons, LLBCSharp.AbsProj.projBorrowsSlotData?]
      cases hgb : giveBackDataTy? R τ with
      | none => simp only [Option.map_none]; exact ih'
      | some _ => simp only [Option.map_some, ih']
    | pendingProjLoans ℓ τ R =>
      rw [List.flatMap_cons, hpending (.pendingProjLoans ℓ τ R) List.mem_cons_self rfl, List.singleton_append]
      rw [List.filterMap_cons]; dsimp only [LLBCSharp.AbsProj.projBorrowsSlotData?]
      exact ih'
    | pendingProjBorrows ℓ τ R =>
      rw [List.flatMap_cons, hpending (.pendingProjBorrows ℓ τ R) List.mem_cons_self rfl, List.singleton_append]
      rw [List.filterMap_cons]; dsimp only [LLBCSharp.AbsProj.projBorrowsSlotData?]
      exact ih'
    | projLoans σ τ R =>
      have hno := hloans σ τ R List.mem_cons_self
      rw [List.flatMap_cons, List.filterMap_append]
      have heq : (f (.projLoans σ τ R)).filterMap LLBCSharp.AbsProj.projBorrowsSlotData? = [] := by
        generalize f (.projLoans σ τ R) = qs at hno
        induction qs with
        | nil => rfl
        | cons q qs ihq =>
          cases q with
          | projBorrows _ _ _ => simp [LLBCSharp.AbsProj.isProjBorrows] at hno
          | projLoans _ _ _
          | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
            rw [List.filterMap_cons]; dsimp only [LLBCSharp.AbsProj.projBorrowsSlotData?]
            exact ihq (fun u hu => hno u (List.mem_cons_of_mem _ hu))
      rw [heq, List.nil_append, List.filterMap_cons]; dsimp only [LLBCSharp.AbsProj.projBorrowsSlotData?]
      exact ih'

theorem nodup_map_fst_flatMap_single_of_filterMap_nodup
    {f : LLBCSharp.AbsProj → List ((SlotKey × DataTy) × DataVal)}
    {ps : List LLBCSharp.AbsProj}
    (hnd : (ps.filterMap LLBCSharp.AbsProj.projLoansSlotData?).Nodup)
    (hf : ∀ p ∈ ps, ∀ e ∈ f p, p.projLoansSlotData? = some e.1)
    (hlen : ∀ p ∈ ps, (f p).length ≤ 1) :
    ((ps.flatMap f).map Prod.fst).Nodup := by
  induction ps with
  | nil => exact List.nodup_nil
  | cons p ps ih =>
    have hfp_len := hlen p List.mem_cons_self
    have ih' : ((ps.flatMap f).map Prod.fst).Nodup := ih
      (by
        dsimp only [List.filterMap_cons] at hnd
        cases hpslot : p.projLoansSlotData? with
        | none => simp only [hpslot] at hnd; exact hnd
        | some _ => simp only [hpslot] at hnd; exact (List.nodup_cons.mp hnd).2)
      (fun q hq e he => hf q (List.mem_cons_of_mem _ hq) e he)
      (fun q hq => hlen q (List.mem_cons_of_mem _ hq))
    rw [List.flatMap_cons, List.map_append]
    cases hfp : f p with
    | nil => exact ih'
    | cons e es =>
      rw [hfp, List.length_cons] at hfp_len
      have hes : es = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (Nat.le_of_succ_le_succ hfp_len))
      subst hes
      have hslot := hf p List.mem_cons_self e (by simp [hfp])
      simp only [List.filterMap_cons, hslot, List.nodup_cons] at hnd
      refine List.nodup_cons.mpr ⟨fun hin => ?_, ih'⟩
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hin
      obtain ⟨q, hq, hqe⟩ := List.mem_flatMap.mp he'
      have hqslot := hf q (List.mem_cons_of_mem _ hq) e' hqe
      rw [heq] at hqslot
      exact hnd.1 (List.mem_filterMap.mpr ⟨q, hq, hqslot⟩)

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem adtShrBackIdxs_isEmpty_of_not_containsAnyRegion {R : List LLBCSharp.RegionVar}
    {s : LLBC.AdtSpec} (h : (LLBCSharp.Ty.adt s).containsAnyRegion R = Bool.false) :
    (adtShrBackIdxs R s).isEmpty = Bool.true := by
  cases heq : adtShrBackIdxs R s with
  | nil => rfl
  | cons idx _ =>
    exfalso
    have hmem : idx ∈ adtShrBackIdxs R s := by rw [heq]; exact List.mem_cons_self
    simp only [adtShrBackIdxs, List.mem_filter, List.mem_range] at hmem
    rcases hmem with ⟨hlt, hcond⟩
    cases hrg : s.regionArgs[idx]? with
    | none => rw [hrg] at hcond; cases hcond
    | some ρ =>
      cases hbm : s.regionBackModels[idx]? with
      | none => rw [hrg, hbm] at hcond; cases hcond
      | some o =>
        cases o with
        | some _ => rw [hrg, hbm] at hcond; cases hcond
        | none =>
          rw [hrg, hbm] at hcond
          dsimp only at hcond
          have hρR : ρ ∈ R := List.contains_iff_mem.mp hcond
          have hρ_s : ρ ∈ s.regionArgs := by
            have := (List.getElem?_eq_some_iff.mp hrg).2
            rw [← this]; exact List.getElem_mem _
          have hc : (LLBCSharp.Ty.adt s).containsAnyRegion R = Bool.true := by
            simp only [LLBCSharp.Ty.containsAnyRegion, List.any_eq_true]
            refine ⟨ρ, hρR, ?_⟩
            cases s with | mk name args szm1 model flags rs bms =>
            change rs.contains ρ || args.containsRegion ρ = true
            simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq]
            exact Or.inl hρ_s
          rw [hc] at h; cases h

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem ProjResShrCore_of_not_containsAnyRegion_shr {γt : LLBC.ThreadId}
    (allowAdt : Bool)
    {R : List LLBCSharp.RegionVar} {τ τ' : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (hm : SymTyMatchesShr τ v hv) (heq : LLBCSharp.EqUpToRegions τ' τ)
    (hnc : τ'.containsAnyRegion R = Bool.false) (shr : ShrList)
    (htok : SymShrTokMatch shr (symShrLeaves τ v hv)) :
    (emp : IProp GF) ⊢ ProjResShrCore allowAdt γt R shr τ' v := by
  induction heq generalizing allowAdt v hv shr with
  | bool => rw [ProjResShrCore_bool]
  | int => rw [ProjResShrCore_int]
  | unit => rw [ProjResShrCore_unit]
  | rawPtr _ => rw [ProjResShrCore_rawPtr]
  | unsafeCell _ => rw [ProjResShrCore_unsafeCell]
  | @refMut ρ_a ρ_b a_in b_in heq_in ih =>
    have hnc_in : a_in.containsAnyRegion R = Bool.false := by
      simp only [LLBCSharp.Ty.containsAnyRegion, List.any_eq_false, Bool.not_eq_true] at hnc ⊢
      intro r hr
      have h1 := hnc r hr
      simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at h1
      exact h1.2
    rw [ProjResShrCore_refMut]
    cases hhs : a_in.hasRef
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
    · have hhs_b : b_in.hasRef = Bool.true :=
        (LLBCSharp.Ty.hasRef_eq_of_eqUpToRegions heq_in).symm ▸ hhs
      cases hm with
      | @refMut _ _ ℓ u_in _ _ _ _ _ _ _ fshr =>
        simp only [symShrLeaves, hhs_b, ↓reduceIte] at htok
        simp only [↓reduceIte]
        exact ih Bool.false (fshr (LLBCSharp.Ty.hasBorrows_of_hasRef hhs_b)) hnc_in shr htok
  | adt _ =>
    rw [ProjResShrCore_adt]
    simp only [adtShrBackIdxs_isEmpty_of_not_containsAnyRegion hnc, Bool.or_true, ↓reduceIte]
    exact .rfl
  | @ref ρ ρ' τ_a τ_b heq_in ih =>
    have hR : R.contains ρ = Bool.false := by
      cases hRc : R.contains ρ with
      | false => rfl
      | true =>
        exfalso
        have hc : (LLBCSharp.Ty.ref ρ τ_a).containsAnyRegion R = Bool.true := by
          simp only [LLBCSharp.Ty.containsAnyRegion, List.any_eq_true]
          refine ⟨ρ, List.contains_iff_mem.mp hRc, ?_⟩
          simp [LLBCSharp.Ty.containsRegion]
        rw [hc] at hnc; cases hnc
    have hnc_in : τ_a.containsAnyRegion R = Bool.false := by
      simp only [LLBCSharp.Ty.containsAnyRegion, List.any_eq_false, Bool.not_eq_true] at hnc ⊢
      intro r hr
      have h1 := hnc r hr
      simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at h1
      exact h1.2
    cases hm with
    | @ref _ _ ℓ _ _ =>
      rw [ProjResShrCore_ref]
      cases hhs : τ_a.hasRef
      · simp only [Bool.false_eq_true, ↓reduceIte, hR]; exact .rfl
      · have hhs_b : τ_b.hasRef = Bool.true :=
          (LLBCSharp.Ty.hasRef_eq_of_eqUpToRegions heq_in).symm ▸ hhs
        cases shr with
        | nil => simp [symShrLeaves] at htok
        | cons x rest =>
          rcases x with ⟨ℓ_pl, q, u_pl⟩
          simp only [symShrLeaves, SymShrTokMatch_cons_cons] at htok
          rcases htok with ⟨_, hm_u, _, htail⟩
          simp only [hhs_b, ↓reduceIte] at htail
          cases hsp : splitShrFor τ_b u_pl rest with
          | none => rw [hsp] at htail; cases htail
          | some p =>
            rcases p with ⟨shr_sub, shr_after⟩
            rw [hsp] at htail
            dsimp only at htail
            rcases htail with ⟨htok_sub, hafter⟩
            rw [SymShrTokMatch.nil_iff] at hafter
            subst hafter
            have happ := (splitShrListFor_eq_some_append _ hsp).1
            rw [List.append_nil] at happ
            subst happ
            simp only [↓reduceIte, hR, Bool.false_eq_true]
            iintro _; isplitl []
            · ipureintro; trivial
            · exact ih Bool.false hm_u hnc_in shr_sub htok_sub
  | @pair a₀ a₁ b₀ b₁ heq₀ heq₁ ih₀ ih₁ =>
    cases hm with | @pair _ _ v₀ v₁ hv₀ hv₁ hm₀ hm₁ =>
    have hnc01 : a₀.containsAnyRegion R = Bool.false ∧ a₁.containsAnyRegion R = Bool.false := by
      simp only [LLBCSharp.Ty.containsAnyRegion, List.any_eq_false, Bool.not_eq_true] at hnc ⊢
      constructor <;> intro ρ hρ <;> have h1 := hnc ρ hρ <;>
        simp [LLBCSharp.Ty.containsRegion] at h1 <;> simp [h1]
    simp only [symShrLeaves] at htok
    obtain ⟨shr₀, shr₁, rfl, htok₀, htok₁⟩ := symShrTokMatch_append_iff.mp htok
    have hsp₀ := SymShrTokMatch_splitShrFor_eq_some_of_shr hm₀ htok₀
    dsimp only [splitShrFor] at hsp₀
    rw [ProjResShrCore_pair]
    dsimp only [splitShrFor]
    rw [splitShrListFor_eq_of_eqUpToRegions _ heq₀ v₀ (shr₀ ++ shr₁),
      splitShrListFor_append_right _ hsp₀]
    dsimp only
    iintro _; isplitl []
    · exact (ih₀ allowAdt hm₀ hnc01.1 shr₀ htok₀).trans .rfl
    · exact (ih₁ allowAdt hm₁ hnc01.2 shr₁ htok₁).trans .rfl
  | @sum a₀ a₁ b₀ b₁ _ _ ih₀ ih₁ =>
    have hnc01 : a₀.containsAnyRegion R = Bool.false ∧ a₁.containsAnyRegion R = Bool.false := by
      simp only [LLBCSharp.Ty.containsAnyRegion, List.any_eq_false, Bool.not_eq_true] at hnc ⊢
      constructor <;> intro ρ hρ <;> have h1 := hnc ρ hρ <;>
        simp [LLBCSharp.Ty.containsRegion] at h1 <;> simp [h1]
    cases hm with
    | left hm₀ _ =>
      rw [ProjResShrCore_sum_left]
      exact ih₀ allowAdt hm₀ hnc01.1 shr htok
    | right hm₁ _ =>
      rw [ProjResShrCore_sum_right]
      exact ih₁ allowAdt hm₁ hnc01.2 shr htok

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem ProjResShr_of_not_containsAnyRegion_shr {γt : LLBC.ThreadId}
    {R : List LLBCSharp.RegionVar} {τ τ' : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (hm : SymTyMatchesShr τ v hv) (heq : LLBCSharp.EqUpToRegions τ' τ)
    (hnc : τ'.containsAnyRegion R = Bool.false) (shr : ShrList)
    (htok : SymShrTokMatch shr (symShrLeaves τ v hv)) :
    (emp : IProp GF) ⊢ ProjResShr γt R shr τ' v :=
  ProjResShrCore_of_not_containsAnyRegion_shr Bool.true hm heq hnc shr htok

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem ProjResShrCore_of_not_containsAnyRegion_own {γt : LLBC.ThreadId}
    (allowAdt : Bool)
    {R : List LLBCSharp.RegionVar} {τ τ' : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (hm : SymTyMatchesOwn τ v hv) (heq : LLBCSharp.EqUpToRegions τ' τ)
    (hnc : τ'.containsAnyRegion R = Bool.false) (shr : ShrList)
    (htok : SymShrTokMatch shr (symShrLeaves τ v hv)) :
    (emp : IProp GF) ⊢ ProjResShrCore allowAdt γt R shr τ' v := by
  induction heq generalizing allowAdt v hv shr with
  | bool => rw [ProjResShrCore_bool]
  | int => rw [ProjResShrCore_int]
  | unit => rw [ProjResShrCore_unit]
  | rawPtr _ => rw [ProjResShrCore_rawPtr]
  | unsafeCell _ => rw [ProjResShrCore_unsafeCell]
  | @refMut ρ_a ρ_b a_in b_in heq_in ih =>
    have hnc_in : a_in.containsAnyRegion R = Bool.false := by
      simp only [LLBCSharp.Ty.containsAnyRegion, List.any_eq_false, Bool.not_eq_true] at hnc ⊢
      intro r hr
      have h1 := hnc r hr
      simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at h1
      exact h1.2
    rw [ProjResShrCore_refMut]
    cases hhs : a_in.hasRef
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
    · have hhs_b : b_in.hasRef = Bool.true :=
        (LLBCSharp.Ty.hasRef_eq_of_eqUpToRegions heq_in).symm ▸ hhs
      cases hm with
      | @refMut _ _ ℓ v_in _ _ _ _ _ _ _ fshr =>
        simp only [symShrLeaves, hhs_b, ↓reduceIte] at htok
        simp only [↓reduceIte]
        exact ih Bool.false (fshr (LLBCSharp.Ty.hasBorrows_of_hasRef hhs_b)) hnc_in shr htok
  | adt _ =>
    rw [ProjResShrCore_adt]
    simp only [adtShrBackIdxs_isEmpty_of_not_containsAnyRegion hnc, Bool.or_true, ↓reduceIte]
    exact .rfl
  | @ref ρ ρ' τ_a τ_b heq_in _ =>
    have hR : R.contains ρ = Bool.false := by
      cases hRc : R.contains ρ with
      | false => rfl
      | true =>
        exfalso
        have hc : (LLBCSharp.Ty.ref ρ τ_a).containsAnyRegion R = Bool.true := by
          simp only [LLBCSharp.Ty.containsAnyRegion, List.any_eq_true]
          refine ⟨ρ, List.contains_iff_mem.mp hRc, ?_⟩
          simp [LLBCSharp.Ty.containsRegion]
        rw [hc] at hnc; cases hnc
    have hnc_in : τ_a.containsAnyRegion R = Bool.false := by
      simp only [LLBCSharp.Ty.containsAnyRegion, List.any_eq_false, Bool.not_eq_true] at hnc ⊢
      intro r hr
      have h1 := hnc r hr
      simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at h1
      exact h1.2
    cases hm with
    | @ref _ _ ℓ _ _ =>
      rw [ProjResShrCore_ref]
      cases hhs : τ_a.hasRef
      · simp only [Bool.false_eq_true, ↓reduceIte, hR]; exact .rfl
      · have hhs_b : τ_b.hasRef = Bool.true :=
          (LLBCSharp.Ty.hasRef_eq_of_eqUpToRegions heq_in).symm ▸ hhs
        cases shr with
        | nil => simp [symShrLeaves] at htok
        | cons x rest =>
          rcases x with ⟨ℓ_pl, q, u_pl⟩
          simp only [symShrLeaves, SymShrTokMatch_cons_cons] at htok
          rcases htok with ⟨_, hm_u, _, htail⟩
          simp only [hhs_b, ↓reduceIte] at htail
          cases hsp : splitShrFor τ_b u_pl rest with
          | none => rw [hsp] at htail; cases htail
          | some p =>
            rcases p with ⟨shr_sub, shr_after⟩
            rw [hsp] at htail
            dsimp only at htail
            rcases htail with ⟨htok_sub, hafter⟩
            rw [SymShrTokMatch.nil_iff] at hafter
            subst hafter
            have happ := (splitShrListFor_eq_some_append _ hsp).1
            rw [List.append_nil] at happ
            subst happ
            simp only [↓reduceIte, hR, Bool.false_eq_true]
            iintro _; isplitl []
            · ipureintro; trivial
            · exact ProjResShrCore_of_not_containsAnyRegion_shr Bool.false hm_u heq_in hnc_in shr_sub htok_sub
  | @pair a₀ a₁ b₀ b₁ heq₀ heq₁ ih₀ ih₁ =>
    cases hm with | @pair _ _ v₀ v₁ hv₀ hv₁ hm₀ hm₁ =>
    have hnc01 : a₀.containsAnyRegion R = Bool.false ∧ a₁.containsAnyRegion R = Bool.false := by
      simp only [LLBCSharp.Ty.containsAnyRegion, List.any_eq_false, Bool.not_eq_true] at hnc ⊢
      constructor <;> intro ρ hρ <;> have h1 := hnc ρ hρ <;>
        simp [LLBCSharp.Ty.containsRegion] at h1 <;> simp [h1]
    simp only [symShrLeaves] at htok
    obtain ⟨shr₀, shr₁, rfl, htok₀, htok₁⟩ := symShrTokMatch_append_iff.mp htok
    have hsp₀ := SymShrTokMatch_splitShrFor_eq_some hm₀ htok₀
    dsimp only [splitShrFor] at hsp₀
    rw [ProjResShrCore_pair]
    dsimp only [splitShrFor]
    rw [splitShrListFor_eq_of_eqUpToRegions _ heq₀ v₀ (shr₀ ++ shr₁),
      splitShrListFor_append_right _ hsp₀]
    dsimp only
    iintro _; isplitl []
    · exact (ih₀ allowAdt hm₀ hnc01.1 shr₀ htok₀).trans .rfl
    · exact (ih₁ allowAdt hm₁ hnc01.2 shr₁ htok₁).trans .rfl
  | @sum a₀ a₁ b₀ b₁ _ _ ih₀ ih₁ =>
    have hnc01 : a₀.containsAnyRegion R = Bool.false ∧ a₁.containsAnyRegion R = Bool.false := by
      simp only [LLBCSharp.Ty.containsAnyRegion, List.any_eq_false, Bool.not_eq_true] at hnc ⊢
      constructor <;> intro ρ hρ <;> have h1 := hnc ρ hρ <;>
        simp [LLBCSharp.Ty.containsRegion] at h1 <;> simp [h1]
    cases hm with
    | left hm₀ _ =>
      rw [ProjResShrCore_sum_left]
      exact ih₀ allowAdt hm₀ hnc01.1 shr htok
    | right hm₁ _ =>
      rw [ProjResShrCore_sum_right]
      exact ih₁ allowAdt hm₁ hnc01.2 shr htok

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem ProjResShr_of_not_containsAnyRegion_own {γt : LLBC.ThreadId}
    {R : List LLBCSharp.RegionVar} {τ τ' : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (hm : SymTyMatchesOwn τ v hv) (heq : LLBCSharp.EqUpToRegions τ' τ)
    (hnc : τ'.containsAnyRegion R = Bool.false) (shr : ShrList)
    (htok : SymShrTokMatch shr (symShrLeaves τ v hv)) :
    (emp : IProp GF) ⊢ ProjResShr γt R shr τ' v :=
  ProjResShrCore_of_not_containsAnyRegion_own Bool.true hm heq hnc shr htok

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem combineAdtBackTys_none_of_not_hasMutBorrowsIn (s s' : LLBC.AdtSpec)
    (R_all R' : List LLBCSharp.RegionVar)
    (hall : ∀ ρ ∈ s.allRegions, ρ ∈ R_all)
    (hmut : s.hasMutBorrowsIn R_all = Bool.false)
    (heqs : LLBC.AdtSpec.EqUpToRegions s' s) :
    LLBCSharp.combineAdtBackTys R' s' = none := by
  let M1 (l : LLBC.TyList) : Prop := ∀ l' R_all R', (∀ ρ ∈ l.allRegions, ρ ∈ R_all) →
    l.hasMutBorrowsIn R_all = Bool.false → LLBC.TyList.EqUpToRegions l' l →
    LLBCSharp.giveBackDataTyList? R' l' = none
  let M2 (s : LLBC.AdtSpec) : Prop := ∀ s' R_all R', (∀ ρ ∈ s.allRegions, ρ ∈ R_all) →
    s.hasMutBorrowsIn R_all = Bool.false → LLBC.AdtSpec.EqUpToRegions s' s →
    LLBCSharp.combineAdtBackTys R' s' = none
  let M3 (τ : LLBC.Ty) : Prop := ∀ τ' R_all R', (∀ ρ ∈ τ.allRegions, ρ ∈ R_all) →
    τ.hasMutBorrowsIn R_all = Bool.false → LLBC.Ty.EqUpToRegions τ' τ →
    LLBCSharp.giveBackDataTyLLBC? R' τ' = none
  refine @LLBC.AdtSpec.rec M1 M2 M3 ?nil ?cons ?mk ?bool ?int ?unit ?pair ?sum ?ref ?refMut ?rawPtr ?unsafeCell ?adt s s' R_all R' hall hmut heqs
  case nil => intro l' _ _ _ _ heq; cases heq; rfl
  case cons =>
    intro τ l ihτ ihl l' R_all R' hall' hmut' heq
    cases heq with | cons heqτ heql =>
    simp only [LLBC.TyList.allRegions, List.mem_append] at hall'
    simp only [LLBC.TyList.hasMutBorrowsIn, Bool.or_eq_false_iff] at hmut'
    have h0 := ihτ _ _ R' (fun ρ h => hall' ρ (Or.inl h)) hmut'.1 heqτ
    have h1 := ihl _ _ R' (fun ρ h => hall' ρ (Or.inr h)) hmut'.2 heql
    simp [LLBCSharp.giveBackDataTyList?, h0, h1, combinePairBackTy]
  case mk =>
    intro name args szm1 model flags rs bms ih s'' R_all' R'' hall' hmut' heq
    rcases s'' with ⟨name', args', szm1', model', flags', rs', bms'⟩
    cases heq with | mk hlen heqa =>
    simp only [LLBC.AdtSpec.allRegions, List.mem_append] at hall'
    simp only [LLBC.AdtSpec.hasMutBorrowsIn, Bool.or_eq_false_iff, List.any_eq_false] at hmut'
    have ha := ih _ _ R'' (fun ρ h => hall' ρ (Or.inr h)) hmut'.2 heqa
    simp only [LLBCSharp.combineAdtBackTys]
    have hfold_none : ∀ (l : List (LLBC.RegionVar × Option LLBC.ModelTy)),
        (∀ p ∈ l, p.2.isSome = false) →
        List.foldl (fun acc (x : LLBC.RegionVar × Option LLBC.ModelTy) =>
          match x.2 with
          | some m => if R''.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
          | none => acc) none l = none := by
      intro l hl
      induction l with
      | nil => rfl
      | cons hd tl ih_l =>
        have hbm : hd.2 = none := Option.not_isSome_iff_eq_none.mp (by simp [hl hd List.mem_cons_self])
        rw [List.foldl_cons, hbm]
        exact ih_l (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have hzip_none : ∀ p ∈ rs'.zip bms, p.2.isSome = false := by
      intro ⟨ρ', bm⟩ hmem
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      simp only [List.length_zip] at hi
      simp only [List.getElem_zip] at hget
      have hlt_rs : i < rs.length := by omega
      have hlt_bm : i < bms.length := by omega
      have hmem_orig : (rs[i], bms[i]) ∈ rs.zip bms := by
        have hi0 : i < (rs.zip bms).length := by simp [List.length_zip]; omega
        have hg0 : (rs.zip bms)[i] = (rs[i], bms[i]) := by simp [List.getElem_zip]
        rw [← hg0]; exact List.getElem_mem hi0
      have h1 := hmut'.1 (rs[i], bms[i]) hmem_orig
      have hR : R_all'.contains rs[i] = true :=
        List.contains_iff_mem.mpr (hall' rs[i] (Or.inl (List.getElem_mem hlt_rs)))
      simp only [hR, Bool.true_and, Bool.not_eq_true] at h1
      have hbm_eq : bm = bms[i] := (Prod.mk.inj hget).2.symm
      rw [hbm_eq]; exact h1
    change combinePairBackTy (List.foldl (fun acc (x : LLBC.RegionVar × Option LLBC.ModelTy) =>
        match x.2 with
        | some m => if R''.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
        | none => acc) none (rs'.zip bms)) (LLBCSharp.giveBackDataTyList? R'' args') = none
    rw [hfold_none _ hzip_none, ha]; rfl
  case bool => intro τ' _ _ _ _ heq; cases heq; rfl
  case int => intro τ' _ _ _ _ heq; cases heq; rfl
  case unit => intro τ' _ _ _ _ heq; cases heq; rfl
  case pair =>
    intro τ₀ τ₁ ih₀ ih₁ τ' R_all R' hall' hmut' heq
    cases heq with | pair heq₀ heq₁ =>
    simp only [LLBC.Ty.allRegions, List.mem_append] at hall'
    simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at hmut'
    have h0 := ih₀ _ _ R' (fun ρ h => hall' ρ (Or.inl h)) hmut'.1 heq₀
    have h1 := ih₁ _ _ R' (fun ρ h => hall' ρ (Or.inr h)) hmut'.2 heq₁
    simp [LLBCSharp.giveBackDataTyLLBC?, h0, h1, combinePairBackTy]
  case sum =>
    intro τ₀ τ₁ ih₀ ih₁ τ' R_all R' hall' hmut' heq
    cases heq with | sum heq₀ heq₁ =>
    simp only [LLBC.Ty.allRegions, List.mem_append] at hall'
    simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at hmut'
    have h0 := ih₀ _ _ R' (fun ρ h => hall' ρ (Or.inl h)) hmut'.1 heq₀
    have h1 := ih₁ _ _ R' (fun ρ h => hall' ρ (Or.inr h)) hmut'.2 heq₁
    simp [LLBCSharp.giveBackDataTyLLBC?, h0, h1]
  case ref => intro ρ τ _ τ' _ _ _ _ heq; cases heq; rfl
  case refMut =>
    intro ρ τ _ τ' R_all R' hall' hmut' heq
    have hρ_in : ρ ∈ (LLBC.Ty.refMut ρ τ).allRegions := by simp [LLBC.Ty.allRegions]
    have hR : R_all.contains ρ = true := List.contains_iff_mem.mpr (hall' ρ hρ_in)
    simp only [LLBC.Ty.hasMutBorrowsIn, hR, Bool.true_or] at hmut'; cases hmut'
  case rawPtr => intro τ _ τ' _ _ _ _ heq; cases heq; rfl
  case unsafeCell => intro τ _ τ' _ _ _ _ heq; cases heq; rfl
  case adt =>
    intro s ih τ' R_all R' hall' hmut' heq
    cases heq with | adt heqs' =>
    exact ih _ _ R' hall' hmut' heqs'

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem giveBackDataTy?_none_of_not_hasMutBorrowsIn_aux {τ τ' : LLBCSharp.Ty}
    {R_all : List LLBCSharp.RegionVar}
    (hall : ∀ ρ ∈ τ.allRegions, ρ ∈ R_all)
    (hmut : τ.hasMutBorrowsIn R_all = Bool.false)
    (heq : LLBCSharp.EqUpToRegions τ' τ) (R : List LLBCSharp.RegionVar) :
    giveBackDataTy? R τ' = none := by
  induction heq generalizing R_all with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ _ => rfl
  | @refMut ρ ρ' a a' _ =>
    have hρ_in : ρ' ∈ (LLBCSharp.Ty.refMut ρ' a').allRegions := by simp [LLBCSharp.Ty.allRegions]
    have hR : R_all.contains ρ' = true := List.contains_iff_mem.mpr (hall ρ' hρ_in)
    simp only [LLBCSharp.Ty.hasMutBorrowsIn, hR, Bool.true_or] at hmut; cases hmut
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.allRegions, List.mem_append] at hall
    simp only [LLBCSharp.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at hmut
    simp [giveBackDataTy?, ih₀ (fun ρ h => hall ρ (Or.inl h)) hmut.1,
      ih₁ (fun ρ h => hall ρ (Or.inr h)) hmut.2, combinePairBackTy]
  | sum _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.allRegions, List.mem_append] at hall
    simp only [LLBCSharp.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at hmut
    simp [giveBackDataTy?, ih₀ (fun ρ h => hall ρ (Or.inl h)) hmut.1,
      ih₁ (fun ρ h => hall ρ (Or.inr h)) hmut.2]
  | adt hadt =>
    exact combineAdtBackTys_none_of_not_hasMutBorrowsIn _ _ R_all R hall hmut hadt

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem giveBackDataTy?_none_of_not_hasMutBorrowsIn {τ τ' : LLBCSharp.Ty}
    (hmut : τ.hasMutBorrowsIn τ.allRegions = Bool.false)
    (heq : LLBCSharp.EqUpToRegions τ' τ) (R : List LLBCSharp.RegionVar) :
    giveBackDataTy? R τ' = none :=
  giveBackDataTy?_none_of_not_hasMutBorrowsIn_aux (fun _ h => h) hmut heq R

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem containsRegion_of_giveBackDataTyLLBC?_some (s : LLBC.AdtSpec)
    (R : List LLBCSharp.RegionVar) (d : DataTy)
    (h : LLBCSharp.combineAdtBackTys R s = some d) :
    ∃ ρ ∈ R, LLBC.AdtSpec.containsRegion ρ s = true := by
  let M1 (l : LLBC.TyList) : Prop := ∀ d, LLBCSharp.giveBackDataTyList? R l = some d → ∃ ρ ∈ R, l.containsRegion ρ = true
  let M2 (s : LLBC.AdtSpec) : Prop := ∀ d, LLBCSharp.combineAdtBackTys R s = some d → ∃ ρ ∈ R, s.containsRegion ρ = true
  let M3 (τ : LLBC.Ty) : Prop := ∀ d, LLBCSharp.giveBackDataTyLLBC? R τ = some d → ∃ ρ ∈ R, τ.containsRegion ρ = true
  refine @LLBC.AdtSpec.rec M1 M2 M3 ?nil ?cons ?mk ?bool ?int ?unit ?pair ?sum ?ref ?refMut ?rawPtr ?unsafeCell ?adt s d h
  case nil => intro d' h'; cases h'
  case cons =>
    intro τ l ihτ ihl d' h'
    simp only [LLBCSharp.giveBackDataTyList?] at h'
    cases h0 : LLBCSharp.giveBackDataTyLLBC? R τ with
    | some d₀ =>
      obtain ⟨ρ, hρ, hc⟩ := ihτ d₀ h0
      exact ⟨ρ, hρ, by simp [LLBC.TyList.containsRegion, hc]⟩
    | none =>
      cases h1 : LLBCSharp.giveBackDataTyList? R l with
      | none => simp [h0, h1, combinePairBackTy] at h'
      | some d₁ =>
        obtain ⟨ρ, hρ, hc⟩ := ihl d₁ h1
        exact ⟨ρ, hρ, by simp [LLBC.TyList.containsRegion, hc]⟩
  case mk =>
    intro name args szm1 model flags rs bms ih d' h'
    simp only [LLBCSharp.combineAdtBackTys] at h'
    cases harg : LLBCSharp.giveBackDataTyList? R args with
    | some d_a =>
      obtain ⟨ρ, hρ, hc⟩ := ih d_a harg
      refine ⟨ρ, hρ, ?_⟩
      change rs.contains ρ || args.containsRegion ρ = true
      simp [hc]
    | none =>
      rw [harg] at h'
      have hfold_ne : List.foldl (fun acc (x : LLBC.RegionVar × Option LLBC.ModelTy) =>
          match x.2 with
          | some m => if R.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
          | none => acc) none (rs.zip bms) ≠ none := by
        intro hnone
        have h'2 : combinePairBackTy (List.foldl (fun acc (x : LLBC.RegionVar × Option LLBC.ModelTy) =>
            match x.2 with
            | some m => if R.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
            | none => acc) none (rs.zip bms)) none = some d' := h'
        rw [hnone] at h'2; cases h'2
      have hex : ∃ p ∈ rs.zip bms, ∃ m, p.2 = some m ∧ R.contains p.1 = true := by
        suffices hs : ∀ (l : List (LLBC.RegionVar × Option LLBC.ModelTy)) (init : Option DataTy),
            List.foldl (fun acc (x : LLBC.RegionVar × Option LLBC.ModelTy) =>
              match x.2 with
              | some m => if R.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
              | none => acc) init l ≠ init →
            ∃ p ∈ l, ∃ m, p.2 = some m ∧ R.contains p.1 = true from
          hs (rs.zip bms) none hfold_ne
        intro l init hne
        induction l generalizing init with
        | nil => exact absurd rfl hne
        | cons hd tl ih_l =>
          rcases hd with ⟨ρ, bm⟩
          cases bm with
          | none =>
            obtain ⟨p, hp, hpm⟩ := ih_l init hne
            exact ⟨p, List.mem_cons_of_mem _ hp, hpm⟩
          | some m =>
            by_cases hRc : R.contains ρ = true
            · exact ⟨(ρ, some m), List.mem_cons_self, m, rfl, hRc⟩
            · simp only [List.foldl_cons, hRc, Bool.false_eq_true, ↓reduceIte] at hne
              obtain ⟨p, hp, hpm⟩ := ih_l init hne
              exact ⟨p, List.mem_cons_of_mem _ hp, hpm⟩
      obtain ⟨⟨ρ, bm⟩, hp, m, rfl, hRc⟩ := hex
      have hρ_rs : ρ ∈ rs := (List.of_mem_zip hp).1
      refine ⟨ρ, List.contains_iff_mem.mp hRc, ?_⟩
      change rs.contains ρ || args.containsRegion ρ = true
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq]
      exact Or.inl hρ_rs
  case bool => intro d' h'; cases h'
  case int => intro d' h'; cases h'
  case unit => intro d' h'; cases h'
  case pair =>
    intro τ₀ τ₁ ih₀ ih₁ d' h'
    simp only [LLBCSharp.giveBackDataTyLLBC?] at h'
    cases h0 : LLBCSharp.giveBackDataTyLLBC? R τ₀ with
    | some d₀ =>
      obtain ⟨ρ, hρ, hc⟩ := ih₀ d₀ h0
      exact ⟨ρ, hρ, by simp [LLBC.Ty.containsRegion, hc]⟩
    | none =>
      cases h1 : LLBCSharp.giveBackDataTyLLBC? R τ₁ with
      | none => simp [h0, h1, combinePairBackTy] at h'
      | some d₁ =>
        obtain ⟨ρ, hρ, hc⟩ := ih₁ d₁ h1
        exact ⟨ρ, hρ, by simp [LLBC.Ty.containsRegion, hc]⟩
  case sum =>
    intro τ₀ τ₁ ih₀ ih₁ d' h'
    simp only [LLBCSharp.giveBackDataTyLLBC?] at h'
    cases h0 : LLBCSharp.giveBackDataTyLLBC? R τ₀ with
    | some d₀ =>
      obtain ⟨ρ, hρ, hc⟩ := ih₀ d₀ h0
      exact ⟨ρ, hρ, by simp [LLBC.Ty.containsRegion, hc]⟩
    | none =>
      cases h1 : LLBCSharp.giveBackDataTyLLBC? R τ₁ with
      | none => simp [h0, h1] at h'
      | some d₁ =>
        obtain ⟨ρ, hρ, hc⟩ := ih₁ d₁ h1
        exact ⟨ρ, hρ, by simp [LLBC.Ty.containsRegion, hc]⟩
  case ref => intro _ _ _ d' h'; cases h'
  case refMut =>
    intro ρ τ ih d' h'
    simp only [LLBCSharp.giveBackDataTyLLBC?] at h'
    split at h'
    · rename_i hR
      exact ⟨ρ, List.contains_iff_mem.mp hR, by simp [LLBC.Ty.containsRegion]⟩
    · obtain ⟨ρ', hρ', hc⟩ := ih d' h'
      exact ⟨ρ', hρ', by simp [LLBC.Ty.containsRegion, hc]⟩
  case rawPtr => intro _ _ d' h'; cases h'
  case unsafeCell => intro _ _ d' h'; cases h'
  case adt => intro s ih d' h'; exact ih d' h'

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem containsAnyRegion_of_giveBackDataTy?_some {R : List LLBCSharp.RegionVar}
    {τ : LLBCSharp.Ty} {d : DataTy} (h : giveBackDataTy? R τ = some d) :
    τ.containsAnyRegion R = Bool.true := by
  suffices hex : ∃ ρ ∈ R, τ.containsRegion ρ = true by
    simp only [LLBCSharp.Ty.containsAnyRegion, List.any_eq_true]
    exact hex
  induction τ generalizing d with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ => cases h
  | refMut ρ τ ih =>
    simp only [giveBackDataTy?] at h
    split at h
    · rename_i hR
      exact ⟨ρ, List.contains_iff_mem.mp hR, by simp [LLBCSharp.Ty.containsRegion]⟩
    · obtain ⟨ρ', hρ', hc⟩ := ih h
      exact ⟨ρ', hρ', by simp [LLBCSharp.Ty.containsRegion, hc]⟩
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [giveBackDataTy?] at h
    cases h0 : giveBackDataTy? R τ₀ with
    | some d₀ =>
      obtain ⟨ρ, hρ, hc⟩ := ih₀ h0
      exact ⟨ρ, hρ, by simp [LLBCSharp.Ty.containsRegion, hc]⟩
    | none =>
      cases h1 : giveBackDataTy? R τ₁ with
      | none => simp [h0, h1, combinePairBackTy] at h
      | some d₁ =>
        obtain ⟨ρ, hρ, hc⟩ := ih₁ h1
        exact ⟨ρ, hρ, by simp [LLBCSharp.Ty.containsRegion, hc]⟩
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [giveBackDataTy?] at h
    cases h0 : giveBackDataTy? R τ₀ with
    | some d₀ =>
      obtain ⟨ρ, hρ, hc⟩ := ih₀ h0
      exact ⟨ρ, hρ, by simp [LLBCSharp.Ty.containsRegion, hc]⟩
    | none =>
      cases h1 : giveBackDataTy? R τ₁ with
      | none => simp [h0, h1] at h
      | some d₁ =>
        obtain ⟨ρ, hρ, hc⟩ := ih₁ h1
        exact ⟨ρ, hρ, by simp [LLBCSharp.Ty.containsRegion, hc]⟩
  | adt s =>
    exact containsRegion_of_giveBackDataTyLLBC?_some s R d h

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem valShrTriples_substSymB (σ_new σ_old : LLBCSharp.SymId) (v : LLBCSharp.Val)
    (ℓ_s : LLBCSharp.Loan) (p : LLBC.ValHole) (ℓ : LLBCSharp.Loan) :
    valShrTriples (v.substSymB σ_new σ_old) ℓ_s p ℓ = valShrTriples v ℓ_s p ℓ := by
  induction v generalizing p with
  | loanShr ℓ' w ih =>
    simp [LLBCSharp.Val.substSymB, valShrTriples, propext (valShrNodes_substSymB σ_new σ_old w ℓ p), ih]
  | pair a b iha ihb => simp [LLBCSharp.Val.substSymB, valShrTriples, iha, ihb]
  | left a _ ih | right a _ ih | borrowMut _ a ih => simp [LLBCSharp.Val.substSymB, valShrTriples, ih]
  | _ => rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem nestedShrTriple_substSymB (σ_new σ_old : LLBCSharp.SymId) {A : RegionAbs}
    {ℓ_s : LLBCSharp.Loan} {p : LLBC.ValHole} {ℓ : LLBCSharp.Loan}
    (h : NestedShrTriple (A.substSymB σ_new σ_old).vals ℓ_s p ℓ) :
    NestedShrTriple A.vals ℓ_s p ℓ := by
  obtain ⟨z, hz, htz⟩ := h
  obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.mp hz
  rw [valShrTriples_substSymB] at htz
  exact ⟨z₀, hz₀, htz⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
/-- Cancel a matched `(.projLoans σ τ R, .projBorrows σ τ' R')` pair in `absProjShrInputs` /
    `absProjShrOutputs` during `MergeAbs.projCancel`. -/
theorem absProjShrCancel {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {pre₀ suf₀ pre₁ suf₁ : List LLBCSharp.AbsProj}
    {σ : LLBCSharp.SymId} {τ τ' : LLBCSharp.Ty} {R R' : List LLBCSharp.RegionVar}
    (hmatch : LLBCSharp.projMaskMatch τ R τ' R' = Bool.true) :
    absProjShrInputs (GF := GF) γt S_sym (pre₀ ++ suf₀) ∗
      absProjShrOutputs γt S_sym (pre₁ ++ [.projBorrows σ τ' R'] ++ suf₁) ⊢
      absProjShrInputs γt S_sym (pre₀ ++ [.projLoans σ τ R] ++ suf₀) ∗
      absProjShrOutputs γt S_sym (pre₁ ++ suf₁) := by
  have h0 : absProjShrInputs (GF := GF) γt S_sym (pre₀ ++ [.projLoans σ τ R] ++ suf₀) ⊣⊢
      projShrAtom γt S_sym σ τ R ∗ absProjShrInputs γt S_sym (pre₀ ++ suf₀) := by
    rw [List.append_assoc]
    exact (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre₀ ([.projLoans σ τ R] ++ suf₀)).trans
      ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrInputs]; exact .rfl)).trans
        (BI.sep_left_comm.trans (BI.sep_congr_right (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre₀ suf₀).symm)))
  have h1 : absProjShrOutputs (GF := GF) γt S_sym (pre₁ ++ [.projBorrows σ τ' R'] ++ suf₁) ⊣⊢
      projShrAtom γt S_sym σ τ' R' ∗ absProjShrOutputs γt S_sym (pre₁ ++ suf₁) := by
    rw [List.append_assoc]
    exact (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre₁ ([.projBorrows σ τ' R'] ++ suf₁)).trans
      ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrOutputs]; exact .rfl)).trans
        (BI.sep_left_comm.trans (BI.sep_congr_right (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre₁ suf₁).symm)))
  iintro ⟨Hi, Ho⟩
  icases h1.mp $$ Ho with ⟨Hatom', Ho'⟩
  ihave Hatom : projShrAtom (GF := GF) γt S_sym σ τ R $$ [Hatom']
  · dsimp only [projShrAtom]
    cases hS : S_sym σ with
    | none => irevert Hatom'; iintro Hatom'; iexact Hatom'
    | some _ =>
      irevert Hatom'; iintro Hatom'
      iapply (ProjResShr_eq_of_projMaskMatch hmatch).mpr $$ Hatom'
  isplitl [Hi Hatom]
  · iapply h0.mpr; iframe Hatom Hi
  · iexact Ho'

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
/-- Cancel a matched `(.projLoans σ τ R, .projBorrows σ τ' R')` pair in `absProjMutInputs` /
    `absProjMutOutputs` for give-back `dv` during `MergeAbs.projCancel`. -/
theorem absProjMutCancel {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : LLBCSharp.SymId} {τ τ' : LLBCSharp.Ty} {R R' : List LLBCSharp.RegionVar}
    {dv : DataVal} (hmatch : LLBCSharp.projMaskMatch τ R τ' R' = Bool.true)
    (hnr : tyNoRawPtrRegions τ = Bool.true) :
    projMutAtom (GF := GF) γt S_sym σ τ' R' dv ⊢ projMutAtom γt S_sym σ τ R dv := by
  dsimp only [projMutAtom]
  cases S_sym σ with
  | none => exact .rfl
  | some _ => exact (ProjResMut_eq_of_projMaskMatch hmatch hnr).mpr


end AbsProjModel

end LeanDev.LLBCSharp.IrisWP
