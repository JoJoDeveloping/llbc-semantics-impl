import LeanDev.LLBCSharp.Generic.SubstCoreFanout
import LeanDev.LLBCSharp.Basic.SemanticsDag

/-!
# Generic `InitSymGen` → `InitSymDag` & `FinalSymGen` → `FinalSymDag` Lowering with Fan-Out

This module lowers `InitSymGen` and `FinalSymGen` to `LLBCSharp.InitSymDag` and
`LLBCSharp.FinalSymDag` under `ValidTySubstMulti` (`substGStateFanout`) with multi-region
abstraction fan-out (e.g., `θ_mutPair 2 3 := fun _ => .pair (.refMut 2 .int) (.refMut 3 .int)`).

Every abstraction's `noPureShr` flag is normalized via
`taintAllNoPureShr (fd.hasMutSignature || !fd.isPureShrCallee)`, matching `InitSymDag` /
`FinalSymDag` propositionally while keeping `BorrowCheck.lean` and `Basic/` unchanged.
-/

namespace LeanDev.LLBCSharp.Generic

open LLBCSharp

namespace SubstInitFinalDagFanout

/-- Normalize `A.noPureShr := true` across all abstractions when `b = true`. -/
def taintAllNoPureShr (b : Bool) (S : LLBCSharp.State) : LLBCSharp.State :=
  if b then { S with abs := S.abs.map (fun A => { A with noPureShr := true }) } else S

@[simp] theorem taintAllNoPureShr_false (S : LLBCSharp.State) :
    taintAllNoPureShr false S = S := rfl

@[simp] theorem taintAllNoPureShr_env (b : Bool) (S : LLBCSharp.State) :
    (taintAllNoPureShr b S).env = S.env := by
  cases b <;> rfl

theorem taintAllNoPureShr_abs (b : Bool) (S : LLBCSharp.State) :
    (taintAllNoPureShr b S).abs =
      if b then S.abs.map (fun A => { A with noPureShr := true }) else S.abs := by
  cases b <;> rfl

theorem taintAllNoPureShr_freshSym (b : Bool) (S : LLBCSharp.State) (σ : LLBCSharp.SymId) :
    (taintAllNoPureShr b S).FreshSym σ ↔ S.FreshSym σ := by
  cases b
  · rfl
  · simp [taintAllNoPureShr, LLBCSharp.State.FreshSym, LLBCSharp.State.containsSym,
      LLBCSharp.State.get?, LLBCSharp.RegionAbs.containsSym,
      LLBCSharp.RegionAbs.containsValsSym, LLBCSharp.RegionAbs.containsProjsSym]

theorem taintAllNoPureShr_freshLoan (b : Bool) (S : LLBCSharp.State) (ℓ : LLBC.Loan) :
    (taintAllNoPureShr b S).FreshLoan ℓ ↔ S.FreshLoan ℓ := by
  cases b
  · rfl
  · simp [taintAllNoPureShr, LLBCSharp.State.FreshLoan, LLBCSharp.State.containsLoan,
      LLBCSharp.State.get?, LLBCSharp.RegionAbs.containsLoan,
      LLBCSharp.RegionAbs.containsValsLoan, LLBCSharp.RegionAbs.containsProjsLoan]

/-! ## Section 1: Guards, Region / Id Lowering, and Pure `ValidTySubstMulti` DAG Lemmas -/

mutual
/-- Check that every type variable appearing in `GTyList` is declared in `tps`. -/
def tvarInList (tps : List TyParamDecl) : GTyList → Bool
  | .nil => true
  | .cons τ τs => tvarIn tps τ && tvarInList tps τs
termination_by xs => sizeOf xs
decreasing_by all_goals (simp_wf; try omega)

/-- Check that every type variable appearing in `GTy` is declared in `tps`. -/
def tvarIn (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => tvarIn tps τ₀ && tvarIn tps τ₁
  | .ref _ τ | .refMut _ τ | .rawPtr τ | .unsafeCell τ => tvarIn tps τ
  | .adt s => match s with | .mk _ args _ _ _ _ _ _ _ _ => tvarInList tps args
  | .tvar α => tps.any (fun tp => tp.id == α)
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)
end

theorem tvarInList_eq_toList (tps : List TyParamDecl) :
    ∀ xs : GTyList, tvarInList tps xs = xs.toList.all (tvarIn tps)
  | .nil => by simp [tvarInList, GTyList.toList]
  | .cons τ τs => by
    simp [tvarInList, GTyList.toList, tvarInList_eq_toList tps τs]

mutual
/-- Check that every explicit region variable appearing in `GTyList` belongs to `regions`. -/
def explicitRegsInList (regions : List LLBC.RegionVar) : GTyList → Bool
  | .nil => true
  | .cons τ τs => explicitRegsIn regions τ && explicitRegsInList regions τs
termination_by xs => sizeOf xs
decreasing_by all_goals (simp_wf; try omega)

/-- Check that every explicit region variable appearing in `GTy` belongs to `regions`. -/
def explicitRegsIn (regions : List LLBC.RegionVar) : GTy → Bool
  | .bool | .int | .unit | .tvar _ => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => explicitRegsIn regions τ₀ && explicitRegsIn regions τ₁
  | .ref ρ τ | .refMut ρ τ => regions.contains ρ && explicitRegsIn regions τ
  | .rawPtr τ | .unsafeCell τ => explicitRegsIn regions τ
  | .adt s => match s with
    | .mk _ args _ _ _ _ _ _ rs _ => rs.all (regions.contains ·) && explicitRegsInList regions args
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)
end

theorem explicitRegsInList_eq_toList (regions : List LLBC.RegionVar) :
    ∀ xs : GTyList, explicitRegsInList regions xs = xs.toList.all (explicitRegsIn regions)
  | .nil => by simp [explicitRegsInList, GTyList.toList]
  | .cons τ τs => by
    simp [explicitRegsInList, GTyList.toList, explicitRegsInList_eq_toList regions τs]

mutual
/-- Check that every `GAdtSpec` type argument in `GTyList` is borrow-free under `tps`. -/
def adtTyArgsNoBorrowsList (tps : List TyParamDecl) : GTyList → Bool
  | .nil => true
  | .cons τ τs => !τ.hasBorrowsOf tps && adtTyArgsNoBorrows tps τ && adtTyArgsNoBorrowsList tps τs
termination_by xs => sizeOf xs
decreasing_by all_goals (simp_wf; try omega)

/-- Check that every `GAdtSpec` type argument in `GTy` is borrow-free under `tps`. -/
def adtTyArgsNoBorrows (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit | .tvar _ => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => adtTyArgsNoBorrows tps τ₀ && adtTyArgsNoBorrows tps τ₁
  | .ref _ τ | .refMut _ τ | .rawPtr τ | .unsafeCell τ => adtTyArgsNoBorrows tps τ
  | .adt s => match s with | .mk _ args _ _ _ _ _ _ _ _ => adtTyArgsNoBorrowsList tps args
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)
end

theorem adtTyArgsNoBorrowsList_all {tps : List TyParamDecl} :
    ∀ xs : GTyList, adtTyArgsNoBorrowsList tps xs = true ↔
      ∀ τ ∈ xs.toList, τ.hasBorrowsOf tps = false ∧ adtTyArgsNoBorrows tps τ = true
  | .nil => by simp [adtTyArgsNoBorrowsList, GTyList.toList]
  | .cons τ τs => by
    simp only [adtTyArgsNoBorrowsList, GTyList.toList, List.mem_cons, Bool.and_eq_true,
      Bool.not_eq_true']
    constructor
    · rintro ⟨⟨hnb, hadt⟩, hrest⟩ x (rfl | hx)
      · exact ⟨hnb, hadt⟩
      · exact (adtTyArgsNoBorrowsList_all τs).mp hrest x hx
    · intro h
      refine ⟨h τ (Or.inl rfl), (adtTyArgsNoBorrowsList_all τs).mpr fun x hx => h x (Or.inr hx)⟩

/-- Check that `τ` avoids nested mutable references inside `.sum`, `.ref`, or `.unsafeCell`
    while permitting arbitrary `.pair`/`.refMut` combinations (including `&'a mut T`). -/
def gtyDagShapeOk (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit | .rawPtr _ | .tvar _ | .adt _ => true
  | .pair τ₀ τ₁ => gtyDagShapeOk tps τ₀ && gtyDagShapeOk tps τ₁
  | .sum τ₀ τ₁ => !τ₀.hasBorrowsOf tps && !τ₁.hasBorrowsOf tps
  | .ref _ τ | .unsafeCell τ => !τ.hasBorrowsOf tps
  | .refMut _ τ_in => gtyDagShapeOk tps τ_in

/-- Check that no explicit region `ρ ∈ gfd.regions` appears nested inside `&^ρ' mut ...`
    in `gfd.params` or `gfd.retTy`. -/
def explicitNotNestedInMut (gfd : GFunDecl) : Bool :=
  gfd.regions.all fun ρ =>
    gfd.params.all (fun (_, τ) => (τ.collectOuterOf ρ gfd.tyParams).isEmpty) &&
    (gfd.retTy.collectOuterOf ρ gfd.tyParams).isEmpty

/-- Check that any bare `.tvar α` in `τ` with `tp.noBorrows = false` lowers to a concrete type
    that is either borrow-free or a valid `isSymProjHeadDag` (`.adt _` / `.sum _ _`). -/
def tvarSymProjOk (tps : List TyParamDecl) (θ : TySubst) : GTy → Bool
  | .bool | .int | .unit | .rawPtr _ | .adt _ => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => tvarSymProjOk tps θ τ₀ && tvarSymProjOk tps θ τ₁
  | .ref _ τ | .unsafeCell τ => tvarSymProjOk tps θ τ
  | .refMut _ (.tvar _) => true
  | .refMut _ τ => tvarSymProjOk tps θ τ
  | .tvar α =>
    match tps.find? (fun tp => tp.id == α) with
    | some tp =>
      tp.noBorrows ||
      let τs := LLBCSharp.toSymbolicTy (θ tp.id)
      !τs.hasBorrows || τs.isSymProjHeadDag
    | none => true

/-- Inverse lookup finding the unique active `(tp, r_tp)` owning concrete region `ρ`, if any. -/
def unmapRegion (tps : List TyParamDecl) (θ : TySubst) (ρ : LLBC.RegionVar) :
    Option (TyParamDecl × LLBC.RegionVar) :=
  (tps.find? fun tp =>
    !tp.noBorrows && tp.implicitRegion.isSome &&
    (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains ρ).bind fun tp =>
    tp.implicitRegion.map (tp, ·)

/-- Compute optional give-back `LLBC.Ty` for `GInternalLink` at inner region set `R`. -/
def giveBackLLBCTy? (R : List LLBC.RegionVar) : LLBC.Ty → Option LLBC.Ty
  | .refMut ρ τ_in => if R.contains ρ then some τ_in else giveBackLLBCTy? R τ_in
  | .pair τ₀ τ₁ =>
    match giveBackLLBCTy? R τ₀, giveBackLLBCTy? R τ₁ with
    | some a, some b => some (.pair a b)
    | some a, none => some a
    | none, some b => some b
    | none, none => none
  | _ => none

/-- Lower a `GInternalLink` to its residual `LLBC.Ty` at concrete inner region `c`. -/
def gLinkLLBCTy? (θ : TySubst) (c : LLBC.RegionVar) : GInternalLink → Option LLBC.Ty
  | .mutLoan _ τ => some (substGTy θ τ)
  | .symProj _ τ => giveBackLLBCTy? [c] (substGTy θ τ)

/-- Lower a generic `GInternalLink` into a concrete `LLBCSharp.InternalLink`. -/
def substGInternalLink (θ : TySubst) : GInternalLink → LLBCSharp.InternalLink
  | .mutLoan ℓ τ => .mutLoan ℓ (substGTySym θ τ)
  | .symProj σ τ => .symProj σ (substGTySym θ τ)

/-- Exact `remSlotTys` hint list for `substGFunDecl θ gfd` under `ValidTySubstMulti` fan-out. -/
def remSlotTysForSubstFanout (gfd : GFunDecl) (θ : TySubst)
    (gLinks : LLBC.RegionVar → List GInternalLink := fun _ => []) :
    List (LLBC.RegionVar × List LLBC.Ty) :=
  gfd.implicitRegions.flatMap fun (tp, r_tp) =>
    (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.filterMap fun c =>
      let tys := (gLinks r_tp).filterMap (gLinkLLBCTy? θ c)
      if tys.isEmpty then none else some (c, tys)

/-- Concrete `absIds` list matching `fd.regions` order under fan-out. -/
def fanoutDagAbsIds (gfd : GFunDecl) (θ : TySubst)
    (absIds mainImpIds : List LLBCSharp.AbsId) : List LLBCSharp.AbsId :=
  absIds.map (fun aid => fanoutAbsId aid 0) ++
  (mainImpIds.zip gfd.implicitRegions).flatMap fun (mid, (tp, _)) =>
    (List.range (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length).map
      (fanoutAbsId mid)

/-- Concrete `pipeIds` list matching `fd.nestedInnerRegionsDag` order under fan-out. -/
def fanoutDagPipeIds (gfd : GFunDecl) (θ : TySubst)
    (pipeIds : List LLBCSharp.AbsId) : List LLBCSharp.AbsId :=
  (pipeIds.zip gfd.implicitRegions).flatMap fun (pid, (tp, r_tp)) =>
    if (gfd.outerRegionsOfImplicit r_tp).isEmpty then []
    else (List.range (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length).map
      (fanoutAbsId pid)

/-- Concrete `(absIds ++ pipeIds)` list matching `InitSymDag`/`FinalSymDag` `allAbsIds`. -/
def fanoutDagAllAbsIds (gfd : GFunDecl) (θ : TySubst)
    (absIds pipeIds mainImpIds : List LLBCSharp.AbsId) : List LLBCSharp.AbsId :=
  fanoutDagAbsIds gfd θ absIds mainImpIds ++ fanoutDagPipeIds gfd θ pipeIds

/-- Lower `(A, M)` to a concrete DAG main map `(RegionVar → List Val × List AbsProj)`. -/
def lowerFanoutAbsMap (tps : List TyParamDecl) (θ : TySubst)
    (A : LLBC.RegionVar → List GVal × List GAbsProj)
    (M : LLBC.RegionVar → List GAbsProj)
    (ρ : LLBC.RegionVar) : List LLBCSharp.Val × List LLBCSharp.AbsProj :=
  match unmapRegion tps θ ρ with
  | some (_, r_tp) =>
    ((A r_tp).1.map (substGVal θ),
     ((A r_tp).2 ++ M r_tp).filterMap (substGAbsProjAt? tps θ ρ))
  | none =>
    ((A ρ).1.map (substGVal θ),
     ((A ρ).2 ++ M ρ).filterMap (substGAbsProjAt? tps θ ρ))

/-- Lower `P` to a concrete DAG pipe projector map `(RegionVar → List AbsProj)`. -/
def lowerFanoutDagPipeMap (tps : List TyParamDecl) (θ : TySubst)
    (P : LLBC.RegionVar → List GAbsProj) (ρ : LLBC.RegionVar) : List LLBCSharp.AbsProj :=
  match unmapRegion tps θ ρ with
  | some (_, r_tp) => (P r_tp).filterMap (substGAbsProjAt? tps θ ρ)
  | none => (P ρ).filterMap (substGAbsProjAt? tps θ ρ)

/-- Lower `impLinks` to concrete `InternalLink`s indexed by concrete region `ρ`. -/
def lowerPipeLinks (tps : List TyParamDecl) (θ : TySubst)
    (impLinks : LLBC.RegionVar → List GInternalLink)
    (ρ : LLBC.RegionVar) : List LLBCSharp.InternalLink :=
  match unmapRegion tps θ ρ with
  | some (_, r_tp) => (impLinks r_tp).map (substGInternalLink θ)
  | none => []

/-! ### Pure `ValidTySubstMulti` Region & Shape Lemmas -/

theorem mem_implicitRegions_iff {gfd : GFunDecl} {tp : TyParamDecl} {r_tp : LLBC.RegionVar} :
    (tp, r_tp) ∈ gfd.implicitRegions ↔
      tp ∈ gfd.tyParams ∧ tp.noBorrows = false ∧ tp.implicitRegion = some r_tp := by
  simp only [GFunDecl.implicitRegions, List.mem_filterMap]
  constructor
  · rintro ⟨tp', hmem, h⟩
    cases hnb : tp'.noBorrows <;> simp [hnb] at h
    cases hreg : tp'.implicitRegion <;> simp [hreg] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hmem, hnb, hreg⟩
  · rintro ⟨hmem, hnb, hreg⟩
    exact ⟨tp, hmem, by simp [hnb, hreg]⟩

theorem find?_eq_some_of_unique {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {x : α}, x ∈ xs → p x = true →
      (∀ y ∈ xs, p y = true → y = x) → xs.find? p = some x
  | [], _, hx, _, _ => nomatch hx
  | a :: as, x, hx, hpx, huniq => by
    dsimp only [List.find?]
    by_cases hpa : p a = true
    · rw [hpa]
      have ha : a = x := huniq a List.mem_cons_self hpa
      rw [ha]
    · have hpf : p a = false := Bool.eq_false_iff.mpr hpa
      rw [hpf]
      rcases List.mem_cons.mp hx with rfl | has
      · exact absurd hpx hpa
      · exact find?_eq_some_of_unique p has hpx (fun y hy => huniq y (List.mem_cons_of_mem _ hy))

theorem implicitRegion_unique {gfd : GFunDecl}
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    {tp₁ tp₂ : TyParamDecl} {r_tp : LLBC.RegionVar}
    (htp₁ : tp₁ ∈ gfd.tyParams) (hr₁ : tp₁.implicitRegion = some r_tp)
    (htp₂ : tp₂ ∈ gfd.tyParams) (hr₂ : tp₂.implicitRegion = some r_tp) :
    tp₁ = tp₂ := by
  have hnb₁ : tp₁.noBorrows = false := by
    cases hb : tp₁.noBorrows
    · rfl
    · have := hnone tp₁ htp₁ hb; rw [hr₁] at this; cases this
  have hnb₂ : tp₂.noBorrows = false := by
    cases hb : tp₂.noBorrows
    · rfl
    · have := hnone tp₂ htp₂ hb; rw [hr₂] at this; cases this
  have hnd_imp : (gfd.implicitRegions.map Prod.snd).Nodup := (List.nodup_append.mp hnodupRegs).2.1
  have hm₁ : (tp₁, r_tp) ∈ gfd.implicitRegions := mem_implicitRegions_iff.mpr ⟨htp₁, hnb₁, hr₁⟩
  have hm₂ : (tp₂, r_tp) ∈ gfd.implicitRegions := mem_implicitRegions_iff.mpr ⟨htp₂, hnb₂, hr₂⟩
  have hmem_pair : ∀ {xs : List (TyParamDecl × LLBC.RegionVar)} {a b : TyParamDecl × LLBC.RegionVar},
      (xs.map Prod.snd).Nodup → a ∈ xs → b ∈ xs → a.2 = b.2 → a = b := by
    intro xs a b hnd ha hb heq
    induction xs with
    | nil => cases ha
    | cons c cs ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exfalso; exact hnd.1 (heq ▸ List.mem_map_of_mem hb')
      · exfalso; exact hnd.1 (heq.symm ▸ List.mem_map_of_mem ha')
      · exact ih hnd.2 ha' hb'
  exact congrArg Prod.fst (hmem_pair hnd_imp hm₁ hm₂ rfl)

theorem mapRegion_explicit {gfd : GFunDecl}
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (θ : TySubst) {r : LLBC.RegionVar} (hr : r ∈ gfd.regions) :
    mapRegion gfd.tyParams θ r = [r] := by
  dsimp only [mapRegion]
  have hdisj := (List.nodup_append.mp hnodupRegs).2.2
  have hfind : gfd.tyParams.find? (fun tp => tp.implicitRegion == some r) = none := by
    rw [List.find?_eq_none]
    intro tp htp heq
    simp only [beq_iff_eq] at heq
    have hnb : tp.noBorrows = false := by
      cases hb : tp.noBorrows
      · rfl
      · have := hnone tp htp hb; rw [heq] at this; cases this
    have hmem : r ∈ gfd.implicitRegions.map Prod.snd :=
      List.mem_map.mpr ⟨(tp, r), mem_implicitRegions_iff.mpr ⟨htp, hnb, heq⟩, rfl⟩
    exact hdisj r hr r hmem rfl
  rw [hfind]

theorem mapRegion_implicit {gfd : GFunDecl}
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (θ : TySubst) {tp : TyParamDecl} {r_tp : LLBC.RegionVar}
    (htp : tp ∈ gfd.tyParams) (hreg : tp.implicitRegion = some r_tp) :
    mapRegion gfd.tyParams θ r_tp = (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
  dsimp only [mapRegion]
  have hfind : gfd.tyParams.find? (fun tp' => tp'.implicitRegion == some r_tp) = some tp := by
    apply find?_eq_some_of_unique _ htp (by simp [hreg])
    intro y hy heq
    simp only [beq_iff_eq] at heq
    exact implicitRegion_unique hnodupRegs hnone hy heq htp hreg
  rw [hfind]
  rfl

theorem unmapRegion_explicit_none {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    {ρ : LLBC.RegionVar} (hρ : ρ ∈ gfd.regions) :
    unmapRegion gfd.tyParams θ ρ = none := by
  dsimp only [unmapRegion]
  have hfind : (gfd.tyParams.find? fun tp =>
      !tp.noBorrows && tp.implicitRegion.isSome &&
      (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains ρ) = none := by
    rw [List.find?_eq_none]
    intro tp htp hcond
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
    exact (hval tp htp).2.2.2.2.2.2.2.2.2.1 ρ hcond.2 hρ
  rw [hfind]; rfl

theorem unmapRegion_implicit_eq {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    {tp : TyParamDecl} {r_tp : LLBC.RegionVar}
    (htp : tp ∈ gfd.tyParams) (hnb : tp.noBorrows = false) (hreg : tp.implicitRegion = some r_tp)
    {c : LLBC.RegionVar} (hc : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) :
    unmapRegion gfd.tyParams θ c = some (tp, r_tp) := by
  dsimp only [unmapRegion]
  have hfind : (gfd.tyParams.find? fun tp' =>
      !tp'.noBorrows && tp'.implicitRegion.isSome &&
      (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.contains c) = some tp := by
    apply find?_eq_some_of_unique _ htp (by simp [hnb, hreg, hc])
    intro y hy hcond
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
    by_cases hid : y.id = tp.id
    · have hnd_mem : ∀ {xs : List TyParamDecl} {a b : TyParamDecl},
          (xs.map TyParamDecl.id).Nodup → a ∈ xs → b ∈ xs → a.id = b.id → a = b := by
        intro xs a b hnd ha hb heq
        induction xs with
        | nil => cases ha
        | cons z zs ih =>
          simp only [List.map_cons, List.nodup_cons] at hnd
          rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exfalso; exact hnd.1 (heq ▸ List.mem_map_of_mem hb')
          · exfalso; exact hnd.1 (heq.symm ▸ List.mem_map_of_mem ha')
          · exact ih hnd.2 ha' hb'
      exact hnd_mem hnd_id hy htp hid
    · exfalso
      exact (hval tp htp).2.2.2.2.2.2.2.2.2.2 y hy hid c hc hcond.2
  rw [hfind]; simp [hreg]

theorem allRegions_toSymbolicTy :
    ∀ τ : LLBC.Ty, (LLBCSharp.toSymbolicTy τ).allRegions = τ.allRegions
  | .bool | .int | .unit | .rawPtr _ | .adt _ => rfl
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => by
    simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions,
      allRegions_toSymbolicTy τ₀, allRegions_toSymbolicTy τ₁]
  | .ref ρ τ | .refMut ρ τ => by
    simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions,
      allRegions_toSymbolicTy τ]
  | .unsafeCell τ => allRegions_toSymbolicTy τ

theorem hasBorrows_toSymbolicTy :
    ∀ τ : LLBC.Ty, (LLBCSharp.toSymbolicTy τ).hasBorrows = τ.hasBorrows
  | .bool | .int | .unit | .rawPtr _ | .ref _ _ | .refMut _ _ | .adt _ => rfl
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => by
    simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows,
      hasBorrows_toSymbolicTy τ₀, hasBorrows_toSymbolicTy τ₁]
  | .unsafeCell τ => hasBorrows_toSymbolicTy τ

theorem containsRegion_toSymbolicTy :
    ∀ (τ : LLBC.Ty) (r : LLBC.RegionVar),
      (LLBCSharp.toSymbolicTy τ).containsRegion r = τ.containsRegion r
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair τ₀ τ₁, r | .sum τ₀ τ₁, r => by
    simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.containsRegion, LLBC.Ty.containsRegion,
      containsRegion_toSymbolicTy τ₀ r, containsRegion_toSymbolicTy τ₁ r]
  | .ref ρ τ, r | .refMut ρ τ, r => by
    simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.containsRegion, LLBC.Ty.containsRegion,
      containsRegion_toSymbolicTy τ r]
  | .unsafeCell τ, r => containsRegion_toSymbolicTy τ r

mutual
theorem allRegionsLLBC_eq_nil_of_hasBorrows_false :
    ∀ (τ : LLBC.Ty), τ.hasBorrows = false → τ.allRegions = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .ref _ _, h | .refMut _ _, h => by simp [LLBC.Ty.hasBorrows] at h
  | .unsafeCell τ', h => by
    simp only [LLBC.Ty.hasBorrows] at h
    exact allRegionsLLBC_eq_nil_of_hasBorrows_false τ' h
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.Ty.allRegions, allRegionsLLBC_eq_nil_of_hasBorrows_false τ₀ h.1,
      allRegionsLLBC_eq_nil_of_hasBorrows_false τ₁ h.2]
  | .adt (.mk nm args szm m fl rs bms), h => by
    simp only [LLBC.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    have hrs : rs = [] := by
      cases rs with | nil => rfl | cons _ _ => exact Bool.noConfusion h.1
    simp [LLBC.Ty.allRegions, LLBC.AdtSpec.allRegions, hrs]
    exact allRegionsList_eq_nil_of_hasBorrows_false args h.2
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)

theorem allRegionsList_eq_nil_of_hasBorrows_false :
    ∀ (xs : LLBC.TyList), xs.hasBorrows = false → xs.allRegions = []
  | .nil, _ => rfl
  | .cons x xs', h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.TyList.allRegions, allRegionsLLBC_eq_nil_of_hasBorrows_false x h.1,
      allRegionsList_eq_nil_of_hasBorrows_false xs' h.2]
termination_by xs => sizeOf xs
decreasing_by all_goals (simp_wf; try omega)
end

theorem allRegions_eq_nil_of_hasBorrows_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.allRegions = [] := by
  intro τ h
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at h
  | unsafeCell τ' ih =>
    simp only [LLBCSharp.Ty.hasBorrows] at h
    exact ih h
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.allRegions, ih₀ h.1, ih₁ h.2]
  | adt s =>
    rcases s with ⟨nm, args, szm, m, fl, rs, bms⟩
    simp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    have hrs : rs = [] := by
      cases rs with | nil => rfl | cons _ _ => exact Bool.noConfusion h.1
    simp [LLBCSharp.Ty.allRegions, LLBC.AdtSpec.allRegions, hrs]
    exact allRegionsList_eq_nil_of_hasBorrows_false args h.2

mutual
theorem mem_allRegionsLLBC_iff_containsRegion :
    ∀ {τ : LLBC.Ty} {r : LLBC.RegionVar},
      r ∈ τ.allRegions ↔ τ.containsRegion r = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => by
    simp [LLBC.Ty.allRegions, LLBC.Ty.containsRegion]
  | .ref ρ τ', r | .refMut ρ τ', r => by
    simp only [LLBC.Ty.allRegions, List.mem_cons, LLBC.Ty.containsRegion,
      Bool.or_eq_true, beq_iff_eq]
    rw [mem_allRegionsLLBC_iff_containsRegion]
  | .unsafeCell τ', r => by
    simp only [LLBC.Ty.allRegions, LLBC.Ty.containsRegion]
    exact mem_allRegionsLLBC_iff_containsRegion
  | .pair τ₀ τ₁, r | .sum τ₀ τ₁, r => by
    simp only [LLBC.Ty.allRegions, List.mem_append, LLBC.Ty.containsRegion,
      Bool.or_eq_true]
    rw [mem_allRegionsLLBC_iff_containsRegion, mem_allRegionsLLBC_iff_containsRegion]
  | .adt (.mk nm args szm m fl rs bms), r => by
    simp only [LLBC.Ty.allRegions, LLBC.AdtSpec.allRegions, List.mem_append,
      LLBC.Ty.containsRegion, LLBC.AdtSpec.containsRegion, Bool.or_eq_true,
      List.contains_iff_mem]
    rw [mem_allRegionsList_iff_containsRegion]
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)

theorem mem_allRegionsList_iff_containsRegion :
    ∀ {xs : LLBC.TyList} {r : LLBC.RegionVar},
      r ∈ xs.allRegions ↔ xs.containsRegion r = true
  | .nil, _ => by simp [LLBC.TyList.allRegions, LLBC.TyList.containsRegion]
  | .cons x xs', r => by
    simp only [LLBC.TyList.allRegions, List.mem_append, LLBC.TyList.containsRegion, Bool.or_eq_true]
    rw [mem_allRegionsLLBC_iff_containsRegion, mem_allRegionsList_iff_containsRegion]
termination_by xs => sizeOf xs
decreasing_by all_goals (simp_wf; try omega)
end

theorem mem_allRegions_iff_containsRegion :
    ∀ {τ : LLBCSharp.Ty} {r : LLBC.RegionVar},
      r ∈ τ.allRegions ↔ τ.containsRegion r = true := by
  intro τ r
  induction τ with
  | bool | int | unit | rawPtr _ => simp [LLBCSharp.Ty.allRegions, LLBCSharp.Ty.containsRegion]
  | ref ρ τ' ih | refMut ρ τ' ih =>
    simp only [LLBCSharp.Ty.allRegions, List.mem_cons, LLBCSharp.Ty.containsRegion,
      Bool.or_eq_true, beq_iff_eq, ih]
  | unsafeCell τ' ih =>
    simp only [LLBCSharp.Ty.allRegions, LLBCSharp.Ty.containsRegion]
    exact ih
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.allRegions, List.mem_append, LLBCSharp.Ty.containsRegion,
      Bool.or_eq_true, ih₀, ih₁]
  | adt s =>
    rcases s with ⟨nm, args, szm, m, fl, rs, bms⟩
    simp only [LLBCSharp.Ty.allRegions, LLBC.AdtSpec.allRegions, List.mem_append,
      LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion, Bool.or_eq_true,
      List.contains_iff_mem, mem_allRegionsList_iff_containsRegion]

theorem containsRegion_eq_false_of_hasBorrows_false {τ : LLBCSharp.Ty}
    (h : τ.hasBorrows = false) (r : LLBC.RegionVar) : τ.containsRegion r = false := by
  rw [Bool.eq_false_iff]
  intro ht
  have hm := mem_allRegions_iff_containsRegion.mpr ht
  rw [allRegions_eq_nil_of_hasBorrows_false h] at hm
  exact List.not_mem_nil hm

private theorem dedupRegionsAux_congr :
    ∀ {xs s₁ s₂ : List LLBC.RegionVar},
      (∀ z ∈ xs, s₁.contains z = s₂.contains z) →
      dedupRegionsAux s₁ xs = dedupRegionsAux s₂ xs
  | [], _, _, _ => rfl
  | x :: xs, s₁, s₂, h => by
    dsimp only [dedupRegionsAux]
    rw [h x List.mem_cons_self]
    cases hs : s₂.contains x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      apply dedupRegionsAux_congr
      intro z hz
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, List.mem_cons]
      have hz' := Bool.eq_iff_iff.mp (h z (List.mem_cons_of_mem _ hz))
      simp only [List.contains_iff_mem] at hz'
      exact or_congr Iff.rfl hz'
    · simp only [↓reduceIte]
      exact dedupRegionsAux_congr (fun z hz => h z (List.mem_cons_of_mem _ hz))

private theorem dedupRegionsAux_cons_not_mem (a : LLBC.RegionVar) (seen ys : List LLBC.RegionVar)
    (ha : a ∉ ys) :
    dedupRegionsAux (a :: seen) ys = dedupRegionsAux seen ys :=
  dedupRegionsAux_congr (fun z hz => by
    have hne : z ≠ a := fun h => ha (h ▸ hz)
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem, List.mem_cons, hne, false_or])

private theorem dedupRegionsAux_append_disj (seen xs ys : List LLBC.RegionVar)
    (hdisj : ∀ x ∈ xs, x ∉ ys) :
    dedupRegionsAux seen (xs ++ ys) = dedupRegionsAux seen xs ++ dedupRegionsAux seen ys := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ∉ ys := hdisj x List.mem_cons_self
    have hdisj' : ∀ z ∈ xs, z ∉ ys := fun z hz => hdisj z (List.mem_cons_of_mem _ hz)
    simp only [List.cons_append, dedupRegionsAux]
    cases hcx : seen.contains x
    · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append]
      rw [ih (x :: seen) hdisj', dedupRegionsAux_cons_not_mem x seen ys hx]
    · simp only [↓reduceIte]
      exact ih seen hdisj'

private theorem dedupRegionsAux_disj_seen (seen xs : List LLBC.RegionVar)
    (hdisj : ∀ x ∈ xs, x ∉ seen) :
    dedupRegionsAux seen xs = dedupRegionsAux [] xs :=
  dedupRegionsAux_congr (fun z hz => by
    have hz' : z ∉ seen := hdisj z hz
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem, List.not_mem_nil, iff_false]
    exact hz')

private theorem any_beq_eq_contains (x : LLBC.RegionVar) :
    ∀ (acc : List LLBC.RegionVar), (acc.any fun y => x == y) = acc.contains x
  | [] => rfl
  | a :: as => by
    have hcomm : (x == a) = (a == x) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact @eq_comm _ x a
    have hcont : (a :: as).contains x = ((a == x) || as.contains x) := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_cons, Bool.or_eq_true, beq_iff_eq,
        List.contains_iff_mem]
      exact or_congr (@eq_comm _ x a) Iff.rfl
    dsimp only [List.any_cons]
    rw [hcomm, any_beq_eq_contains x as, hcont]

private theorem eraseDupsBy_loop_eq_dedupRegionsAux :
    ∀ (xs acc : List LLBC.RegionVar),
      List.eraseDupsBy.loop (· == ·) xs acc = acc.reverse ++ dedupRegionsAux acc xs
  | [], acc => by simp [List.eraseDupsBy.loop, dedupRegionsAux]
  | x :: xs, acc => by
    dsimp only [List.eraseDupsBy.loop, dedupRegionsAux]
    rw [any_beq_eq_contains x acc]
    cases hc : acc.contains x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eraseDupsBy_loop_eq_dedupRegionsAux xs (x :: acc), List.reverse_cons, List.append_assoc,
        List.singleton_append]
    · simp only [↓reduceIte]
      exact eraseDupsBy_loop_eq_dedupRegionsAux xs acc

private theorem dedupRegionsAux_nil_eq_eraseDups (xs : List LLBC.RegionVar) :
    dedupRegionsAux [] xs = xs.eraseDups := by
  have h := eraseDupsBy_loop_eq_dedupRegionsAux xs []
  simpa [List.eraseDups, List.eraseDupsBy] using h.symm

theorem instRegions_eq_append_flat_multi {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup) :
    instRegions gfd.tyParams gfd.regions θ =
      gfd.regions ++ gfd.implicitRegions.flatMap
        (fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups) := by
  dsimp only [instRegions]
  have hnd_base : gfd.regions.Nodup := (List.nodup_append.mp hnodupRegs).1
  have himp_part :
      (gfd.tyParams.flatMap fun tp => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) =
      gfd.implicitRegions.flatMap (fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) := by
    have hsub : ∀ xs : List TyParamDecl,
        (∀ tp ∈ xs, tp ∈ gfd.tyParams) →
        (xs.flatMap fun tp => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) =
        ((xs.filterMap fun tp => if tp.noBorrows then none else tp.implicitRegion.map (tp, ·)).flatMap
          fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons tp tps ih =>
        have htp := hxs tp List.mem_cons_self
        have htail := ih (fun tp' hm => hxs tp' (List.mem_cons_of_mem _ hm))
        dsimp only [List.flatMap_cons, List.filterMap_cons]
        cases hnb : tp.noBorrows
        · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (himp_complete tp htp hnb)
          simp only [hr, Option.map_some, List.flatMap_cons]
          exact congrArg (_ ++ ·) htail
        · have hnoBor : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false :=
            (hval tp htp).2.2.2.2.2.2.2.2.1 hnb
          have hnil : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [] :=
            allRegions_eq_nil_of_hasBorrows_false hnoBor
          simp [hnil]
          exact htail
    exact hsub gfd.tyParams (fun _ hm => hm)
  rw [himp_part]
  have hnd_imp : (gfd.implicitRegions.map (fun p => p.1.id)).Nodup := by
    have hsub : ∀ xs : List TyParamDecl, (xs.map TyParamDecl.id).Nodup →
        ((xs.filterMap fun tp => if tp.noBorrows then none else tp.implicitRegion.map (tp, ·)).map
          (fun p => p.1.id)).Nodup := by
      intro xs hxs
      induction xs with
      | nil => exact .nil
      | cons x xs ih =>
        simp only [List.map_cons, List.nodup_cons] at hxs
        dsimp only [List.filterMap_cons]
        cases hxb : x.noBorrows
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases x.implicitRegion with
          | none => exact ih hxs.2
          | some r =>
            simp only [Option.map_some, List.map_cons]
            rw [List.nodup_cons]
            refine ⟨fun hm => hxs.1 (by
              rw [List.mem_map] at hm
              rcases hm with ⟨⟨tp', r'⟩, hmem', heq⟩
              dsimp only at heq
              rw [List.mem_filterMap] at hmem'
              rcases hmem' with ⟨tp'', hmem'', hopt⟩
              cases hnb'' : tp''.noBorrows <;> simp [hnb''] at hopt
              cases hreg'' : tp''.implicitRegion <;> simp [hreg''] at hopt
              rcases hopt with ⟨rfl, rfl⟩
              exact heq ▸ List.mem_map_of_mem hmem''), ih hxs.2⟩
        · simp only [↓reduceIte]
          exact ih hxs.2
    exact hsub gfd.tyParams hnd_id
  have hdedup_imps : ∀ (seen : List LLBC.RegionVar) (ps : List (TyParamDecl × LLBC.RegionVar)),
      (∀ p ∈ ps, p.1 ∈ gfd.tyParams) → (ps.map (fun p => p.1.id)).Nodup →
      (∀ p ∈ ps, ∀ ρ ∈ (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions, ρ ∉ seen) →
      dedupRegionsAux seen (ps.flatMap (fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions)) =
        ps.flatMap (fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups) := by
    intro seen ps hsub hndp hdisj_s
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, List.nodup_cons] at hndp
      simp only [List.flatMap_cons]
      have hp_mem : p.1 ∈ gfd.tyParams := hsub p List.mem_cons_self
      have hdisj_tail : ∀ ρ₁ ∈ (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions,
          ρ₁ ∉ ps.flatMap (fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) := by
        intro ρ₁ hρ₁ hρ₂
        rw [List.mem_flatMap] at hρ₂
        rcases hρ₂ with ⟨q, hq, hρq⟩
        have hq_mem : q.1 ∈ gfd.tyParams := hsub q (List.mem_cons_of_mem _ hq)
        have hne_id : q.1.id ≠ p.1.id := fun heq => hndp.1 (heq ▸ List.mem_map_of_mem hq)
        exact (hval p.1 hp_mem).2.2.2.2.2.2.2.2.2.2 q.1 hq_mem hne_id ρ₁ hρ₁ hρq
      rw [dedupRegionsAux_append_disj seen _ _ hdisj_tail,
        dedupRegionsAux_disj_seen seen _ (hdisj_s p List.mem_cons_self),
        dedupRegionsAux_nil_eq_eraseDups,
        ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) hndp.2
          (fun q hq => hdisj_s q (List.mem_cons_of_mem _ hq))]
  rw [hdedup_imps gfd.regions gfd.implicitRegions (fun p hp => (mem_implicitRegions_iff.mp hp).1) hnd_imp
    (fun ⟨tp, r_tp⟩ hm ρ hρ_tp hρ_base =>
      (hval tp (mem_implicitRegions_iff.mp hm).1).2.2.2.2.2.2.2.2.2.1 ρ hρ_tp hρ_base)]

theorem hasBorrows_false_imp_flatMut :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.flatMut = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell τ, h => by simp [LLBCSharp.Ty.hasBorrows] at h; simp [LLBCSharp.Ty.flatMut, h]
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.flatMut, hasBorrows_false_imp_flatMut h.1, hasBorrows_false_imp_flatMut h.2]
  | .adt s, h => by
    simp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.flatMut, LLBC.AdtSpec.flatMut_eq, h.2]

theorem substGTySym_flatMut_of_hasBorrowsOf_false {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    {τ : GTy} (hnb : τ.hasBorrowsOf tps = false) :
    (substGTySym θ τ).flatMut = true :=
  hasBorrows_false_imp_flatMut (substGTySym_hasBorrows_false_multi hval hnb)

theorem adtTyArgsNoBorrowsList_hasBorrows {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ xs : GTyList, adtTyArgsNoBorrowsList tps xs = true → (substGTyList θ xs).hasBorrows = false
  | .nil, _ => rfl
  | .cons x xs', hxs => by
    simp only [adtTyArgsNoBorrowsList, Bool.and_eq_true, Bool.not_eq_true'] at hxs
    have hx : (substGTy θ x).hasBorrows = false := by
      have := substGTySym_hasBorrows_false_multi hval hxs.1.1
      simpa [substGTySym, hasBorrows_toSymbolicTy] using this
    simp [substGTyList, LLBC.TyList.hasBorrows, hx,
      adtTyArgsNoBorrowsList_hasBorrows hval xs' hxs.2]
termination_by xs => sizeOf xs
decreasing_by all_goals (simp_wf; try omega)

theorem substGTySym_nestedMutShapeOk_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {τ : GTy}, tvarIn tps τ = true → gtyDagShapeOk tps τ = true → adtTyArgsNoBorrows tps τ = true →
      (substGTySym θ τ).nestedMutShapeOk = true := by
  intro τ htvar hshape hadt
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | adt s =>
    rcases s with ⟨nm, args, szm1, m, fr, se, sy, cp, rs, bms⟩
    simp only [adtTyArgsNoBorrows] at hadt
    simp only [substGTySym, substGTy, substGAdtSpec, LLBCSharp.toSymbolicTy,
      LLBCSharp.Ty.nestedMutShapeOk, LLBC.AdtSpec.flatMut_eq, LLBC.AdtSpec.typeArgs]
    rw [adtTyArgsNoBorrowsList_hasBorrows hval args hadt]; rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [tvarIn, Bool.and_eq_true] at htvar
    simp only [gtyDagShapeOk, Bool.and_eq_true] at hshape
    simp only [adtTyArgsNoBorrows, Bool.and_eq_true] at hadt
    simp [substGTySym_pair, ih₀ htvar.1 hshape.1 hadt.1, ih₁ htvar.2 hshape.2 hadt.2]
  | sum τ₀ τ₁ =>
    simp only [gtyDagShapeOk, Bool.and_eq_true, Bool.not_eq_true'] at hshape
    simp [substGTySym_sum,
      LLBCSharp.Ty.hasBorrows_false_imp_nestedMutShapeOk (substGTySym_hasBorrows_false_multi hval hshape.1),
      LLBCSharp.Ty.hasBorrows_false_imp_nestedMutShapeOk (substGTySym_hasBorrows_false_multi hval hshape.2)]
  | ref ρ τ =>
    simp only [gtyDagShapeOk, Bool.not_eq_true'] at hshape
    simp [substGTySym_ref, LLBCSharp.Ty.nestedMutShapeOk,
      substGTySym_flatMut_of_hasBorrowsOf_false hval hshape]
  | unsafeCell τ =>
    simp only [gtyDagShapeOk, Bool.not_eq_true'] at hshape
    simp [substGTySym_unsafeCell, LLBCSharp.Ty.nestedMutShapeOk,
      substGTySym_hasBorrows_false_multi hval hshape]
  | refMut ρ τ ih =>
    simp only [tvarIn] at htvar
    simp only [gtyDagShapeOk] at hshape
    simp only [adtTyArgsNoBorrows] at hadt
    simp [substGTySym_refMut, ih htvar hshape hadt]
  | tvar α =>
    simp only [tvarIn, List.any_eq_true, beq_iff_eq] at htvar
    rcases htvar with ⟨tp, htp, rfl⟩
    dsimp only [substGTySym, substGTy]
    exact LLBCSharp.Ty.flatMut_imp_nestedMutShapeOk (hval tp htp).2.1

theorem find?_id_eq_some :
    ∀ {tps : List TyParamDecl}, (tps.map TyParamDecl.id).Nodup →
      ∀ {tp : TyParamDecl}, tp ∈ tps → tps.find? (fun t => t.id == tp.id) = some tp
  | [], _, _, htp => nomatch htp
  | z :: zs, hnd_id, tp, htp => by
    simp only [List.map_cons, List.nodup_cons] at hnd_id
    dsimp only [List.find?]
    rcases List.mem_cons.mp htp with rfl | htp'
    · simp
    · have hne : (z.id == tp.id) = false :=
        beq_false_of_ne (fun heq => hnd_id.1 (heq ▸ List.mem_map_of_mem htp'))
      rw [hne]
      exact find?_id_eq_some hnd_id.2 htp'

mutual
theorem gty_containsRegion_eq_false_of_hasBorrowsOf_false (tps : List TyParamDecl)
    (r : LLBC.RegionVar)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) :
    ∀ (τ : GTy), τ.hasBorrowsOf tps = false → τ.containsRegion tps r = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .ref _ _, h | .refMut _ _, h => by simp [GTy.hasBorrowsOf] at h
  | .unsafeCell τ, h => by
    simp only [GTy.hasBorrowsOf] at h
    exact gty_containsRegion_eq_false_of_hasBorrowsOf_false tps r hnone τ h
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [GTy.containsRegion, gty_containsRegion_eq_false_of_hasBorrowsOf_false tps r hnone τ₀ h.1,
      gty_containsRegion_eq_false_of_hasBorrowsOf_false tps r hnone τ₁ h.2]
  | .adt (.mk nm args szm m fr se sy cp rs bms), h => by
    simp only [GTy.hasBorrowsOf, GAdtSpec.hasBorrowsOf, Bool.or_eq_false_iff] at h
    have hrs : rs = [] := by
      cases rs with | nil => rfl | cons _ _ => exact Bool.noConfusion h.1
    simp [GTy.containsRegion, GAdtSpec.containsRegion, hrs,
      gtyList_containsRegion_eq_false_of_hasBorrowsOf_false tps r hnone args h.2]
  | .tvar α, h => by
    simp only [GTy.hasBorrowsOf] at h
    dsimp only [GTy.containsRegion]
    cases hfind : tps.find? (fun tp => tp.id == α) with
    | none => rfl
    | some tp =>
      rw [hfind] at h
      simp only [Bool.not_eq_false'] at h
      have hmem := List.mem_of_find?_eq_some hfind
      dsimp only
      rw [hnone tp hmem h]; rfl
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)

theorem gtyList_containsRegion_eq_false_of_hasBorrowsOf_false (tps : List TyParamDecl)
    (r : LLBC.RegionVar)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) :
    ∀ (xs : GTyList), xs.hasBorrowsOf tps = false → xs.containsRegion tps r = false
  | .nil, _ => rfl
  | .cons x xs', h => by
    simp only [GTyList.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [GTyList.containsRegion, gty_containsRegion_eq_false_of_hasBorrowsOf_false tps r hnone x h.1,
      gtyList_containsRegion_eq_false_of_hasBorrowsOf_false tps r hnone xs' h.2]
termination_by xs => sizeOf xs
decreasing_by all_goals (simp_wf; try omega)
end

theorem adtTyArgsNoBorrowsList_containsRegion {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (c r_tp : LLBC.RegionVar) :
    ∀ xs : GTyList, adtTyArgsNoBorrowsList gfd.tyParams xs = true →
      (substGTyList θ xs).containsRegion c = false ∧ xs.containsRegion gfd.tyParams r_tp = false
  | .nil, _ => ⟨rfl, rfl⟩
  | .cons x xs', hxs => by
    simp only [adtTyArgsNoBorrowsList, Bool.and_eq_true, Bool.not_eq_true'] at hxs
    have h1 := containsRegion_eq_false_of_hasBorrows_false
      (substGTySym_hasBorrows_false_multi hval hxs.1.1) c
    have h1' : (substGTy θ x).containsRegion c = false := by
      simpa [substGTySym, containsRegion_toSymbolicTy] using h1
    have h2 : x.containsRegion gfd.tyParams r_tp = false :=
      gty_containsRegion_eq_false_of_hasBorrowsOf_false gfd.tyParams r_tp hnone x hxs.1.1
    have hrest := adtTyArgsNoBorrowsList_containsRegion hval hnone c r_tp xs' hxs.2
    simp [substGTyList, LLBC.TyList.containsRegion, GTyList.containsRegion, h1', h2, hrest.1, hrest.2]
termination_by xs => sizeOf xs
decreasing_by all_goals (simp_wf; try omega)

theorem containsRegion_substGTySym_implicit_multi {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    {tp : TyParamDecl} {r_tp : LLBC.RegionVar}
    (htp : tp ∈ gfd.tyParams) (hnb : tp.noBorrows = false) (hreg : tp.implicitRegion = some r_tp)
    {c : LLBC.RegionVar} (hc : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) :
    ∀ {τ : GTy}, tvarIn gfd.tyParams τ = true →
      explicitRegsIn gfd.regions τ = true →
      adtTyArgsNoBorrows gfd.tyParams τ = true →
      (substGTySym θ τ).containsRegion c = τ.containsRegion gfd.tyParams r_tp := by
  intro τ htvar hexp hadt
  have hc_not_fn : c ∉ gfd.regions := (hval tp htp).2.2.2.2.2.2.2.2.2.1 c hc
  have hr_not_fn : r_tp ∉ gfd.regions := by
    have hdisj := (List.nodup_append.mp hnodupRegs).2.2
    have hmem : r_tp ∈ gfd.implicitRegions.map Prod.snd :=
      List.mem_map.mpr ⟨(tp, r_tp), mem_implicitRegions_iff.mpr ⟨htp, hnb, hreg⟩, rfl⟩
    exact fun hr => hdisj r_tp hr r_tp hmem rfl
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | unsafeCell τ ih =>
    simp only [tvarIn, explicitRegsIn, adtTyArgsNoBorrows] at htvar hexp hadt
    exact ih htvar hexp hadt
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [tvarIn, Bool.and_eq_true] at htvar
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    simp only [adtTyArgsNoBorrows, Bool.and_eq_true] at hadt
    simp only [substGTySym_pair, substGTySym_sum, LLBCSharp.Ty.containsRegion, GTy.containsRegion]
    rw [ih₀ htvar.1 hexp.1 hadt.1, ih₁ htvar.2 hexp.2 hadt.2]
  | ref ρ τ ih | refMut ρ τ ih =>
    simp only [tvarIn] at htvar
    simp only [explicitRegsIn, Bool.and_eq_true, List.contains_iff_mem] at hexp
    simp only [adtTyArgsNoBorrows] at hadt
    have hc_ne : (c == ρ) = false := beq_false_of_ne (fun h => hc_not_fn (h ▸ hexp.1))
    have hr_ne : (r_tp == ρ) = false := beq_false_of_ne (fun h => hr_not_fn (h ▸ hexp.1))
    simp only [substGTySym_ref, substGTySym_refMut, LLBCSharp.Ty.containsRegion, GTy.containsRegion,
      hc_ne, hr_ne, Bool.false_or]
    exact ih htvar hexp.2 hadt
  | adt s =>
    rcases s with ⟨nm, args, szm1, m, fr, se, sy, cp, rs, bms⟩
    simp only [explicitRegsIn, List.all_eq_true, List.contains_iff_mem, Bool.and_eq_true] at hexp
    simp only [adtTyArgsNoBorrows] at hadt
    have hc_not : c ∉ rs := fun hm => hc_not_fn (hexp.1 c hm)
    have hr_not : r_tp ∉ rs := fun hm => hr_not_fn (hexp.1 r_tp hm)
    have hargs := adtTyArgsNoBorrowsList_containsRegion hval hnone c r_tp args hadt
    simp [substGTySym, substGTy, substGAdtSpec, LLBCSharp.toSymbolicTy,
      LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion,
      GTy.containsRegion, GAdtSpec.containsRegion, hc_not, hr_not, hargs.1, hargs.2]
  | tvar α =>
    simp only [tvarIn, List.any_eq_true, beq_iff_eq] at htvar
    rcases htvar with ⟨tp', htp', rfl⟩
    dsimp only [substGTySym, substGTy, GTy.containsRegion]
    rw [find?_id_eq_some hnd_id htp']
    by_cases hid : tp'.id = tp.id
    · have heq : tp' = tp := by
        have h1 := find?_id_eq_some hnd_id htp'
        have h2 := find?_id_eq_some hnd_id htp
        rw [hid] at h1
        rw [h1] at h2
        exact Option.some.inj h2
      rw [heq]
      have hlhs : (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion c = true :=
        mem_allRegions_iff_containsRegion.mp hc
      simp [hlhs, hreg]
    · have hdisj := (hval tp htp).2.2.2.2.2.2.2.2.2.2 tp' htp' hid c hc
      have hlhs : (LLBCSharp.toSymbolicTy (θ tp'.id)).containsRegion c = false :=
        Bool.eq_false_iff.mpr (fun hm => hdisj (mem_allRegions_iff_containsRegion.mpr hm))
      have hrhs : (tp'.implicitRegion == some r_tp) = false :=
        beq_false_of_ne (fun hreq => hid (congrArg TyParamDecl.id
          (implicitRegion_unique hnodupRegs hnone htp' hreq htp hreg)))
      simp [hlhs, hrhs]

theorem collectNestedOuterRegionsDag_substGTySym_multi {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    {tp : TyParamDecl} {r_tp : LLBC.RegionVar}
    (htp : tp ∈ gfd.tyParams) (hnb : tp.noBorrows = false) (hreg : tp.implicitRegion = some r_tp)
    {c : LLBC.RegionVar} (hc : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) :
    ∀ {τ : GTy}, tvarIn gfd.tyParams τ = true →
      explicitRegsIn gfd.regions τ = true →
      adtTyArgsNoBorrows gfd.tyParams τ = true →
      gtyDagShapeOk gfd.tyParams τ = true →
      (substGTySym θ τ).collectNestedOuterRegionsDag c =
        τ.collectOuterOfImplicit r_tp gfd.tyParams := by
  intro τ htvar hexp hadt hshape
  have hc_not_fn : c ∉ gfd.regions := (hval tp htp).2.2.2.2.2.2.2.2.2.1 c hc
  have hr_not_fn : r_tp ∉ gfd.regions := by
    have hdisj := (List.nodup_append.mp hnodupRegs).2.2
    have hmem : r_tp ∈ gfd.implicitRegions.map Prod.snd :=
      List.mem_map.mpr ⟨(tp, r_tp), mem_implicitRegions_iff.mpr ⟨htp, hnb, hreg⟩, rfl⟩
    exact fun hr => hdisj r_tp hr r_tp hmem rfl
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | ref _ τ | unsafeCell τ =>
    simp only [gtyDagShapeOk, Bool.not_eq_true'] at hshape
    have hc_nil : (substGTySym θ τ).collectNestedOuterRegionsDag c = [] := by
      have hnb_s := substGTySym_hasBorrows_false_multi hval hshape
      clear hexp htvar hadt
      have hgen : ∀ {σ : LLBCSharp.Ty}, σ.hasBorrows = false →
          σ.collectNestedOuterRegionsDag c = [] := by
        intro σ hσ
        induction σ with
        | bool | int | unit | rawPtr _ | adt _ => rfl
        | pair a b iha ihb | sum a b iha ihb =>
          simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hσ
          simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, iha hσ.1, ihb hσ.2]
        | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hσ
        | unsafeCell a iha => exact iha hσ
      exact hgen hnb_s
    have hr_nil : τ.collectOuterOfImplicit r_tp gfd.tyParams = [] := by
      clear hc_nil hexp htvar hadt
      have hgen_r : ∀ {τ' : GTy}, τ'.hasBorrowsOf gfd.tyParams = false →
          τ'.collectOuterOfImplicit r_tp gfd.tyParams = [] := by
        intro τ' hτ'
        induction τ' with
        | bool | int | unit | rawPtr _ | adt _ | tvar _ => rfl
        | pair a b iha ihb | sum a b iha ihb =>
          simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at hτ'
          simp [GTy.collectOuterOfImplicit, iha hτ'.1, ihb hτ'.2]
        | ref _ _ | refMut _ _ => simp [GTy.hasBorrowsOf] at hτ'
        | unsafeCell a iha => exact iha hτ'
      exact hgen_r hshape
    try simp [substGTySym_ref, LLBCSharp.Ty.collectNestedOuterRegionsDag, GTy.collectOuterOfImplicit,
      hc_nil, hr_nil]
    try simp [substGTySym_unsafeCell, LLBCSharp.Ty.collectNestedOuterRegionsDag,
      GTy.collectOuterOfImplicit, hc_nil, hr_nil]
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [tvarIn, Bool.and_eq_true] at htvar
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    simp only [adtTyArgsNoBorrows, Bool.and_eq_true] at hadt
    simp only [gtyDagShapeOk, Bool.and_eq_true] at hshape
    have h0 := ih₀ htvar.1 hexp.1 hadt.1 hshape.1
    have h1 := ih₁ htvar.2 hexp.2 hadt.2 hshape.2
    simp [substGTySym_pair, LLBCSharp.Ty.collectNestedOuterRegionsDag, GTy.collectOuterOfImplicit,
      h0, h1]
  | sum τ₀ τ₁ =>
    simp only [gtyDagShapeOk, Bool.and_eq_true, Bool.not_eq_true'] at hshape
    have hc_nil : ∀ {σ : LLBCSharp.Ty}, σ.hasBorrows = false →
        σ.collectNestedOuterRegionsDag c = [] := by
      intro σ hσ
      induction σ with
      | bool | int | unit | rawPtr _ | adt _ => rfl
      | pair a b iha ihb | sum a b iha ihb =>
        simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hσ
        simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, iha hσ.1, ihb hσ.2]
      | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hσ
      | unsafeCell a iha => exact iha hσ
    have hr_nil : ∀ {τ' : GTy}, τ'.hasBorrowsOf gfd.tyParams = false →
        τ'.collectOuterOfImplicit r_tp gfd.tyParams = [] := by
      intro τ' hτ'
      induction τ' with
      | bool | int | unit | rawPtr _ | adt _ | tvar _ => rfl
      | pair a b iha ihb | sum a b iha ihb =>
        simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at hτ'
        simp [GTy.collectOuterOfImplicit, iha hτ'.1, ihb hτ'.2]
      | ref _ _ | refMut _ _ => simp [GTy.hasBorrowsOf] at hτ'
      | unsafeCell a iha => exact iha hτ'
    simp [substGTySym_sum, LLBCSharp.Ty.collectNestedOuterRegionsDag, GTy.collectOuterOfImplicit,
      hc_nil (substGTySym_hasBorrows_false_multi hval hshape.1),
      hc_nil (substGTySym_hasBorrows_false_multi hval hshape.2),
      hr_nil hshape.1, hr_nil hshape.2]
  | refMut ρ τ_in ih =>
    simp only [tvarIn] at htvar
    simp only [explicitRegsIn, Bool.and_eq_true, List.contains_iff_mem] at hexp
    simp only [adtTyArgsNoBorrows] at hadt
    simp only [gtyDagShapeOk] at hshape
    have hrest := ih htvar hexp.2 hadt hshape
    have hc_ne : (ρ != c) = true := bne_iff_ne.mpr (fun h => hc_not_fn (h ▸ hexp.1))
    have hr_ne : (ρ != r_tp) = true := bne_iff_ne.mpr (fun h => hr_not_fn (h ▸ hexp.1))
    have hcon := containsRegion_substGTySym_implicit_multi hval hnd_id hnodupRegs hnone htp hnb hreg hc
      htvar hexp.2 hadt
    have hnest := substGTySym_nestedMutShapeOk_multi hval htvar hshape hadt
    simp only [substGTySym_refMut, LLBCSharp.Ty.collectNestedOuterRegionsDag,
      GTy.collectOuterOfImplicit, hrest, hc_ne, hr_ne, hnest, hcon, Bool.true_and]
    cases hc_in : τ_in.containsRegion gfd.tyParams r_tp
    · simp
    · have hbor : (substGTySym θ τ_in).hasBorrows = true := by
        cases hhb : (substGTySym θ τ_in).hasBorrows
        · rw [containsRegion_eq_false_of_hasBorrows_false hhb c] at hcon
          rw [← hcon] at hc_in
          cases hc_in
        · rfl
      simp [hbor]
  | tvar α =>
    simp only [tvarIn, List.any_eq_true, beq_iff_eq] at htvar
    rcases htvar with ⟨tp', htp', rfl⟩
    dsimp only [substGTySym, substGTy, GTy.collectOuterOfImplicit]
    have hfm : (LLBCSharp.toSymbolicTy (θ tp'.id)).flatMut = true := (hval tp' htp').2.1
    clear hexp hadt hshape
    have hgen : ∀ {σ : LLBCSharp.Ty}, σ.flatMut = true → σ.collectNestedOuterRegionsDag c = [] := by
      intro σ hσ
      induction σ with
      | bool | int | unit | rawPtr _ | adt _ => rfl
      | pair a b iha ihb | sum a b iha ihb =>
        simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hσ
        simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, iha hσ.1, ihb hσ.2]
      | ref _ a iha =>
        simp only [LLBCSharp.Ty.flatMut] at hσ
        exact iha hσ
      | unsafeCell a =>
        simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hσ
        have hgen_nb : ∀ {υ : LLBCSharp.Ty}, υ.hasBorrows = false →
            υ.collectNestedOuterRegionsDag c = [] := by
          intro υ hυ
          induction υ with
          | bool | int | unit | rawPtr _ | adt _ => rfl
          | pair u v ihu ihv | sum u v ihu ihv =>
            simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hυ
            simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, ihu hυ.1, ihv hυ.2]
          | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hυ
          | unsafeCell u ihu => exact ihu hυ
        exact hgen_nb hσ
      | refMut ρ' a _ =>
        simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hσ
        have hgen_nb : ∀ {υ : LLBCSharp.Ty}, υ.hasBorrows = false →
            υ.collectNestedOuterRegionsDag c = [] := by
          intro υ hυ
          induction υ with
          | bool | int | unit | rawPtr _ | adt _ => rfl
          | pair u v ihu ihv | sum u v ihu ihv =>
            simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hυ
            simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, ihu hυ.1, ihv hυ.2]
          | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hυ
          | unsafeCell u ihu => exact ihu hυ
        simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, hgen_nb hσ, hσ]
    exact hgen hfm

theorem eraseDupsBy_loop_ne_nil {α : Type} (r : α → α → Bool) :
    ∀ (xs acc : List α), acc ≠ [] → List.eraseDupsBy.loop r xs acc ≠ []
  | [], acc, hne => by simp [List.eraseDupsBy.loop]; exact hne
  | a :: as, acc, hne => by
    dsimp only [List.eraseDupsBy.loop]
    split
    · exact eraseDupsBy_loop_ne_nil r as acc hne
    · exact eraseDupsBy_loop_ne_nil r as (a :: acc) (List.cons_ne_nil a acc)

theorem eraseDups_eq_nil_iff {α : Type} [BEq α] :
    ∀ {xs : List α}, xs.eraseDups.isEmpty = true ↔ xs = []
  | [] => by simp [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
  | a :: as => by
    constructor
    · intro h
      exfalso
      have hne : (a :: as).eraseDups ≠ [] := by
        dsimp only [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
        exact eraseDupsBy_loop_ne_nil (· == ·) as [a] (List.cons_ne_nil a [])
      rw [List.isEmpty_iff] at h
      exact hne h
    · intro h; cases h

theorem containsRegion_substGTySym_explicit_multi {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    {ρ : LLBC.RegionVar} (hρ : ρ ∈ gfd.regions) :
    ∀ {τ : GTy}, tvarIn gfd.tyParams τ = true →
      adtTyArgsNoBorrows gfd.tyParams τ = true →
      (substGTySym θ τ).containsRegion ρ = τ.containsRegion gfd.tyParams ρ := by
  intro τ htvar hadt
  have hρ_not_imp : ∀ tp ∈ gfd.tyParams, tp.implicitRegion ≠ some ρ := by
    intro tp htp hreg
    have hnb : tp.noBorrows = false := by
      cases hb : tp.noBorrows
      · rfl
      · have := hnone tp htp hb; rw [hreg] at this; cases this
    have hdisj := (List.nodup_append.mp hnodupRegs).2.2
    exact hdisj ρ hρ ρ (List.mem_map.mpr ⟨(tp, ρ), mem_implicitRegions_iff.mpr ⟨htp, hnb, hreg⟩, rfl⟩) rfl
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | unsafeCell τ ih =>
    simp only [tvarIn, adtTyArgsNoBorrows] at htvar hadt
    exact ih htvar hadt
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [tvarIn, Bool.and_eq_true] at htvar
    simp only [adtTyArgsNoBorrows, Bool.and_eq_true] at hadt
    simp only [substGTySym_pair, substGTySym_sum, LLBCSharp.Ty.containsRegion, GTy.containsRegion]
    rw [ih₀ htvar.1 hadt.1, ih₁ htvar.2 hadt.2]
  | ref ρ' τ ih | refMut ρ' τ ih =>
    simp only [tvarIn] at htvar
    simp only [adtTyArgsNoBorrows] at hadt
    simp only [substGTySym_ref, substGTySym_refMut, LLBCSharp.Ty.containsRegion, GTy.containsRegion]
    rw [ih htvar hadt]
  | adt s =>
    rcases s with ⟨nm, args, szm1, m, fr, se, sy, cp, rs, bms⟩
    simp only [adtTyArgsNoBorrows] at hadt
    have hargs := adtTyArgsNoBorrowsList_containsRegion hval hnone ρ ρ args hadt
    simp [substGTySym, substGTy, substGAdtSpec, LLBCSharp.toSymbolicTy,
      LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion,
      GTy.containsRegion, GAdtSpec.containsRegion, hargs.1, hargs.2]
  | tvar α =>
    simp only [tvarIn, List.any_eq_true, beq_iff_eq] at htvar
    rcases htvar with ⟨tp', htp', rfl⟩
    dsimp only [substGTySym, substGTy, GTy.containsRegion]
    rw [find?_id_eq_some hnd_id htp']
    have hnot : ρ ∉ (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions :=
      fun hm => (hval tp' htp').2.2.2.2.2.2.2.2.2.1 ρ hm hρ
    have hlhs : (LLBCSharp.toSymbolicTy (θ tp'.id)).containsRegion ρ = false :=
      Bool.eq_false_iff.mpr (fun hm => hnot (mem_allRegions_iff_containsRegion.mpr hm))
    have hrhs : (tp'.implicitRegion == some ρ) = false :=
      beq_false_of_ne (hρ_not_imp tp' htp')
    simp [hlhs, hrhs]

theorem collectNestedOuterRegionsDag_substGTySym_explicit_empty_multi
    {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    {ρ : LLBC.RegionVar} (hρ : ρ ∈ gfd.regions) :
    ∀ {τ : GTy}, tvarIn gfd.tyParams τ = true →
      gtyDagShapeOk gfd.tyParams τ = true →
      adtTyArgsNoBorrows gfd.tyParams τ = true →
      (τ.collectOuterOf ρ gfd.tyParams).isEmpty = true →
      (substGTySym θ τ).collectNestedOuterRegionsDag ρ = [] := by
  intro τ htvar hshape hadt hnil
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | ref _ τ | unsafeCell τ =>
    simp only [gtyDagShapeOk, Bool.not_eq_true'] at hshape
    have hnb := substGTySym_hasBorrows_false_multi hval hshape
    clear htvar hadt hnil
    have hgen : ∀ {σ : LLBCSharp.Ty}, σ.hasBorrows = false →
        σ.collectNestedOuterRegionsDag ρ = [] := by
      intro σ hσ
      induction σ with
      | bool | int | unit | rawPtr _ | adt _ => rfl
      | pair a b iha ihb | sum a b iha ihb =>
        simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hσ
        simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, iha hσ.1, ihb hσ.2]
      | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hσ
      | unsafeCell a iha => exact iha hσ
    try simp [substGTySym_ref, LLBCSharp.Ty.collectNestedOuterRegionsDag, hgen hnb]
    try simp [substGTySym_unsafeCell, LLBCSharp.Ty.collectNestedOuterRegionsDag, hgen hnb]
  | sum τ₀ τ₁ =>
    simp only [gtyDagShapeOk, Bool.and_eq_true, Bool.not_eq_true'] at hshape
    have hgen : ∀ {σ : LLBCSharp.Ty}, σ.hasBorrows = false →
        σ.collectNestedOuterRegionsDag ρ = [] := by
      intro σ hσ
      induction σ with
      | bool | int | unit | rawPtr _ | adt _ => rfl
      | pair a b iha ihb | sum a b iha ihb =>
        simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hσ
        simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, iha hσ.1, ihb hσ.2]
      | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hσ
      | unsafeCell a iha => exact iha hσ
    simp [substGTySym_sum, LLBCSharp.Ty.collectNestedOuterRegionsDag,
      hgen (substGTySym_hasBorrows_false_multi hval hshape.1),
      hgen (substGTySym_hasBorrows_false_multi hval hshape.2)]
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [tvarIn, Bool.and_eq_true] at htvar
    simp only [gtyDagShapeOk, Bool.and_eq_true] at hshape
    simp only [adtTyArgsNoBorrows, Bool.and_eq_true] at hadt
    dsimp only [GTy.collectOuterOf] at hnil
    rw [eraseDups_eq_nil_iff, List.append_eq_nil_iff] at hnil
    have h0 := ih₀ htvar.1 hshape.1 hadt.1 (by simp [hnil.1])
    have h1 := ih₁ htvar.2 hshape.2 hadt.2 (by simp [hnil.2])
    simp [substGTySym_pair, LLBCSharp.Ty.collectNestedOuterRegionsDag, h0, h1]
  | refMut ρ' τ_in ih =>
    simp only [tvarIn, gtyDagShapeOk, adtTyArgsNoBorrows] at htvar hshape hadt
    dsimp only [GTy.collectOuterOf] at hnil
    have hcon := containsRegion_substGTySym_explicit_multi hval hnd_id hnodupRegs hnone hρ
      htvar hadt
    have hrest : (substGTySym θ τ_in).collectNestedOuterRegionsDag ρ = [] := by
      apply ih htvar hshape hadt
      by_cases hc : (ρ' != ρ && τ_in.containsRegion gfd.tyParams ρ) = true
      · rw [hc] at hnil; simp only [↓reduceIte] at hnil
        rw [eraseDups_eq_nil_iff] at hnil; cases hnil
      · have hcf := Bool.eq_false_iff.mpr hc
        rw [hcf] at hnil; exact hnil
    have hnot_hit : (ρ' != ρ && (substGTySym θ τ_in).hasBorrows &&
        (substGTySym θ τ_in).nestedMutShapeOk && (substGTySym θ τ_in).containsRegion ρ) = false := by
      by_cases h1 : (ρ' != ρ) = true
      · by_cases h2 : τ_in.containsRegion gfd.tyParams ρ = true
        · exfalso
          have hcond : (ρ' != ρ && τ_in.containsRegion gfd.tyParams ρ) = true := by simp [h1, h2]
          rw [hcond] at hnil; simp only [↓reduceIte] at hnil
          rw [eraseDups_eq_nil_iff] at hnil; cases hnil
        · have h2f := Bool.eq_false_iff.mpr h2
          rw [hcon, h2f]; simp
      · have h1f := Bool.eq_false_iff.mpr h1
        rw [h1f]; simp
    simp [substGTySym_refMut, LLBCSharp.Ty.collectNestedOuterRegionsDag, hnot_hit, hrest]
  | tvar α =>
    simp only [tvarIn, List.any_eq_true, beq_iff_eq] at htvar
    rcases htvar with ⟨tp', htp', rfl⟩
    have hfm : (LLBCSharp.toSymbolicTy (θ tp'.id)).flatMut = true := (hval tp' htp').2.1
    clear hshape hadt hnil
    dsimp only [substGTySym, substGTy]
    have hgen : ∀ {σ : LLBCSharp.Ty}, σ.flatMut = true → σ.collectNestedOuterRegionsDag ρ = [] := by
      intro σ hσ
      induction σ with
      | bool | int | unit | rawPtr _ | adt _ => rfl
      | pair a b iha ihb | sum a b iha ihb =>
        simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hσ
        simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, iha hσ.1, ihb hσ.2]
      | ref _ a iha => simp only [LLBCSharp.Ty.flatMut] at hσ; exact iha hσ
      | unsafeCell a =>
        simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hσ
        have hgen_nb : ∀ {υ : LLBCSharp.Ty}, υ.hasBorrows = false →
            υ.collectNestedOuterRegionsDag ρ = [] := by
          intro υ hυ
          induction υ with
          | bool | int | unit | rawPtr _ | adt _ => rfl
          | pair u v ihu ihv | sum u v ihu ihv =>
            simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hυ
            simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, ihu hυ.1, ihv hυ.2]
          | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hυ
          | unsafeCell u ihu => exact ihu hυ
        exact hgen_nb hσ
      | refMut ρ' a _ =>
        simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hσ
        have hgen_nb : ∀ {υ : LLBCSharp.Ty}, υ.hasBorrows = false →
            υ.collectNestedOuterRegionsDag ρ = [] := by
          intro υ hυ
          induction υ with
          | bool | int | unit | rawPtr _ | adt _ => rfl
          | pair u v ihu ihv | sum u v ihu ihv =>
            simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hυ
            simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, ihu hυ.1, ihv hυ.2]
          | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hυ
          | unsafeCell u ihu => exact ihu hυ
        simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, hgen_nb hσ, hσ]
    exact hgen hfm

theorem outerRegionsOfInnerDag_substGFunDecl_eq_implicit_multi
    {gfd : GFunDecl} {θ : TySubst}
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    {tp : TyParamDecl} {r_tp : LLBC.RegionVar}
    (htp : tp ∈ gfd.tyParams) (hnb : tp.noBorrows = false) (hreg : tp.implicitRegion = some r_tp)
    {c : LLBC.RegionVar} (hc : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) :
    (substGFunDecl θ gfd rem remE).toSymbolicFunDecl.outerRegionsOfInnerDag c =
      gfd.outerRegionsOfImplicit r_tp := by
  dsimp only [LLBCSharp.FunDecl.outerRegionsOfInnerDag, LLBCSharp.outerRegionsOfInnerDag,
    GFunDecl.outerRegionsOfImplicit, substGFunDecl, LLBCSharp.SafeFunDecl.toSymbolicFunDecl,
    LLBCSharp.toSymbolicFunDecl]
  rw [List.map_map, List.flatMap_map]
  dsimp only [Function.comp_def]
  congr 1
  congr 1
  · have hgo : ∀ ps : List (LLBC.Var × GTy),
        (∀ p ∈ ps, tvarIn gfd.tyParams p.2 = true) →
        (∀ p ∈ ps, explicitRegsIn gfd.regions p.2 = true) →
        (∀ p ∈ ps, adtTyArgsNoBorrows gfd.tyParams p.2 = true) →
        (∀ p ∈ ps, gtyDagShapeOk gfd.tyParams p.2 = true) →
        ps.flatMap (fun p => (LLBCSharp.toSymbolicTy (substGTy θ p.2)).collectNestedOuterRegionsDag c) =
          ps.flatMap (fun p => p.2.collectOuterOfImplicit r_tp gfd.tyParams) := by
      intro ps ht he ha hd
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        have htail := ih
          (fun q hq => ht q (List.mem_cons_of_mem _ hq))
          (fun q hq => he q (List.mem_cons_of_mem _ hq))
          (fun q hq => ha q (List.mem_cons_of_mem _ hq))
          (fun q hq => hd q (List.mem_cons_of_mem _ hq))
        rw [List.flatMap_cons, List.flatMap_cons]
        rw [show LLBCSharp.toSymbolicTy (substGTy θ p.2) = substGTySym θ p.2 from rfl]
        rw [collectNestedOuterRegionsDag_substGTySym_multi hval hnd_id hnodupRegs hnone
          htp hnb hreg hc (ht p List.mem_cons_self) (he p List.mem_cons_self)
          (ha p List.mem_cons_self) (hd p List.mem_cons_self), htail]
    exact hgo gfd.params hparamTvars hparamExp hparamAdt hparamDag
  · exact collectNestedOuterRegionsDag_substGTySym_multi hval hnd_id hnodupRegs hnone
      htp hnb hreg hc hretTvars hretExp hretAdt hretDag

theorem outerRegionsOfInnerDag_substGFunDecl_eq_nil_of_explicit_multi
    {gfd : GFunDecl} {θ : TySubst}
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hexpNoNest : explicitNotNestedInMut gfd = true)
    {ρ : LLBC.RegionVar} (hρ : ρ ∈ gfd.regions) :
    (substGFunDecl θ gfd rem remE).toSymbolicFunDecl.outerRegionsOfInnerDag ρ = [] := by
  simp only [explicitNotNestedInMut, List.all_eq_true, Bool.and_eq_true] at hexpNoNest
  have hnest := hexpNoNest ρ hρ
  simp only [LLBCSharp.FunDecl.outerRegionsOfInnerDag, LLBCSharp.outerRegionsOfInnerDag,
    substGFunDecl, LLBCSharp.SafeFunDecl.toSymbolicFunDecl, toSymbolicFunDecl,
    List.map_map, List.flatMap_map]
  have hparams_nil :
      (gfd.params.flatMap (fun p =>
        (LLBCSharp.toSymbolicTy (substGTy θ p.2)).collectNestedOuterRegionsDag ρ)) = [] := by
    have hgo : ∀ ps : List (LLBC.Var × GTy),
        (∀ p ∈ ps, tvarIn gfd.tyParams p.2 = true) →
        (∀ p ∈ ps, adtTyArgsNoBorrows gfd.tyParams p.2 = true) →
        (∀ p ∈ ps, gtyDagShapeOk gfd.tyParams p.2 = true) →
        (∀ p ∈ ps, (p.2.collectOuterOf ρ gfd.tyParams).isEmpty = true) →
        (ps.flatMap (fun p =>
          (LLBCSharp.toSymbolicTy (substGTy θ p.2)).collectNestedOuterRegionsDag ρ)) = [] := by
      intro ps ht ha hd ho
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        rw [List.flatMap_cons]
        have h1 := collectNestedOuterRegionsDag_substGTySym_explicit_empty_multi hval hnd_id hnodupRegs
          hnone hρ (ht p List.mem_cons_self) (hd p List.mem_cons_self)
          (ha p List.mem_cons_self) (ho p List.mem_cons_self)
        have h2 := ih
          (fun q hq => ht q (List.mem_cons_of_mem _ hq))
          (fun q hq => ha q (List.mem_cons_of_mem _ hq))
          (fun q hq => hd q (List.mem_cons_of_mem _ hq))
          (fun q hq => ho q (List.mem_cons_of_mem _ hq))
        rw [show LLBCSharp.toSymbolicTy (substGTy θ p.2) = substGTySym θ p.2 from rfl, h1, h2]
        rfl
    exact hgo gfd.params hparamTvars hparamAdt hparamDag (by simpa using hnest.1)
  have hret_nil := collectNestedOuterRegionsDag_substGTySym_explicit_empty_multi hval hnd_id hnodupRegs
    hnone hρ hretTvars hretDag hretAdt hnest.2
  have hflat : gfd.params.flatMap (fun a =>
      (LLBCSharp.toSymbolicTy (substGTy θ a.2)).collectNestedOuterRegionsDag ρ) = [] := hparams_nil
  dsimp only [Function.comp_def]
  rw [show (List.flatMap (fun a => ((LLBCSharp.toSymbolicVarTy (a.fst, substGTy θ a.snd)).snd.collectNestedOuterRegionsDag ρ)) gfd.params) =
      gfd.params.flatMap (fun a => (LLBCSharp.toSymbolicTy (substGTy θ a.2)).collectNestedOuterRegionsDag ρ) from rfl]
  rw [hflat, show LLBCSharp.toSymbolicTy (substGTy θ gfd.retTy) = substGTySym θ gfd.retTy from rfl,
    hret_nil]
  rfl

theorem outerRegionsOfInnerDag_map_snd (ps : List (LLBC.Var × LLBCSharp.Ty))
    (retTy : LLBCSharp.Ty) (ρ : LLBC.RegionVar) :
    LLBCSharp.outerRegionsOfInnerDag (List.map ((fun τ => ("", τ)) ∘ Prod.snd) ps) retTy ρ =
      LLBCSharp.outerRegionsOfInnerDag ps retTy ρ := by
  dsimp only [LLBCSharp.outerRegionsOfInnerDag]
  congr 1; congr 1
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [List.flatMap_cons, ih]

theorem dagNestedInner_substGFunDecl_eq_multi
    {gfd : GFunDecl} {θ : TySubst}
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hexpNoNest : explicitNotNestedInMut gfd = true) :
    (substGFunDecl θ gfd rem remE).toSymbolicFunDecl.nestedInnerRegionsDag =
      gfd.implicitRegions.flatMap (fun (tp, r_tp) =>
        if (gfd.outerRegionsOfImplicit r_tp).isEmpty then []
        else (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups) := by
  let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
  change fd.nestedInnerRegionsDag = _
  dsimp only [LLBCSharp.FunDecl.nestedInnerRegionsDag, LLBCSharp.nestedInnerRegionsDagOf]
  have hregs : fd.regions = gfd.regions ++ gfd.implicitRegions.flatMap
      (fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups) :=
    instRegions_eq_append_flat_multi hval hnd_id himp_complete hnodupRegs
  rw [hregs, List.filter_append]
  have h1' : gfd.regions.filter (fun ρ =>
      LLBCSharp.isNestedInnerRegionDag (fd.params.map Prod.snd |>.map (fun τ => ("", τ))) fd.retTy ρ) = [] := by
    rw [List.filter_eq_nil_iff]
    intro ρ hρ
    dsimp only [LLBCSharp.isNestedInnerRegionDag]
    rw [List.map_map]
    have hnil := outerRegionsOfInnerDag_substGFunDecl_eq_nil_of_explicit_multi rem remE hval hnd_id
      hnodupRegs hnone hparamTvars hretTvars hparamAdt hretAdt hparamDag hretDag hexpNoNest hρ
    rw [outerRegionsOfInnerDag_map_snd]
    have hnil' : LLBCSharp.outerRegionsOfInnerDag fd.params fd.retTy ρ = [] := hnil
    simp [hnil']
  rw [h1', List.nil_append]
  have hsub : ∀ ps : List (TyParamDecl × LLBC.RegionVar),
      (∀ p ∈ ps, p ∈ gfd.implicitRegions) →
      (ps.flatMap (fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups)).filter
        (fun ρ => LLBCSharp.isNestedInnerRegionDag (fd.params.map Prod.snd |>.map (fun τ => ("", τ))) fd.retTy ρ) =
      ps.flatMap (fun (tp, r_tp) =>
        if (gfd.outerRegionsOfImplicit r_tp).isEmpty then []
        else (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups) := by
    intro ps hps
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rcases p with ⟨tp, r_tp⟩
      have hp_mem := mem_implicitRegions_iff.mp (hps (tp, r_tp) List.mem_cons_self)
      simp only [List.flatMap_cons, List.filter_append]
      have hhead : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.filter
          (fun ρ => LLBCSharp.isNestedInnerRegionDag (fd.params.map Prod.snd |>.map (fun τ => ("", τ))) fd.retTy ρ) =
          if (gfd.outerRegionsOfImplicit r_tp).isEmpty then []
          else (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups := by
        cases hemp : (gfd.outerRegionsOfImplicit r_tp).isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_eq_self]
          intro c hc
          have hout := outerRegionsOfInnerDag_substGFunDecl_eq_implicit_multi rem remE hval hnd_id
            hnodupRegs hnone hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt
            hparamDag hretDag hp_mem.1 hp_mem.2.1 hp_mem.2.2 (List.mem_eraseDups.mp hc)
          dsimp only [LLBCSharp.isNestedInnerRegionDag]
          rw [List.map_map]
          rw [outerRegionsOfInnerDag_map_snd]
          have hout' : LLBCSharp.outerRegionsOfInnerDag fd.params fd.retTy c =
              gfd.outerRegionsOfImplicit r_tp := hout
          simp [hout', hemp]
        · simp only [↓reduceIte, List.filter_eq_nil_iff]
          intro c hc
          have hout := outerRegionsOfInnerDag_substGFunDecl_eq_implicit_multi rem remE hval hnd_id
            hnodupRegs hnone hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt
            hparamDag hretDag hp_mem.1 hp_mem.2.1 hp_mem.2.2 (List.mem_eraseDups.mp hc)
          dsimp only [LLBCSharp.isNestedInnerRegionDag]
          rw [List.map_map]
          rw [outerRegionsOfInnerDag_map_snd]
          have hout' : LLBCSharp.outerRegionsOfInnerDag fd.params fd.retTy c =
              gfd.outerRegionsOfImplicit r_tp := hout
          simp [hout', hemp]
      rw [hhead, ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
  exact hsub gfd.implicitRegions (fun _ hm => hm)

theorem outlivesChildrenFor_substGFunDecl_eq_nil_multi
    {gfd : GFunDecl} {θ : TySubst}
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hexpNoNest : explicitNotNestedInMut gfd = true)
    (hout : gfd.outlives = [])
    (htpOut : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → ∀ r_tp, tp.implicitRegion = some r_tp →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true →
      ∀ rs ∈ tp.outlivesRegions, rs ∈ gfd.outerRegionsOfImplicit r_tp)
    (r_long : LLBC.RegionVar) :
    let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
    LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag
      fd.outlives r_long = [] := by
  intro fd
  have hfm : fd.outlives.filterMap (fun p =>
      if p.1 == r_long && fd.regions.contains p.2 && p.2 != r_long &&
          !(fd.nestedInnerRegionsDag.contains r_long && (fd.outerRegionsOfInnerDag r_long).contains p.2)
      then some p.2 else none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro p hp
    have hp' : p ∈ instOutlives gfd.tyParams gfd.outlives θ := hp
    dsimp only [instOutlives] at hp'
    rw [hout, List.nil_append, List.mem_flatMap] at hp'
    rcases hp' with ⟨tp, htp, hpair⟩
    cases hnb : tp.noBorrows
    · obtain ⟨r_tp, hreg⟩ := Option.isSome_iff_exists.mp (himp_complete tp htp hnb)
      have hnb_sym : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true := by
        cases hhb : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows
        · have hnil := allRegions_eq_nil_of_hasBorrows_false hhb
          simp [hnil] at hpair
        · rfl
      rw [List.mem_flatMap] at hpair
      rcases hpair with ⟨c, hc_er, hrs⟩
      have hc := List.mem_eraseDups.mp hc_er
      rw [List.mem_map] at hrs
      rcases hrs with ⟨rs, hrs_mem, rfl⟩
      have hrs_outer : rs ∈ gfd.outerRegionsOfImplicit r_tp :=
        htpOut tp htp hnb r_tp hreg hnb_sym rs hrs_mem
      have hnest_dag := dagNestedInner_substGFunDecl_eq_multi rem remE hval hnd_id hnone
        himp_complete hnodupRegs hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt
        hparamDag hretDag hexpNoNest
      have houter_dag := outerRegionsOfInnerDag_substGFunDecl_eq_implicit_multi rem remE hval hnd_id
        hnodupRegs hnone hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt
        hparamDag hretDag htp hnb hreg hc
      by_cases hrl : c == r_long
      · have hc_eq : c = r_long := beq_iff_eq.mp hrl
        subst hc_eq
        have hne_outer : (gfd.outerRegionsOfImplicit r_tp).isEmpty = false := by
          cases he : (gfd.outerRegionsOfImplicit r_tp).isEmpty
          · rfl
          · rw [List.isEmpty_iff] at he; rw [he] at hrs_outer; cases hrs_outer
        have hc_in_nest : c ∈ fd.nestedInnerRegionsDag := by
          rw [hnest_dag, List.mem_flatMap]
          exact ⟨(tp, r_tp), mem_implicitRegions_iff.mpr ⟨htp, hnb, hreg⟩,
            by simp [hne_outer, hc_er]⟩
        have hrs_in_outer : rs ∈ fd.outerRegionsOfInnerDag c := by
          rw [houter_dag]; exact hrs_outer
        simp [hc_in_nest, hrs_in_outer]
      · simp [hrl]
    · have hnil := allRegions_eq_nil_of_hasBorrows_false ((hval tp htp).2.2.2.2.2.2.2.2.1 hnb)
      simp [hnil] at hpair
  dsimp only [LLBCSharp.outlivesChildrenFor]
  rw [hfm]; rfl

mutual
theorem giveBackDataTyLLBC?_eq_none_of_noRegions (R : List LLBC.RegionVar) :
    ∀ {τ : LLBC.Ty}, R.all (fun r => !τ.containsRegion r) = true →
      LLBCSharp.giveBackDataTyLLBC? R τ = none
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .ref _ _, _ => rfl
  | .refMut ρ τ_in, h => by
    simp only [LLBC.Ty.containsRegion, Bool.not_or, Bool.and_eq_true, List.all_eq_true] at h
    have hR : R.contains ρ = false := Bool.eq_false_iff.mpr (fun hm => by
      have := (h ρ (List.contains_iff_mem.mp hm)).1
      simp at this)
    dsimp only [LLBCSharp.giveBackDataTyLLBC?]
    rw [hR]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact giveBackDataTyLLBC?_eq_none_of_noRegions R (List.all_eq_true.mpr (fun r hr => (h r hr).2))
  | .pair τ₀ τ₁, h => by
    simp only [LLBC.Ty.containsRegion, Bool.not_or, Bool.and_eq_true, List.all_eq_true] at h
    dsimp only [LLBCSharp.giveBackDataTyLLBC?]
    rw [giveBackDataTyLLBC?_eq_none_of_noRegions R (List.all_eq_true.mpr (fun r hr => (h r hr).1)),
        giveBackDataTyLLBC?_eq_none_of_noRegions R (List.all_eq_true.mpr (fun r hr => (h r hr).2))]
    rfl
  | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.containsRegion, Bool.not_or, Bool.and_eq_true, List.all_eq_true] at h
    dsimp only [LLBCSharp.giveBackDataTyLLBC?]
    rw [giveBackDataTyLLBC?_eq_none_of_noRegions R (List.all_eq_true.mpr (fun r hr => (h r hr).1)),
        giveBackDataTyLLBC?_eq_none_of_noRegions R (List.all_eq_true.mpr (fun r hr => (h r hr).2))]
  | .adt (.mk nm args szm m fl rs bms), h => by
    simp only [LLBC.Ty.containsRegion, LLBC.AdtSpec.containsRegion, Bool.not_or,
      Bool.and_eq_true, List.all_eq_true] at h
    have hargs : LLBCSharp.giveBackDataTyList? R args = none :=
      giveBackDataTyList?_eq_none_of_noRegions R (List.all_eq_true.mpr (fun r hr => (h r hr).2))
    have hrs : ∀ r ∈ rs, R.contains r = false := fun r hr =>
      Bool.eq_false_iff.mpr (fun hm => by
        have := (h r (List.contains_iff_mem.mp hm)).1
        rw [List.contains_iff_mem.mpr hr] at this
        simp at this)
    have hfold : ∀ ps : List (LLBC.RegionVar × Option LLBC.ModelTy),
        (∀ p ∈ ps, R.contains p.1 = false) →
        ps.foldl (fun acc (ρ, bm) =>
          match bm with
          | some m => if R.contains ρ then LLBCSharp.combinePairBackTy acc (some (LLBCSharp.modelTyToBackDataTy nm m)) else acc
          | none => acc) none = none := by
      intro ps hps
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        dsimp only [List.foldl_cons]
        cases hp2 : p.2 with
        | none => exact ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
        | some m' =>
          simp only [hps p List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
          exact ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    have hreg := hfold (rs.zip bms) (fun p hp => hrs p.1 (List.of_mem_zip hp).1)
    dsimp only [LLBCSharp.giveBackDataTyLLBC?, LLBCSharp.combineAdtBackTys]
    have h1 := congrArg (fun a => LLBCSharp.combinePairBackTy a (LLBCSharp.giveBackDataTyList? R args)) hreg
    exact h1.trans (by rw [hargs]; rfl)
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)

theorem giveBackDataTyList?_eq_none_of_noRegions (R : List LLBC.RegionVar) :
    ∀ {xs : LLBC.TyList}, R.all (fun r => !xs.containsRegion r) = true →
      LLBCSharp.giveBackDataTyList? R xs = none
  | .nil, _ => rfl
  | .cons x xs', h => by
    simp only [LLBC.TyList.containsRegion, Bool.not_or, Bool.and_eq_true, List.all_eq_true] at h
    dsimp only [LLBCSharp.giveBackDataTyList?]
    rw [giveBackDataTyLLBC?_eq_none_of_noRegions R (List.all_eq_true.mpr (fun r hr => (h r hr).1)),
        giveBackDataTyList?_eq_none_of_noRegions R (List.all_eq_true.mpr (fun r hr => (h r hr).2))]
    rfl
termination_by xs => sizeOf xs
decreasing_by all_goals (simp_wf; try omega)
end

theorem eraseTyData_toSymbolicTy :
    ∀ τ : LLBC.Ty, LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ) = LLBC.eraseTyDataLLBC τ
  | .bool | .int | .unit | .rawPtr _ | .unsafeCell _ | .adt _ => rfl
  | .ref _ τ | .refMut _ τ => eraseTyData_toSymbolicTy τ
  | .pair τ₀ τ₁ => by
    simp only [LLBCSharp.toSymbolicTy, LLBCSharp.eraseTyData, LLBC.eraseTyDataLLBC,
      eraseTyData_toSymbolicTy τ₀, eraseTyData_toSymbolicTy τ₁]
  | .sum τ₀ τ₁ => by
    simp only [LLBCSharp.toSymbolicTy, LLBCSharp.eraseTyData, LLBC.eraseTyDataLLBC,
      eraseTyData_toSymbolicTy τ₀, eraseTyData_toSymbolicTy τ₁]

theorem giveBackDataTy?_toSymbolicTy (R : List LLBC.RegionVar) :
    ∀ τ : LLBC.Ty, LLBCSharp.giveBackDataTy? R (LLBCSharp.toSymbolicTy τ) = LLBCSharp.giveBackDataTyLLBC? R τ
  | .bool | .int | .unit | .rawPtr _ | .unsafeCell _ | .ref _ _ | .adt _ => rfl
  | .refMut ρ τ => by
    simp only [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?, LLBCSharp.giveBackDataTyLLBC?]
    split
    · simp [eraseTyData_toSymbolicTy]
    · exact giveBackDataTy?_toSymbolicTy R τ
  | .pair τ₀ τ₁ => by
    simp only [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?, LLBCSharp.giveBackDataTyLLBC?,
      giveBackDataTy?_toSymbolicTy R τ₀, giveBackDataTy?_toSymbolicTy R τ₁]
  | .sum τ₀ τ₁ => by
    simp only [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?, LLBCSharp.giveBackDataTyLLBC?,
      giveBackDataTy?_toSymbolicTy R τ₀, giveBackDataTy?_toSymbolicTy R τ₁]

theorem giveBackDataTy?_eq_none_of_noRegions (R : List LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, R.all (fun r => !τ.containsRegion r) = true →
      LLBCSharp.giveBackDataTy? R τ = none
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .ref _ _, _ => rfl
  | .refMut ρ τ_in, h => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.not_or, Bool.and_eq_true, List.all_eq_true] at h
    have hR : R.contains ρ = false := Bool.eq_false_iff.mpr (fun hm => by
      have := (h ρ (List.contains_iff_mem.mp hm)).1
      simp at this)
    dsimp only [LLBCSharp.giveBackDataTy?]
    rw [hR]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact giveBackDataTy?_eq_none_of_noRegions R (List.all_eq_true.mpr (fun r hr => (h r hr).2))
  | .pair τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.not_or, Bool.and_eq_true, List.all_eq_true] at h
    dsimp only [LLBCSharp.giveBackDataTy?]
    rw [giveBackDataTy?_eq_none_of_noRegions R (List.all_eq_true.mpr (fun r hr => (h r hr).1)),
        giveBackDataTy?_eq_none_of_noRegions R (List.all_eq_true.mpr (fun r hr => (h r hr).2))]
    rfl
  | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.not_or, Bool.and_eq_true, List.all_eq_true] at h
    dsimp only [LLBCSharp.giveBackDataTy?]
    rw [giveBackDataTy?_eq_none_of_noRegions R (List.all_eq_true.mpr (fun r hr => (h r hr).1)),
        giveBackDataTy?_eq_none_of_noRegions R (List.all_eq_true.mpr (fun r hr => (h r hr).2))]
  | .adt (.mk nm args szm m fl rs bms), h => by
    simp only [LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion, Bool.not_or,
      Bool.and_eq_true, List.all_eq_true] at h
    exact giveBackDataTyLLBC?_eq_none_of_noRegions R (τ := .adt (.mk nm args szm m fl rs bms))
      (List.all_eq_true.mpr (fun r hr => by simpa [LLBC.Ty.containsRegion, LLBC.AdtSpec.containsRegion] using h r hr))

theorem giveBackDataTy?_isSome_of_giveBackLLBCTy?_isSome (R : List LLBC.RegionVar) :
    ∀ {τ : LLBC.Ty},
      (giveBackLLBCTy? R τ).isSome = true →
      (LLBCSharp.giveBackDataTy? R (LLBCSharp.toSymbolicTy τ)).isSome = true
  | .bool, h | .int, h | .unit, h | .rawPtr _, h
  | .unsafeCell _, h | .ref _ _, h | .sum _ _, h | .adt _, h => by
    simp [giveBackLLBCTy?] at h
  | .refMut ρ τ_in, h => by
    dsimp only [giveBackLLBCTy?] at h
    dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?]
    by_cases hR : R.contains ρ = true
    · simp only [hR, ↓reduceIte, Option.isSome_some]
    · have hRf : R.contains ρ = false := Bool.eq_false_iff.mpr hR
      simp only [hRf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact giveBackDataTy?_isSome_of_giveBackLLBCTy?_isSome R h
  | .pair τ₀ τ₁, h => by
    dsimp only [giveBackLLBCTy?] at h
    dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?]
    cases g0 : giveBackLLBCTy? R τ₀ <;> cases g1 : giveBackLLBCTy? R τ₁ <;>
      simp only [g0, g1] at h
    · cases h
    · have ih := giveBackDataTy?_isSome_of_giveBackLLBCTy?_isSome R (by rw [g1]; rfl)
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ih
      cases LLBCSharp.giveBackDataTy? R (LLBCSharp.toSymbolicTy τ₀) <;>
        simp [LLBCSharp.combinePairBackTy, hb]
    · have ih := giveBackDataTy?_isSome_of_giveBackLLBCTy?_isSome R (by rw [g0]; rfl)
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ih
      cases LLBCSharp.giveBackDataTy? R (LLBCSharp.toSymbolicTy τ₁) <;>
        simp [LLBCSharp.combinePairBackTy, ha]
    · have ih0 := giveBackDataTy?_isSome_of_giveBackLLBCTy?_isSome R (by rw [g0]; rfl)
      have ih1 := giveBackDataTy?_isSome_of_giveBackLLBCTy?_isSome R (by rw [g1]; rfl)
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ih0
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ih1
      simp [LLBCSharp.combinePairBackTy, ha, hb]

def noOpaqueBorrow : LLBC.Ty → Bool
  | .bool | .int | .unit | .rawPtr _ | .unsafeCell _ | .ref _ _ => true
  | .refMut _ τ => noOpaqueBorrow τ
  | .pair τ₀ τ₁ => noOpaqueBorrow τ₀ && noOpaqueBorrow τ₁
  | .sum τ₀ τ₁ => !τ₀.hasBorrows && !τ₁.hasBorrows
  | .adt (.mk _ args _ _ _ _ bms) => !args.hasBorrows && bms.all Option.isNone

theorem giveBackDataTy?_eq_none_of_giveBackLLBCTy?_none (R : List LLBC.RegionVar) :
    ∀ {τ : LLBC.Ty},
      noOpaqueBorrow τ = true →
      giveBackLLBCTy? R τ = none →
      LLBCSharp.giveBackDataTy? R (LLBCSharp.toSymbolicTy τ) = none
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _
  | .unsafeCell _, _, _ | .ref _ _, _, _ => rfl
  | .refMut ρ τ_in, hns, h => by
    dsimp only [giveBackLLBCTy?] at h
    dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?]
    by_cases hR : R.contains ρ = true
    · simp only [hR, ↓reduceIte] at h; cases h
    · have hRf : R.contains ρ = false := Bool.eq_false_iff.mpr hR
      simp only [hRf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact giveBackDataTy?_eq_none_of_giveBackLLBCTy?_none R hns h
  | .pair τ₀ τ₁, hns, h => by
    simp only [noOpaqueBorrow, Bool.and_eq_true] at hns
    dsimp only [giveBackLLBCTy?] at h
    cases g0 : giveBackLLBCTy? R τ₀ <;> cases g1 : giveBackLLBCTy? R τ₁ <;>
      simp [g0, g1] at h
    rw [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?,
      giveBackDataTy?_eq_none_of_giveBackLLBCTy?_none R hns.1 g0,
      giveBackDataTy?_eq_none_of_giveBackLLBCTy?_none R hns.2 g1]
    rfl
  | .sum τ₀ τ₁, hns, _ => by
    simp only [noOpaqueBorrow, Bool.and_eq_true, Bool.not_eq_true'] at hns
    have hb0 : R.all (fun r => !(LLBCSharp.toSymbolicTy τ₀).containsRegion r) = true :=
      List.all_eq_true.mpr (fun r _ => by
        rw [Bool.not_eq_true']
        exact containsRegion_eq_false_of_hasBorrows_false (by rw [toSymbolicTy_hasBorrows]; exact hns.1) r)
    have hb1 : R.all (fun r => !(LLBCSharp.toSymbolicTy τ₁).containsRegion r) = true :=
      List.all_eq_true.mpr (fun r _ => by
        rw [Bool.not_eq_true']
        exact containsRegion_eq_false_of_hasBorrows_false (by rw [toSymbolicTy_hasBorrows]; exact hns.2) r)
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?,
      giveBackDataTy?_eq_none_of_noRegions R hb0,
      giveBackDataTy?_eq_none_of_noRegions R hb1]
  | .adt (.mk nm args szm m fl rs bms), hns, _ => by
    simp only [noOpaqueBorrow, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hns
    have hargs : LLBCSharp.giveBackDataTyList? R args = none :=
      giveBackDataTyList?_eq_none_of_noRegions R (List.all_eq_true.mpr (fun r _ => by
        rw [Bool.not_eq_true']
        exact Bool.eq_false_iff.mpr (fun hm => by
          have := mem_allRegionsList_iff_containsRegion.mpr hm
          rw [allRegionsList_eq_nil_of_hasBorrows_false args hns.1] at this
          exact List.not_mem_nil this)))
    have hfold : ∀ ps : List (LLBC.RegionVar × Option LLBC.ModelTy),
        (∀ p ∈ ps, p.2.isNone = true) →
        ps.foldl (fun acc (ρ, bm) =>
          match bm with
          | some m => if R.contains ρ then LLBCSharp.combinePairBackTy acc (some (LLBCSharp.modelTyToBackDataTy nm m)) else acc
          | none => acc) none = none := by
      intro ps hps
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        dsimp only [List.foldl_cons]
        cases hp2 : p.2 with
        | none => exact ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
        | some m' =>
          have := hps p List.mem_cons_self
          simp [hp2] at this
    have hreg := hfold (rs.zip bms) (fun p hp => hns.2 p.2 (List.of_mem_zip hp).2)
    dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?, LLBCSharp.combineAdtBackTys]
    have h1 := congrArg (fun a => LLBCSharp.combinePairBackTy a (LLBCSharp.giveBackDataTyList? R args)) hreg
    exact h1.trans (by rw [hargs]; rfl)

theorem eraseTyData_giveBackLLBCTy?_eq (R : List LLBC.RegionVar) :
    ∀ {τ : LLBC.Ty} {t : LLBC.Ty},
      noOpaqueBorrow τ = true →
      giveBackLLBCTy? R τ = some t →
      LLBCSharp.giveBackDataTy? R (LLBCSharp.toSymbolicTy τ) =
        some (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy t))
  | .bool, _, _, h | .int, _, _, h | .unit, _, _, h | .rawPtr _, _, _, h
  | .unsafeCell _, _, _, h | .ref _ _, _, _, h | .sum _ _, _, _, h | .adt _, _, _, h => by
    simp [giveBackLLBCTy?] at h
  | .refMut ρ τ_in, t, hns, h => by
    dsimp only [giveBackLLBCTy?] at h
    dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?]
    by_cases hR : R.contains ρ = true
    · rw [hR] at h ⊢
      simp only [↓reduceIte, Option.some.injEq] at h ⊢
      subst h; rfl
    · have hRf : R.contains ρ = false := Bool.eq_false_iff.mpr hR
      rw [hRf] at h ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact eraseTyData_giveBackLLBCTy?_eq R hns h
  | .pair τ₀ τ₁, t, hns, h => by
    simp only [noOpaqueBorrow, Bool.and_eq_true] at hns
    dsimp only [giveBackLLBCTy?] at h
    dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?]
    cases g0 : giveBackLLBCTy? R τ₀ <;> cases g1 : giveBackLLBCTy? R τ₁ <;>
      simp [g0, g1] at h
    · subst h
      rw [giveBackDataTy?_eq_none_of_giveBackLLBCTy?_none R hns.1 g0,
        eraseTyData_giveBackLLBCTy?_eq R hns.2 g1]; rfl
    · subst h
      rw [giveBackDataTy?_eq_none_of_giveBackLLBCTy?_none R hns.2 g1,
        eraseTyData_giveBackLLBCTy?_eq R hns.1 g0]; rfl
    · subst h
      rw [eraseTyData_giveBackLLBCTy?_eq R hns.1 g0,
        eraseTyData_giveBackLLBCTy?_eq R hns.2 g1]; rfl

/-! ### Section 2: Lowering `ProjOutputGen` and `InitExternGen` under Fan-Out -/

theorem substGAbsProjAt?_containsLoan {tps : List TyParamDecl} {θ : TySubst}
    {c : LLBC.RegionVar} {pg : GAbsProj} {pc : LLBCSharp.AbsProj} {ℓ : LLBC.Loan}
    (h : substGAbsProjAt? tps θ c pg = some pc)
    (hln : pc.containsLoan ℓ = true) : pg.containsLoan ℓ = true := by
  cases pg <;> dsimp only [substGAbsProjAt?] at h <;> split at h
  · cases h; simp [LLBCSharp.AbsProj.containsLoan] at hln
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsLoan] at hln
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsLoan, GAbsProj.containsLoan] using hln
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsLoan, GAbsProj.containsLoan] using hln
  · cases h

theorem substGAbsProjAt?_containsSym {tps : List TyParamDecl} {θ : TySubst}
    {c : LLBC.RegionVar} {pg : GAbsProj} {pc : LLBCSharp.AbsProj} {σ : LLBCSharp.SymId}
    (h : substGAbsProjAt? tps θ c pg = some pc)
    (hs : pc.containsSym σ = true) : pg.containsSym σ = true := by
  cases pg <;> dsimp only [substGAbsProjAt?] at h <;> split at h
  · cases h; simpa [LLBCSharp.AbsProj.containsSym, GAbsProj.containsSym] using hs
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsSym, GAbsProj.containsSym] using hs
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsSym] at hs
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsSym] at hs
  · cases h

theorem substGAbsProjAt?_eq_none_of_false {tps : List TyParamDecl} {θ : TySubst}
    {c r : LLBC.RegionVar} {p : GAbsProj}
    (hR : match p with
      | .projLoans _ _ R | .projBorrows _ _ R
      | .pendingProjLoans _ _ R | .pendingProjBorrows _ _ R => R = [r])
    (hc : (mapRegion tps θ r).contains c = false ∨
      (match p with
       | .projLoans _ τ _ | .projBorrows _ τ _
       | .pendingProjLoans _ τ _ | .pendingProjBorrows _ τ _ => (substGTySym θ τ).containsRegion c = false)) :
    substGAbsProjAt? tps θ c p = none := by
  cases p <;> dsimp only at hR hc <;> subst hR <;> dsimp only [substGAbsProjAt?]
  all_goals
    rcases hc with hc | hc
    · have hnot : c ∉ mapRegion tps θ r := fun hm =>
        Bool.noConfusion ((List.contains_iff_mem.mpr hm).symm.trans hc)
      simp [hnot]
    · simp [hc]

theorem substGAbsProjAt?_projLoans {tps : List TyParamDecl} {θ : TySubst}
    {c r : LLBC.RegionVar} {σ : LLBCSharp.SymId} {τ : GTy}
    (h1 : (mapRegion tps θ r).contains c = true)
    (h2 : (substGTySym θ τ).containsRegion c = true) :
    substGAbsProjAt? tps θ c (.projLoans σ τ [r]) = some (.projLoans σ (substGTySym θ τ) [c]) := by
  have h1' : c ∈ mapRegion tps θ r := List.contains_iff_mem.mp h1
  simp [substGAbsProjAt?, h1', h2]

theorem substGAbsProjAt?_projBorrows {tps : List TyParamDecl} {θ : TySubst}
    {c r : LLBC.RegionVar} {σ : LLBCSharp.SymId} {τ : GTy}
    (h1 : (mapRegion tps θ r).contains c = true)
    (h2 : (substGTySym θ τ).containsRegion c = true) :
    substGAbsProjAt? tps θ c (.projBorrows σ τ [r]) = some (.projBorrows σ (substGTySym θ τ) [c]) := by
  have h1' : c ∈ mapRegion tps θ r := List.contains_iff_mem.mp h1
  simp [substGAbsProjAt?, h1', h2]

theorem substGAbsProjAt?_pendingProjLoans {tps : List TyParamDecl} {θ : TySubst}
    {c r : LLBC.RegionVar} {ℓ : LLBC.Loan} {τ : GTy}
    (h1 : (mapRegion tps θ r).contains c = true)
    (h2 : (substGTySym θ τ).containsRegion c = true) :
    substGAbsProjAt? tps θ c (.pendingProjLoans ℓ τ [r]) =
      some (.pendingProjLoans ℓ (substGTySym θ τ) [c]) := by
  have h1' : c ∈ mapRegion tps θ r := List.contains_iff_mem.mp h1
  simp [substGAbsProjAt?, h1', h2]

theorem substGAbsProjAt?_pendingProjBorrows {tps : List TyParamDecl} {θ : TySubst}
    {c r : LLBC.RegionVar} {ℓ : LLBC.Loan} {τ : GTy}
    (h1 : (mapRegion tps θ r).contains c = true)
    (h2 : (substGTySym θ τ).containsRegion c = true) :
    substGAbsProjAt? tps θ c (.pendingProjBorrows ℓ τ [r]) =
      some (.pendingProjBorrows ℓ (substGTySym θ τ) [c]) := by
  have h1' : c ∈ mapRegion tps θ r := List.contains_iff_mem.mp h1
  simp [substGAbsProjAt?, h1', h2]

theorem lowerFanoutAbsMap_containsLoan {tps : List TyParamDecl} {θ : TySubst}
    {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {M : LLBC.RegionVar → List GAbsProj} {ℓ : LLBC.Loan}
    (h : LLBCSharp.AbsMapDag.containsLoan (lowerFanoutAbsMap tps θ A M) ℓ) :
    ∃ r, (A r).1.any (GVal.containsLoan ℓ) = true ∨
      (A r).2.any (GAbsProj.containsLoan ℓ) = true ∨
      (M r).any (GAbsProj.containsLoan ℓ) = true := by
  rcases h with ⟨ρ, hval | hproj⟩
  · dsimp only [lowerFanoutAbsMap] at hval
    cases hun : unmapRegion tps θ ρ with
    | some pair =>
      rw [hun] at hval
      rcases hval with ⟨v, hv, hln⟩
      rw [List.mem_map] at hv
      rcases hv with ⟨vg, hvg, rfl⟩
      rw [substGVal_containsLoan] at hln
      exact ⟨pair.2, Or.inl (List.any_eq_true.mpr ⟨vg, hvg, hln⟩)⟩
    | none =>
      rw [hun] at hval
      rcases hval with ⟨v, hv, hln⟩
      rw [List.mem_map] at hv
      rcases hv with ⟨vg, hvg, rfl⟩
      rw [substGVal_containsLoan] at hln
      exact ⟨ρ, Or.inl (List.any_eq_true.mpr ⟨vg, hvg, hln⟩)⟩
  · dsimp only [lowerFanoutAbsMap] at hproj
    cases hun : unmapRegion tps θ ρ with
    | some pair =>
      rw [hun] at hproj
      rcases hproj with ⟨pc, hmem, hln⟩
      rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨pg, hpg_mem, hpg_eq⟩
      have hpg_ln := substGAbsProjAt?_containsLoan hpg_eq hln
      rcases List.mem_append.mp hpg_mem with hA | hM
      · exact ⟨pair.2, Or.inr (Or.inl (List.any_eq_true.mpr ⟨pg, hA, hpg_ln⟩))⟩
      · exact ⟨pair.2, Or.inr (Or.inr (List.any_eq_true.mpr ⟨pg, hM, hpg_ln⟩))⟩
    | none =>
      rw [hun] at hproj
      rcases hproj with ⟨pc, hmem, hln⟩
      rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨pg, hpg_mem, hpg_eq⟩
      have hpg_ln := substGAbsProjAt?_containsLoan hpg_eq hln
      rcases List.mem_append.mp hpg_mem with hA | hM
      · exact ⟨ρ, Or.inr (Or.inl (List.any_eq_true.mpr ⟨pg, hA, hpg_ln⟩))⟩
      · exact ⟨ρ, Or.inr (Or.inr (List.any_eq_true.mpr ⟨pg, hM, hpg_ln⟩))⟩

theorem lowerFanoutAbsMap_containsSym {tps : List TyParamDecl} {θ : TySubst}
    {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {M : LLBC.RegionVar → List GAbsProj} {σ : LLBCSharp.SymId}
    (h : LLBCSharp.AbsMapDag.containsSym (lowerFanoutAbsMap tps θ A M) σ) :
    ∃ r, (A r).1.any (GVal.containsSym σ) = true ∨
      (A r).2.any (GAbsProj.containsSym σ) = true ∨
      (M r).any (GAbsProj.containsSym σ) = true := by
  rcases h with ⟨ρ, hval | hproj⟩
  · dsimp only [lowerFanoutAbsMap] at hval
    cases hun : unmapRegion tps θ ρ with
    | some pair =>
      rw [hun] at hval
      rcases hval with ⟨v, hv, hs⟩
      rw [List.mem_map] at hv
      rcases hv with ⟨vg, hvg, rfl⟩
      dsimp only [substGVal] at hs
      rw [substGValWith_containsSym] at hs
      exact ⟨pair.2, Or.inl (List.any_eq_true.mpr ⟨vg, hvg, hs⟩)⟩
    | none =>
      rw [hun] at hval
      rcases hval with ⟨v, hv, hs⟩
      rw [List.mem_map] at hv
      rcases hv with ⟨vg, hvg, rfl⟩
      dsimp only [substGVal] at hs
      rw [substGValWith_containsSym] at hs
      exact ⟨ρ, Or.inl (List.any_eq_true.mpr ⟨vg, hvg, hs⟩)⟩
  · dsimp only [lowerFanoutAbsMap] at hproj
    cases hun : unmapRegion tps θ ρ with
    | some pair =>
      rw [hun] at hproj
      rcases hproj with ⟨pc, hmem, hs⟩
      rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨pg, hpg_mem, hpg_eq⟩
      have hpg_s := substGAbsProjAt?_containsSym hpg_eq hs
      rcases List.mem_append.mp hpg_mem with hA | hM
      · exact ⟨pair.2, Or.inr (Or.inl (List.any_eq_true.mpr ⟨pg, hA, hpg_s⟩))⟩
      · exact ⟨pair.2, Or.inr (Or.inr (List.any_eq_true.mpr ⟨pg, hM, hpg_s⟩))⟩
    | none =>
      rw [hun] at hproj
      rcases hproj with ⟨pc, hmem, hs⟩
      rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨pg, hpg_mem, hpg_eq⟩
      have hpg_s := substGAbsProjAt?_containsSym hpg_eq hs
      rcases List.mem_append.mp hpg_mem with hA | hM
      · exact ⟨ρ, Or.inr (Or.inl (List.any_eq_true.mpr ⟨pg, hA, hpg_s⟩))⟩
      · exact ⟨ρ, Or.inr (Or.inr (List.any_eq_true.mpr ⟨pg, hM, hpg_s⟩))⟩

theorem lowerFanoutDagPipeMap_containsLoan {tps : List TyParamDecl} {θ : TySubst}
    {P : LLBC.RegionVar → List GAbsProj} {ℓ : LLBC.Loan}
    (h : LLBCSharp.PipeProjMapDag.containsLoan (lowerFanoutDagPipeMap tps θ P) ℓ) :
    ∃ r, (P r).any (GAbsProj.containsLoan ℓ) = true := by
  rcases h with ⟨ρ, hproj⟩
  dsimp only [lowerFanoutDagPipeMap] at hproj
  cases hun : unmapRegion tps θ ρ with
  | some pair =>
    rw [hun] at hproj
    rcases hproj with ⟨pc, hmem, hln⟩
    rw [List.mem_filterMap] at hmem
    rcases hmem with ⟨pg, hpg_mem, hpg_eq⟩
    exact ⟨pair.2, List.any_eq_true.mpr ⟨pg, hpg_mem, substGAbsProjAt?_containsLoan hpg_eq hln⟩⟩
  | none =>
    rw [hun] at hproj
    rcases hproj with ⟨pc, hmem, hln⟩
    rw [List.mem_filterMap] at hmem
    rcases hmem with ⟨pg, hpg_mem, hpg_eq⟩
    exact ⟨ρ, List.any_eq_true.mpr ⟨pg, hpg_mem, substGAbsProjAt?_containsLoan hpg_eq hln⟩⟩

theorem lowerFanoutDagPipeMap_containsSym {tps : List TyParamDecl} {θ : TySubst}
    {P : LLBC.RegionVar → List GAbsProj} {σ : LLBCSharp.SymId}
    (h : LLBCSharp.PipeProjMapDag.containsSym (lowerFanoutDagPipeMap tps θ P) σ) :
    ∃ r, (P r).any (GAbsProj.containsSym σ) = true := by
  rcases h with ⟨ρ, hproj⟩
  dsimp only [lowerFanoutDagPipeMap] at hproj
  cases hun : unmapRegion tps θ ρ with
  | some pair =>
    rw [hun] at hproj
    rcases hproj with ⟨pc, hmem, hs⟩
    rw [List.mem_filterMap] at hmem
    rcases hmem with ⟨pg, hpg_mem, hpg_eq⟩
    exact ⟨pair.2, List.any_eq_true.mpr ⟨pg, hpg_mem, substGAbsProjAt?_containsSym hpg_eq hs⟩⟩
  | none =>
    rw [hun] at hproj
    rcases hproj with ⟨pc, hmem, hs⟩
    rw [List.mem_filterMap] at hmem
    rcases hmem with ⟨pg, hpg_mem, hpg_eq⟩
    exact ⟨ρ, List.any_eq_true.mpr ⟨pg, hpg_mem, substGAbsProjAt?_containsSym hpg_eq hs⟩⟩

theorem lowerFanoutDagPipeMap_empty (tps : List TyParamDecl) (θ : TySubst) :
    lowerFanoutDagPipeMap tps θ (fun _ => []) = fun _ => [] := by
  funext ρ; dsimp only [lowerFanoutDagPipeMap]; cases unmapRegion tps θ ρ <;> rfl

theorem lowerFanoutDagPipeMap_append (tps : List TyParamDecl) (θ : TySubst)
    (P₀ P₁ : LLBC.RegionVar → List GAbsProj) :
    lowerFanoutDagPipeMap tps θ (fun r => P₀ r ++ P₁ r) =
      fun ρ => lowerFanoutDagPipeMap tps θ P₀ ρ ++ lowerFanoutDagPipeMap tps θ P₁ ρ := by
  funext ρ
  dsimp only [lowerFanoutDagPipeMap]
  cases unmapRegion tps θ ρ <;> exact List.filterMap_append

def OnlyAtRegions (regs : List LLBC.RegionVar)
    (A : LLBC.RegionVar → List GVal × List GAbsProj) : Prop :=
  ∀ r, r ∉ regs → A r = ([], [])

def ProjAtImplicit (tps : List TyParamDecl)
    (P : LLBC.RegionVar → List GAbsProj) : Prop :=
  ∀ r p, p ∈ P r →
    ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧
      match p with
      | .projLoans _ _ R | .projBorrows _ _ R
      | .pendingProjLoans _ _ R | .pendingProjBorrows _ _ R => R = [r]

theorem unmapRegion_none_imp_proj_filterMap_nil {gfd : GFunDecl} {θ : TySubst}
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    {P : LLBC.RegionVar → List GAbsProj} (hP : ProjAtImplicit gfd.tyParams P)
    {ρ : LLBC.RegionVar} (hun : unmapRegion gfd.tyParams θ ρ = none) :
    (P ρ).filterMap (substGAbsProjAt? gfd.tyParams θ ρ) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro p hp
  rcases hP ρ p hp with ⟨tp, htp, hnb, hreg, hR⟩
  have hnot : ρ ∉ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
    intro hm
    dsimp only [unmapRegion] at hun
    cases hf : gfd.tyParams.find? (fun tp' =>
        !tp'.noBorrows && tp'.implicitRegion.isSome &&
        (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.contains ρ) with
    | none =>
      have := List.find?_eq_none.mp hf tp htp
      simp [hnb, hreg, hm] at this
    | some tp' =>
      rw [hf] at hun
      have hsat := List.mem_of_find?_eq_some hf
      have hne := List.find?_some hf
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hne
      rcases hne.1.2 with ⟨r', hr'⟩
      simp [hr'] at hun
  have hmap : mapRegion gfd.tyParams θ ρ = (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions :=
    mapRegion_implicit hnodupRegs hnone θ htp hreg
  have hcont : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains ρ = false :=
    Bool.eq_false_iff.mpr (fun hm => hnot (List.contains_iff_mem.mp hm))
  exact substGAbsProjAt?_eq_none_of_false hR (Or.inl (by rw [hmap]; exact hcont))

theorem unmapRegion_some_mem {tps : List TyParamDecl} {θ : TySubst}
    {ρ : LLBC.RegionVar} {tp : TyParamDecl} {r_tp : LLBC.RegionVar}
    (hun : unmapRegion tps θ ρ = some (tp, r_tp)) :
    tp ∈ tps ∧ tp.noBorrows = false ∧ tp.implicitRegion = some r_tp ∧
      ρ ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
  dsimp only [unmapRegion] at hun
  cases hf : tps.find? (fun tp' =>
      !tp'.noBorrows && tp'.implicitRegion.isSome &&
      (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.contains ρ) with
  | none => rw [hf] at hun; cases hun
  | some tp' =>
    rw [hf] at hun
    have hmem := List.mem_of_find?_eq_some hf
    have hsat := List.find?_some hf
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hsat
    cases hreg : tp'.implicitRegion with
    | none => simp [hreg] at hun
    | some r' =>
      simp [hreg] at hun
      rcases hun with ⟨rfl, rfl⟩
      exact ⟨hmem, hsat.1.1, hreg, hsat.2⟩

theorem implicitRegion_not_in_regions {gfd : GFunDecl}
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    {tp : TyParamDecl} {r_tp : LLBC.RegionVar}
    (htp : tp ∈ gfd.tyParams) (hnb : tp.noBorrows = false) (hreg : tp.implicitRegion = some r_tp) :
    r_tp ∉ gfd.regions := by
  have hdisj := (List.nodup_append.mp hnodupRegs).2.2
  have hmem : r_tp ∈ gfd.implicitRegions.map Prod.snd :=
    List.mem_map.mpr ⟨(tp, r_tp), mem_implicitRegions_iff.mpr ⟨htp, hnb, hreg⟩, rfl⟩
  exact fun hr => hdisj r_tp hr r_tp hmem rfl

theorem lowerFanoutAbsMap_append {gfd : GFunDecl} {θ : TySubst}
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {M₀ M₁ : LLBC.RegionVar → List GAbsProj}
    (hA₀ : OnlyAtRegions gfd.regions A₀) (hA₁ : OnlyAtRegions gfd.regions A₁)
    (hM₀ : ProjAtImplicit gfd.tyParams M₀) (hM₁ : ProjAtImplicit gfd.tyParams M₁) :
    lowerFanoutAbsMap gfd.tyParams θ
      (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2)) (fun r => M₀ r ++ M₁ r) =
    fun ρ =>
      ((lowerFanoutAbsMap gfd.tyParams θ A₀ M₀ ρ).1 ++
        (lowerFanoutAbsMap gfd.tyParams θ A₁ M₁ ρ).1,
       (lowerFanoutAbsMap gfd.tyParams θ A₀ M₀ ρ).2 ++
        (lowerFanoutAbsMap gfd.tyParams θ A₁ M₁ ρ).2) := by
  funext ρ
  dsimp only [lowerFanoutAbsMap]
  cases hun : unmapRegion gfd.tyParams θ ρ with
  | some pair =>
    rcases pair with ⟨tp, r_tp⟩
    obtain ⟨htp, hnb, hreg, _⟩ := unmapRegion_some_mem hun
    have hnot : r_tp ∉ gfd.regions := implicitRegion_not_in_regions hnodupRegs htp hnb hreg
    have h0 := hA₀ r_tp hnot
    have h1 := hA₁ r_tp hnot
    dsimp only
    simp [h0, h1, List.filterMap_append]
  | none =>
    have hm0 := unmapRegion_none_imp_proj_filterMap_nil hnodupRegs hnone hM₀ hun
    have hm1 := unmapRegion_none_imp_proj_filterMap_nil hnodupRegs hnone hM₁ hun
    dsimp only
    simp [List.map_append, List.filterMap_append, hm0, hm1]

theorem hasBorrows_false_imp_hasTopRef_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.hasTopRef = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell _, _ | .adt _, _ => rfl
  | .pair a b, h | .sum a b, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasTopRef, hasBorrows_false_imp_hasTopRef_false h.1,
      hasBorrows_false_imp_hasTopRef_false h.2]

theorem hasBorrows_false_imp_noRefInRef :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.noRefInRef = true := by
  intro τ h
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at h
  | unsafeCell τ ih =>
    simp only [LLBCSharp.Ty.hasBorrows] at h
    exact ih h
  | pair a b iha ihb | sum a b iha ihb =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.noRefInRef, iha h.1, ihb h.2]

theorem tvarSymProjOk_elim {tps : List TyParamDecl} {θ : TySubst} {tp : TyParamDecl}
    (hnd_id : (tps.map TyParamDecl.id).Nodup) (htp : tp ∈ tps) (hnb : tp.noBorrows = false)
    (hsym : tvarSymProjOk tps θ (.tvar tp.id) = true)
    (hbor : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true) :
    (LLBCSharp.toSymbolicTy (θ tp.id)).isSymProjHeadDag = true := by
  dsimp only [tvarSymProjOk] at hsym
  rw [find?_id_eq_some hnd_id htp] at hsym
  simp [hnb, hbor] at hsym
  exact hsym

theorem projOutputGen_regions_meta {gfd : GFunDecl} {Ω : GState} {τ : GTy} {v : GVal}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    (h : ProjOutputGen gfd.tyParams Ω τ v A P M)
    (hexp : explicitRegsIn gfd.regions τ = true) :
    OnlyAtRegions gfd.regions A ∧ ProjAtImplicit gfd.tyParams P ∧ ProjAtImplicit gfd.tyParams M := by
  induction h with
  | symbolic _ _ =>
    refine ⟨fun _ _ => rfl, ?_, ?_⟩ <;> intro _ _ hp <;> cases hp
  | pair h₀ h₁ _ ih₀ ih₁ =>
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    obtain ⟨ha0, hp0, hm0⟩ := ih₀ hexp.1
    obtain ⟨ha1, hp1, hm1⟩ := ih₁ hexp.2
    refine ⟨fun r hr => by simp [ha0 r hr, ha1 r hr], ?_, ?_⟩
    · intro r p hp
      rcases List.mem_append.mp hp with h_ | h_
      · exact hp0 r p h_
      · exact hp1 r p h_
    · intro r p hp
      rcases List.mem_append.mp hp with h_ | h_
      · exact hm0 r p h_
      · exact hm1 r p h_
  | @shared ρ _ _ _ _ _ _ =>
    have hρ : ρ ∈ gfd.regions := by
      simp only [explicitRegsIn, Bool.and_eq_true, List.contains_iff_mem] at hexp; exact hexp.1
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have hne : (r == ρ) = false := beq_false_of_ne (fun h => hr (h ▸ hρ))
      simp [hne]
    · intro _ _ hp; cases hp
    · intro _ _ hp; cases hp
  | @mutPlain ρ _ _ _ _ _ _ =>
    have hρ : ρ ∈ gfd.regions := by
      simp only [explicitRegsIn, Bool.and_eq_true, List.contains_iff_mem] at hexp; exact hexp.1
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have hne : (r == ρ) = false := beq_false_of_ne (fun h => hr (h ▸ hρ))
      simp [hne]
    · intro _ _ hp; cases hp
    · intro _ _ hp; cases hp
  | @mutNestedTvar ρ tp r_tp _ _ htp hnb hreg _ _ _ =>
    have hρ : ρ ∈ gfd.regions := by
      simp only [explicitRegsIn, Bool.and_eq_true, List.contains_iff_mem] at hexp; exact hexp.1
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have hne : (r == ρ) = false := beq_false_of_ne (fun h => hr (h ▸ hρ))
      simp [hne]
    · intro r p hp
      dsimp only at hp
      split at hp
      · next hr =>
        have hreq := beq_iff_eq.mp hr; subst hreq
        simp only [List.mem_singleton] at hp; subst hp
        exact ⟨tp, htp, hnb, hreg, rfl⟩
      · cases hp
    · intro r p hp
      dsimp only at hp
      split at hp
      · next hr =>
        have hreq := beq_iff_eq.mp hr; subst hreq
        simp only [List.mem_singleton] at hp; subst hp
        exact ⟨tp, htp, hnb, hreg, rfl⟩
      · cases hp
  | @symProjTvar tp r_tp _ htp hnb hreg _ =>
    refine ⟨fun _ _ => rfl, ?_, ?_⟩
    · intro _ _ hp; cases hp
    · intro r p hp
      dsimp only at hp
      split at hp
      · next hr =>
        have hreq := beq_iff_eq.mp hr; subst hreq
        simp only [List.mem_singleton] at hp; subst hp
        exact ⟨tp, htp, hnb, hreg, rfl⟩
      · cases hp
  | @symProjAdt s _ _ _ _ =>
    have hexp_rs : ∀ r ∈ s.regionArgs, r ∈ gfd.regions := by
      cases s
      simp only [explicitRegsIn, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hexp
      exact hexp.1
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have hnot : r ∉ s.regionArgs := fun hm => hr (hexp_rs r hm)
      simp [hnot]
    · intro _ _ hp; cases hp
    · intro _ _ hp; cases hp

theorem projOutputGenList_regions_meta {gfd : GFunDecl} {Ω : GState} {τs : List GTy}
    {vs : List GVal} {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (h : ProjOutputGenList gfd.tyParams Ω τs vs A P M)
    (hexp : ∀ τ ∈ τs, explicitRegsIn gfd.regions τ = true) :
    OnlyAtRegions gfd.regions A ∧ ProjAtImplicit gfd.tyParams P ∧ ProjAtImplicit gfd.tyParams M := by
  induction h with
  | nil => refine ⟨fun _ _ => rfl, ?_, ?_⟩ <;> intro _ _ hp <;> cases hp
  | cons hh ht _ ih =>
    obtain ⟨ha0, hp0, hm0⟩ := projOutputGen_regions_meta hh (hexp _ List.mem_cons_self)
    obtain ⟨ha1, hp1, hm1⟩ := ih (fun τ hτ => hexp τ (List.mem_cons_of_mem _ hτ))
    refine ⟨fun r hr => by simp [ha0 r hr, ha1 r hr], ?_, ?_⟩
    · intro r p hp
      rcases List.mem_append.mp hp with h_ | h_
      · exact hp0 r p h_
      · exact hp1 r p h_
    · intro r p hp
      rcases List.mem_append.mp hp with h_ | h_
      · exact hm0 r p h_
      · exact hm1 r p h_

theorem initExternGen_regions_meta {gfd : GFunDecl} {Ω : GState} {τ : GTy}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    (h : InitExternGen gfd.tyParams Ω τ A P M)
    (hexp : explicitRegsIn gfd.regions τ = true) :
    OnlyAtRegions gfd.regions A ∧ ProjAtImplicit gfd.tyParams P ∧ ProjAtImplicit gfd.tyParams M := by
  induction h with
  | symbolic _ => refine ⟨fun _ _ => rfl, ?_, ?_⟩ <;> intro _ _ hp <;> cases hp
  | pair h₀ h₁ _ _ ih₀ ih₁ =>
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    obtain ⟨ha0, hp0, hm0⟩ := ih₀ hexp.1
    obtain ⟨ha1, hp1, hm1⟩ := ih₁ hexp.2
    refine ⟨fun r hr => by simp [ha0 r hr, ha1 r hr], ?_, ?_⟩
    · intro r p hp
      rcases List.mem_append.mp hp with h_ | h_
      · exact hp0 r p h_
      · exact hp1 r p h_
    · intro r p hp
      rcases List.mem_append.mp hp with h_ | h_
      · exact hm0 r p h_
      · exact hm1 r p h_
  | @shared ρ _ _ _ _ =>
    have hρ : ρ ∈ gfd.regions := by
      simp only [explicitRegsIn, Bool.and_eq_true, List.contains_iff_mem] at hexp; exact hexp.1
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have hne : (r == ρ) = false := beq_false_of_ne (fun h => hr (h ▸ hρ))
      simp [hne]
    · intro _ _ hp; cases hp
    · intro _ _ hp; cases hp
  | @mutPlain ρ _ _ _ _ =>
    have hρ : ρ ∈ gfd.regions := by
      simp only [explicitRegsIn, Bool.and_eq_true, List.contains_iff_mem] at hexp; exact hexp.1
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have hne : (r == ρ) = false := beq_false_of_ne (fun h => hr (h ▸ hρ))
      simp [hne]
    · intro _ _ hp; cases hp
    · intro _ _ hp; cases hp
  | @mutNestedTvar ρ tp r_tp _ _ htp hnb hreg _ _ _ =>
    have hρ : ρ ∈ gfd.regions := by
      simp only [explicitRegsIn, Bool.and_eq_true, List.contains_iff_mem] at hexp; exact hexp.1
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have hne : (r == ρ) = false := beq_false_of_ne (fun h => hr (h ▸ hρ))
      simp [hne]
    · intro r p hp
      dsimp only at hp
      split at hp
      · next hr =>
        have hreq := beq_iff_eq.mp hr; subst hreq
        simp only [List.mem_singleton] at hp; subst hp
        exact ⟨tp, htp, hnb, hreg, rfl⟩
      · cases hp
    · intro r p hp
      dsimp only at hp
      split at hp
      · next hr =>
        have hreq := beq_iff_eq.mp hr; subst hreq
        simp only [List.mem_singleton] at hp; subst hp
        exact ⟨tp, htp, hnb, hreg, rfl⟩
      · cases hp
  | @symProjTvar tp r_tp _ htp hnb hreg _ =>
    refine ⟨fun _ _ => rfl, ?_, ?_⟩
    · intro _ _ hp; cases hp
    · intro r p hp
      dsimp only at hp
      split at hp
      · next hr =>
        have hreq := beq_iff_eq.mp hr; subst hreq
        simp only [List.mem_singleton] at hp; subst hp
        exact ⟨tp, htp, hnb, hreg, rfl⟩
      · cases hp
  | @symProjAdt s _ _ _ _ =>
    have hexp_rs : ∀ r ∈ s.regionArgs, r ∈ gfd.regions := by
      cases s
      simp only [explicitRegsIn, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hexp
      exact hexp.1
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have hnot : r ∉ s.regionArgs := fun hm => hr (hexp_rs r hm)
      simp [hnot]
    · intro _ _ hp; cases hp
    · intro _ _ hp; cases hp

theorem initExternGenList_regions_meta {gfd : GFunDecl} {Ω : GState} {τs : List GTy}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    (h : InitExternGenList gfd.tyParams Ω τs A P M)
    (hexp : ∀ τ ∈ τs, explicitRegsIn gfd.regions τ = true) :
    OnlyAtRegions gfd.regions A ∧ ProjAtImplicit gfd.tyParams P ∧ ProjAtImplicit gfd.tyParams M := by
  induction h with
  | nil => refine ⟨fun _ _ => rfl, ?_, ?_⟩ <;> intro _ _ hp <;> cases hp
  | cons hh ht _ _ ih =>
    obtain ⟨ha0, hp0, hm0⟩ := initExternGen_regions_meta hh (hexp _ List.mem_cons_self)
    obtain ⟨ha1, hp1, hm1⟩ := ih (fun τ hτ => hexp τ (List.mem_cons_of_mem _ hτ))
    refine ⟨fun r hr => by simp [ha0 r hr, ha1 r hr], ?_, ?_⟩
    · intro r p hp
      rcases List.mem_append.mp hp with h_ | h_
      · exact hp0 r p h_
      · exact hp1 r p h_
    · intro r p hp
      rcases List.mem_append.mp hp with h_ | h_
      · exact hm0 r p h_
      · exact hm1 r p h_

theorem projOutputGen_subst_dag_fanout {gfd : GFunDecl} {θ : TySubst} (b : Bool)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none) :
    ∀ {Ω : GState} {τ : GTy} {v : GVal}
      {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGen gfd.tyParams Ω τ v A P M →
      tvarIn gfd.tyParams τ = true →
      explicitRegsIn gfd.regions τ = true →
      adtTyArgsNoBorrows gfd.tyParams τ = true →
      tvarSymProjOk gfd.tyParams θ τ = true →
      LLBCSharp.ProjOutputDag (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω))
        (substGTySym θ τ) (substGVal θ v)
        (lowerFanoutAbsMap gfd.tyParams θ A M)
        (lowerFanoutDagPipeMap gfd.tyParams θ P)
  | Ω, _, _, _, _, _, .symbolic (τ := τ) (σ := σ) hnoBor hfreshSym, htvar, _, hadt, _ => by
    have hnb : (substGTySym θ τ).hasBorrows = false := substGTySym_hasBorrows_false_multi hval hnoBor
    have hfs : (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω)).FreshSym σ :=
      (taintAllNoPureShr_freshSym b _ σ).mpr (substGStateFanoutWith_freshSym false _ _ _ hfreshSym)
    have hA : lowerFanoutAbsMap gfd.tyParams θ (fun _ => ([], [])) (fun _ => []) = fun _ => ([], []) := by
      funext ρ; dsimp only [lowerFanoutAbsMap]; cases unmapRegion gfd.tyParams θ ρ <;> rfl
    rw [hA, lowerFanoutDagPipeMap_empty]
    exact .symbolic hnb hfs
  | Ω, _, _, _, _, _, .pair (v₀ := v₀) (v₁ := v₁) (A₀ := A₀) (A₁ := A₁) (P₀ := P₀) (P₁ := P₁)
      (M₀ := M₀) (M₁ := M₁) h₀ h₁ hdisj, htvar, hexp, hadt, hsym => by
    simp only [tvarIn, Bool.and_eq_true] at htvar
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    simp only [adtTyArgsNoBorrows, Bool.and_eq_true] at hadt
    simp only [tvarSymProjOk, Bool.and_eq_true] at hsym
    have d₀ := projOutputGen_subst_dag_fanout b hval hnd_id hnodupRegs hnone h₀
      htvar.1 hexp.1 hadt.1 hsym.1
    have d₁ := projOutputGen_subst_dag_fanout b hval hnd_id hnodupRegs hnone h₁
      htvar.2 hexp.2 hadt.2 hsym.2
    obtain ⟨hA0, _, hM0⟩ := projOutputGen_regions_meta h₀ hexp.1
    obtain ⟨hA1, _, hM1⟩ := projOutputGen_regions_meta h₁ hexp.2
    rw [lowerFanoutAbsMap_append hnodupRegs hnone hA0 hA1 hM0 hM1, lowerFanoutDagPipeMap_append]
    refine .pair d₀ d₁ ?_
    refine ⟨fun σ h => ?_, fun ℓ h => ?_⟩
    · have h' : v₀.containsSym σ = true ∨ GAbsMap.containsSym A₀ P₀ M₀ σ := by
        rcases h with h_v | h_a | h_p
        · rw [substGValWith_containsSym] at h_v; exact Or.inl h_v
        · rcases lowerFanoutAbsMap_containsSym h_a with ⟨r, hr⟩
          exact Or.inr ⟨r, hr.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))⟩
        · rcases lowerFanoutDagPipeMap_containsSym h_p with ⟨r, hr⟩
          exact Or.inr ⟨r, Or.inr (Or.inr (Or.inl hr))⟩
      obtain ⟨hv1, ha1⟩ := hdisj.2 σ h'
      refine ⟨?_, ?_, ?_⟩
      · rw [substGValWith_containsSym]; exact hv1
      · intro hc; rcases lowerFanoutAbsMap_containsSym hc with ⟨r, hr⟩
        exact ha1 ⟨r, hr.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))⟩
      · intro hc; rcases lowerFanoutDagPipeMap_containsSym hc with ⟨r, hr⟩
        exact ha1 ⟨r, Or.inr (Or.inr (Or.inl hr))⟩
    · have h' : v₀.containsLoan ℓ = true ∨ GAbsMap.containsLoan A₀ P₀ M₀ ℓ := by
        rcases h with h_v | h_a | h_p
        · rw [substGValWith_containsLoan_of_ne false (fun _ => 0) θ ℓ (fun h => by cases h)] at h_v
          exact Or.inl h_v
        · rcases lowerFanoutAbsMap_containsLoan h_a with ⟨r, hr⟩
          exact Or.inr ⟨r, hr.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))⟩
        · rcases lowerFanoutDagPipeMap_containsLoan h_p with ⟨r, hr⟩
          exact Or.inr ⟨r, Or.inr (Or.inr (Or.inl hr))⟩
      obtain ⟨hv1, ha1⟩ := hdisj.1 ℓ h'
      refine ⟨?_, ?_, ?_⟩
      · rw [substGValWith_containsLoan_of_ne false (fun _ => 0) θ ℓ (fun h => by cases h)]
        exact hv1
      · intro hc; rcases lowerFanoutAbsMap_containsLoan hc with ⟨r, hr⟩
        exact ha1 ⟨r, hr.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))⟩
      · intro hc; rcases lowerFanoutDagPipeMap_containsLoan hc with ⟨r, hr⟩
        exact ha1 ⟨r, Or.inr (Or.inr (Or.inl hr))⟩
  | Ω, _, _, _, _, _, .shared (ρ := ρ) (τ := τ) (σ := σ) (ℓ := ℓ) hnoBor hfreshSym hfreshLoan,
      htvar, hexp, hadt, _ => by
    have hρ : ρ ∈ gfd.regions := by
      simp only [explicitRegsIn, Bool.and_eq_true, List.contains_iff_mem] at hexp; exact hexp.1
    have hnb : (substGTySym θ τ).hasBorrows = false := substGTySym_hasBorrows_false_multi hval hnoBor
    have hflat : (substGTySym θ τ).flatMut = true := hasBorrows_false_imp_flatMut hnb
    have hnr : (substGTySym θ τ).noRefInRef = true := hasBorrows_false_imp_noRefInRef hnb
    have htop : (substGTySym θ τ).hasTopRef = false := hasBorrows_false_imp_hasTopRef_false hnb
    have hfs : (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω)).FreshSym σ :=
      (taintAllNoPureShr_freshSym b _ σ).mpr (substGStateFanoutWith_freshSym false _ _ _ hfreshSym)
    have hfl : (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω)).FreshLoan ℓ :=
      (taintAllNoPureShr_freshLoan b _ ℓ).mpr
        (substGStateFanoutWith_freshLoan false _ _ _ (fun h => by cases h) hfreshLoan)
    have hA : lowerFanoutAbsMap gfd.tyParams θ
        (fun r => (if r == ρ then [.loanShr ℓ (.sym σ τ)] else [], [])) (fun _ => []) =
        fun ρ' => (if ρ' == ρ then [.loanShr ℓ (LLBCSharp.Val.mkSym σ (substGTySym θ τ))] else [], []) := by
      funext r
      dsimp only [lowerFanoutAbsMap]
      cases hun : unmapRegion gfd.tyParams θ r with
      | some pair =>
        rcases pair with ⟨tp', r_tp'⟩
        obtain ⟨htp', hnb', hreg', _⟩ := unmapRegion_some_mem hun
        have hne : (r_tp' == ρ) = false :=
          beq_false_of_ne (fun h => implicitRegion_not_in_regions hnodupRegs htp' hnb' hreg' (h ▸ hρ))
        have hne_r : (r == ρ) = false := beq_false_of_ne (fun h => by
          rw [h, unmapRegion_explicit_none hval hρ] at hun; cases hun)
        simp [hne, hne_r]
      | none =>
        by_cases hr : r == ρ
        · simp [hr, substGVal, substGValWith, LLBCSharp.Val.mkSym, hnb]
        · simp [hr]
    rw [hA, lowerFanoutDagPipeMap_empty]
    exact .shared hflat hfs hfl hnr htop
  | Ω, _, _, _, _, _, .mutPlain (ρ := ρ) (τ := τ) (σ := σ) (ℓ := ℓ) hnoBor hfreshSym hfreshLoan,
      htvar, hexp, hadt, _ => by
    have hρ : ρ ∈ gfd.regions := by
      simp only [explicitRegsIn, Bool.and_eq_true, List.contains_iff_mem] at hexp; exact hexp.1
    have hnb : (substGTySym θ τ).hasBorrows = false := substGTySym_hasBorrows_false_multi hval hnoBor
    have hfs : (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω)).FreshSym σ :=
      (taintAllNoPureShr_freshSym b _ σ).mpr (substGStateFanoutWith_freshSym false _ _ _ hfreshSym)
    have hfl : (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω)).FreshLoan ℓ :=
      (taintAllNoPureShr_freshLoan b _ ℓ).mpr
        (substGStateFanoutWith_freshLoan false _ _ _ (fun h => by cases h) hfreshLoan)
    have hA : lowerFanoutAbsMap gfd.tyParams θ
        (fun r => (if r == ρ then [.loanMut ℓ τ] else [], [])) (fun _ => []) =
        fun ρ' => (if ρ' == ρ then [.loanMut ℓ (substGTySym θ τ)] else [], []) := by
      funext r
      dsimp only [lowerFanoutAbsMap]
      cases hun : unmapRegion gfd.tyParams θ r with
      | some pair =>
        rcases pair with ⟨tp', r_tp'⟩
        obtain ⟨htp', hnb', hreg', _⟩ := unmapRegion_some_mem hun
        have hne : (r_tp' == ρ) = false :=
          beq_false_of_ne (fun h => implicitRegion_not_in_regions hnodupRegs htp' hnb' hreg' (h ▸ hρ))
        have hne_r : (r == ρ) = false := beq_false_of_ne (fun h => by
          rw [h, unmapRegion_explicit_none hval hρ] at hun; cases hun)
        simp [hne, hne_r]
      | none =>
        by_cases hr : r == ρ <;> simp [hr, substGVal, substGValWith]
    rw [hA, lowerFanoutDagPipeMap_empty]
    exact .mut hnb hfs hfl
  | Ω, _, _, _, _, _, .mutNestedTvar (ρ := ρ) (tp := tp) (r_tp := r_tp) (ℓ := ℓ) (σ := σ)
      htp hnb hreg hnoSelf hfreshSym hfreshLoan, htvar, hexp, hadt, _ => by
    have hρ : ρ ∈ gfd.regions := by
      simp only [explicitRegsIn, Bool.and_eq_true, List.contains_iff_mem] at hexp; exact hexp.1
    have hfs : (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω)).FreshSym σ :=
      (taintAllNoPureShr_freshSym b _ σ).mpr (substGStateFanoutWith_freshSym false _ _ _ hfreshSym)
    have hfl : (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω)).FreshLoan ℓ :=
      (taintAllNoPureShr_freshLoan b _ ℓ).mpr
        (substGStateFanoutWith_freshLoan false _ _ _ (fun h => by cases h) hfreshLoan)
    let τ' := LLBCSharp.toSymbolicTy (θ tp.id)
    have hτ' : substGTySym θ (.tvar tp.id) = τ' := rfl
    have hmap_r : mapRegion gfd.tyParams θ r_tp = τ'.allRegions :=
      mapRegion_implicit hnodupRegs hnone θ htp hreg
    cases hbor : τ'.hasBorrows with
    | false =>
      have hregs_nil : τ'.allRegions = [] := allRegions_eq_nil_of_hasBorrows_false hbor
      have hv : substGVal θ (.borrowMut ℓ (.symB σ (.tvar tp.id))) =
          .borrowMut ℓ (.sym σ τ') := by
        simp [substGVal, substGValWith, hτ', hbor]
      have hA : lowerFanoutAbsMap gfd.tyParams θ
          (fun r => (if r == ρ then [.loanMut ℓ (.tvar tp.id)] else [], []))
          (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []) =
          fun r => (if r == ρ then [.loanMut ℓ τ'] else [], []) := by
        funext r
        dsimp only [lowerFanoutAbsMap]
        cases hun : unmapRegion gfd.tyParams θ r with
        | some pair =>
          rcases pair with ⟨tp', r_tp'⟩
          obtain ⟨htp', hnb', hreg', hr_mem⟩ := unmapRegion_some_mem hun
          have hne_ρ : (r_tp' == ρ) = false :=
            beq_false_of_ne (fun h => implicitRegion_not_in_regions hnodupRegs htp' hnb' hreg' (h ▸ hρ))
          have hne_id : tp' ≠ tp := fun h => by
            rw [h] at hr_mem; rw [hregs_nil] at hr_mem; cases hr_mem
          have hne_rtp : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
            hne_id (implicitRegion_unique hnodupRegs hnone htp' (h ▸ hreg') htp hreg))
          have hne_r : (r == ρ) = false := beq_false_of_ne (fun h => by
            rw [h, unmapRegion_explicit_none hval hρ] at hun; cases hun)
          simp [hne_ρ, hne_rtp, hne_r]
        | none =>
          have hnil : ([r_tp] : List LLBC.RegionVar).flatMap (mapRegion gfd.tyParams θ) = [] := by
            simp [hmap_r, hregs_nil]
          by_cases hrr : r == r_tp <;> by_cases hrρ : r == ρ <;>
            simp [hrr, hrρ, substGAbsProjAt?, hnil, substGVal, substGValWith, hτ']
      have hP : lowerFanoutDagPipeMap gfd.tyParams θ
          (fun r => if r == r_tp then [.pendingProjBorrows ℓ (.tvar tp.id) [r_tp]] else []) =
          fun _ => [] := by
        funext r
        dsimp only [lowerFanoutDagPipeMap]
        cases hun : unmapRegion gfd.tyParams θ r with
        | some pair =>
          rcases pair with ⟨tp', r_tp'⟩
          obtain ⟨htp', hnb', hreg', hr_mem⟩ := unmapRegion_some_mem hun
          have hne_id : tp' ≠ tp := fun h => by
            rw [h] at hr_mem; rw [hregs_nil] at hr_mem; cases hr_mem
          have hne_rtp : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
            hne_id (implicitRegion_unique hnodupRegs hnone htp' (h ▸ hreg') htp hreg))
          simp [hne_rtp]
        | none =>
          have hnil : ([r_tp] : List LLBC.RegionVar).flatMap (mapRegion gfd.tyParams θ) = [] := by
            simp [hmap_r, hregs_nil]
          by_cases hrr : r == r_tp <;> simp [hrr, substGAbsProjAt?, hnil]
      change LLBCSharp.ProjOutputDag _ (.refMut ρ τ') _ _ _
      rw [hv, hA, hP]
      exact .mut hbor hfs hfl
    | true =>
      have hfm : τ'.flatMut = true := (hval tp htp).2.1
      have hshape : τ'.nestedMutShapeOk = true := LLBCSharp.Ty.flatMut_imp_nestedMutShapeOk hfm
      have hnr : τ'.noRefInRef = true := (hval tp htp).1
      have hnoSelf' : τ'.containsRegion ρ = false := by
        rw [Bool.eq_false_iff]; intro hm
        exact (hval tp htp).2.2.2.2.2.2.2.2.2.1 ρ (mem_allRegions_iff_containsRegion.mpr hm) hρ
      have hv : substGVal θ (.borrowMut ℓ (.symB σ (.tvar tp.id))) =
          .borrowMut ℓ (.symB σ τ') := by
        simp [substGVal, substGValWith, hτ', hbor]
      have hA : lowerFanoutAbsMap gfd.tyParams θ
          (fun r => (if r == ρ then [.loanMut ℓ (.tvar tp.id)] else [], []))
          (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []) =
          fun r => (if r == ρ then [.loanMut ℓ τ'] else [],
                    if τ'.containsRegion r then [.projLoans σ τ' [r]] else []) := by
        funext r
        dsimp only [lowerFanoutAbsMap]
        cases hcr : τ'.containsRegion r
        · have hnot : r ∉ τ'.allRegions := fun hm =>
            Bool.noConfusion ((mem_allRegions_iff_containsRegion.mp hm).symm.trans hcr)
          cases hun : unmapRegion gfd.tyParams θ r with
          | some pair =>
            rcases pair with ⟨tp', r_tp'⟩
            obtain ⟨htp', hnb', hreg', hr_mem⟩ := unmapRegion_some_mem hun
            have hne_id : tp' ≠ tp := fun h => by rw [h] at hr_mem; exact hnot hr_mem
            have hne_rtp : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
              hne_id (implicitRegion_unique hnodupRegs hnone htp' (h ▸ hreg') htp hreg))
            have hne_ρ : (r_tp' == ρ) = false :=
              beq_false_of_ne (fun h => implicitRegion_not_in_regions hnodupRegs htp' hnb' hreg' (h ▸ hρ))
            have hne_r : (r == ρ) = false := beq_false_of_ne (fun h => by
              rw [h, unmapRegion_explicit_none hval hρ] at hun; cases hun)
            simp [hne_ρ, hne_rtp, hne_r]
          | none =>
            by_cases hrr : r == r_tp <;> by_cases hrρ : r == ρ <;>
              simp [hrr, hrρ, substGAbsProjAt?, hmap_r, hτ', hcr,
                substGVal, substGValWith]
        · have hm : r ∈ τ'.allRegions := mem_allRegions_iff_containsRegion.mpr hcr
          have hun := unmapRegion_implicit_eq hval hnd_id htp hnb hreg hm
          have hne_r : (r == ρ) = false := beq_false_of_ne (fun h =>
            (hval tp htp).2.2.2.2.2.2.2.2.2.1 r hm (h ▸ hρ))
          have hne_rtp : (r_tp == ρ) = false := beq_false_of_ne hnoSelf
          have hcont_all : (mapRegion gfd.tyParams θ r_tp).contains r = true := by
            rw [hmap_r]; exact List.contains_iff_mem.mpr hm
          rw [hun]
          simp only [hne_rtp, hne_r, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
            substGVal, List.nil_append, List.map_nil, List.filterMap_cons,
            substGAbsProjAt?_projLoans hcont_all (by rw [hτ']; exact hcr), List.filterMap_nil]
          simp [hτ']
      have hP : lowerFanoutDagPipeMap gfd.tyParams θ
          (fun r => if r == r_tp then [.pendingProjBorrows ℓ (.tvar tp.id) [r_tp]] else []) =
          fun r => if τ'.containsRegion r then [.pendingProjBorrows ℓ τ' [r]] else [] := by
        funext r
        dsimp only [lowerFanoutDagPipeMap]
        cases hcr : τ'.containsRegion r
        · have hnot : r ∉ τ'.allRegions := fun hm =>
            Bool.noConfusion ((mem_allRegions_iff_containsRegion.mp hm).symm.trans hcr)
          cases hun : unmapRegion gfd.tyParams θ r with
          | some pair =>
            rcases pair with ⟨tp', r_tp'⟩
            obtain ⟨htp', hnb', hreg', hr_mem⟩ := unmapRegion_some_mem hun
            have hne_id : tp' ≠ tp := fun h => by rw [h] at hr_mem; exact hnot hr_mem
            have hne_rtp : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
              hne_id (implicitRegion_unique hnodupRegs hnone htp' (h ▸ hreg') htp hreg))
            simp [hne_rtp]
          | none =>
            by_cases hrr : r == r_tp <;>
              simp [hrr, substGAbsProjAt?, hmap_r, hτ', hcr]
        · have hm : r ∈ τ'.allRegions := mem_allRegions_iff_containsRegion.mpr hcr
          have hun := unmapRegion_implicit_eq hval hnd_id htp hnb hreg hm
          have hcont_all : (mapRegion gfd.tyParams θ r_tp).contains r = true := by
            rw [hmap_r]; exact List.contains_iff_mem.mpr hm
          rw [hun]
          simp only [beq_self_eq_true, ↓reduceIte, List.filterMap_cons,
            substGAbsProjAt?_pendingProjBorrows hcont_all (by rw [hτ']; exact hcr),
            List.filterMap_nil]; rfl
      change LLBCSharp.ProjOutputDag _ (.refMut ρ τ') _ _ _
      rw [hv, hA, hP]
      exact .refMutNested hbor hshape hnoSelf' hfl hfs hnr
  | Ω, _, _, _, _, _, .symProjTvar (tp := tp) (r_tp := r_tp) (σ := σ) htp hnb hreg hfreshSym,
      _, _, _, hsym => by
    have hfs : (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω)).FreshSym σ :=
      (taintAllNoPureShr_freshSym b _ σ).mpr (substGStateFanoutWith_freshSym false _ _ _ hfreshSym)
    let τ' := LLBCSharp.toSymbolicTy (θ tp.id)
    have hτ' : substGTySym θ (.tvar tp.id) = τ' := rfl
    have hmap_r : mapRegion gfd.tyParams θ r_tp = τ'.allRegions :=
      mapRegion_implicit hnodupRegs hnone θ htp hreg
    cases hbor : τ'.hasBorrows with
    | false =>
      have hregs_nil : τ'.allRegions = [] := allRegions_eq_nil_of_hasBorrows_false hbor
      have hv : substGVal θ (.symB σ (.tvar tp.id)) = .sym σ τ' := by
        simp [substGVal, substGValWith, hτ', hbor]
      have hA : lowerFanoutAbsMap gfd.tyParams θ (fun _ => ([], []))
          (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []) =
          fun _ => ([], []) := by
        funext r
        dsimp only [lowerFanoutAbsMap]
        cases hun : unmapRegion gfd.tyParams θ r with
        | some pair =>
          rcases pair with ⟨tp', r_tp'⟩
          obtain ⟨htp', hnb', hreg', hr_mem⟩ := unmapRegion_some_mem hun
          have hne_id : tp' ≠ tp := fun h => by
            rw [h] at hr_mem; rw [hregs_nil] at hr_mem; cases hr_mem
          have hne_rtp : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
            hne_id (implicitRegion_unique hnodupRegs hnone htp' (h ▸ hreg') htp hreg))
          simp [hne_rtp]
        | none =>
          have hnil : ([r_tp] : List LLBC.RegionVar).flatMap (mapRegion gfd.tyParams θ) = [] := by
            simp [hmap_r, hregs_nil]
          by_cases hrr : r == r_tp <;> simp [hrr, substGAbsProjAt?, hnil]
      change LLBCSharp.ProjOutputDag _ τ' _ _ _
      rw [hv, hA, lowerFanoutDagPipeMap_empty]
      exact .symbolic hbor hfs
    | true =>
      have hhead : τ'.isSymProjHeadDag = true := tvarSymProjOk_elim hnd_id htp hnb hsym hbor
      have hfm : τ'.flatMut = true := (hval tp htp).2.1
      have hnr : τ'.noRefInRef = true := (hval tp htp).1
      have hv : substGVal θ (.symB σ (.tvar tp.id)) = .symB σ τ' := by
        simp [substGVal, substGValWith, hτ', hbor]
      have hA : lowerFanoutAbsMap gfd.tyParams θ (fun _ => ([], []))
          (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []) =
          fun r => if τ'.containsRegion r then ([], [.projLoans σ τ' [r]]) else ([], []) := by
        funext r
        dsimp only [lowerFanoutAbsMap]
        cases hcr : τ'.containsRegion r
        · have hnot : r ∉ τ'.allRegions := fun hm =>
            Bool.noConfusion ((mem_allRegions_iff_containsRegion.mp hm).symm.trans hcr)
          cases hun : unmapRegion gfd.tyParams θ r with
          | some pair =>
            rcases pair with ⟨tp', r_tp'⟩
            obtain ⟨htp', hnb', hreg', hr_mem⟩ := unmapRegion_some_mem hun
            have hne_id : tp' ≠ tp := fun h => by rw [h] at hr_mem; exact hnot hr_mem
            have hne_rtp : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
              hne_id (implicitRegion_unique hnodupRegs hnone htp' (h ▸ hreg') htp hreg))
            simp [hne_rtp]
          | none =>
            by_cases hrr : r == r_tp <;>
              simp [hrr, substGAbsProjAt?, hmap_r, hτ', hcr]
        · have hm : r ∈ τ'.allRegions := mem_allRegions_iff_containsRegion.mpr hcr
          have hun := unmapRegion_implicit_eq hval hnd_id htp hnb hreg hm
          have hcont_all : (mapRegion gfd.tyParams θ r_tp).contains r = true := by
            rw [hmap_r]; exact List.contains_iff_mem.mpr hm
          rw [hun]
          simp only [beq_self_eq_true, ↓reduceIte, List.map_nil, List.nil_append,
            List.filterMap_cons, substGAbsProjAt?_projLoans hcont_all (by rw [hτ']; exact hcr),
            List.filterMap_nil]; rfl
      change LLBCSharp.ProjOutputDag _ τ' _ _ _
      rw [hv, hA, lowerFanoutDagPipeMap_empty]
      exact .symProj hbor hfm hfs hhead hnr
  | Ω, _, _, _, _, _, .symProjAdt (s := s) (σ := σ) hbor hregs hfreshSym,
      htvar, hexp, hadt, _ => by
    have htv_args : tvarInList gfd.tyParams s.typeArgs = true := by
      cases s; simp only [tvarIn] at htvar; exact htvar
    have hexp_rs : ∀ r ∈ s.regionArgs, r ∈ gfd.regions := by
      cases s
      simp only [explicitRegsIn, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hexp
      exact hexp.1
    have hadt_args : adtTyArgsNoBorrowsList gfd.tyParams s.typeArgs = true := by
      cases s; simp only [adtTyArgsNoBorrows] at hadt; exact hadt
    have hargs_nb : (substGTyList θ s.typeArgs).hasBorrows = false :=
      adtTyArgsNoBorrowsList_hasBorrows hval s.typeArgs hadt_args
    let s' := substGAdtSpec θ s
    have hs'_rs : s'.regionArgs = s.regionArgs := by cases s; rfl
    have hs'_args : s'.typeArgs = substGTyList θ s.typeArgs := by cases s; rfl
    have hb : (LLBCSharp.Ty.adt s').hasBorrows = true := by
      have hne : s.regionArgs.isEmpty = false := by cases h : s.regionArgs <;> simp_all
      simp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, hs'_rs, hne]
      rfl
    have hfl : (LLBCSharp.Ty.adt s').flatMut = true := by
      simp [LLBCSharp.Ty.flatMut, LLBC.AdtSpec.flatMut_eq, hs'_args, hargs_nb]
    have hnr : (LLBCSharp.Ty.adt s').noRefInRef = true := rfl
    have hcr : ∀ r, (LLBCSharp.Ty.adt s').containsRegion r = s.regionArgs.contains r := by
      intro r
      have harg_cr : (substGTyList θ s.typeArgs).containsRegion r = false := by
        cases hc : (substGTyList θ s.typeArgs).containsRegion r
        · rfl
        · exfalso
          have hm := mem_allRegionsList_iff_containsRegion.mpr hc
          rw [allRegionsList_eq_nil_of_hasBorrows_false _ hargs_nb] at hm
          cases hm
      simp [LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion_eq, hs'_rs, hs'_args, harg_cr]
    have hfs : (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω)).FreshSym σ :=
      (taintAllNoPureShr_freshSym b _ σ).mpr (substGStateFanoutWith_freshSym false _ _ _ hfreshSym)
    have hv : substGVal θ (.symB σ (.adt s)) = .symB σ (.adt s') := by
      dsimp only [substGVal, substGValWith]
      have hb' : (substGTySym θ (.adt s)).hasBorrows = true := hb
      rw [hb']; rfl
    have hA : lowerFanoutAbsMap gfd.tyParams θ
        (fun r => ([], if s.regionArgs.contains r then [.projLoans σ (.adt s) [r]] else []))
        (fun _ => []) =
        fun r => if (LLBCSharp.Ty.adt s').containsRegion r then ([], [.projLoans σ (.adt s') [r]]) else ([], []) := by
      funext r
      rw [hcr r]
      dsimp only [lowerFanoutAbsMap]
      cases hun : unmapRegion gfd.tyParams θ r with
      | some pair =>
        rcases pair with ⟨tp', r_tp'⟩
        obtain ⟨htp', hnb', hreg', _⟩ := unmapRegion_some_mem hun
        have hc1 : r_tp' ∉ s.regionArgs := fun hm =>
          implicitRegion_not_in_regions hnodupRegs htp' hnb' hreg' (hexp_rs r_tp' hm)
        have hc2 : r ∉ s.regionArgs := fun hm => by
          rw [unmapRegion_explicit_none hval (hexp_rs r hm)] at hun
          cases hun
        simp [hc1, hc2]
      | none =>
        by_cases hc : r ∈ s.regionArgs
        · have hmap : (mapRegion gfd.tyParams θ r).contains r = true := by
            rw [mapRegion_explicit hnodupRegs hnone θ (hexp_rs r hc)]; simp
          have hcr_s' : (substGTySym θ (.adt s)).containsRegion r = true := by
            change (LLBCSharp.Ty.adt s').containsRegion r = true
            rw [hcr r]; exact List.contains_iff_mem.mpr hc
          simp only [hc, ↓reduceIte, List.contains_iff_mem, List.map_nil, List.append_nil,
            List.filterMap_cons, substGAbsProjAt?_projLoans hmap hcr_s', List.filterMap_nil]
          rfl
        · simp [hc]
    change LLBCSharp.ProjOutputDag _ (.adt s') _ _ _
    rw [hv, hA, lowerFanoutDagPipeMap_empty]
    exact .symProj hb hfl hfs rfl hnr

theorem projOutputGenList_subst_dag_fanout {gfd : GFunDecl} {θ : TySubst} (b : Bool)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none) :
    ∀ {Ω : GState} {τs : List GTy} {vs : List GVal}
      {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGenList gfd.tyParams Ω τs vs A P M →
      (∀ τ ∈ τs, tvarIn gfd.tyParams τ = true) →
      (∀ τ ∈ τs, explicitRegsIn gfd.regions τ = true) →
      (∀ τ ∈ τs, adtTyArgsNoBorrows gfd.tyParams τ = true) →
      (∀ τ ∈ τs, tvarSymProjOk gfd.tyParams θ τ = true) →
      LLBCSharp.ProjOutputDagList (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω))
        (τs.map (substGTySym θ)) (vs.map (substGVal θ))
        (lowerFanoutAbsMap gfd.tyParams θ A M)
        (lowerFanoutDagPipeMap gfd.tyParams θ P)
  | _, _, _, _, _, _, .nil, _, _, _, _ => by
    have hA : lowerFanoutAbsMap gfd.tyParams θ (fun _ => ([], [])) (fun _ => []) = fun _ => ([], []) := by
      funext ρ; dsimp only [lowerFanoutAbsMap]; cases unmapRegion gfd.tyParams θ ρ <;> rfl
    rw [hA, lowerFanoutDagPipeMap_empty]
    exact .nil
  | Ω, _, _, _, _, _, .cons (τ := τ) (τs := τs) (v := v) (vs := vs)
      (A_h := Ah) (A_t := At) (P_h := Ph) (P_t := Pt) (M_h := Mh) (M_t := Mt)
      hh ht hdisj, htvar, hexp, hadt, hsym => by
    have dh := projOutputGen_subst_dag_fanout b hval hnd_id hnodupRegs hnone hh
      (htvar τ List.mem_cons_self) (hexp τ List.mem_cons_self)
      (hadt τ List.mem_cons_self) (hsym τ List.mem_cons_self)
    have dt := projOutputGenList_subst_dag_fanout b hval hnd_id hnodupRegs hnone ht
      (fun x hx => htvar x (List.mem_cons_of_mem _ hx))
      (fun x hx => hexp x (List.mem_cons_of_mem _ hx))
      (fun x hx => hadt x (List.mem_cons_of_mem _ hx))
      (fun x hx => hsym x (List.mem_cons_of_mem _ hx))
    obtain ⟨hA0, _, hM0⟩ := projOutputGen_regions_meta hh (hexp τ List.mem_cons_self)
    obtain ⟨hA1, _, hM1⟩ := projOutputGenList_regions_meta ht
      (fun x hx => hexp x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons]
    rw [lowerFanoutAbsMap_append hnodupRegs hnone hA0 hA1 hM0 hM1, lowerFanoutDagPipeMap_append]
    refine .cons dh dt ?_
    refine ⟨fun σ h => ?_, fun ℓ h => ?_⟩
    · have h' : v.containsSym σ = true ∨ GAbsMap.containsSym Ah Ph Mh σ := by
        rcases h with h_v | h_a | h_p
        · dsimp only [substGVal] at h_v; rw [substGValWith_containsSym] at h_v; exact Or.inl h_v
        · rcases lowerFanoutAbsMap_containsSym h_a with ⟨r, hr⟩
          exact Or.inr ⟨r, hr.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))⟩
        · rcases lowerFanoutDagPipeMap_containsSym h_p with ⟨r, hr⟩
          exact Or.inr ⟨r, Or.inr (Or.inr (Or.inl hr))⟩
      obtain ⟨hvs, ha1⟩ := hdisj.2 σ h'
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.any_map, Function.comp_def]; dsimp only [substGVal]
        simpa [substGValWith_containsSym] using hvs
      · intro hc; rcases lowerFanoutAbsMap_containsSym hc with ⟨r, hr⟩
        exact ha1 ⟨r, hr.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))⟩
      · intro hc; rcases lowerFanoutDagPipeMap_containsSym hc with ⟨r, hr⟩
        exact ha1 ⟨r, Or.inr (Or.inr (Or.inl hr))⟩
    · have h' : v.containsLoan ℓ = true ∨ GAbsMap.containsLoan Ah Ph Mh ℓ := by
        rcases h with h_v | h_a | h_p
        · rw [substGVal_containsLoan] at h_v; exact Or.inl h_v
        · rcases lowerFanoutAbsMap_containsLoan h_a with ⟨r, hr⟩
          exact Or.inr ⟨r, hr.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))⟩
        · rcases lowerFanoutDagPipeMap_containsLoan h_p with ⟨r, hr⟩
          exact Or.inr ⟨r, Or.inr (Or.inr (Or.inl hr))⟩
      obtain ⟨hvs, ha1⟩ := hdisj.1 ℓ h'
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.any_map, Function.comp_def, substGVal_containsLoan]; exact hvs
      · intro hc; rcases lowerFanoutAbsMap_containsLoan hc with ⟨r, hr⟩
        exact ha1 ⟨r, hr.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))⟩
      · intro hc; rcases lowerFanoutDagPipeMap_containsLoan hc with ⟨r, hr⟩
        exact ha1 ⟨r, Or.inr (Or.inr (Or.inl hr))⟩

theorem initExternGen_subst_dag_fanout {gfd : GFunDecl} {θ : TySubst} (b : Bool)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none) :
    ∀ {Ω : GState} {τ : GTy}
      {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj},
      InitExternGen gfd.tyParams Ω τ A P M →
      tvarIn gfd.tyParams τ = true →
      explicitRegsIn gfd.regions τ = true →
      adtTyArgsNoBorrows gfd.tyParams τ = true →
      tvarSymProjOk gfd.tyParams θ τ = true →
      LLBCSharp.InitExternDag (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω))
        (substGTySym θ τ)
        (lowerFanoutAbsMap gfd.tyParams θ A M)
        (lowerFanoutDagPipeMap gfd.tyParams θ P)
  | Ω, _, _, _, _, .symbolic (τ := τ) hnoBor, _, _, _, _ => by
    have hnb : (substGTySym θ τ).hasBorrows = false := substGTySym_hasBorrows_false_multi hval hnoBor
    have hA : lowerFanoutAbsMap gfd.tyParams θ (fun _ => ([], [])) (fun _ => []) = fun _ => ([], []) := by
      funext ρ; dsimp only [lowerFanoutAbsMap]; cases unmapRegion gfd.tyParams θ ρ <;> rfl
    rw [hA, lowerFanoutDagPipeMap_empty]
    exact .symbolic hnb
  | Ω, _, _, _, _, .pair (A₀ := A₀) (A₁ := A₁) (P₀ := P₀) (P₁ := P₁)
      (M₀ := M₀) (M₁ := M₁) h₀ h₁ hdisjLoan hdisjSym, htvar, hexp, hadt, hsym => by
    simp only [tvarIn, Bool.and_eq_true] at htvar
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    simp only [adtTyArgsNoBorrows, Bool.and_eq_true] at hadt
    simp only [tvarSymProjOk, Bool.and_eq_true] at hsym
    have d₀ := initExternGen_subst_dag_fanout b hval hnd_id hnodupRegs hnone h₀
      htvar.1 hexp.1 hadt.1 hsym.1
    have d₁ := initExternGen_subst_dag_fanout b hval hnd_id hnodupRegs hnone h₁
      htvar.2 hexp.2 hadt.2 hsym.2
    obtain ⟨hA0, _, hM0⟩ := initExternGen_regions_meta h₀ hexp.1
    obtain ⟨hA1, _, hM1⟩ := initExternGen_regions_meta h₁ hexp.2
    rw [lowerFanoutAbsMap_append hnodupRegs hnone hA0 hA1 hM0 hM1, lowerFanoutDagPipeMap_append]
    refine .pair d₀ d₁ ?_ ?_
    · intro ℓ h
      have h' : GAbsMap.containsLoan A₀ P₀ M₀ ℓ := by
        rcases h with h_a | h_p
        · rcases lowerFanoutAbsMap_containsLoan h_a with ⟨r, hr⟩
          exact ⟨r, hr.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))⟩
        · rcases lowerFanoutDagPipeMap_containsLoan h_p with ⟨r, hr⟩
          exact ⟨r, Or.inr (Or.inr (Or.inl hr))⟩
      have ha1 := hdisjLoan ℓ h'
      refine ⟨?_, ?_⟩
      · intro hc; rcases lowerFanoutAbsMap_containsLoan hc with ⟨r, hr⟩
        exact ha1 ⟨r, hr.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))⟩
      · intro hc; rcases lowerFanoutDagPipeMap_containsLoan hc with ⟨r, hr⟩
        exact ha1 ⟨r, Or.inr (Or.inr (Or.inl hr))⟩
    · intro σ h
      have h' : GAbsMap.containsSym A₀ P₀ M₀ σ := by
        rcases h with h_a | h_p
        · rcases lowerFanoutAbsMap_containsSym h_a with ⟨r, hr⟩
          exact ⟨r, hr.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))⟩
        · rcases lowerFanoutDagPipeMap_containsSym h_p with ⟨r, hr⟩
          exact ⟨r, Or.inr (Or.inr (Or.inl hr))⟩
      have ha1 := hdisjSym σ h'
      refine ⟨?_, ?_⟩
      · intro hc; rcases lowerFanoutAbsMap_containsSym hc with ⟨r, hr⟩
        exact ha1 ⟨r, hr.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))⟩
      · intro hc; rcases lowerFanoutDagPipeMap_containsSym hc with ⟨r, hr⟩
        exact ha1 ⟨r, Or.inr (Or.inr (Or.inl hr))⟩
  | Ω, _, _, _, _, .shared (ρ := ρ) (τ := τ) (ℓ := ℓ) hnoBor hfreshLoan, _, hexp, _, _ => by
    have hρ : ρ ∈ gfd.regions := by
      simp only [explicitRegsIn, Bool.and_eq_true, List.contains_iff_mem] at hexp; exact hexp.1
    have hnb : (substGTySym θ τ).hasBorrows = false := substGTySym_hasBorrows_false_multi hval hnoBor
    have hfl : (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω)).FreshLoan ℓ :=
      (taintAllNoPureShr_freshLoan b _ ℓ).mpr
        (substGStateFanoutWith_freshLoan false _ _ _ (fun h => by cases h) hfreshLoan)
    have hA : lowerFanoutAbsMap gfd.tyParams θ
        (fun r => (if r == ρ then [.borrowShr ℓ τ] else [], [])) (fun _ => []) =
        fun ρ' => if ρ' == ρ then ([.borrowShr ℓ (substGTySym θ τ)], []) else ([], []) := by
      funext r
      dsimp only [lowerFanoutAbsMap]
      cases hun : unmapRegion gfd.tyParams θ r with
      | some pair =>
        rcases pair with ⟨tp', r_tp'⟩
        obtain ⟨htp', hnb', hreg', _⟩ := unmapRegion_some_mem hun
        have hne : (r_tp' == ρ) = false :=
          beq_false_of_ne (fun h => implicitRegion_not_in_regions hnodupRegs htp' hnb' hreg' (h ▸ hρ))
        have hne_r : (r == ρ) = false := beq_false_of_ne (fun h => by
          rw [h, unmapRegion_explicit_none hval hρ] at hun; cases hun)
        simp [hne, hne_r]
      | none =>
        by_cases hr : r == ρ <;> simp [hr, substGVal, substGValWith]
    rw [hA, lowerFanoutDagPipeMap_empty]
    exact .shared hnb hfl
  | Ω, _, _, _, _, .mutPlain (ρ := ρ) (τ := τ) (ℓ := ℓ) hnoBor hfreshLoan, _, hexp, _, _ => by
    have hρ : ρ ∈ gfd.regions := by
      simp only [explicitRegsIn, Bool.and_eq_true, List.contains_iff_mem] at hexp; exact hexp.1
    have hnb : (substGTySym θ τ).hasBorrows = false := substGTySym_hasBorrows_false_multi hval hnoBor
    have hfl : (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω)).FreshLoan ℓ :=
      (taintAllNoPureShr_freshLoan b _ ℓ).mpr
        (substGStateFanoutWith_freshLoan false _ _ _ (fun h => by cases h) hfreshLoan)
    have hA : lowerFanoutAbsMap gfd.tyParams θ
        (fun r => (if r == ρ then [.borrowMut ℓ (.ignored τ)] else [], [])) (fun _ => []) =
        fun ρ' => if ρ' == ρ then ([.borrowMut ℓ (.ignored (substGTySym θ τ))], []) else ([], []) := by
      funext r
      dsimp only [lowerFanoutAbsMap]
      cases hun : unmapRegion gfd.tyParams θ r with
      | some pair =>
        rcases pair with ⟨tp', r_tp'⟩
        obtain ⟨htp', hnb', hreg', _⟩ := unmapRegion_some_mem hun
        have hne : (r_tp' == ρ) = false :=
          beq_false_of_ne (fun h => implicitRegion_not_in_regions hnodupRegs htp' hnb' hreg' (h ▸ hρ))
        have hne_r : (r == ρ) = false := beq_false_of_ne (fun h => by
          rw [h, unmapRegion_explicit_none hval hρ] at hun; cases hun)
        simp [hne, hne_r]
      | none =>
        by_cases hr : r == ρ <;> simp [hr, substGVal, substGValWith]
    rw [hA, lowerFanoutDagPipeMap_empty]
    exact .mut hnb hfl
  | Ω, _, _, _, _, .mutNestedTvar (ρ := ρ) (tp := tp) (r_tp := r_tp)
      (ℓ_ext := ℓ_ext) (σ_ext := σ_ext) htp hnb hreg hnoSelf hfreshLoan hfreshSym,
      _, hexp, _, _ => by
    have hρ : ρ ∈ gfd.regions := by
      simp only [explicitRegsIn, Bool.and_eq_true, List.contains_iff_mem] at hexp; exact hexp.1
    have hfl : (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω)).FreshLoan ℓ_ext :=
      (taintAllNoPureShr_freshLoan b _ ℓ_ext).mpr
        (substGStateFanoutWith_freshLoan false _ _ _ (fun h => by cases h) hfreshLoan)
    have hfs : (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω)).FreshSym σ_ext :=
      (taintAllNoPureShr_freshSym b _ σ_ext).mpr (substGStateFanoutWith_freshSym false _ _ _ hfreshSym)
    let τ' := LLBCSharp.toSymbolicTy (θ tp.id)
    have hτ' : substGTySym θ (.tvar tp.id) = τ' := rfl
    have hmap_r : mapRegion gfd.tyParams θ r_tp = τ'.allRegions :=
      mapRegion_implicit hnodupRegs hnone θ htp hreg
    cases hbor : τ'.hasBorrows with
    | false =>
      have hregs_nil : τ'.allRegions = [] := allRegions_eq_nil_of_hasBorrows_false hbor
      have hA : lowerFanoutAbsMap gfd.tyParams θ
          (fun r => (if r == ρ then [.borrowMut ℓ_ext (.ignored (.tvar tp.id))] else [], []))
          (fun r => if r == r_tp then [.projBorrows σ_ext (.tvar tp.id) [r_tp]] else []) =
          fun r => if r == ρ then ([.borrowMut ℓ_ext (.ignored τ')], []) else ([], []) := by
        funext r
        dsimp only [lowerFanoutAbsMap]
        cases hun : unmapRegion gfd.tyParams θ r with
        | some pair =>
          rcases pair with ⟨tp', r_tp'⟩
          obtain ⟨htp', hnb', hreg', hr_mem⟩ := unmapRegion_some_mem hun
          have hne_ρ : (r_tp' == ρ) = false :=
            beq_false_of_ne (fun h => implicitRegion_not_in_regions hnodupRegs htp' hnb' hreg' (h ▸ hρ))
          have hne_id : tp' ≠ tp := fun h => by
            rw [h] at hr_mem; rw [hregs_nil] at hr_mem; cases hr_mem
          have hne_rtp : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
            hne_id (implicitRegion_unique hnodupRegs hnone htp' (h ▸ hreg') htp hreg))
          have hne_r : (r == ρ) = false := beq_false_of_ne (fun h => by
            rw [h, unmapRegion_explicit_none hval hρ] at hun; cases hun)
          simp [hne_ρ, hne_rtp, hne_r]
        | none =>
          have hnil : ([r_tp] : List LLBC.RegionVar).flatMap (mapRegion gfd.tyParams θ) = [] := by
            simp [hmap_r, hregs_nil]
          by_cases hrr : r == r_tp <;> by_cases hrρ : r == ρ <;>
            simp [hrr, hrρ, substGAbsProjAt?, hnil, substGVal, substGValWith, hτ']
      have hP : lowerFanoutDagPipeMap gfd.tyParams θ
          (fun r => if r == r_tp then [.pendingProjLoans ℓ_ext (.tvar tp.id) [r_tp]] else []) =
          fun _ => [] := by
        funext r
        dsimp only [lowerFanoutDagPipeMap]
        cases hun : unmapRegion gfd.tyParams θ r with
        | some pair =>
          rcases pair with ⟨tp', r_tp'⟩
          obtain ⟨htp', hnb', hreg', hr_mem⟩ := unmapRegion_some_mem hun
          have hne_id : tp' ≠ tp := fun h => by
            rw [h] at hr_mem; rw [hregs_nil] at hr_mem; cases hr_mem
          have hne_rtp : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
            hne_id (implicitRegion_unique hnodupRegs hnone htp' (h ▸ hreg') htp hreg))
          simp [hne_rtp]
        | none =>
          have hnil : ([r_tp] : List LLBC.RegionVar).flatMap (mapRegion gfd.tyParams θ) = [] := by
            simp [hmap_r, hregs_nil]
          by_cases hrr : r == r_tp <;> simp [hrr, substGAbsProjAt?, hnil]
      change LLBCSharp.InitExternDag _ (.refMut ρ τ') _ _
      rw [hA, hP]
      exact .mut hbor hfl
    | true =>
      have hfm : τ'.flatMut = true := (hval tp htp).2.1
      have hshape : τ'.nestedMutShapeOk = true := LLBCSharp.Ty.flatMut_imp_nestedMutShapeOk hfm
      have hnr : τ'.noRefInRef = true := (hval tp htp).1
      have hnoSelf' : τ'.containsRegion ρ = false := by
        rw [Bool.eq_false_iff]; intro hm
        exact (hval tp htp).2.2.2.2.2.2.2.2.2.1 ρ (mem_allRegions_iff_containsRegion.mpr hm) hρ
      have hA : lowerFanoutAbsMap gfd.tyParams θ
          (fun r => (if r == ρ then [.borrowMut ℓ_ext (.ignored (.tvar tp.id))] else [], []))
          (fun r => if r == r_tp then [.projBorrows σ_ext (.tvar tp.id) [r_tp]] else []) =
          fun r => (if r == ρ then [.borrowMut ℓ_ext (.ignored τ')] else [],
                    if τ'.containsRegion r then [.projBorrows σ_ext τ' [r]] else []) := by
        funext r
        dsimp only [lowerFanoutAbsMap]
        cases hcr : τ'.containsRegion r
        · have hnot : r ∉ τ'.allRegions := fun hm =>
            Bool.noConfusion ((mem_allRegions_iff_containsRegion.mp hm).symm.trans hcr)
          cases hun : unmapRegion gfd.tyParams θ r with
          | some pair =>
            rcases pair with ⟨tp', r_tp'⟩
            obtain ⟨htp', hnb', hreg', hr_mem⟩ := unmapRegion_some_mem hun
            have hne_id : tp' ≠ tp := fun h => by rw [h] at hr_mem; exact hnot hr_mem
            have hne_rtp : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
              hne_id (implicitRegion_unique hnodupRegs hnone htp' (h ▸ hreg') htp hreg))
            have hne_ρ : (r_tp' == ρ) = false :=
              beq_false_of_ne (fun h => implicitRegion_not_in_regions hnodupRegs htp' hnb' hreg' (h ▸ hρ))
            have hne_r : (r == ρ) = false := beq_false_of_ne (fun h => by
              rw [h, unmapRegion_explicit_none hval hρ] at hun; cases hun)
            simp [hne_ρ, hne_rtp, hne_r]
          | none =>
            by_cases hrr : r == r_tp <;> by_cases hrρ : r == ρ <;>
              simp [hrr, hrρ, substGAbsProjAt?, hmap_r, hτ', hcr,
                substGVal, substGValWith]
        · have hm : r ∈ τ'.allRegions := mem_allRegions_iff_containsRegion.mpr hcr
          have hun := unmapRegion_implicit_eq hval hnd_id htp hnb hreg hm
          have hne_r : (r == ρ) = false := beq_false_of_ne (fun h =>
            (hval tp htp).2.2.2.2.2.2.2.2.2.1 r hm (h ▸ hρ))
          have hne_rtp : (r_tp == ρ) = false := beq_false_of_ne hnoSelf
          have hcont_all : (mapRegion gfd.tyParams θ r_tp).contains r = true := by
            rw [hmap_r]; exact List.contains_iff_mem.mpr hm
          rw [hun]
          simp only [hne_rtp, hne_r, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
            substGVal, List.nil_append, List.map_nil, List.filterMap_cons,
            substGAbsProjAt?_projBorrows hcont_all (by rw [hτ']; exact hcr), List.filterMap_nil]
          simp [hτ']
      have hP : lowerFanoutDagPipeMap gfd.tyParams θ
          (fun r => if r == r_tp then [.pendingProjLoans ℓ_ext (.tvar tp.id) [r_tp]] else []) =
          fun r => if τ'.containsRegion r then [.pendingProjLoans ℓ_ext τ' [r]] else [] := by
        funext r
        dsimp only [lowerFanoutDagPipeMap]
        cases hcr : τ'.containsRegion r
        · have hnot : r ∉ τ'.allRegions := fun hm =>
            Bool.noConfusion ((mem_allRegions_iff_containsRegion.mp hm).symm.trans hcr)
          cases hun : unmapRegion gfd.tyParams θ r with
          | some pair =>
            rcases pair with ⟨tp', r_tp'⟩
            obtain ⟨htp', hnb', hreg', hr_mem⟩ := unmapRegion_some_mem hun
            have hne_id : tp' ≠ tp := fun h => by rw [h] at hr_mem; exact hnot hr_mem
            have hne_rtp : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
              hne_id (implicitRegion_unique hnodupRegs hnone htp' (h ▸ hreg') htp hreg))
            simp [hne_rtp]
          | none =>
            by_cases hrr : r == r_tp <;>
              simp [hrr, substGAbsProjAt?, hmap_r, hτ', hcr]
        · have hm : r ∈ τ'.allRegions := mem_allRegions_iff_containsRegion.mpr hcr
          have hun := unmapRegion_implicit_eq hval hnd_id htp hnb hreg hm
          have hcont_all : (mapRegion gfd.tyParams θ r_tp).contains r = true := by
            rw [hmap_r]; exact List.contains_iff_mem.mpr hm
          rw [hun]
          simp only [beq_self_eq_true, ↓reduceIte, List.filterMap_cons,
            substGAbsProjAt?_pendingProjLoans hcont_all (by rw [hτ']; exact hcr),
            List.filterMap_nil]; rfl
      change LLBCSharp.InitExternDag _ (.refMut ρ τ') _ _
      rw [hA, hP]
      exact .refMutNested hbor hshape hnoSelf' hfl hfs hnr
  | Ω, _, _, _, _, .symProjTvar (tp := tp) (r_tp := r_tp) (σ_ext := σ_ext) htp hnb hreg hfreshSym,
      _, _, _, hsym => by
    have hfs : (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω)).FreshSym σ_ext :=
      (taintAllNoPureShr_freshSym b _ σ_ext).mpr (substGStateFanoutWith_freshSym false _ _ _ hfreshSym)
    let τ' := LLBCSharp.toSymbolicTy (θ tp.id)
    have hτ' : substGTySym θ (.tvar tp.id) = τ' := rfl
    have hmap_r : mapRegion gfd.tyParams θ r_tp = τ'.allRegions :=
      mapRegion_implicit hnodupRegs hnone θ htp hreg
    cases hbor : τ'.hasBorrows with
    | false =>
      have hregs_nil : τ'.allRegions = [] := allRegions_eq_nil_of_hasBorrows_false hbor
      have hA : lowerFanoutAbsMap gfd.tyParams θ (fun _ => ([], []))
          (fun r => if r == r_tp then [.projBorrows σ_ext (.tvar tp.id) [r_tp]] else []) =
          fun _ => ([], []) := by
        funext r
        dsimp only [lowerFanoutAbsMap]
        cases hun : unmapRegion gfd.tyParams θ r with
        | some pair =>
          rcases pair with ⟨tp', r_tp'⟩
          obtain ⟨htp', hnb', hreg', hr_mem⟩ := unmapRegion_some_mem hun
          have hne_id : tp' ≠ tp := fun h => by
            rw [h] at hr_mem; rw [hregs_nil] at hr_mem; cases hr_mem
          have hne_rtp : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
            hne_id (implicitRegion_unique hnodupRegs hnone htp' (h ▸ hreg') htp hreg))
          simp [hne_rtp]
        | none =>
          have hnil : ([r_tp] : List LLBC.RegionVar).flatMap (mapRegion gfd.tyParams θ) = [] := by
            simp [hmap_r, hregs_nil]
          by_cases hrr : r == r_tp <;> simp [hrr, substGAbsProjAt?, hnil]
      change LLBCSharp.InitExternDag _ τ' _ _
      rw [hA, lowerFanoutDagPipeMap_empty]
      exact .symbolic hbor
    | true =>
      have hhead : τ'.isSymProjHeadDag = true := tvarSymProjOk_elim hnd_id htp hnb hsym hbor
      have hfm : τ'.flatMut = true := (hval tp htp).2.1
      have hnr : τ'.noRefInRef = true := (hval tp htp).1
      have hA : lowerFanoutAbsMap gfd.tyParams θ (fun _ => ([], []))
          (fun r => if r == r_tp then [.projBorrows σ_ext (.tvar tp.id) [r_tp]] else []) =
          fun r => if τ'.containsRegion r then ([], [.projBorrows σ_ext τ' [r]]) else ([], []) := by
        funext r
        dsimp only [lowerFanoutAbsMap]
        cases hcr : τ'.containsRegion r
        · have hnot : r ∉ τ'.allRegions := fun hm =>
            Bool.noConfusion ((mem_allRegions_iff_containsRegion.mp hm).symm.trans hcr)
          cases hun : unmapRegion gfd.tyParams θ r with
          | some pair =>
            rcases pair with ⟨tp', r_tp'⟩
            obtain ⟨htp', hnb', hreg', hr_mem⟩ := unmapRegion_some_mem hun
            have hne_id : tp' ≠ tp := fun h => by rw [h] at hr_mem; exact hnot hr_mem
            have hne_rtp : (r_tp' == r_tp) = false := beq_false_of_ne (fun h =>
              hne_id (implicitRegion_unique hnodupRegs hnone htp' (h ▸ hreg') htp hreg))
            simp [hne_rtp]
          | none =>
            by_cases hrr : r == r_tp <;>
              simp [hrr, substGAbsProjAt?, hmap_r, hτ', hcr]
        · have hm : r ∈ τ'.allRegions := mem_allRegions_iff_containsRegion.mpr hcr
          have hun := unmapRegion_implicit_eq hval hnd_id htp hnb hreg hm
          have hcont_all : (mapRegion gfd.tyParams θ r_tp).contains r = true := by
            rw [hmap_r]; exact List.contains_iff_mem.mpr hm
          rw [hun]
          simp only [beq_self_eq_true, ↓reduceIte, List.map_nil, List.nil_append,
            List.filterMap_cons, substGAbsProjAt?_projBorrows hcont_all (by rw [hτ']; exact hcr),
            List.filterMap_nil]; rfl
      change LLBCSharp.InitExternDag _ τ' _ _
      rw [hA, lowerFanoutDagPipeMap_empty]
      exact .symProj hbor hfm hfs hhead hnr
  | Ω, _, _, _, _, .symProjAdt (s := s) (σ_ext := σ_ext) hbor hregs hfreshSym,
      htvar, hexp, hadt, _ => by
    have htv_args : tvarInList gfd.tyParams s.typeArgs = true := by
      cases s; simp only [tvarIn] at htvar; exact htvar
    have hexp_rs : ∀ r ∈ s.regionArgs, r ∈ gfd.regions := by
      cases s
      simp only [explicitRegsIn, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hexp
      exact hexp.1
    have hadt_args : adtTyArgsNoBorrowsList gfd.tyParams s.typeArgs = true := by
      cases s; simp only [adtTyArgsNoBorrows] at hadt; exact hadt
    have hargs_nb : (substGTyList θ s.typeArgs).hasBorrows = false :=
      adtTyArgsNoBorrowsList_hasBorrows hval s.typeArgs hadt_args
    let s' := substGAdtSpec θ s
    have hs'_rs : s'.regionArgs = s.regionArgs := by cases s; rfl
    have hs'_args : s'.typeArgs = substGTyList θ s.typeArgs := by cases s; rfl
    have hb : (LLBCSharp.Ty.adt s').hasBorrows = true := by
      have hne : s.regionArgs.isEmpty = false := by cases h : s.regionArgs <;> simp_all
      simp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, hs'_rs, hne]
      rfl
    have hfl : (LLBCSharp.Ty.adt s').flatMut = true := by
      simp [LLBCSharp.Ty.flatMut, LLBC.AdtSpec.flatMut_eq, hs'_args, hargs_nb]
    have hnr : (LLBCSharp.Ty.adt s').noRefInRef = true := rfl
    have hcr : ∀ r, (LLBCSharp.Ty.adt s').containsRegion r = s.regionArgs.contains r := by
      intro r
      have harg_cr : (substGTyList θ s.typeArgs).containsRegion r = false := by
        cases hc : (substGTyList θ s.typeArgs).containsRegion r
        · rfl
        · exfalso
          have hm := mem_allRegionsList_iff_containsRegion.mpr hc
          rw [allRegionsList_eq_nil_of_hasBorrows_false _ hargs_nb] at hm
          cases hm
      simp [LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion_eq, hs'_rs, hs'_args, harg_cr]
    have hfs : (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω)).FreshSym σ_ext :=
      (taintAllNoPureShr_freshSym b _ σ_ext).mpr (substGStateFanoutWith_freshSym false _ _ _ hfreshSym)
    have hA : lowerFanoutAbsMap gfd.tyParams θ
        (fun r => ([], if s.regionArgs.contains r then [.projBorrows σ_ext (.adt s) [r]] else []))
        (fun _ => []) =
        fun r => if (LLBCSharp.Ty.adt s').containsRegion r then ([], [.projBorrows σ_ext (.adt s') [r]]) else ([], []) := by
      funext r
      rw [hcr r]
      dsimp only [lowerFanoutAbsMap]
      cases hun : unmapRegion gfd.tyParams θ r with
      | some pair =>
        rcases pair with ⟨tp', r_tp'⟩
        obtain ⟨htp', hnb', hreg', _⟩ := unmapRegion_some_mem hun
        have hc1 : r_tp' ∉ s.regionArgs := fun hm =>
          implicitRegion_not_in_regions hnodupRegs htp' hnb' hreg' (hexp_rs r_tp' hm)
        have hc2 : r ∉ s.regionArgs := fun hm => by
          rw [unmapRegion_explicit_none hval (hexp_rs r hm)] at hun
          cases hun
        simp [hc1, hc2]
      | none =>
        by_cases hc : r ∈ s.regionArgs
        · have hmap : (mapRegion gfd.tyParams θ r).contains r = true := by
            rw [mapRegion_explicit hnodupRegs hnone θ (hexp_rs r hc)]; simp
          have hcr_s' : (substGTySym θ (.adt s)).containsRegion r = true := by
            change (LLBCSharp.Ty.adt s').containsRegion r = true
            rw [hcr r]; exact List.contains_iff_mem.mpr hc
          simp only [hc, ↓reduceIte, List.contains_iff_mem, List.map_nil, List.append_nil,
            List.filterMap_cons, substGAbsProjAt?_projBorrows hmap hcr_s', List.filterMap_nil]
          rfl
        · simp [hc]
    change LLBCSharp.InitExternDag _ (.adt s') _ _
    rw [hA, lowerFanoutDagPipeMap_empty]
    exact .symProj hb hfl hfs rfl hnr

theorem initExternGenList_subst_dag_fanout {gfd : GFunDecl} {θ : TySubst} (b : Bool)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none) :
    ∀ {Ω : GState} {τs : List GTy}
      {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj},
      InitExternGenList gfd.tyParams Ω τs A P M →
      (∀ τ ∈ τs, tvarIn gfd.tyParams τ = true) →
      (∀ τ ∈ τs, explicitRegsIn gfd.regions τ = true) →
      (∀ τ ∈ τs, adtTyArgsNoBorrows gfd.tyParams τ = true) →
      (∀ τ ∈ τs, tvarSymProjOk gfd.tyParams θ τ = true) →
      LLBCSharp.InitExternDagList (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω))
        (τs.map (substGTySym θ))
        (lowerFanoutAbsMap gfd.tyParams θ A M)
        (lowerFanoutDagPipeMap gfd.tyParams θ P)
  | _, _, _, _, _, .nil, _, _, _, _ => by
    have hA : lowerFanoutAbsMap gfd.tyParams θ (fun _ => ([], [])) (fun _ => []) = fun _ => ([], []) := by
      funext ρ; dsimp only [lowerFanoutAbsMap]; cases unmapRegion gfd.tyParams θ ρ <;> rfl
    rw [hA, lowerFanoutDagPipeMap_empty]
    exact .nil
  | Ω, _, _, _, _, .cons (τ := τ) (τs := τs)
      (A_h := Ah) (A_t := At) (P_h := Ph) (P_t := Pt) (M_h := Mh) (M_t := Mt)
      hh ht hdisjLoan hdisjSym, htvar, hexp, hadt, hsym => by
    have dh := initExternGen_subst_dag_fanout b hval hnd_id hnodupRegs hnone hh
      (htvar τ List.mem_cons_self) (hexp τ List.mem_cons_self)
      (hadt τ List.mem_cons_self) (hsym τ List.mem_cons_self)
    have dt := initExternGenList_subst_dag_fanout b hval hnd_id hnodupRegs hnone ht
      (fun x hx => htvar x (List.mem_cons_of_mem _ hx))
      (fun x hx => hexp x (List.mem_cons_of_mem _ hx))
      (fun x hx => hadt x (List.mem_cons_of_mem _ hx))
      (fun x hx => hsym x (List.mem_cons_of_mem _ hx))
    obtain ⟨hA0, _, hM0⟩ := initExternGen_regions_meta hh (hexp τ List.mem_cons_self)
    obtain ⟨hA1, _, hM1⟩ := initExternGenList_regions_meta ht
      (fun x hx => hexp x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons]
    rw [lowerFanoutAbsMap_append hnodupRegs hnone hA0 hA1 hM0 hM1, lowerFanoutDagPipeMap_append]
    refine .cons dh dt ?_ ?_
    · intro ℓ h
      have h' : GAbsMap.containsLoan Ah Ph Mh ℓ := by
        rcases h with h_a | h_p
        · rcases lowerFanoutAbsMap_containsLoan h_a with ⟨r, hr⟩
          exact ⟨r, hr.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))⟩
        · rcases lowerFanoutDagPipeMap_containsLoan h_p with ⟨r, hr⟩
          exact ⟨r, Or.inr (Or.inr (Or.inl hr))⟩
      have ha1 := hdisjLoan ℓ h'
      refine ⟨?_, ?_⟩
      · intro hc; rcases lowerFanoutAbsMap_containsLoan hc with ⟨r, hr⟩
        exact ha1 ⟨r, hr.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))⟩
      · intro hc; rcases lowerFanoutDagPipeMap_containsLoan hc with ⟨r, hr⟩
        exact ha1 ⟨r, Or.inr (Or.inr (Or.inl hr))⟩
    · intro σ h
      have h' : GAbsMap.containsSym Ah Ph Mh σ := by
        rcases h with h_a | h_p
        · rcases lowerFanoutAbsMap_containsSym h_a with ⟨r, hr⟩
          exact ⟨r, hr.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))⟩
        · rcases lowerFanoutDagPipeMap_containsSym h_p with ⟨r, hr⟩
          exact ⟨r, Or.inr (Or.inr (Or.inl hr))⟩
      have ha1 := hdisjSym σ h'
      refine ⟨?_, ?_⟩
      · intro hc; rcases lowerFanoutAbsMap_containsSym hc with ⟨r, hr⟩
        exact ha1 ⟨r, hr.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))⟩
      · intro hc; rcases lowerFanoutDagPipeMap_containsSym hc with ⟨r, hr⟩
        exact ha1 ⟨r, Or.inr (Or.inr (Or.inl hr))⟩


end SubstInitFinalDagFanout

end LeanDev.LLBCSharp.Generic
