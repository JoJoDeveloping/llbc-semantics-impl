import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedDriver
import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedExpandLift

/-!
# Stage 1b Nested Lifting of Sum Symbol-Expansion (`StmtSoundNestedExpandSum`)

Proves `ownStateNested_expandSymSum` and `expandSymSum_nested_sound` (discharging
`ExpandSymSumNestedSoundProp` for any `CtxWF` ensuring `loanChildSlot?` targets `.childOut`)
directly over `OwnStateNested`, `OwnStateNestedBaseFrameAt`, and `NestedReorgBaseWF`.

Handles arbitrary tail shapes (`A.waitsOn` and `A.pendingProjLoansData`) unconditionally.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

/-! ## Section 1: Pure `NestedReorgBaseWF`, `ExtSymCtxPin`, & Pending Helpers -/

section ExpandSumHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private def expandSumProjStep_es (isLeft : Bool) (σ σ_new : SymId) : AbsProj → List AbsProj
  | .projLoans σ' (.sum τ₀' τ₁') R =>
    let sub := if isLeft then τ₀' else τ₁'
    if σ' == σ then
      if Ty.containsAnyRegion R sub then [.projLoans σ_new sub R] else []
    else [.projLoans σ' (.sum τ₀' τ₁') R]
  | p => [p]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem expandSumProjStep_es_eq (isLeft : Bool) (σ σ_new : SymId) (τ₀ τ₁ : Ty) :
    expandSumProjStep_es isLeft σ σ_new =
      if isLeft then AbsProj.expandSymSumLeft σ σ_new τ₀ else AbsProj.expandSymSumRight σ σ_new τ₁ := by
  funext p; cases isLeft <;> cases p with
  | projLoans s t R =>
    cases t <;> simp [expandSumProjStep_es, AbsProj.expandSymSumLeft, AbsProj.expandSymSumRight]
  | _ => rfl

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProj_expandSumStep_isPending {isLeft : Bool} {σ σ_new : SymId} (p : AbsProj)
    (hp : p.isPending = Bool.false) :
    ∀ q ∈ expandSumProjStep_es isLeft σ σ_new p, q.isPending = Bool.false := by
  intro q hq
  cases p with
  | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
  | projBorrows _ _ _ =>
    simp only [expandSumProjStep_es, List.mem_singleton] at hq; subst hq; rfl
  | projLoans s t R =>
    cases t <;> simp only [expandSumProjStep_es] at hq
    case sum a b =>
      by_cases hs : (s == σ) = true
      · simp only [hs, ↓reduceIte] at hq
        by_cases hreg : Ty.containsAnyRegion R (if isLeft then a else b) = true
        · simp only [hreg, ↓reduceIte, List.mem_singleton] at hq; subst hq; rfl
        · simp [hreg] at hq
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hq; subst hq; rfl
    all_goals (simp only [List.mem_singleton] at hq; subst hq; rfl)

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProj_expandSumStep_pending_loans_only (isLeft : Bool) (σ σ_new : SymId) :
    ∀ s t R, ∀ q ∈ expandSumProjStep_es isLeft σ σ_new (.projLoans s t R),
      q.isPendingProjLoans = Bool.false ∧ q.isPendingProjBorrows = Bool.false := by
  intro s t R q hq
  have hp := absProj_expandSumStep_isPending (isLeft := isLeft) (σ := σ) (σ_new := σ_new)
    (.projLoans s t R) rfl q hq
  cases q <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProj_expandSumStep_containsLoan {isLeft : Bool} {σ σ_new : SymId}
    {p : AbsProj} {ℓ : Loan} :
    ((expandSumProjStep_es isLeft σ σ_new p).any fun q => q.containsLoan ℓ) = p.containsLoan ℓ := by
  cases p with
  | projBorrows _ _ _ => rfl
  | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
    simp [expandSumProjStep_es]
  | projLoans σ' τ' R =>
    cases τ' with
    | sum a b =>
      dsimp only [expandSumProjStep_es, AbsProj.containsLoan]
      split
      · split <;> simp
      · rfl
    | _ => rfl

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem list_any_set_eq_of_eq_es {α : Type} {xs : List α} {idx : Nat} {a b : α}
    (hidx : xs[idx]? = some a) (P : α → Bool) (hP : P b = P a) : (xs.set idx b).any P = xs.any P := by
  apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]; constructor
  · rintro ⟨z, hz, hpz⟩; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
    by_cases hj : j = idx
    · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq; exact ⟨a, List.mem_of_getElem? hidx, by simpa [hP] using hpz⟩
    · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq; exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hpz⟩
  · rintro ⟨z, hz, hpz⟩; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
    by_cases hj : j = idx
    · subst hj; have : z = a := Option.some.inj ((List.getElem?_eq_some_iff.mpr ⟨hj_lt, hj_eq⟩).symm.trans hidx)
      subst this; exact ⟨b, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, List.getElem_set_self ..⟩, by simpa [hP] using hpz⟩
    · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by rw [List.getElem_set_ne (Ne.symm hj)]; exact hj_eq⟩, hpz⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProj_flatMap_slotData_eq_es {α : Type}
    (slot : AbsProj → Option α) {f : AbsProj → List AbsProj}
    (hf_loans : ∀ s t R, ∀ q ∈ f (.projLoans s t R), slot q = none)
    (hf_pb : ∀ s t R, f (.projBorrows s t R) = [.projBorrows s t R])
    (hf_ppl : ∀ ℓ t R, f (.pendingProjLoans ℓ t R) = [.pendingProjLoans ℓ t R])
    (hf_ppb : ∀ ℓ t R, f (.pendingProjBorrows ℓ t R) = [.pendingProjBorrows ℓ t R])
    (hslot_pb : ∀ s t R, slot (.projBorrows s t R) = none)
    (hslot_pl : ∀ s t R, slot (.projLoans s t R) = none) :
    ∀ ps : List AbsProj, (ps.flatMap f).filterMap slot = ps.filterMap slot
  | [] => rfl
  | p :: ps => by
    have ih := absPendingProj_flatMap_slotData_eq_es slot hf_loans hf_pb hf_ppl hf_ppb
      hslot_pb hslot_pl ps
    rw [List.flatMap_cons]
    cases p with
    | projLoans s t R =>
      have hnone : ∀ {qs : List AbsProj}, (∀ q ∈ qs, slot q = none) →
          (qs ++ ps.flatMap f).filterMap slot = (ps.flatMap f).filterMap slot := by
        intro qs hqs; induction qs with
        | nil => rfl
        | cons q qs' ihq =>
          simp only [List.cons_append, List.filterMap_cons, hqs q (.head _)]
          exact ihq (fun r hr => hqs r (.tail _ hr))
      rw [hnone (hf_loans s t R), ih, List.filterMap_cons, hslot_pl]
    | projBorrows s t R =>
      rw [hf_pb, List.singleton_append, List.filterMap_cons, hslot_pb, List.filterMap_cons, hslot_pb]; exact ih
    | pendingProjLoans ℓ t R =>
      rw [hf_ppl, List.singleton_append, List.filterMap_cons, List.filterMap_cons]
      cases slot (.pendingProjLoans ℓ t R) <;> simp [ih]
    | pendingProjBorrows ℓ t R =>
      rw [hf_ppb, List.singleton_append, List.filterMap_cons, List.filterMap_cons]
      cases slot (.pendingProjBorrows ℓ t R) <;> simp [ih]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrInputs_flatMap_eq_es {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} {f : AbsProj → List AbsProj}
    (hf_loans : ∀ s t R, ∀ q ∈ f (.projLoans s t R), q.isPendingProjLoans = Bool.false)
    (hf_pb : ∀ s t R, f (.projBorrows s t R) = [.projBorrows s t R])
    (hf_ppl : ∀ ℓ t R, f (.pendingProjLoans ℓ t R) = [.pendingProjLoans ℓ t R])
    (hf_ppb : ∀ ℓ t R, f (.pendingProjBorrows ℓ t R) = [.pendingProjBorrows ℓ t R]) :
    ∀ ps : List AbsProj, absPendingProjShrInputs (GF := GF) γt ctx (ps.flatMap f) = absPendingProjShrInputs γt ctx ps
  | [] => rfl
  | p :: ps => by
    have ih := absPendingProjShrInputs_flatMap_eq_es (γt := γt) (ctx := ctx) hf_loans hf_pb hf_ppl hf_ppb ps
    rw [List.flatMap_cons]; cases p with
    | projLoans s t R =>
      suffices h : ∀ qs : List AbsProj, (∀ q ∈ qs, q.isPendingProjLoans = Bool.false) →
          absPendingProjShrInputs (GF := GF) γt ctx (qs ++ ps.flatMap f) = absPendingProjShrInputs γt ctx (ps.flatMap f) from
        (h _ (hf_loans s t R)).trans ih
      intro qs hqs; induction qs with
      | nil => rfl
      | cons q qs' ihq =>
        have hq := hqs q (.head _); cases q with | pendingProjLoans => cases hq | _ => exact ihq (fun r hr => hqs r (.tail _ hr))
    | projBorrows => rw [hf_pb]; exact ih
    | pendingProjBorrows => rw [hf_ppb]; exact ih
    | pendingProjLoans => rw [hf_ppl, List.singleton_append]; dsimp only [absPendingProjShrInputs]; rw [ih]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjInputs_flatMap_eq_es {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} {f : AbsProj → List AbsProj}
    (hf_loans : ∀ s t R, ∀ q ∈ f (.projLoans s t R), q.isPendingProjLoans = Bool.false)
    (hf_pb : ∀ s t R, f (.projBorrows s t R) = [.projBorrows s t R])
    (hf_ppl : ∀ ℓ t R, f (.pendingProjLoans ℓ t R) = [.pendingProjLoans ℓ t R])
    (hf_ppb : ∀ ℓ t R, f (.pendingProjBorrows ℓ t R) = [.pendingProjBorrows ℓ t R]) :
    ∀ (ps : List AbsProj) (hvs : List DataVal), absPendingProjInputs (GF := GF) γt ctx (ps.flatMap f) hvs = absPendingProjInputs γt ctx ps hvs
  | [], _ => rfl
  | p :: ps, hvs => by
    have ih (hvs') := absPendingProjInputs_flatMap_eq_es (γt := γt) (ctx := ctx) hf_loans hf_pb hf_ppl hf_ppb ps hvs'
    rw [List.flatMap_cons]; cases p with
    | projLoans s t R =>
      suffices h : ∀ qs : List AbsProj, (∀ q ∈ qs, q.isPendingProjLoans = Bool.false) →
          absPendingProjInputs (GF := GF) γt ctx (qs ++ ps.flatMap f) hvs = absPendingProjInputs γt ctx (ps.flatMap f) hvs from
        (h _ (hf_loans s t R)).trans (ih hvs)
      intro qs hqs; induction qs with
      | nil => rfl
      | cons q qs' ihq =>
        have hq := hqs q (.head _); cases q with | pendingProjLoans => cases hq | _ => exact ihq (fun r hr => hqs r (.tail _ hr))
    | projBorrows => rw [hf_pb]; exact ih hvs
    | pendingProjBorrows => rw [hf_ppb]; exact ih hvs
    | pendingProjLoans ℓ t R =>
      rw [hf_ppl, List.singleton_append]; dsimp only [absPendingProjInputs]
      cases giveBackDataTy? R t with
      | none => dsimp only; rw [ih hvs]
      | some _ => dsimp only; cases hvs with | nil => rfl | cons _ hvs' => dsimp only; rw [ih hvs']

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrOutputs_flatMap_eq_es {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF} {f : AbsProj → List AbsProj}
    (hf_loans : ∀ s t R, ∀ q ∈ f (.projLoans s t R), q.isPendingProjBorrows = Bool.false)
    (hf_pb : ∀ s t R, f (.projBorrows s t R) = [.projBorrows s t R])
    (hf_ppl : ∀ ℓ t R, f (.pendingProjLoans ℓ t R) = [.pendingProjLoans ℓ t R])
    (hf_ppb : ∀ ℓ t R, f (.pendingProjBorrows ℓ t R) = [.pendingProjBorrows ℓ t R]) :
    ∀ ps : List AbsProj, absPendingProjShrOutputs (GF := GF) γt M ctx (ps.flatMap f) = absPendingProjShrOutputs γt M ctx ps
  | [] => rfl
  | p :: ps => by
    have ih := absPendingProjShrOutputs_flatMap_eq_es (γt := γt) (M := M) (ctx := ctx) hf_loans hf_pb hf_ppl hf_ppb ps
    rw [List.flatMap_cons]; cases p with
    | projLoans s t R =>
      suffices h : ∀ qs : List AbsProj, (∀ q ∈ qs, q.isPendingProjBorrows = Bool.false) →
          absPendingProjShrOutputs (GF := GF) γt M ctx (qs ++ ps.flatMap f) = absPendingProjShrOutputs γt M ctx (ps.flatMap f) from
        (h _ (hf_loans s t R)).trans ih
      intro qs hqs; induction qs with
      | nil => rfl
      | cons q qs' ihq =>
        have hq := hqs q (.head _); cases q with | pendingProjBorrows => cases hq | _ => exact ihq (fun r hr => hqs r (.tail _ hr))
    | projBorrows => rw [hf_pb]; exact ih
    | pendingProjLoans => rw [hf_ppl]; exact ih
    | pendingProjBorrows => rw [hf_ppb, List.singleton_append]; dsimp only [absPendingProjShrOutputs]; rw [ih]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjOutputs_flatMap_eq_es {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF}
    {inTable : List ((SlotKey × DataTy) × DataVal)} {f : AbsProj → List AbsProj}
    (hf_loans : ∀ s t R, ∀ q ∈ f (.projLoans s t R), q.isPendingProjBorrows = Bool.false)
    (hf_pb : ∀ s t R, f (.projBorrows s t R) = [.projBorrows s t R])
    (hf_ppl : ∀ ℓ t R, f (.pendingProjLoans ℓ t R) = [.pendingProjLoans ℓ t R])
    (hf_ppb : ∀ ℓ t R, f (.pendingProjBorrows ℓ t R) = [.pendingProjBorrows ℓ t R]) :
    ∀ (ps : List AbsProj) (hvs : List DataVal),
      absPendingProjOutputs (GF := GF) γt M ctx inTable (ps.flatMap f) hvs = absPendingProjOutputs γt M ctx inTable ps hvs
  | [], _ => rfl
  | p :: ps, hvs => by
    have ih (hvs') := absPendingProjOutputs_flatMap_eq_es (γt := γt) (M := M) (ctx := ctx) (inTable := inTable) hf_loans hf_pb hf_ppl hf_ppb ps hvs'
    rw [List.flatMap_cons]; cases p with
    | projLoans s t R =>
      suffices h : ∀ qs : List AbsProj, (∀ q ∈ qs, q.isPendingProjBorrows = Bool.false) →
          absPendingProjOutputs (GF := GF) γt M ctx inTable (qs ++ ps.flatMap f) hvs = absPendingProjOutputs γt M ctx inTable (ps.flatMap f) hvs from
        (h _ (hf_loans s t R)).trans (ih hvs)
      intro qs hqs; induction qs with
      | nil => rfl
      | cons q qs' ihq =>
        have hq := hqs q (.head _); cases q with | pendingProjBorrows => cases hq | _ => exact ihq (fun r hr => hqs r (.tail _ hr))
    | projBorrows => rw [hf_pb]; exact ih hvs
    | pendingProjLoans => rw [hf_ppl]; exact ih hvs
    | pendingProjBorrows ℓ t R =>
      rw [hf_ppb, List.singleton_append]; dsimp only [absPendingProjOutputs]
      cases giveBackDataTy? R t with
      | none => dsimp only; rw [ih hvs]
      | some _ => dsimp only; cases hvs with | nil => rfl | cons _ hvs' => dsimp only; rw [ih hvs']

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem lookupSlotDataVal_prepend_childOut_es {pid cid : AbsId} {i : Nat} {dty : DataTy}
    (pfx : List ((SlotKey × DataTy) × DataVal))
    {t₀ t₁ : List ((SlotKey × DataTy) × DataVal)}
    (ht₀ : ∀ x ∈ t₀, x.1.1 ≠ SlotKey.childOut pid cid i)
    (ht₁ : ∀ x ∈ t₁, x.1.1 ≠ SlotKey.childOut pid cid i) :
    lookupSlotDataVal (pfx ++ t₀) (.childOut pid cid i, dty) =
      lookupSlotDataVal (pfx ++ t₁) (.childOut pid cid i, dty) := by
  have hnil : ∀ (xs : List ((SlotKey × DataTy) × DataVal)),
      (∀ x ∈ xs, x.1.1 ≠ SlotKey.childOut pid cid i) →
      lookupSlotDataVal xs (.childOut pid cid i, dty) = lookupSlotDataVal [] (.childOut pid cid i, dty) := by
    intro xs hxs; induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [lookupSlotDataVal, List.findSome?_cons]
      have hne : (x.1 == (.childOut pid cid i, dty)) = Bool.false :=
        beq_false_of_ne fun he => hxs x (.head _) (congrArg Prod.fst he)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih fun y hy => hxs y (.tail _ hy)
  induction pfx with
  | nil => exact (hnil t₀ ht₀).trans (hnil t₁ ht₁).symm
  | cons x pfx ih =>
    by_cases h : x.1 = (.childOut pid cid i, dty)
    · simp [List.cons_append, lookupSlotDataVal, h]
    · simp only [List.cons_append, lookupSlotDataVal, List.findSome?_cons, beq_false_of_ne h,
        Bool.false_eq_true, ↓reduceIte]
      exact ih

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem inSlotData_no_childOut_es (A : RegionAbs) (hvs : List DataVal) (pid cid : AbsId) (i : Nat) :
    ∀ x ∈ A.inSlotData.zip hvs, x.1.1 ≠ SlotKey.childOut pid cid i := by
  intro x hx heq
  have hm : x.1 ∈ A.inSlotData := (List.of_mem_zip hx).1
  simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, List.mem_append, List.mem_map,
    List.mem_filterMap] at hm
  rcases hm with ⟨⟨_, _⟩, _, h1⟩ | ⟨p, _, hp⟩
  · cases (congrArg Prod.fst h1).trans heq
  · cases p with
    | projLoans _ _ _ =>
      simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hp
      obtain ⟨_, _, h1⟩ := hp; cases (congrArg Prod.fst h1).trans heq
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp [AbsProj.projLoansSlotData?] at hp

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem foldl_adtBack_isSome_es {name : LLBC.AdtName} {R : List RegionVar}
    (l : List (RegionVar × Option LLBC.ModelTy)) (init : Option DataTy) (h : init.isSome = true) :
    (l.foldl (fun acc (p : RegionVar × Option LLBC.ModelTy) =>
      match p.2 with | some m => if R.contains p.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc | none => acc) init).isSome = true := by
  induction l generalizing init with
  | nil => exact h
  | cons hd tl ih =>
    apply ih; rcases hd with ⟨ρ, _ | m⟩
    · exact h
    · dsimp only; split
      · cases init with | none => simp at h | some => simp [combinePairBackTy]
      · exact h

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem combineAdtBackTys_eq_none_imp_es {R : List RegionVar} {s : LLBC.AdtSpec}
    (h : combineAdtBackTys R s = none) :
    (adtMutBackIdxs R s).isEmpty = true ∧ (giveBackDataTyList? R s.typeArgs).isNone = true := by
  have his : ∀ (l : List (RegionVar × Option LLBC.ModelTy)) {ρ m}, (ρ, some m) ∈ l → R.contains ρ = true → ∀ init : Option DataTy,
      (l.foldl (fun acc (p : RegionVar × Option LLBC.ModelTy) =>
        match p.2 with | some m' => if R.contains p.1 then combinePairBackTy acc (some (modelTyToBackDataTy s.name m')) else acc | none => acc) init).isSome = true := by
    intro l ρ m hmem hR init; induction l generalizing init with
    | nil => cases hmem
    | cons hd tl ih =>
      rcases List.mem_cons.mp hmem with rfl | htl
      · dsimp only [List.foldl]; simp only [hR, ↓reduceIte]; apply foldl_adtBack_isSome_es; cases init <;> simp [combinePairBackTy]
      · exact ih htl _
  have hnone : (List.foldl (fun acc (x : RegionVar × Option LLBC.ModelTy) =>
      match x.2 with | some m => if R.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy s.name m)) else acc | none => acc)
      none (s.regionArgs.zip s.regionBackModels)) = none ∧ giveBackDataTyList? R s.typeArgs = none := by
    cases s with | mk name args szm1 model flags rs bms =>
    have h_defeq : combinePairBackTy (List.foldl (fun acc (x : RegionVar × Option LLBC.ModelTy) =>
        match x.2 with | some m => if R.contains x.1 then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc | none => acc)
        none (rs.zip bms)) (giveBackDataTyList? R args) = none := h
    cases h1 : List.foldl _ none (rs.zip bms) with
    | some _ => rw [h1] at h_defeq; cases h2 : giveBackDataTyList? R args <;> simp [h2, combinePairBackTy] at h_defeq
    | none => rw [h1] at h_defeq; cases h2 : giveBackDataTyList? R args with | some _ => simp [h2, combinePairBackTy] at h_defeq | none => exact ⟨h1, h2⟩
  refine ⟨?_, by simp [hnone.2]⟩
  cases heq : adtMutBackIdxs R s with
  | nil => rfl
  | cons idx _ =>
    exfalso; have hmem : idx ∈ adtMutBackIdxs R s := by rw [heq]; exact List.mem_cons_self
    simp only [adtMutBackIdxs, List.mem_filter, List.mem_range] at hmem; rcases hmem with ⟨_, hcond⟩
    cases hrg : s.regionArgs[idx]? with
    | none => rw [hrg] at hcond; cases hcond
    | some ρ =>
      cases hbm : s.regionBackModels[idx]? with
      | none => rw [hrg, hbm] at hcond; cases hcond
      | some o =>
        cases o with
        | none => rw [hrg, hbm] at hcond; cases hcond
        | some m =>
          rw [hrg, hbm] at hcond; dsimp only at hcond
          have hlt_bm : idx < s.regionBackModels.length := by
            cases Nat.lt_or_ge idx s.regionBackModels.length with | inl hlt' => exact hlt' | inr hge => rw [List.getElem?_eq_none hge] at hbm; cases hbm
          have hzip_len : idx < (s.regionArgs.zip s.regionBackModels).length := by simp [List.length_zip]; omega
          have hget : (s.regionArgs.zip s.regionBackModels)[idx] = (ρ, some m) := by
            simp [List.getElem_zip, (List.getElem?_eq_some_iff.mp hrg).2, (List.getElem?_eq_some_iff.mp hbm).2]
          have hsome := his (s.regionArgs.zip s.regionBackModels) (hget ▸ List.getElem_mem hzip_len) hcond none
          rw [hnone.1] at hsome; cases hsome

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ProjResMut_unit_of_giveBackDataTy?_none_es {γt : LLBC.ThreadId} {R : List RegionVar} {τ : Ty} (v : LLBC.Val)
    (h : giveBackDataTy? R τ = none) : (emp : IProp GF) ⊢ ProjResMut γt R τ v (.lit .unit) := by
  induction τ generalizing v with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ => dsimp only [ProjResMut]; iintro _; ipureintro; rfl
  | refMut ρ τ =>
    dsimp only [giveBackDataTy?] at h
    have hR : R.contains ρ = false := by cases hc : R.contains ρ <;> simp_all
    have hτ : giveBackDataTy? R τ = none := by simp only [hR, Bool.false_eq_true, ↓reduceIte] at h; exact h
    dsimp only [ProjResMut]; simp only [hR, Bool.false_eq_true, ↓reduceIte, hτ]; iintro _; ipureintro; trivial
  | pair τ₀ τ₁ _ _ =>
    dsimp only [giveBackDataTy?] at h
    have h01 : giveBackDataTy? R τ₀ = none ∧ giveBackDataTy? R τ₁ = none := by
      cases h0 : giveBackDataTy? R τ₀ <;> cases h1 : giveBackDataTy? R τ₁ <;> simp_all [combinePairBackTy]
    dsimp only [ProjResMut]; rw [h01.1, h01.2]; iintro _; ipureintro; rfl
  | sum _ _ => dsimp only [ProjResMut]; rw [h]; iintro _; ipureintro; rfl
  | adt s =>
    dsimp only [giveBackDataTy?] at h; obtain ⟨h1, h2⟩ := combineAdtBackTys_eq_none_imp_es h
    dsimp only [ProjResMut]; simp only [h1, h2, Bool.and_self, ↓reduceIte]; iintro _; ipureintro; trivial

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] in
private theorem wrapBackExpandSum_congr_inSlotData_es {isLeft : Bool}
    {σ σ_new : SymId} {τ₀ τ₁ : Ty} {A₁ A₂ : RegionAbs} {back : BackClosure Eff}
    (hin : A₁.inSlotData = A₂.inSlotData) (hpr : A₁.projs = A₂.projs) :
    (if isLeft then wrapBackExpandSumLeft σ σ_new τ₀ τ₁ A₁ back else wrapBackExpandSumRight σ σ_new τ₀ τ₁ A₁ back) =
      (if isLeft then wrapBackExpandSumLeft σ σ_new τ₀ τ₁ A₂ back else wrapBackExpandSumRight σ σ_new τ₀ τ₁ A₂ back) := by
  have hmap : A₁.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ)) =
      A₂.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ)) := by
    dsimp only [RegionAbs.inSlotData] at hin
    rw [show A₁.projLoansData = A₂.projLoansData by simp [RegionAbs.projLoansData, hpr]] at hin
    exact List.append_cancel_right hin
  cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> funext remVals
  · have hin_exp : (A₁.expandSymSumRight σ σ_new τ₁).inSlotData =
        (A₂.expandSymSumRight σ σ_new τ₁).inSlotData := by
      simp only [RegionAbs.inSlotData, RegionAbs.expandSymSumRight, RegionAbs.loansMutData, RegionAbs.projLoansData, hpr]
      dsimp only [RegionAbs.loansMutData] at hmap; exact congrArg (· ++ _) hmap
    dsimp only [wrapBackExpandSumRight]; rw [hin, hpr, hin_exp]
  · have hin_exp : (A₁.expandSymSumLeft σ σ_new τ₀).inSlotData =
        (A₂.expandSymSumLeft σ σ_new τ₀).inSlotData := by
      simp only [RegionAbs.inSlotData, RegionAbs.expandSymSumLeft, RegionAbs.loansMutData, RegionAbs.projLoansData, hpr]
      dsimp only [RegionAbs.loansMutData] at hmap; exact congrArg (· ++ _) hmap
    dsimp only [wrapBackExpandSumLeft]; rw [hin, hpr, hin_exp]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem State.update_preserves_borrowMut_ignored_es {Ω Ω' : State} {h : Hole} {u w : Val}
    (hall : Ω.AllUniqueAbs) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hne₁ : ∀ ℓ τ, u ≠ .borrowMut ℓ (.ignored τ)) (hne₂ : ∀ τ, u ≠ .ignored τ) :
    ∀ B ∈ Ω.abs, ∀ ℓ τ, Val.borrowMut ℓ (.ignored τ) ∈ B.vals →
      ∃ B' ∈ Ω'.abs, B'.absId = B.absId ∧ B'.waitsOn = B.waitsOn ∧ B'.projs = B.projs ∧
        Val.borrowMut ℓ (.ignored τ) ∈ B'.vals := by
  have hcontra : ∀ {ℓ : Loan} {τ : Ty} {vh : ValHole}, (Val.borrowMut ℓ (.ignored τ)).lookup vh = some u → False := fun {ℓ τ vh} hlk => by
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlk; exact hne₁ ℓ τ hlk.symm
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> simp [Val.lookup] at hlk
      rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₁, _, rfl⟩
      · simp [Val.lookup] at hlk; exact hne₂ τ hlk.symm
      · rw [Val.lookup_prepend] at hlk; cases δ₁ <;> cases hlk
  intro B hB ℓ τ hmem; cases hia : h.insideAbs with
  | false =>
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    exact ⟨B, by simpa [State.set] using hB, rfl, rfl, rfl, hmem⟩
  | true =>
    obtain ⟨absId, idx, A, v_r, v_r', _, hfind, hidx, _, hvl, _, rfl⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
    have hA := List.mem_of_find?_eq_some hfind
    have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind
    refine ⟨if B.absId == absId then { B with vals := A.vals.set idx v_r' } else B,
      List.mem_map_of_mem hB, by split <;> rfl, by split <;> rfl, by split <;> rfl, ?_⟩
    by_cases hBid : B.absId = absId
    · have hBA : B = A := abs_eq_of_nodup_absId hall hB hA (hBid.trans hAid.symm); subst B
      simp only [hAid, beq_self_eq_true, ↓reduceIte]; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem
      have hj_ne : j ≠ idx := fun heq => by
        subst heq; have h1 : A.vals[j]? = some (.borrowMut ℓ (.ignored τ)) := by rw [getElem?_pos A.vals j hj_lt, hj_eq]
        rw [hidx] at h1; exact hcontra (Option.some.inj h1 ▸ hvl)
      exact List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by simp [List.getElem_set_ne (Ne.symm hj_ne), hj_eq]⟩
    · simp [beq_false_of_ne hBid, hmem]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem PendingProjWF.of_update_nonIgnored_es {Ω Ω' : State} {h : Hole} {u w : Val}
    (hwf : Ω.PendingProjWF) (hall : Ω.AllUniqueAbs)
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hne₁ : ∀ ℓ τ, u ≠ .borrowMut ℓ (.ignored τ)) (hne₂ : ∀ τ, u ≠ .ignored τ)
    (hlm : ∀ ℓ, Ω.containsLoanMut ℓ → Ω'.containsLoanMut ℓ) : Ω'.PendingProjWF := by
  have hfwd : ∀ C' ∈ Ω'.abs, ∃ C ∈ Ω.abs, C.waitsOn = C'.waitsOn ∧ C.projs = C'.projs := fun C' hC' => by
    cases hia : h.insideAbs with
    | false => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd; exact ⟨C', by simpa [State.set] using hC', rfl, rfl⟩
    | true =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
      dsimp only [State.updateAbsVals] at hC'; obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'; exact ⟨C, hC, by split <;> rfl, by split <;> rfl⟩
  exact {
    loan_ty := fun C' hC' ℓ τ R hp => by obtain ⟨C, hC, _, hpr⟩ := hfwd C' hC'; exact hwf.loan_ty C hC ℓ τ R (hpr ▸ hp)
    loan_borrow := fun C' hC' ℓ τ R hp => by
      obtain ⟨C, hC, hw, hpr⟩ := hfwd C' hC'; obtain ⟨B, hB, hbm, hBwaits⟩ := hwf.loan_borrow C hC ℓ τ R (hpr ▸ hp)
      obtain ⟨B', hB', hid, _, _, hbm'⟩ := State.update_preserves_borrowMut_ignored_es hall hlook hupd hne₁ hne₂ B hB ℓ τ hbm
      exact ⟨B', hB', hbm', hw ▸ hid ▸ hBwaits⟩
    borrow_ty := fun C' hC' ℓ τ R hp => by obtain ⟨C, hC, _, hpr⟩ := hfwd C' hC'; exact hwf.borrow_ty C hC ℓ τ R (hpr ▸ hp)
    borrow_loan := fun C' hC' ℓ τ R hp => by obtain ⟨C, hC, _, hpr⟩ := hfwd C' hC'; exact hlm ℓ (hwf.borrow_loan C hC ℓ τ R (hpr ▸ hp)) }

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem State.update_preserves_containsLoanMut_of_noLoanMut_es {Ω Ω' : State} {h : Hole} {u w : Val}
    (hall : Ω.AllUniqueAbs) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hu_lm : ∀ ℓ, u.containsLoanMut ℓ = Bool.false) : ∀ ℓ, Ω.containsLoanMut ℓ → Ω'.containsLoanMut ℓ := fun ℓ hcm => by
  have hval_upd : ∀ {v v' : Val} {vh : ValHole}, v.lookup vh = some u → v.update vh w = some v' →
      v.containsLoanMut ℓ = Bool.true → v'.containsLoanMut ℓ = Bool.true := by
    intro v v' vh hvl hvu hc; induction v generalizing vh v' with
    | pair a b iha ihb =>
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hvl; subst hvl; rw [hu_lm] at hc; cases hc
      · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
        cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
        · obtain ⟨a', ha', rfl⟩ := hvu; simp only [Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
          rcases hc with ha | hb
          · exact .inl (iha hvl ha' ha)
          · exact .inr hb
        · obtain ⟨b', hb', rfl⟩ := hvu; simp only [Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
          rcases hc with ha | hb
          · exact .inl ha
          · exact .inr (ihb hvl hb' hb)
    | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hvl; subst hvl; rw [hu_lm] at hc; cases hc
      · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
        cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
        obtain ⟨a', ha', rfl⟩ := hvu; simpa [Val.containsLoanMut] using ih hvl ha' (by simpa [Val.containsLoanMut] using hc)
    | _ =>
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
      · simp [Val.lookup] at hvl; subst hvl; rw [hu_lm] at hc; cases hc
      · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    rcases hcm with ⟨id', z, hg, hcz⟩ | ⟨B, hB, hcz⟩
    · by_cases hid' : id' = id₀
      · subst hid'; rw [hget] at hg; cases hg; exact .inl ⟨id', v_r', State.set_self .., hval_upd hvl hvu hcz⟩
      · exact .inl ⟨id', z, by rwa [State.set_ne _ _ hid'], hcz⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, hcz⟩
  | true =>
    obtain ⟨absId, idx, A, v_r, v_r', _, hfind, hidx, _, hvl, hvu, rfl⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
    have hA := List.mem_of_find?_eq_some hfind; have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind
    rcases hcm with ⟨id', z, hg, hcz⟩ | ⟨B, hB, hcz⟩
    · exact .inl ⟨id', z, hg, hcz⟩
    · refine .inr ⟨if B.absId == absId then { B with vals := A.vals.set idx v_r' } else B, List.mem_map_of_mem hB, ?_⟩
      by_cases hBid : B.absId = absId
      · have hBA : B = A := abs_eq_of_nodup_absId hall hB hA (hBid.trans hAid.symm); subst B
        simp only [hAid, beq_self_eq_true, ↓reduceIte, RegionAbs.containsLoanMut, List.any_eq_true] at hcz ⊢
        obtain ⟨z, hz, hcz'⟩ := hcz; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
        by_cases hj : j = idx
        · subst hj
          have hzr : z = v_r := Option.some.inj ((by rw [getElem?_pos A.vals j hj_lt, hj_eq] : A.vals[j]? = some z).symm.trans hidx)
          subst hzr; exact ⟨v_r', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by simp⟩, hval_upd hvl hvu hcz'⟩
        · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by simp [List.getElem_set_ne (Ne.symm hj), hj_eq]⟩, hcz'⟩
      · simp [beq_false_of_ne hBid, hcz]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] in
theorem NestedReorgBaseWF.preserves_expandSymSum_branch {isLeft : Bool}
    {Ω Ω₁ : State} {ρ ρ_out : SemEnv Eff}
    {h : Hole} {σ σ_new : SymId} {τ₀ τ₁ : Ty}
    (hwf : NestedReorgBaseWF Ω ρ)
    (hlook : Ω.lookup h = some (.symB σ (.sum τ₀ τ₁)))
    (hfresh : Ω.FreshSym σ_new)
    (hupd : Ω.update h (if isLeft then .left (Val.mkSym σ_new τ₀) τ₁
      else .right (Val.mkSym σ_new τ₁) τ₀) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (hρ_old : ∀ σ', Ω.containsSym σ' → ρ_out.getVar (.sym σ') = ρ.getVar (.sym σ'))
    (hρ_new : ∃ hv, ρ_out.getVar (.sym σ_new) = some hv ∧
      DataValHasTy hv (eraseTyData (if isLeft then τ₀ else τ₁))) :
    NestedReorgBaseWF (if isLeft then Ω₁.expandSymSumLeftProjs σ σ_new τ₀
      else Ω₁.expandSymSumRightProjs σ σ_new τ₁) ρ_out := by
  let sub_ty := if isLeft then τ₀ else τ₁
  let w : Val := if isLeft then .left (Val.mkSym σ_new τ₀) τ₁ else .right (Val.mkSym σ_new τ₁) τ₀
  let Ω' := if isLeft then Ω₁.expandSymSumLeftProjs σ σ_new τ₀ else Ω₁.expandSymSumRightProjs σ σ_new τ₁
  have hΩ := hwf.wf
  have hall₁ : Ω₁.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hΩ.allUniqueAbs
  have h_noMixed : Ω₁.NoMixedLoans := fun ℓ' hshr => by
    have hts : ∀ (g : Val → Nat), (∀ t, (Val.mkSym σ_new t).treeSum g = 0) → w.treeSum g = 0 := fun g h0 => by
      cases isLeft <;> simp [w, Val.treeSum, h0]
    have hzero : ∀ {P : State → Prop} {g : Val → Nat}, (∀ s, P s ↔ s.AnyValTree g) →
        (∀ t, (Val.mkSym σ_new t).treeSum g = 0) → P Ω₁ → P Ω := fun hiff h0 hp => by
      rw [hiff] at hp ⊢; rcases State.AnyValTree.of_update hupd hp with h | hpos
      · exact h
      · rw [hts _ h0] at hpos; cases hpos
    have hshr_Ω := hzero (fun s => s.containsLoanShr_iff_anyValTree ℓ') (fun _ => by simp [Val.mkSym_treeSum_fLoanShr]) hshr
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr_Ω
    exact ⟨fun hlm' => hlm (hzero (fun s => s.containsLoanMut_iff_anyValTree ℓ') (fun _ => by simp [Val.mkSym_treeSum_fLoanMut]) hlm'),
      fun hbm' => hbm (hzero (fun s => s.containsBorrowMut_iff_anyValTree ℓ') (fun _ => by simp [Val.mkSym_treeSum_fBorMut]) hbm')⟩
  have h_sym : Ω₁.UniqueSym := fun σ' => by
    rw [atMostOneSym_iff]; have hadd := valStepAdditive_countSym σ'
    by_cases h0 : σ' = σ_new
    · refine AtMostOneOf.of_zero_update hadd (h0 ▸ isZeroOf_countSym_of_freshSym hfresh) hlook hupd huniq ?_
      cases isLeft <;> simp [Val.countSym, Val.mkSym_countSym, h0]
    · refine ((atMostOneSym_iff).mp (hΩ.uniqueSym σ')).of_update_le hadd hlook hupd huniq ?_
      cases isLeft <;> simp [Val.countSym, Val.mkSym_countSym, beq_false_of_ne h0]
  have hw_zero : ∀ (P : Val → Nat), (∀ t, P (Val.mkSym σ_new t) = 0) →
      (∀ v t, P (v.left t) = P v) → (∀ v t, P (v.right t) = P v) → P w = 0 := fun P h0 hl hr => by
    cases isLeft; exact (hr _ _).trans (h0 _); exact (hl _ _).trans (h0 _)
  have hw_bf : ∀ (P : Val → Bool), (∀ t, P (Val.mkSym σ_new t) = Bool.false) →
      (∀ v t, P (v.left t) = P v) → (∀ v t, P (v.right t) = P v) → P w = Bool.false := fun P h0 hl hr => by
    cases isLeft; exact (hr _ _).trans (h0 _); exact (hl _ _).trans (h0 _)
  have hcnt_lm : ∀ ℓ', w.countLoanMut ℓ' = 0 := fun ℓ' => by cases isLeft <;> simp [w, Val.countLoanMut, Val.mkSym_countLoanMut]
  have hcnt_bm : ∀ ℓ', w.countBorrowMut ℓ' = 0 := fun ℓ' => by cases isLeft <;> simp [w, Val.countBorrowMut, Val.mkSym_countBorrowMut]
  have hcnt_ls : ∀ ℓ', w.countLoanShr ℓ' = 0 := fun ℓ' => by cases isLeft <;> simp [w, Val.countLoanShr, Val.mkSym_countLoanShr]
  have hns_w : w.noStackedLoanShr = Bool.true := by
    have h0 : (Val.mkSym σ_new sub_ty).noStackedLoanShr = Bool.true := by unfold Val.mkSym; split <;> rfl
    cases isLeft <;> simp [w, Val.noStackedLoanShr] <;> exact h0
  have henv_w : w.isEnvVal = Bool.true := by
    have h0 : (Val.mkSym σ_new sub_ty).isEnvVal = Bool.true := by unfold Val.mkSym; split <;> rfl
    cases isLeft <;> simp [w, Val.isEnvVal] <;> exact h0
  have hty_w : w.ty = .sum τ₀ τ₁ := by
    have hm : ∀ s t, (Val.mkSym s t).ty = t := fun s t => by cases hb : t.hasBorrows <;> simp [Val.mkSym, hb, Val.ty]
    cases isLeft <;> simp [w, Val.ty, hm]
  have hbls_w : ∀ ℓ' τ_r, w.badLoanShrTy ℓ' τ_r = 0 := fun ℓ' τ_r => by cases isLeft <;> simp [w, Val.badLoanShrTy, Val.mkSym_badLoanShrTy]
  have hbbr_w : ∀ ℓ' τ_r, w.badBorrowShrResTy ℓ' τ_r = 0 := fun ℓ' τ_r => by cases isLeft <;> simp [w, Val.badBorrowShrResTy, Val.mkSym_badBorrowShrResTy]
  have hΩ₁ : PartialStateWF Ω₁ := ⟨hall₁, h_noMixed, h_sym,
    fun ℓ' => (atMostOneLoanMut_iff).mpr (((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_update_le
      (valStepAdditive_countLoanMut ℓ') hlook hupd huniq (by rw [hcnt_lm]; exact Nat.zero_le _)),
    fun ℓ' => (atMostOneBorrowMut_iff).mpr (((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_update_le
      (valStepAdditive_countBorrowMut ℓ') hlook hupd huniq (by rw [hcnt_bm]; exact Nat.zero_le _)),
    hΩ.noStackedLoanShr.of_update hupd hns_w (Or.inl (by cases isLeft <;> rfl)),
    hΩ.envIsEnvVal.of_update hupd (fun _ => henv_w),
    fun ℓ' => let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
      ⟨τ_ref, isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq
          (Or.inr (by rw [hty_w]; exact EqUpToRegions.refl _)) (by rw [hbls_w]; exact Nat.zero_le _),
        hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hlook hupd huniq (by rw [hbbr_w]; exact Nat.zero_le _)⟩⟩
  have hclean_w : w.badLoanShrClean = 0 := hw_zero _ (fun t => by unfold Val.mkSym; split <;> rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hbadshr_w : w.badInShared = 0 := hw_zero _ (fun t => by unfold Val.mkSym; split <;> rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hu₁ : Ω₁.UniqueLoanShr := fun ℓ' =>
    (hwf.uniqueLoanShr ℓ').of_hole_update_le (valHoleAdditive_countLoanShr ℓ') hlook hupd huniq (by rw [hcnt_ls ℓ']; exact Nat.le_refl 0)
  have hz₁ : Ω₁.LoanShrClean :=
    isZeroOf_badLoanShrClean_of_update_le hwf.loanShrClean hlook hupd huniq (Or.inr (Nat.le_of_eq hbadshr_w)) (by rw [hclean_w]; exact Nat.le_refl 0)
  have hbr_w : ∀ ℓ', w.containsBorrowShrRes ℓ' = Bool.false := fun ℓ' =>
    hw_bf _ (fun t => by unfold Val.mkSym; split <;> rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hno₁ : Ω₁.EnvBorrowsHaveLoan := fun id' v' ℓ' hg' hb' => by
    have hval_ls : ∀ {v_r v_r' : Val} {vh : ValHole},
        v_r.lookup vh = some (.symB σ (.sum τ₀ τ₁)) → v_r.update vh w = some v_r' →
        v_r'.containsLoanShr ℓ' = v_r.containsLoanShr ℓ' ∧ v_r'.containsBorrowShrRes ℓ' = v_r.containsBorrowShrRes ℓ' := fun hvl hvu => by
      obtain ⟨h1, h2, _, _⟩ := val_contains_or_of_lookup_update hvl hvu
      have hw_ls_f : w.containsLoanShr ℓ' = Bool.false := by
        cases hb : w.containsLoanShr ℓ'
        · rfl
        · exact False.elim (by have := Val.containsLoanShr_iff_countLoanShr_pos.mp hb; rw [hcnt_ls ℓ'] at this; omega)
      exact ⟨by simpa [hw_ls_f] using h2 ℓ' rfl, by simpa [hbr_w ℓ'] using h1 ℓ' rfl⟩
    cases hia : h.insideAbs with
    | false =>
      obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁_eq⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
      rw [hΩ₁_eq] at hg' ⊢
      have hΩ_ls : Ω.containsLoanShr ℓ' := by
        by_cases he : id' = id₀
        · subst he; have hg2 : (Ω.set id' v_r').get? id' = some v_r' := State.set_self ..
          rw [hg'] at hg2; cases hg2; exact hwf.envBorrowsHaveLoan id' v_r ℓ' hget ((hval_ls hvl hvu).2 ▸ hb')
        · exact hwf.envBorrowsHaveLoan id' v' ℓ' (by rwa [State.set_ne _ _ he] at hg') hb'
      rcases hΩ_ls with ⟨id₁, u₁, hg₁, hc₁⟩ | ⟨A, hA, hcA⟩
      · by_cases he : id₁ = id₀
        · subst he; rw [hget] at hg₁; cases hg₁; exact .inl ⟨id₁, v_r', State.set_self .., (hval_ls hvl hvu).1 ▸ hc₁⟩
        · exact .inl ⟨id₁, u₁, by rwa [State.set_ne _ _ he], hc₁⟩
      · exact .inr ⟨A, hA, hcA⟩
    | true =>
      obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁_eq⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
      rw [hΩ₁_eq] at hg' ⊢
      rcases hwf.envBorrowsHaveLoan id' v' ℓ' hg' hb' with ⟨id₁, u₁, hg₁, hc₁⟩ | ⟨A, hA, hcA⟩
      · exact .inl ⟨id₁, u₁, hg₁, hc₁⟩
      · simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hcA; obtain ⟨u₁, hu₁, hc₁⟩ := hcA
        dsimp only [State.updateAbsVals]; by_cases he : A.absId = absId
        · have hA_h := List.mem_of_find?_eq_some hfA
          have hAid_h : A_h.absId = absId := beq_iff_eq.mp (List.find?_some (p := fun (B : RegionAbs) => B.absId == absId) hfA)
          have hEq := abs_eq_of_nodup_absId hΩ.allUniqueAbs hA hA_h (he.trans hAid_h.symm); subst A
          refine .inr ⟨{ A_h with vals := A_h.vals.set idx v_r' }, List.mem_map.mpr ⟨A_h, hA_h, by simp [he]⟩, ?_⟩
          simp only [RegionAbs.containsLoanShr, List.any_eq_true]; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hu₁
          by_cases hj : j = idx
          · subst hj; subst hj_eq; have heqv : A_h.vals[j] = v_r := Option.some.inj ((List.getElem?_eq_getElem hj_lt).symm.trans hidx)
            rw [heqv] at hc₁; exact ⟨v_r', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, List.getElem_set_self ..⟩, (hval_ls hvl hvu).1 ▸ hc₁⟩
          · exact ⟨u₁, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by rw [List.getElem_set_ne (Ne.symm hj)]; exact hj_eq⟩, hc₁⟩
        · exact .inr ⟨A, List.mem_map.mpr ⟨A, hA, by simp [beq_false_of_ne he]⟩,
            by simp only [RegionAbs.containsLoanShr, List.any_eq_true]; exact ⟨u₁, hu₁, hc₁⟩⟩
  have hbor_w : ∀ ℓ', w.hasBorInLoanShr ℓ' = Bool.false := fun ℓ' =>
    hw_bf _ (fun t => by unfold Val.mkSym; split <;> rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hshr₁ : Ω₁.SharedLoansBorrowsHaveLoan :=
    (State.allSharedLoansBorrowsHaveLoan_of_hole_update (hwf.sharedLoansBorrowsHaveLoan.to_all hwf.uniqueLoanShr)
      hlook hupd huniq (fun ℓ' hs => by
        rcases hs with hw_h | ⟨_, hw_b⟩
        · rw [hbor_w ℓ'] at hw_h; cases hw_h
        · rw [hbr_w ℓ'] at hw_b; cases hw_b)
      (fun ℓ' _ => Nat.zero_le _)).to_sharedLoansBorrowsHaveLoan
  have hget_mid : ∀ id', Ω'.get? id' = Ω₁.get? id' := fun id' => by
    show Iris.Std.get? Ω'.env id' = Iris.Std.get? Ω₁.env id'; cases isLeft <;> rfl
  have hwf1 : PartialStateWF Ω' := by
    cases isLeft
    · exact ⟨State.expandSymSumRightProjs_preserves_allUniqueAbs _ _ _ _ hΩ₁.allUniqueAbs,
        State.expandSymSumRightProjs_preserves_noMixedLoans _ _ _ _ hΩ₁.noMixedLoans,
        State.expandSymSumRightProjs_preserves_uniqueSym _ _ _ _ hΩ₁.uniqueSym,
        State.expandSymSumRightProjs_preserves_uniqueLoanMut _ _ _ _ hΩ₁.uniqueLoanMut,
        State.expandSymSumRightProjs_preserves_uniqueBorrowMut _ _ _ _ hΩ₁.uniqueBorrowMut,
        State.expandSymSumRightProjs_preserves_noStackedLoanShr _ _ _ _ hΩ₁.noStackedLoanShr,
        State.expandSymSumRightProjs_preserves_envIsEnvVal _ _ _ _ hΩ₁.envIsEnvVal,
        State.expandSymSumRightProjs_preserves_sharedLoansTyped _ _ _ _ hΩ₁.sharedLoansTyped⟩
    · exact ⟨State.expandSymSumLeftProjs_preserves_allUniqueAbs _ _ _ _ hΩ₁.allUniqueAbs,
        State.expandSymSumLeftProjs_preserves_noMixedLoans _ _ _ _ hΩ₁.noMixedLoans,
        State.expandSymSumLeftProjs_preserves_uniqueSym _ _ _ _ hΩ₁.uniqueSym,
        State.expandSymSumLeftProjs_preserves_uniqueLoanMut _ _ _ _ hΩ₁.uniqueLoanMut,
        State.expandSymSumLeftProjs_preserves_uniqueBorrowMut _ _ _ _ hΩ₁.uniqueBorrowMut,
        State.expandSymSumLeftProjs_preserves_noStackedLoanShr _ _ _ _ hΩ₁.noStackedLoanShr,
        State.expandSymSumLeftProjs_preserves_envIsEnvVal _ _ _ _ hΩ₁.envIsEnvVal,
        State.expandSymSumLeftProjs_preserves_sharedLoansTyped _ _ _ _ hΩ₁.sharedLoansTyped⟩
  have hu' : Ω'.UniqueLoanShr := by cases isLeft; exact State.expandSymSumRightProjs_preserves_uniqueLoanShr _ _ _ _ hu₁; exact State.expandSymSumLeftProjs_preserves_uniqueLoanShr _ _ _ _ hu₁
  have hz' : Ω'.LoanShrClean := by cases isLeft; exact State.expandSymSumRightProjs_preserves_loanShrClean _ _ _ _ hz₁; exact State.expandSymSumLeftProjs_preserves_loanShrClean _ _ _ _ hz₁
  have hno' : Ω'.EnvBorrowsHaveLoan := by cases isLeft; exact State.expandSymSumRightProjs_preserves_envBorrowsHaveLoan _ _ _ _ hno₁; exact State.expandSymSumLeftProjs_preserves_envBorrowsHaveLoan _ _ _ _ hno₁
  have hshr' : Ω'.SharedLoansBorrowsHaveLoan := by cases isLeft; exact State.expandSymSumRightProjs_preserves_sharedLoansBorrowsHaveLoan _ _ _ _ hshr₁; exact State.expandSymSumLeftProjs_preserves_sharedLoansBorrowsHaveLoan _ _ _ _ hshr₁
  have hwt' : StateSymWT Ω' ρ_out := fun σ' τ' hc => by
    have hc₁ : stateContainsSymWithTy Ω₁ σ' τ' := by
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨B', hB', v, hv, hcv⟩
      · exact .inl ⟨id, v, hget_mid id ▸ hg, hv⟩
      · have hB_m : ∃ B ∈ Ω₁.abs, B.vals = B'.vals := by
          dsimp only [Ω'] at hB'; cases isLeft
          · simp only [Bool.false_eq_true, ↓reduceIte, State.expandSymSumRightProjs, List.mem_map] at hB'
            obtain ⟨B, hB, rfl⟩ := hB'; exact ⟨B, hB, rfl⟩
          · simp only [↓reduceIte, State.expandSymSumLeftProjs, List.mem_map] at hB'
            obtain ⟨B, hB, rfl⟩ := hB'; exact ⟨B, hB, rfl⟩
        obtain ⟨B, hB, hv_eq⟩ := hB_m; exact .inr ⟨B, hB, v, hv_eq ▸ hv, hcv⟩
    rcases stateContainsSymWithTy_of_update hΩ.allUniqueAbs hupd hc₁ with hold | hnew
    · have hcs : Ω.containsSym σ' := by
        rcases hold with ⟨id, u, hg, hu⟩ | ⟨A, hA, u, hu, hu'⟩
        · exact Or.inl ⟨id, u, hg, containsSym_of_valContainsSymWithTy hu⟩
        · exact Or.inr ⟨A, hA, by
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
            exact Or.inl ⟨u, hu, containsSym_of_valContainsSymWithTy hu'⟩⟩
      obtain ⟨hv, hget, hty⟩ := hwf.symWT σ' τ' hold
      exact ⟨hv, (hρ_old σ' hcs).trans hget, hty⟩
    · have hmk : ∀ (s₀ : SymId) (t₀ : Ty),
          valContainsSymWithTy (Val.mkSym s₀ t₀) σ' τ' = Bool.true → σ' = s₀ ∧ τ' = t₀ := fun s₀ t₀ hcm => by
        cases hb : t₀.hasBorrows <;> simp [Val.mkSym, hb, valContainsSymWithTy] at hcm <;> exact ⟨hcm.1.symm, hcm.2.symm⟩
      have hsub_new : valContainsSymWithTy (Val.mkSym σ_new sub_ty) σ' τ' = Bool.true := by
        cases isLeft <;> simpa [w, sub_ty, valContainsSymWithTy] using hnew
      obtain ⟨rfl, rfl⟩ := hmk σ_new sub_ty hsub_new; exact hρ_new
  have hproj' : StateProjWF Ω' := by
    cases isLeft
    · exact StateProjWF.preserves_expandSymSumRight hΩ.allUniqueAbs hΩ.uniqueSym hwf.projWF hlook hfresh hupd huniq
    · exact StateProjWF.preserves_expandSymSumLeft hΩ.allUniqueAbs hΩ.uniqueSym hwf.projWF hlook hfresh hupd huniq
  have hwaits' : Ω'.WaitsOnWF := by
    have hw₁ := hwf.waitsOnWF.of_update hupd
    cases isLeft
    · exact hw₁.expandSymSumRightProjs σ σ_new τ₁
    · exact hw₁.expandSymSumLeftProjs σ σ_new τ₀
  have hpp' : Ω'.PendingProjWF := by
    have hpp₁ : Ω₁.PendingProjWF := PendingProjWF.of_update_nonIgnored_es hwf.pendingProjWF hΩ.allUniqueAbs
      hlook hupd (fun _ _ he => by cases he) (fun _ he => by cases he)
      (State.update_preserves_containsLoanMut_of_noLoanMut_es hΩ.allUniqueAbs hlook hupd (fun _ => rfl))
    have hstep_abs : Ω'.abs = Ω₁.abs.map (fun A => { A with projs := A.projs.flatMap (expandSumProjStep_es isLeft σ σ_new) }) := by
      dsimp only [Ω']; cases isLeft
      · simp [State.expandSymSumRightProjs, RegionAbs.expandSymSumRight, expandSumProjStep_es_eq (τ₀ := τ₀) (τ₁ := τ₁)]
      · simp [State.expandSymSumLeftProjs, RegionAbs.expandSymSumLeft, expandSumProjStep_es_eq (τ₀ := τ₀) (τ₁ := τ₁)]
    have hmap : ∀ {A : RegionAbs} {p : AbsProj}, p.isPending = Bool.true →
        p ∈ A.projs.flatMap (expandSumProjStep_es isLeft σ σ_new) → p ∈ A.projs := fun {A p} hp hmem => by
      simp only [List.mem_flatMap] at hmem; obtain ⟨q, hq, hpq⟩ := hmem
      cases hqp : q.isPending
      · have := absProj_expandSumStep_isPending (isLeft := isLeft) (σ := σ) (σ_new := σ_new) q hqp p hpq; rw [hp] at this; cases this
      · cases q with
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp only [expandSumProjStep_es, List.mem_singleton] at hpq; exact hpq ▸ hq
        | _ => cases hqp
    exact {
      loan_ty := fun C' hC' ℓ τ R hp => by
        rw [hstep_abs] at hC'; obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'; exact hpp₁.loan_ty C hC ℓ τ R (hmap rfl hp)
      loan_borrow := fun C' hC' ℓ τ R hp => by
        rw [hstep_abs] at hC'; obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
        obtain ⟨B, hB, hbm, hbw⟩ := hpp₁.loan_borrow C hC ℓ τ R (hmap rfl hp)
        exact ⟨{ B with projs := B.projs.flatMap (expandSumProjStep_es isLeft σ σ_new) },
          hstep_abs ▸ List.mem_map_of_mem hB, hbm, hbw⟩
      borrow_ty := fun C' hC' ℓ τ R hp => by
        rw [hstep_abs] at hC'; obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'; exact hpp₁.borrow_ty C hC ℓ τ R (hmap rfl hp)
      borrow_loan := fun C' hC' ℓ τ R hp => by
        rw [hstep_abs] at hC'; obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
        obtain ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩ := hpp₁.borrow_loan C hC ℓ τ R (hmap rfl hp)
        · exact .inl ⟨id, v, (hget_mid id).symm ▸ hg, hc⟩
        · exact .inr ⟨{ B with projs := B.projs.flatMap (expandSumProjStep_es isLeft σ σ_new) },
            hstep_abs ▸ List.mem_map_of_mem hB, hc⟩
    }
  have hslot' : Ω'.PendingProjSlotWF := by
    have hslot₁ : Ω₁.PendingProjSlotWF := hwf.pendingProjSlotWF.of_update hupd
    have hstep_abs : Ω'.abs = Ω₁.abs.map (fun A => { A with projs := A.projs.flatMap (expandSumProjStep_es isLeft σ σ_new) }) := by
      dsimp only [Ω']; cases isLeft
      · simp [State.expandSymSumRightProjs, RegionAbs.expandSymSumRight, expandSumProjStep_es_eq (τ₀ := τ₀) (τ₁ := τ₁)]
      · simp [State.expandSymSumLeftProjs, RegionAbs.expandSymSumLeft, expandSumProjStep_es_eq (τ₀ := τ₀) (τ₁ := τ₁)]
    have hpres : ∀ p : AbsProj,
        (p.isPending = Bool.false ∧ ∀ q ∈ expandSumProjStep_es isLeft σ σ_new p, q.isPending = Bool.false) ∨
          expandSumProjStep_es isLeft σ σ_new p = [p] := fun p => by
      cases p with
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact .inr rfl
      | projLoans s t R =>
        exact .inl ⟨rfl, absProj_expandSumStep_isPending (.projLoans s t R) rfl⟩
      | projBorrows s t R =>
        exact .inl ⟨rfl, absProj_expandSumStep_isPending (.projBorrows s t R) rfl⟩
    have auxL : ∀ ps : List AbsProj,
        ((ps.flatMap (expandSumProjStep_es isLeft σ σ_new)).filterMap AbsProj.pendingProjLoansSlotData?) =
          ps.filterMap AbsProj.pendingProjLoansSlotData? := fun ps => by
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        rcases hpres p with ⟨hpnp, hqnp⟩ | hfp
        · have hnil : ((expandSumProjStep_es isLeft σ σ_new p).filterMap AbsProj.pendingProjLoansSlotData?) = [] := by
            rw [List.filterMap_eq_nil_iff]; intro q hq
            have h1 := hqnp q hq
            cases q <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at h1 <;> rfl
          have hpn : p.pendingProjLoansSlotData? = none := by
            cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hpnp <;> rfl
          rw [List.flatMap_cons, List.filterMap_append, hnil, List.nil_append, List.filterMap_cons, hpn]
          exact ih
        · rw [List.flatMap_cons, hfp, List.singleton_append, List.filterMap_cons, List.filterMap_cons]
          cases p.pendingProjLoansSlotData? <;> simp [ih]
    have auxB : ∀ ps : List AbsProj,
        ((ps.flatMap (expandSumProjStep_es isLeft σ σ_new)).filterMap AbsProj.pendingProjBorrowsSlotData?) =
          ps.filterMap AbsProj.pendingProjBorrowsSlotData? := fun ps => by
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        rcases hpres p with ⟨hpnp, hqnp⟩ | hfp
        · have hnil : ((expandSumProjStep_es isLeft σ σ_new p).filterMap AbsProj.pendingProjBorrowsSlotData?) = [] := by
            rw [List.filterMap_eq_nil_iff]; intro q hq
            have h1 := hqnp q hq
            cases q <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at h1 <;> rfl
          have hpn : p.pendingProjBorrowsSlotData? = none := by
            cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hpnp <;> rfl
          rw [List.flatMap_cons, List.filterMap_append, hnil, List.nil_append, List.filterMap_cons, hpn]
          exact ih
        · rw [List.flatMap_cons, hfp, List.singleton_append, List.filterMap_cons, List.filterMap_cons]
          cases p.pendingProjBorrowsSlotData? <;> simp [ih]
    have auxR : ∀ (ℓ : Loan) (ps : List AbsProj),
        ((ps.flatMap (expandSumProjStep_es isLeft σ σ_new)).filter fun p => p.isPendingProjLoans && p.containsLoan ℓ) =
          ps.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ := fun ℓ ps => by
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        rcases hpres p with ⟨hpnp, hqnp⟩ | hfp
        · have hnil : ((expandSumProjStep_es isLeft σ σ_new p).filter fun q => q.isPendingProjLoans && q.containsLoan ℓ) = [] := by
            rw [List.filter_eq_nil_iff]; intro q hq
            have h1 := hqnp q hq
            cases q <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at h1 ⊢
          have hpf : (p.isPendingProjLoans && p.containsLoan ℓ) = Bool.false := by
            cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hpnp ⊢
          rw [List.flatMap_cons, List.filter_append, hnil, List.nil_append, List.filter_cons, hpf]
          exact ih
        · rw [List.flatMap_cons, hfp, List.singleton_append, List.filter_cons, List.filter_cons]
          split <;> simp [ih]
    exact {
      inSlotNodup := fun A' hA' => by
        rw [hstep_abs] at hA'; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
        dsimp only [RegionAbs.pendingProjLoansData]; rw [auxL]; exact hslot₁.inSlotNodup A hA
      outSlotNodup := fun A' hA' => by
        rw [hstep_abs] at hA'; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
        dsimp only [RegionAbs.pendingProjBorrowsData]; rw [auxB]; exact hslot₁.outSlotNodup A hA
      pendRegionsNodup := fun ℓ => by
        have hm : (Ω'.abs.flatMap fun A =>
            (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) =
            (Ω₁.abs.flatMap fun A =>
              (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) := by
          rw [hstep_abs, List.flatMap_map]
          congr 1; funext A; exact congrArg (fun ps => ps.flatMap AbsProj.regions) (auxR ℓ A.projs)
        rw [hm]; exact hslot₁.pendRegionsNodup ℓ
      loanNoRefInRef := fun A' hA' ℓ τ R hp => by
        rw [hstep_abs] at hA'; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
        obtain ⟨p, hp₀, hqm⟩ := List.mem_flatMap.mp hp
        rcases hpres p with ⟨_, hqnp⟩ | hfp
        · have h1 := hqnp _ hqm; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at h1
        · rw [hfp, List.mem_singleton] at hqm; subst hqm
          exact hslot₁.loanNoRefInRef A hA ℓ τ R hp₀
    }
  have habs_nr' : ∀ A ∈ Ω'.abs, ∀ u ∈ A.vals, absValNoNestedRef u = Bool.true := by
    have hmk_nn : ∀ s₀ t₀, absValNoNestedRef (Val.mkSym s₀ t₀) = Bool.true := fun s₀ t₀ => by
      cases hb : t₀.hasBorrows <;> simp [Val.mkSym, hb, absValNoNestedRef]
    have hw_nn : absValNoNestedRef w = Bool.true := by cases isLeft <;> simp [w, absValNoNestedRef, hmk_nn]
    have habs_nr₁ := absNoNestedRef_of_update hΩ.allUniqueAbs hupd hwf.absNoNestedRef
      (fun _ => ⟨hw_nn, fun u hu hok => by rw [hlook] at hu; cases hu; simp [absBorrowMutPayloadOK] at hok⟩)
    intro A' hA' u hu
    have hB_m : ∃ A ∈ Ω₁.abs, A.vals = A'.vals := by
      dsimp only [Ω'] at hA'; cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte, State.expandSymSumRightProjs, List.mem_map] at hA'
        obtain ⟨A, hA, rfl⟩ := hA'; exact ⟨A, hA, rfl⟩
      · simp only [↓reduceIte, State.expandSymSumLeftProjs, List.mem_map] at hA'
        obtain ⟨A, hA, rfl⟩ := hA'; exact ⟨A, hA, rfl⟩
    obtain ⟨A, hA, hv_eq⟩ := hB_m
    exact habs_nr₁ A hA u (hv_eq ▸ hu)
  have hstatic₁ := hwf.staticRegionsWF.of_update_val_rule hlook hupd huniq
    ⟨fun h => by simp [LLBCSharp.Val.isStaticAbsVal] at h,
     fun h => by simp [LLBCSharp.Val.isStaticShrPayload] at h⟩
  have hstatic' : Ω'.StaticRegionsWF := by
    dsimp only [Ω']; cases isLeft
    · exact hstatic₁.expandSymSumRightProjs σ σ_new τ₁
    · exact hstatic₁.expandSymSumLeftProjs σ σ_new τ₀
  exact ⟨hwf1, hu', hz', hno', hshr', hwt', hproj', hwaits', hpp', hslot', habs_nr', hstatic'⟩

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem ExtSymCtxPin.of_expandSymSum_branch {isLeft : Bool} {S_sym_ext S_sym S_sym' : SymCtx}
    {Ω Ω_mid : State} {h : Hole} {σ σ_new : SymId} {τ₀ τ₁ : Ty}
    (hExt : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hfresh : Ω.FreshSym σ_new)
    (hupd : Ω.update h (if isLeft then .left (Val.mkSym σ_new τ₀) τ₁
      else .right (Val.mkSym σ_new τ₁) τ₀) = some Ω_mid)
    (hS : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ') :
    ExtSymCtxPin S_sym_ext S_sym'
      (if isLeft then Ω_mid.expandSymSumLeftProjs σ σ_new τ₀ else Ω_mid.expandSymSumRightProjs σ σ_new τ₁) := by
  let Ω' := if isLeft then Ω_mid.expandSymSumLeftProjs σ σ_new τ₀ else Ω_mid.expandSymSumRightProjs σ σ_new τ₁
  have hstep_abs : Ω'.abs = Ω_mid.abs.map (fun A => { A with projs := A.projs.flatMap (expandSumProjStep_es isLeft σ σ_new) }) := by
    dsimp only [Ω']; cases isLeft
    · simp [State.expandSymSumRightProjs, RegionAbs.expandSymSumRight, expandSumProjStep_es_eq (τ₀ := τ₀) (τ₁ := τ₁)]
    · simp [State.expandSymSumLeftProjs, RegionAbs.expandSymSumLeft, expandSumProjStep_es_eq (τ₀ := τ₀) (τ₁ := τ₁)]
  intro σ_e sr hs
  obtain ⟨⟨B, hB, τ_b, R_b, hpB⟩, hnl, hnv, hss⟩ := hExt σ_e sr hs
  have hcs := State.containsSym_of_projBorrows' hB hpB
  have hne : σ_new ≠ σ_e := fun he => hfresh (he ▸ hcs)
  have hprojs₁ := State.abs_map_projs_update' hupd
  obtain ⟨B₁, hB₁, hpeq₁⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem (f := RegionAbs.projs) hB)
  have hmk_sym : ∀ {s t}, (Val.mkSym s t).containsSym σ_e = Bool.true → s = σ_e := fun {s t} hc => by
    cases hb : t.hasBorrows <;> simp [Val.mkSym, hb, Val.containsSym] at hc <;> exact hc.symm
  refine ⟨?_, ?_, ?_, (hS σ_e (fun hfr => hfr hcs)).trans hss⟩
  · refine ⟨{ B₁ with projs := B₁.projs.flatMap (expandSumProjStep_es isLeft σ σ_new) },
      hstep_abs ▸ List.mem_map_of_mem hB₁, τ_b, R_b, ?_⟩
    exact List.mem_flatMap.mpr ⟨.projBorrows σ_e τ_b R_b, hpeq₁ ▸ hpB, by simp [expandSumProjStep_es]⟩
  · intro B' hB' p hp hpl hpid
    rw [hstep_abs] at hB'
    obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB'
    obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hp
    obtain ⟨C₀, hC₀, hpeq₀⟩ := List.mem_map.mp (hprojs₁.symm ▸ List.mem_map_of_mem (f := RegionAbs.projs) hC₁)
    cases q with
    | projLoans s t R_q =>
      cases t with
      | sum a b =>
        dsimp only [expandSumProjStep_es] at hpq
        by_cases hs : (s == σ) = true
        · simp only [hs, ↓reduceIte] at hpq
          by_cases hreg : Ty.containsAnyRegion R_q (if isLeft then a else b) = true
          · simp only [hreg, ↓reduceIte, List.mem_singleton] at hpq; subst hpq; exact hne hpid
          · simp [hreg] at hpq
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hpq; subst hpq
          exact hnl C₀ hC₀ (.projLoans s (.sum a b) R_q) (hpeq₀ ▸ hq) rfl hpid
      | _ =>
        simp only [expandSumProjStep_es, List.mem_singleton] at hpq; subst hpq
        exact hnl C₀ hC₀ (.projLoans s _ _) (hpeq₀ ▸ hq) rfl hpid
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp only [expandSumProjStep_es, List.mem_singleton] at hpq; subst hpq; cases hpl
  · intro hc
    have hc₁ : Ω_mid.containsValsSym σ_e := by
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨B', hB', hv⟩
      · have hg' : Ω_mid.get? id = some v := by cases isLeft <;> exact hg
        exact .inl ⟨id, v, hg', hv⟩
      · rw [hstep_abs] at hB'; obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB'; exact .inr ⟨C₁, hC₁, hv⟩
    rcases EnvStateITree.containsValsSym_of_update hupd hc₁ with hwc | hΩc
    · cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte] at hwc
        exact hne (hmk_sym (t := τ₁) (by simpa [Val.containsSym] using hwc))
      · simp only [↓reduceIte] at hwc
        exact hne (hmk_sym (t := τ₀) (by simpa [Val.containsSym] using hwc))
    · exact hnv hΩc

end ExpandSumHelpers

/-! ## Section 2: `OwnAbsEntryNested.expandSymSum_branch` (`Left` & `Right`) -/

section AbsExpandSumNested

private theorem mem_extraTable_es {isLeft : Bool} {σ σ_new : SymId} {τ₀ τ₁ : Ty}
    {tbl : List ((SlotKey × DataTy) × DataVal)} {ps : List AbsProj} {e : (SlotKey × DataTy) × DataVal}
    (he : e ∈ ps.flatMap (if isLeft then expandSymSumLeftEntry σ σ_new τ₀ τ₁ tbl else expandSymSumRightEntry σ σ_new τ₀ τ₁ tbl)) :
    ∃ R_p d dv, e = ((SlotKey.symProj σ R_p, d), dv) := by
  obtain ⟨p, _, hep⟩ := List.mem_flatMap.mp he
  cases p with
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
    cases isLeft <;> simp [expandSymSumLeftEntry, expandSymSumRightEntry] at hep
  | projLoans _ τ' R' =>
    cases τ' with
    | sum τ₀' τ₁' =>
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte, expandSymSumRightEntry] at hep; split at hep
        · cases h0 : giveBackDataTy? R' τ₀' <;> cases h1 : giveBackDataTy? R' τ₁' <;>
            simp only [h0, h1, List.mem_singleton, List.not_mem_nil] at hep
          all_goals exact ⟨R', _, _, hep⟩
        · cases hep
      · simp only [↓reduceIte, expandSymSumLeftEntry] at hep; split at hep
        · cases h0 : giveBackDataTy? R' τ₀' <;> cases h1 : giveBackDataTy? R' τ₁' <;>
            simp only [h0, h1, List.mem_singleton, List.not_mem_nil] at hep
          all_goals exact ⟨R', _, _, hep⟩
        · cases hep
    | _ => cases isLeft <;> simp [expandSymSumLeftEntry, expandSymSumRightEntry] at hep

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem list_zip_take_right_es {α β : Type _} (xs : List α) (ys : List β) :
    xs.zip ys = xs.zip (ys.take xs.length) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [ih ys]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem lookupSlotDataVal_middle_nonChildOut_es {pid cid : AbsId} {i : Nat} {dty : DataTy}
    (pfx : List ((SlotKey × DataTy) × DataVal))
    {m₀ m₁ : List ((SlotKey × DataTy) × DataVal)}
    (hm₀ : ∀ x ∈ m₀, x.1.1 ≠ SlotKey.childOut pid cid i)
    (hm₁ : ∀ x ∈ m₁, x.1.1 ≠ SlotKey.childOut pid cid i)
    (tl : List ((SlotKey × DataTy) × DataVal)) :
    lookupSlotDataVal (pfx ++ (m₀ ++ tl)) (.childOut pid cid i, dty) =
      lookupSlotDataVal (pfx ++ (m₁ ++ tl)) (.childOut pid cid i, dty) := by
  have hskip : ∀ (xs : List ((SlotKey × DataTy) × DataVal)),
      (∀ x ∈ xs, x.1.1 ≠ SlotKey.childOut pid cid i) →
      lookupSlotDataVal (xs ++ tl) (.childOut pid cid i, dty) = lookupSlotDataVal tl (.childOut pid cid i, dty) := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.cons_append, lookupSlotDataVal, List.findSome?_cons]
      have hne : (x.1 == (.childOut pid cid i, dty)) = Bool.false :=
        beq_false_of_ne fun he => hxs x (.head _) (congrArg Prod.fst he)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih fun y hy => hxs y (.tail _ hy)
  induction pfx with
  | nil => exact (hskip m₀ hm₀).trans (hskip m₁ hm₁).symm
  | cons x pfx ih =>
    by_cases h : x.1 = (.childOut pid cid i, dty)
    · simp [List.cons_append, lookupSlotDataVal, h]
    · simp only [List.cons_append, lookupSlotDataVal, List.findSome?_cons, beq_false_of_ne h,
        Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem OwnAbsEntryNested.expandSymSum_branch {isLeft : Bool} {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {σ σ_new : SymId} {τ₀ τ₁ : Ty}
    {sub_llbc : LLBC.Val} {other_llbc_ty : LLBC.Ty} {shrOrig : ShrList} {isOwn : Bool} {backA : BackClosure Eff}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hS_old : S_sym σ = some (if isLeft then
        (if isOwn then .owned (.left sub_llbc other_llbc_ty) shrOrig
         else .shared (.left sub_llbc other_llbc_ty) shrOrig)
      else
        (if isOwn then .owned (.right sub_llbc other_llbc_ty) shrOrig
         else .shared (.right sub_llbc other_llbc_ty) shrOrig)))
    (hS_new : ∃ r_new : SymReal, S_sym' σ_new = some r_new ∧ r_new.lv = sub_llbc ∧ r_new.shrOrig = shrOrig)
    (hS_other : ∀ p ∈ A.projs, p.isPending = Bool.false → p.symId ≠ σ → S_sym' p.symId = S_sym p.symId)
    (hproj_sum : ∀ τ' R, AbsProj.projLoans σ τ' R ∈ A.projs → EqUpToRegions τ' (.sum τ₀ τ₁))
    (hno_pb : ∀ τ' R, AbsProj.projBorrows σ τ' R ∈ A.projs → False)
    (hnd_in : A.inSlotData.Nodup)
    (hnd_in' : (if isLeft then A.expandSymSumLeft σ σ_new τ₀ else A.expandSymSumRight σ σ_new τ₁).inSlotData.Nodup)
    (hne : σ_new ≠ σ)
    (hshr_none : ∀ τ₀' τ₁' R, AbsProj.projLoans σ (.sum τ₀' τ₁') R ∈ A.projs →
      (if isLeft then τ₀' else τ₁').containsAnyRegion R = Bool.false →
      (emp : IProp GF) ⊢ ProjResShr γt R shrOrig (if isLeft then τ₀' else τ₁') sub_llbc)
    (hloanChild : ∀ ℓ₁ k₁, ctx.loanChildSlot? ℓ₁ = some k₁ → ∃ pid cid i, k₁ = .childOut pid cid i)
    (hback_old : ρ.getBack A.absId = some backA)
    (hback_new : ρ'.getBack A.absId = some (if isLeft
        then wrapBackExpandSumLeft σ σ_new τ₀ τ₁ A backA
        else wrapBackExpandSumRight σ σ_new τ₀ τ₁ A backA)) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym' ρ' ctx q_req f_out
        (if isLeft then A.expandSymSumLeft σ σ_new τ₀ else A.expandSymSumRight σ σ_new τ₁)
        extraOuts extraIn extraShrOuts extraShrIn := by
  let A' := if isLeft then A.expandSymSumLeft σ σ_new τ₀ else A.expandSymSumRight σ σ_new τ₁
  let f := expandSumProjStep_es isLeft σ σ_new
  have hA'_def : A' = { A with projs := A.projs.flatMap f } := by
    dsimp only [A', f]; cases isLeft
    · simp [RegionAbs.expandSymSumRight, expandSumProjStep_es_eq (τ₀ := τ₀) (τ₁ := τ₁)]
    · simp [RegionAbs.expandSymSumLeft, expandSumProjStep_es_eq (τ₀ := τ₀) (τ₁ := τ₁)]
  obtain ⟨r_new, hS_new_eq, hlv_new, hshr_new_eq⟩ := hS_new
  have hS_old' : ∃ r_old : SymReal, S_sym σ = some r_old ∧
      r_old.lv = (if isLeft then .left sub_llbc other_llbc_ty else .right sub_llbc other_llbc_ty) ∧
      r_old.shrOrig = shrOrig := by
    rw [hS_old]; cases isLeft <;> cases isOwn <;> exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨r_old, hS_old_eq, hlv_old, hshr_old⟩ := hS_old'
  have hf_loans_only : ∀ s t r, AbsProj.projLoans s t r ∈ A.projs →
      ∀ q ∈ f (.projLoans s t r), q.isProjBorrows = Bool.false := by
    intro s t r _ q hq; dsimp only [f, expandSumProjStep_es] at hq
    cases t with
    | sum a b =>
      dsimp only at hq; split at hq
      · split at hq <;> simp_all [AbsProj.isProjBorrows]
      · simp only [List.mem_singleton] at hq; subst hq; rfl
    | _ => simp only [List.mem_singleton] at hq; subst hq; rfl
  have hf_pb : ∀ s t r, AbsProj.projBorrows s t r ∈ A.projs →
      f (.projBorrows s t r) = [.projBorrows s t r] ∧ S_sym' s = S_sym s := fun s t r hm =>
    ⟨rfl, hS_other _ hm rfl (fun heq => hno_pb t r (heq ▸ hm))⟩
  have hA'_projs : A'.projs = A.projs.flatMap f := by rw [hA'_def]
  have hpend_l := fun s t R q hq => (absProj_expandSumStep_pending_loans_only isLeft σ σ_new s t R q hq).1
  have hpend_b := fun s t R q hq => (absProj_expandSumStep_pending_loans_only isLeft σ σ_new s t R q hq).2
  have hppj_A' : A'.pendingProjLoansData = A.pendingProjLoansData := by
    dsimp only [RegionAbs.pendingProjLoansData]; rw [hA'_projs]
    exact absPendingProj_flatMap_slotData_eq_es _
      (fun s t R q hq => by have h := hpend_l s t R q hq; cases q <;> simp_all [AbsProj.isPendingProjLoans, AbsProj.pendingProjLoansSlotData?])
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs
  have hpbd_A' : A'.pendingProjBorrowsData = A.pendingProjBorrowsData := by
    dsimp only [RegionAbs.pendingProjBorrowsData]; rw [hA'_projs]
    exact absPendingProj_flatMap_slotData_eq_es _
      (fun s t R q hq => by have h := hpend_b s t R q hq; cases q <;> simp_all [AbsProj.isPendingProjBorrows, AbsProj.pendingProjBorrowsSlotData?])
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs
  have hA'_waits : A'.waitsOn = A.waitsOn := by rw [hA'_def]
  have hA'_absId : A'.absId = A.absId := by rw [hA'_def]
  have hA'_noPureShr : A'.noPureShr = A.noPureShr := by rw [hA'_def]
  have hch_A' : A'.childOutSlotData ctx.edgeChildTys = A.childOutSlotData ctx.edgeChildTys := by
    dsimp only [RegionAbs.childOutSlotData]; rw [hA'_waits, hA'_absId]
  have hbv : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := by rw [hA'_def]; rfl
  have hfl_pb := fun s t r hm => (hf_pb s t r hm).1
  have hfl_l1 := fun s t r hm q hq => hf_loans_only s t r hm q hq
  have hnout : A'.numOutSlots = A.numOutSlots := by
    simp only [RegionAbs.numOutSlots_eq, ← regionAbsBorrowMutTys_length]
    change (regionAbsBorrowMutTys A').length + (A'.projs.filterMap AbsProj.projBorrowsSlotData?).length = _
    rw [hbv, hA'_projs, filterMap_projBorrows_flatMap_eq_of_projLoans_only hfl_l1 hfl_pb]
  have hallOut : A'.allOutSlotData = A.allOutSlotData := by
    have hpj : A'.projBorrowsData = A.projBorrowsData := by
      dsimp only [RegionAbs.projBorrowsData]; rw [hA'_projs]; exact filterMap_projBorrows_flatMap_eq_of_projLoans_only hfl_l1 hfl_pb
    have hbmd : A'.borrowsMutData = A.borrowsMutData := by rw [hA'_def]; rfl
    simp [RegionAbs.allOutSlotData, RegionAbs.outSlotData, hbmd, hpj, hpbd_A']
  have hpso_same : absProjShrOutputs (GF := GF) γt S_sym A.projs = absProjShrOutputs γt S_sym' A'.projs := by
    rw [hA'_projs]; exact absProjShrOutputs_flatMap_eq_of_projLoans_only (GF := GF) (γt := γt) hfl_l1 hf_pb
  have hpout_same : ∀ hvs, absProjMutOutputs (GF := GF) γt S_sym A.projs hvs = absProjMutOutputs γt S_sym' A'.projs hvs := fun hvs => by
    rw [hA'_projs]; exact absProjMutOutputs_flatMap_eq_of_projLoans_only hfl_l1 hf_pb
  have hpend_si : absPendingProjShrInputs (GF := GF) γt ctx A'.projs = absPendingProjShrInputs γt ctx A.projs := by
    rw [hA'_projs]; exact absPendingProjShrInputs_flatMap_eq_es hpend_l (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs
  have hpend_in : ∀ hvs, absPendingProjInputs (GF := GF) γt ctx A'.projs hvs = absPendingProjInputs γt ctx A.projs hvs := by
    rw [hA'_projs]; exact absPendingProjInputs_flatMap_eq_es hpend_l (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs
  have hpend_so : absPendingProjShrOutputs (GF := GF) γt M ctx A'.projs = absPendingProjShrOutputs γt M ctx A.projs := by
    rw [hA'_projs]; exact absPendingProjShrOutputs_flatMap_eq_es hpend_b (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs
  have hpend_out : ∀ tbl hvs, absPendingProjOutputs (GF := GF) γt M ctx tbl A'.projs hvs =
      absPendingProjOutputs γt M ctx tbl A.projs hvs := fun tbl hvs => by
    rw [hA'_projs]; exact absPendingProjOutputs_flatMap_eq_es hpend_b (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs hvs
  dsimp only [OwnAbsEntryNested]
  have hisStatic_sum : (if isLeft then A.expandSymSumLeft σ σ_new τ₀ else A.expandSymSumRight σ σ_new τ₁).isStatic =
      A.isStatic := by
    change A'.isStatic = A.isStatic; rw [hA'_def]; rfl
  rw [hisStatic_sum]
  by_cases hs_sum : A.isStatic = Bool.true
  · simp only [hs_sum, ↓reduceIte]
    iintro ⟨#Hag, %_, %_, %hq, %hf, %hwf, %heo, %hei, %heso, %hesi⟩
    have hp := ((RegionAbs.staticWFExt_iff A).mp hwf).1
    have hA_eq : (if isLeft then A.expandSymSumLeft σ σ_new τ₀ else A.expandSymSumRight σ σ_new τ₁) = A := by
      change A' = A; rw [hA'_def, hp]; cases A; dsimp only at hp ⊢; subst hp; rfl
    isplitl []; · rw [hA_eq]; iexact Hag
    iexists (if isLeft then wrapBackExpandSumLeft σ σ_new τ₀ τ₁ A backA else wrapBackExpandSumRight σ σ_new τ₀ τ₁ A backA)
    ipureintro
    rw [hA_eq]
    exact ⟨hback_new, hq, hf, hwf, heo, hei, heso, hesi⟩
  have hns_sum : A.isStatic = Bool.false := Bool.eq_false_iff.mpr hs_sum
  simp only [hns_sum, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hlook, %hq, %hdisj, %hex⟩, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
  have hvb : v_back = backA := by rw [hback_old] at hlook; cases hlook; rfl
  subst v_back
  have hA'_vals : A'.vals = A.vals := by rw [hA'_def]
  have hA'_ls : ∀ ℓ, A'.containsLoanShr ℓ = A.containsLoanShr ℓ := fun ℓ => by
    simp only [RegionAbs.containsLoanShr, hA'_vals]
  have hA'_br : ∀ ℓ, A'.containsTopBorrowShrRes ℓ = A.containsTopBorrowShrRes ℓ := fun ℓ => by
    simp only [LLBCSharp.RegionAbs.containsTopBorrowShrRes, hA'_vals]
  isplitl []; · rw [hA'_vals]; iexact Hag
  let wrapBack := if isLeft
    then wrapBackExpandSumLeft σ σ_new τ₀ τ₁ A backA
    else wrapBackExpandSumRight σ σ_new τ₀ τ₁ A backA
  iexists wrapBack, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []; · rw [hA'_absId, hA'_waits]; ipureintro; refine ⟨hback_new, (fun ℓ h => ?_), hdisj, hex⟩; rw [hA'_ls]; exact hq ℓ h
  iframe Hraw Hpsh Hpmh Hres
  have hpsi_step : absProjShrInputs (GF := GF) γt S_sym' A'.projs ⊢ absProjShrInputs γt S_sym A.projs := by
    rw [hA'_projs]
    suffices h : ∀ ps : List AbsProj, (∀ p ∈ ps, p ∈ A.projs) →
        absProjShrInputs (GF := GF) γt S_sym' (ps.flatMap f) ⊢ absProjShrInputs γt S_sym ps from
      h A.projs fun _ h => h
    intro ps hsub; induction ps with
    | nil => exact .rfl
    | cons p ps ih =>
      have ih' := ih fun q hq => hsub q (.tail _ hq); have hpA := hsub p (.head _)
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        rw [List.flatMap_cons]; exact ih'
      | projLoans σ' τ' R' =>
        rw [List.flatMap_cons]; by_cases heq : σ' = σ
        · subst σ'; dsimp only [f, expandSumProjStep_es]
          cases hproj_sum τ' R' hpA with | @sum τ₀' τ₁' _ _ _ _ =>
          simp only [beq_self_eq_true, ↓reduceIte]
          dsimp only [absProjShrInputs, projShrAtom]; rw [hS_old_eq]; dsimp only; rw [hlv_old, hshr_old]
          cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte, ProjResShr.expandSymSum_left, ProjResShr.expandSymSum_right]
          · cases hnc : τ₁'.containsAnyRegion R' <;> simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.singleton_append]
            · iintro Htl; isplitl []
              · have hsn : (emp : IProp GF) ⊢ ProjResShr γt R' shrOrig τ₁' sub_llbc := by simpa using hshr_none τ₀' τ₁' R' hpA hnc
                iapply hsn; ipureintro; trivial
              · iapply ih' $$ Htl
            · simp only [absProjShrInputs, projShrAtom, hS_new_eq, hlv_new, hshr_new_eq]; exact BI.sep_mono .rfl ih'
          · cases hnc : τ₀'.containsAnyRegion R' <;> simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.singleton_append]
            · iintro Htl; isplitl []
              · have hsn : (emp : IProp GF) ⊢ ProjResShr γt R' shrOrig τ₀' sub_llbc := by simpa using hshr_none τ₀' τ₁' R' hpA hnc
                iapply hsn; ipureintro; trivial
              · iapply ih' $$ Htl
            · simp only [absProjShrInputs, projShrAtom, hS_new_eq, hlv_new, hshr_new_eq]; exact BI.sep_mono .rfl ih'
        · have hstep : f (.projLoans σ' τ' R') = [.projLoans σ' τ' R'] := by
            cases τ' <;> simp [f, expandSumProjStep_es, beq_false_of_ne heq]
          rw [hstep, List.singleton_append]; dsimp only [absProjShrInputs, projShrAtom]
          have hS := hS_other (.projLoans σ' τ' R') hpA rfl heq
          dsimp only [AbsProj.symId] at hS; rw [hS]; exact BI.sep_mono .rfl ih'
  irevert Hinterp; dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; intro ℓ; rw [hA'_br]; exact hfout ℓ
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw0 Hpsh0 Hpsi Hpend_s Hch_s HexShrIn
    have hp0 : ITree.Iris.pureShrM GF Eff = Bool.true ∧ A.noPureShr = Bool.false := ⟨hp.1, hA'_noPureShr ▸ hp.2⟩
    ihave Hpsi0 : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hpsi]
    · iapply hpsi_step; iexact Hpsi
    irevert Hpend_s Hch_s; rw [hpend_si, hA'_waits, hA'_absId]; iintro Hpend_s Hch_s
    imod Hrel $$ %hp0 %ls_in %hnd Hshr Hraw0 Hpsh0 Hpsi0 Hpend_s Hch_s HexShrIn with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_so, HexShrOut⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    iframe Hshr_out HexShrOut; rw [← hpso_same, hpend_so]; iframe Hpso Hpend_so Hch_so
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_rem, %hnd_in_ls, %hcov_in⟩
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres0 HexIn HexShrIn Hshr Hraw0 Hpsh0 Hpsi
    have h_allIn_len : ∀ B : RegionAbs,
        (B.allInSlotData ctx.edgeChildTys).length =
          B.inSlotData.length + B.pendingProjLoansData.length + (B.childOutSlotData ctx.edgeChildTys).length := fun B => by
      simp only [RegionAbs.allInSlotData, List.length_append, Nat.add_assoc]
    have hle_rem_in : A'.inSlotData.length ≤ allIns.length := by
      rw [hlen_rem, h_allIn_len A']; omega
    let remVals := allIns.take A'.inSlotData.length
    let tail := allIns.drop A'.inSlotData.length
    have hremVals_len : remVals.length = A'.inSlotData.length := List.length_take_of_le hle_rem_in
    let remTable := A'.inSlotData.zip allIns
    have hremTable_eq : remTable = A'.inSlotData.zip remVals := list_zip_take_right_es A'.inSlotData allIns
    let extraFn := if isLeft then expandSymSumLeftEntry σ σ_new τ₀ τ₁ remTable
      else expandSymSumRightEntry σ σ_new τ₀ τ₁ remTable
    let extraTable := A.projs.flatMap extraFn
    let fullArgs := A.inSlotData.map (lookupSlotDataVal (extraTable ++ remTable))
    have hrem_nd : (remTable.map Prod.fst).Nodup := by
      rw [List.map_fst_zip hle_rem_in]; exact hnd_in'
    have hextra_disj : ∀ e ∈ extraTable, ∀ k ∈ remTable, e.1 ≠ k.1 := by
      intro e he k hk heq
      obtain ⟨R_p, d, dv, rfl⟩ := mem_extraTable_es he
      have hkmem : k.1 ∈ A'.inSlotData := (List.of_mem_zip hk).1
      rw [← heq] at hkmem
      simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, hA'_projs, List.mem_append, List.mem_map, List.mem_filterMap] at hkmem
      rcases hkmem with ⟨⟨_, _⟩, _, hkeq⟩ | ⟨q, hq, hqslot⟩
      · cases hkeq
      · obtain ⟨p₀, hp₀, hqp₀⟩ := List.mem_flatMap.mp hq
        cases p₀ with
        | projLoans s₀ t₀ r₀ =>
          cases t₀ with
          | sum a₀ b₀ =>
            dsimp only [f, expandSumProjStep_es] at hqp₀
            by_cases hs₀ : (s₀ == σ) = true
            · simp only [hs₀, ↓reduceIte] at hqp₀
              by_cases hreg : Ty.containsAnyRegion r₀ (if isLeft then a₀ else b₀) = true
              · simp only [hreg, ↓reduceIte, List.mem_singleton] at hqp₀; subst hqp₀
                simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqslot; obtain ⟨_, _, hse⟩ := hqslot; cases hse; exact hne rfl
              · simp [hreg] at hqp₀
            · simp only [hs₀, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hqp₀; subst hqp₀
              simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqslot; obtain ⟨_, _, hse⟩ := hqslot; cases hse; exact hs₀ (beq_self_eq_true σ)
          | _ =>
            simp only [f, expandSumProjStep_es, List.mem_singleton] at hqp₀; subst hqp₀
            simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqslot; obtain ⟨_, _, hse⟩ := hqslot
            have hs₀ : s₀ = σ := by cases hse; rfl
            subst hs₀; cases hproj_sum _ r₀ hp₀
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simp only [f, expandSumProjStep_es, List.mem_singleton] at hqp₀; subst hqp₀; simp [AbsProj.projLoansSlotData?] at hqslot
    have hextra_nd : (extraTable.map Prod.fst).Nodup := by
      refine nodup_map_fst_flatMap_single_of_filterMap_nodup (List.nodup_append.mp hnd_in).2.1 ?_ ?_
      · intro p hp e he
        cases p with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          cases isLeft <;> simp [extraFn, expandSymSumLeftEntry, expandSymSumRightEntry] at he
        | projLoans σ' τ' R' =>
          by_cases hs : (σ' == σ) = true
          · have hsc : σ' = σ := beq_iff_eq.mp hs; subst hsc; cases hproj_sum τ' R' hp with | @sum τ₀' τ₁' _ _ _ _ =>
            dsimp only [AbsProj.projLoansSlotData?]
            cases isLeft <;> simp only [extraFn, Bool.false_eq_true, ↓reduceIte, expandSymSumLeftEntry, expandSymSumRightEntry, hs] at he <;>
              (cases h0 : giveBackDataTy? R' τ₀' <;> cases h1 : giveBackDataTy? R' τ₁' <;>
                simp only [h0, h1, List.mem_singleton, List.not_mem_nil] at he <;> subst he <;> simp [giveBackDataTy?, h0, h1])
          · cases τ' <;> cases isLeft <;> simp [extraFn, expandSymSumLeftEntry, expandSymSumRightEntry, hs] at he
      · intro p _
        cases p with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          cases isLeft <;> simp [extraFn, expandSymSumLeftEntry, expandSymSumRightEntry]
        | projLoans σ' τ' R' =>
          cases τ' with
          | sum a b =>
            by_cases hs : (σ' == σ) = true <;> cases isLeft <;>
              simp only [extraFn, Bool.false_eq_true, ↓reduceIte, expandSymSumLeftEntry, expandSymSumRightEntry, hs] <;>
              first | (cases giveBackDataTy? R' a <;> cases giveBackDataTy? R' b <;> simp) | simp
          | _ => cases isLeft <;> simp [extraFn, expandSymSumLeftEntry, expandSymSumRightEntry]
    have hcomb_nd : ((extraTable ++ remTable).map Prod.fst).Nodup := by
      rw [List.map_append]; exact List.nodup_append.mpr ⟨hextra_nd, hrem_nd, fun k₁ hk₁ k₂ hk₂ heq => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk₁; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hk₂; exact hextra_disj e he k hk heq⟩
    let loans := A.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))
    have hA'_lmd : A'.loansMutData = A.loansMutData := by rw [hA'_def]; rfl
    have hA'_nlm : A'.numLoansMut = A.numLoansMut := by rw [hA'_def]; rfl
    have h1_len : (remVals.take A.numLoansMut).length = loans.length := by
      simp only [loans, List.length_map, RegionAbs.loansMutData_length, RegionAbs.numLoansMut]
      rw [List.length_take_of_le (by rw [hremVals_len, RegionAbs.inSlotData_length, show A'.numLoansMutI = A.numLoansMut from hA'_nlm]; exact Nat.le_add_right _ _)]
    have hrem_split : remTable = loans.zip (remVals.take A.numLoansMut) ++ A'.projLoansData.zip (remVals.drop A.numLoansMut) := by
      have hzip_lhs : remTable = (loans ++ A'.projLoansData).zip (remVals.take A.numLoansMut ++ remVals.drop A.numLoansMut) := by
        rw [hremTable_eq]; simp only [RegionAbs.inSlotData, hA'_lmd, List.take_append_drop]; rfl
      rw [hzip_lhs, List.zip_append h1_len.symm]
    have hloans_map : loans.map (lookupSlotDataVal (extraTable ++ remTable)) = remVals.take A.numLoansMut := by
      have hdisj_l : ∀ x ∈ loans, ∀ e ∈ extraTable, e.1 ≠ x := fun x hx e he heq => by
        obtain ⟨⟨ℓ, _⟩, _, rfl⟩ := List.mem_map.mp hx; obtain ⟨R_p, d, dv, rfl⟩ := mem_extraTable_es he; cases heq
      rw [hrem_split, ← List.append_assoc]
      exact map_lookupSlotDataVal_pfx_zip_append extraTable loans (remVals.take A.numLoansMut)
        (A'.projLoansData.zip (remVals.drop A.numLoansMut)) hdisj_l (List.nodup_append.mp hnd_in).1 h1_len
    have hdrop_rem : remVals.drop A.numLoansMut = A'.projLoansData.map (lookupSlotDataVal remTable) := by
      have h2 : (remVals.drop A.numLoansMut).length = A'.projLoansData.length := by
        rw [List.length_drop, hremVals_len, RegionAbs.inSlotData_length, show A'.numLoansMutI = A.numLoansMut from hA'_nlm]; exact Nat.add_sub_cancel_left _ _
      rw [hrem_split]
      have hnd_in'_l := hA'_lmd ▸ List.nodup_append.mp hnd_in'
      simpa [List.append_nil] using (map_lookupSlotDataVal_pfx_zip_append
        (loans.zip (remVals.take A.numLoansMut)) A'.projLoansData (remVals.drop A.numLoansMut) []
        (fun x hx q hq heq => hnd_in'_l.2.2 q.1 (List.of_mem_zip hq).1 x hx heq) hnd_in'_l.2.1 h2).symm
    have hpmut_step : ∀ ps : List AbsProj, (∀ p ∈ ps, p ∈ A.projs) →
        absProjMutInputs (GF := GF) γt S_sym' (ps.flatMap f)
          ((ps.flatMap f).filterMap AbsProj.projLoansSlotData? |>.map (lookupSlotDataVal remTable)) ⊢
        absProjMutInputs γt S_sym ps
          ((ps.filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal (extraTable ++ remTable))) := by
      intro ps hsub; induction ps with
      | nil => exact .rfl
      | cons p ps ih =>
        have ih' := ih fun q hq => hsub q (.tail _ hq); have hpA := hsub p (.head _)
        cases p with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih'
        | projLoans σ' τ' R' =>
          rw [List.flatMap_cons]; by_cases heq : σ' = σ
          · subst σ'; dsimp only [f, expandSumProjStep_es]
            cases hproj_sum τ' R' hpA with | @sum τ₀' τ₁' _ _ _ _ =>
            simp only [beq_self_eq_true, ↓reduceIte]
            cases isLeft with
            | true =>
              simp only [↓reduceIte]
              cases h0 : giveBackDataTy? R' τ₀' with
              | none =>
                have hsplit_pm : absProjMutInputs (GF := GF) γt S_sym'
                    ((if τ₀'.containsAnyRegion R' = Bool.true then [AbsProj.projLoans σ_new τ₀' R'] else []) ++ ps.flatMap f)
                    ((((if τ₀'.containsAnyRegion R' = Bool.true then [AbsProj.projLoans σ_new τ₀' R'] else []) ++
                        ps.flatMap f).filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable)) =
                    absProjMutInputs γt S_sym' (ps.flatMap f)
                      (((ps.flatMap f).filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable)) := by
                  by_cases hc0 : τ₀'.containsAnyRegion R' = Bool.true <;> simp [hc0, absProjMutInputs, AbsProj.projLoansSlotData?, h0]
                rw [hsplit_pm]
                cases h1 : giveBackDataTy? R' τ₁' with
                | none =>
                  have hgb : giveBackDataTy? R' (.sum τ₀' τ₁') = none := by simp [giveBackDataTy?, h0, h1]
                  simp only [absProjMutInputs, List.filterMap_cons, AbsProj.projLoansSlotData?, hgb, Option.map_none]; exact ih'
                | some d₁ =>
                  have hgb : giveBackDataTy? R' (.sum τ₀' τ₁') = some (.sum .unit d₁) := by simp [giveBackDataTy?, h0, h1]
                  simp only [absProjMutInputs, List.filterMap_cons, List.map_cons, AbsProj.projLoansSlotData?, hgb, Option.map_some]
                  have hmem_ex : ((SlotKey.symProj σ R', DataTy.unit.sum d₁), DataVal.inl (DataVal.lit .unit)) ∈ extraTable :=
                    List.mem_flatMap.mpr ⟨.projLoans σ (.sum τ₀' τ₁') R', hpA, by simp [extraFn, expandSymSumLeftEntry, h0, h1]⟩
                  rw [lookupSlotDataVal_of_mem_nodup hcomb_nd (List.mem_append_left _ hmem_ex)]
                  dsimp only [projMutAtom]; rw [hS_old_eq]; dsimp only; rw [hlv_old]
                  simp only [↓reduceIte, ProjResMut.expandSymSum_left_some hgb]
                  exact BI.emp_sep.2.trans (BI.sep_mono (ProjResMut_unit_of_giveBackDataTy?_none_es sub_llbc h0) ih')
              | some d₀ =>
                have hc0 := containsAnyRegion_of_giveBackDataTy?_some h0
                let o₁ := giveBackDataTy? R' τ₁'
                have hgb : giveBackDataTy? R' (.sum τ₀' τ₁') = some (.sum d₀ (o₁.getD .unit)) := by dsimp only [giveBackDataTy?]; rw [h0]; rfl
                simp only [hc0, ↓reduceIte, List.singleton_append, List.filterMap_cons, List.map_cons,
                  AbsProj.projLoansSlotData?, Option.map_some, absProjMutInputs, h0, hgb]
                have hmem_ex : ((SlotKey.symProj σ R', .sum d₀ (o₁.getD .unit)), DataVal.inl
                    (lookupSlotDataVal remTable (.symProj σ_new R', d₀))) ∈ extraTable :=
                  List.mem_flatMap.mpr ⟨.projLoans σ (.sum τ₀' τ₁') R', hpA, by simp [extraFn, expandSymSumLeftEntry, h0, o₁]⟩
                rw [lookupSlotDataVal_of_mem_nodup hcomb_nd (List.mem_append_left _ hmem_ex)]
                dsimp only [projMutAtom]; rw [hS_new_eq]; dsimp only; rw [hlv_new, hS_old_eq]; dsimp only; rw [hlv_old]
                simp only [↓reduceIte, ProjResMut.expandSymSum_left_some hgb]; exact BI.sep_mono .rfl ih'
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases h1 : giveBackDataTy? R' τ₁' with
              | none =>
                have hsplit_pm : absProjMutInputs (GF := GF) γt S_sym'
                    ((if τ₁'.containsAnyRegion R' = Bool.true then [AbsProj.projLoans σ_new τ₁' R'] else []) ++ ps.flatMap f)
                    ((((if τ₁'.containsAnyRegion R' = Bool.true then [AbsProj.projLoans σ_new τ₁' R'] else []) ++
                        ps.flatMap f).filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable)) =
                    absProjMutInputs γt S_sym' (ps.flatMap f)
                      (((ps.flatMap f).filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable)) := by
                  by_cases hc1 : τ₁'.containsAnyRegion R' = Bool.true <;> simp [hc1, absProjMutInputs, AbsProj.projLoansSlotData?, h1]
                rw [hsplit_pm]
                cases h0 : giveBackDataTy? R' τ₀' with
                | none =>
                  have hgb : giveBackDataTy? R' (.sum τ₀' τ₁') = none := by simp [giveBackDataTy?, h0, h1]
                  simp only [absProjMutInputs, List.filterMap_cons, AbsProj.projLoansSlotData?, hgb, Option.map_none]; exact ih'
                | some d₀ =>
                  have hgb : giveBackDataTy? R' (.sum τ₀' τ₁') = some (.sum d₀ .unit) := by simp [giveBackDataTy?, h0, h1]
                  simp only [absProjMutInputs, List.filterMap_cons, List.map_cons, AbsProj.projLoansSlotData?, hgb, Option.map_some]
                  have hmem_ex : ((SlotKey.symProj σ R', d₀.sum DataTy.unit), DataVal.inr (DataVal.lit .unit)) ∈ extraTable :=
                    List.mem_flatMap.mpr ⟨.projLoans σ (.sum τ₀' τ₁') R', hpA, by simp [extraFn, expandSymSumRightEntry, h0, h1]⟩
                  rw [lookupSlotDataVal_of_mem_nodup hcomb_nd (List.mem_append_left _ hmem_ex)]
                  dsimp only [projMutAtom]; rw [hS_old_eq]; dsimp only; rw [hlv_old]
                  simp only [Bool.false_eq_true, ↓reduceIte, ProjResMut.expandSymSum_right_some hgb]
                  exact BI.emp_sep.2.trans (BI.sep_mono (ProjResMut_unit_of_giveBackDataTy?_none_es sub_llbc h1) ih')
              | some d₁ =>
                have hc1 := containsAnyRegion_of_giveBackDataTy?_some h1
                let o₀ := giveBackDataTy? R' τ₀'
                have hgb : giveBackDataTy? R' (.sum τ₀' τ₁') = some (.sum (o₀.getD .unit) d₁) := by
                  dsimp only [giveBackDataTy?, o₀]; rw [h1]; cases giveBackDataTy? R' τ₀' <;> rfl
                simp only [hc1, ↓reduceIte, List.singleton_append, List.filterMap_cons, List.map_cons,
                  AbsProj.projLoansSlotData?, Option.map_some, absProjMutInputs, h1, hgb]
                have hmem_ex : ((SlotKey.symProj σ R', .sum (o₀.getD .unit) d₁), DataVal.inr
                    (lookupSlotDataVal remTable (.symProj σ_new R', d₁))) ∈ extraTable :=
                  List.mem_flatMap.mpr ⟨.projLoans σ (.sum τ₀' τ₁') R', hpA, by simp [extraFn, expandSymSumRightEntry, h1, o₀]⟩
                rw [lookupSlotDataVal_of_mem_nodup hcomb_nd (List.mem_append_left _ hmem_ex)]
                dsimp only [projMutAtom]; rw [hS_new_eq]; dsimp only; rw [hlv_new, hS_old_eq]; dsimp only; rw [hlv_old]
                simp only [Bool.false_eq_true, ↓reduceIte, ProjResMut.expandSymSum_right_some hgb]; exact BI.sep_mono .rfl ih'
          · have hstep : f (.projLoans σ' τ' R') = [.projLoans σ' τ' R'] := by
              cases τ' <;> simp [f, expandSumProjStep_es, beq_false_of_ne heq]
            rw [hstep, List.singleton_append]; dsimp only [List.filterMap_cons, AbsProj.projLoansSlotData?, absProjMutInputs]
            cases hgb : giveBackDataTy? R' τ' with
            | none => simp only [Option.map_none]; exact ih'
            | some d' =>
              simp only [Option.map_some, List.map_cons, projMutAtom]
              have hdisj_ex : ∀ e ∈ extraTable, e.1 ≠ (SlotKey.symProj σ' R', d') := fun e he heq_k => by
                obtain ⟨R_p, _, _, rfl⟩ := mem_extraTable_es he; exact heq (by cases heq_k; rfl)
              rw [lookupSlotDataVal_append_left extraTable remTable _ hdisj_ex]
              have hS := hS_other (.projLoans σ' τ' R') hpA rfl heq
              dsimp only [AbsProj.symId] at hS; rw [hS]; exact BI.sep_mono .rfl ih'
    let fullArgsTail := fullArgs ++ tail
    have hfullArgs_len : fullArgs.length = A.inSlotData.length := by simp [fullArgs]
    have htail_len : tail.length = A.pendingProjLoansData.length + (A.childOutSlotData ctx.edgeChildTys).length := by
      dsimp only [tail]
      rw [List.length_drop, hlen_rem, h_allIn_len A', hppj_A', hch_A']
      omega
    have hlen_full : fullArgsTail.length = (A.allInSlotData ctx.edgeChildTys).length := by
      dsimp only [fullArgsTail]
      rw [List.length_append, hfullArgs_len, htail_len, h_allIn_len A]
      omega
    have hA_nlm_le : A.numLoansMut ≤ A'.inSlotData.length := by
      rw [← hA'_nlm, RegionAbs.inSlotData_length]; exact Nat.le_add_right _ _
    have htake_rem : remVals.take A.numLoansMut = allIns.take A.numLoansMut := by
      dsimp only [remVals]; rw [List.take_take, Nat.min_eq_left hA_nlm_le]
    have htake_full : fullArgsTail.take A.numLoansMut = allIns.take A.numLoansMut := by
      have hle_f : A.numLoansMut ≤ fullArgs.length := by
        rw [hfullArgs_len, RegionAbs.inSlotData_length]; exact Nat.le_add_right _ _
      dsimp only [fullArgsTail]; rw [List.take_append_of_le_length hle_f]
      simp only [fullArgs, List.map_append]
      rw [List.take_append_of_le_length (by simp [List.length_map, RegionAbs.loansMutData_length, RegionAbs.numLoansMut]),
        List.take_of_length_le (by simp [List.length_map, RegionAbs.loansMutData_length, RegionAbs.numLoansMut])]
      exact hloans_map.trans htake_rem
    have hdrop_full : (fullArgsTail.drop A.numLoansMut).take A.projLoansData.length =
        (A.projs.filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal (extraTable ++ remTable)) := by
      have hl : (fullArgs.drop A.numLoansMut).length = A.projLoansData.length := by
        rw [List.length_drop, hfullArgs_len, RegionAbs.inSlotData_length]
        change A.numLoansMutI + A.projLoansData.length - A.numLoansMutI = _; exact Nat.add_sub_cancel_left _ _
      have hle_f : A.numLoansMut ≤ fullArgs.length := by
        rw [hfullArgs_len, RegionAbs.inSlotData_length]; exact Nat.le_add_right _ _
      dsimp only [fullArgsTail]
      rw [List.drop_append_of_le_length hle_f, List.take_append_of_le_length (Nat.le_of_eq hl.symm),
        List.take_of_length_le (Nat.le_of_eq hl)]
      simp only [fullArgs, List.map_append]
      rw [List.drop_append_of_le_length (by simp [List.length_map, RegionAbs.loansMutData_length, RegionAbs.numLoansMut]),
        List.drop_of_length_le (by simp [List.length_map, RegionAbs.loansMutData_length, RegionAbs.numLoansMut]), List.nil_append]
      rfl
    have hwp' : wrapBack allIns = backA fullArgsTail := by
      cases isLeft <;> rfl
    irevert Hwp; rw [hwp']; iintro Hwp
    have hA'_nlm : A'.numLoansMut = A.numLoansMut := by rw [hA'_def]; rfl
    have hmut_eq : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys A') (allIns.take A'.numLoansMut) nestedIns =
        absMutLoanInputsNested γt L (regionAbsLoanMutTys A) (fullArgsTail.take A.numLoansMut) nestedIns := by
      have hmt : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := by rw [hA'_def]; rfl
      rw [hmt, hA'_nlm, htake_full]
    irevert Hmut; rw [hmut_eq]; iintro Hmut0
    have hpm_len' : ((allIns.drop A'.numLoansMut).take A'.projLoansData.length) = remVals.drop A'.numLoansMut := by
      dsimp only [remVals]
      rw [List.drop_take, show A'.projLoansData.length = A'.inSlotData.length - A'.numLoansMut from by
        rw [RegionAbs.inSlotData_length]; change _ = A'.numLoansMutI + _ - A'.numLoansMutI; rw [Nat.add_sub_cancel_left]]
    irevert Hpmut; rw [hpm_len', hA'_nlm, hdrop_rem]
    dsimp only [RegionAbs.projLoansData]; rw [hA'_projs]; iintro Hpmut_in
    ihave Hpmut0 := (hpmut_step A.projs fun _ h => h) $$ Hpmut_in
    irevert Hpmut0; rw [← hdrop_full]; iintro Hpmut0
    ihave Hpsi0 : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hpsi]
    · irevert Hpsi; rw [← hA'_projs]; iintro Hpsi; iapply hpsi_step; iexact Hpsi
    have hdrop_in_eq : fullArgsTail.drop A.numInSlots = tail := by
      dsimp only [fullArgsTail, RegionAbs.numInSlots]
      rw [List.drop_append_of_le_length (by rw [hfullArgs_len]; exact Nat.le_refl _),
        List.drop_of_length_le (by rw [hfullArgs_len]; exact Nat.le_refl _), List.nil_append]
    have hdrop_in_eq' : allIns.drop A'.numInSlots = tail := rfl
    ihave Hpend0 : absPendingProjInputs (GF := GF) γt ctx A.projs ((fullArgsTail.drop A.numInSlots).take A.pendingProjLoansData.length) $$ [Hpend]
    · rw [hdrop_in_eq, ← hppj_A', ← hdrop_in_eq']
      irevert Hpend; rw [← hA'_projs, hpend_in]; iintro Hpend; iexact Hpend
    have hch_list : fullArgsTail.drop (A.numInSlots + A.pendingProjLoansData.length) =
        allIns.drop (A'.numInSlots + A'.pendingProjLoansData.length) := by
      rw [← List.drop_drop, ← List.drop_drop, hdrop_in_eq, hdrop_in_eq', hppj_A']
    ihave Hch0 : absChildOutInputs ctx A.absId A.waitsOn (fullArgsTail.drop (A.numInSlots + A.pendingProjLoansData.length)) $$ [Hch]
    · irevert Hch; rw [hch_list, hA'_waits, hA'_absId]; iintro Hch; iexact Hch
    ihave Hch_s0 : absChildOutShrInputs ctx A.absId A.waitsOn $$ [Hch_s]
    · irevert Hch_s; rw [hA'_waits, hA'_absId]; iintro Hch_s; iexact Hch_s
    have hzip_A : (A.allInSlotData ctx.edgeChildTys).zip fullArgsTail =
        A.inSlotData.zip fullArgs ++ (A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys).zip tail := by
      rw [RegionAbs.allInSlotData, List.append_assoc]
      exact List.zip_append hfullArgs_len.symm
    have hzip_A' : (A'.allInSlotData ctx.edgeChildTys).zip allIns =
        A'.inSlotData.zip remVals ++ (A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys).zip tail := by
      have hsplit : allIns = remVals ++ tail := (List.take_append_drop A'.inSlotData.length allIns).symm
      conv => lhs; rw [hsplit]
      rw [RegionAbs.allInSlotData, List.append_assoc, hppj_A', hch_A']
      exact List.zip_append hremVals_len.symm
    have hcongr_ex : extraInsEval ctx A.absId extraIn (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip allIns) =
        extraInsEval ctx A.absId extraIn (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip fullArgsTail) := by
      refine extraInsEval_congr_table ctx A.absId fun p _ => ?_
      dsimp only [extractChildVals]; refine List.map_congr_left fun x hx => ?_
      rw [List.mem_mapIdx] at hx; obtain ⟨i, _, _, rfl⟩ := hx
      rw [hzip_A', hzip_A]
      exact lookupSlotDataVal_middle_nonChildOut_es appliedTable
        (inSlotData_no_childOut_es A' remVals p.1 A.absId i) (inSlotData_no_childOut_es A fullArgs p.1 A.absId i) _
    irevert HexIn; rw [hA'_absId, hcongr_ex]; iintro HexIn0
    irevert Hpmut0; dsimp only [RegionAbs.projLoansData]; iintro Hpmut0
    imod Hfun $$ %fullArgsTail %nestedIns %Φ_panic %Ψ %ls_in %⟨hlen_full, hnd_in_ls, hcov_in⟩
      Hwp Hmut0 Hpmut0 Hpend0 Hch0 Hch_s0 Hpm Hres0 HexIn0 HexShrIn Hshr Hraw0 Hpsh0 Hpsi0 with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hkp, Hpout, Hpend_out, HresLoan, Hrem, Hch_so, Hshr_out, Hpso, Hextra, HextraShr⟩
    imodintro; iexists allOuts, ls_out
    have hnb_eq : A'.numBorrowsMut = A.numBorrowsMut := by rw [hA'_def]; rfl
    have hmut_tys_eq : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := by rw [hA'_def]; rfl
    have hch_id : A'.absId = A.absId := by rw [hA'_def]
    isplitl []; · ipureintro; rw [hallOut]; exact hout
    have hpend_tbl : absPendingProjOutputs (GF := GF) γt M ctx
        (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip fullArgsTail) A.projs
        ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) =
        absPendingProjOutputs γt M ctx
        (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip allIns) A.projs
        ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) := by
      refine absPendingProjOutputs_congr_inTable fun _ _ _ k_s _ hk => ?_
      obtain ⟨pid, cid, i, rfl⟩ := hloanChild _ _ hk
      rw [hzip_A, hzip_A']
      exact (lookupSlotDataVal_middle_nonChildOut_es appliedTable
        (inSlotData_no_childOut_es A fullArgs pid cid i) (inSlotData_no_childOut_es A' remVals pid cid i) _).symm
    rw [hallOut, hnout, hnb_eq, hmut_tys_eq, htake_full, ← hA'_projs]
    iframe HΨ HresLoan Hrem Hch_so Hshr_out Hextra HextraShr
    isplitl [Hkp]
    · rw [hbv]; iexact Hkp
    isplitl [Hpout]; · rw [← hpout_same]; iexact Hpout
    isplitl [Hpend_out]; · rw [hpend_out, hpend_tbl]; iexact Hpend_out
    · rw [← hpso_same]; iexact Hpso

end AbsExpandSumNested

/-! ## Section 3: Pure Preservation, Modular Transport Helpers, & `ownStateNested_expandSymSum` -/

section StateExpandSumNested

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem ownStateNested_pure_expandSymSum_branch {isLeft : Bool}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsReq fracsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {ctx : NestedResCtx GF} {edges : List (HandoffEdge GF)}
    {Ω Ω_mid : State} {ρ ρ₂ : SemEnv Eff}
    {h : Hole} {σ σ_new : SymId} {τ₀ τ₁ : Ty}
    {sub_llbc : LLBC.Val} {other_llbc_ty : LLBC.Ty} {sub_hv : DataVal} {shrOrig : ShrList} {isOwn : Bool}
    (hwf : NestedReorgBaseWF Ω ρ)
    (hwf' : NestedReorgBaseWF (if isLeft then Ω_mid.expandSymSumLeftProjs σ σ_new τ₀
      else Ω_mid.expandSymSumRightProjs σ σ_new τ₁) ρ₂)
    (hlook : Ω.lookup h = some (.symB σ (.sum τ₀ τ₁)))
    (hfresh : Ω.FreshSym σ_new)
    (hupd : Ω.update h (if isLeft then .left (Val.mkSym σ_new τ₀) τ₁
      else .right (Val.mkSym σ_new τ₁) τ₀) = some Ω_mid)
    (hS_σ : S_sym σ = some (if isLeft then
        (if isOwn then .owned (.left sub_llbc other_llbc_ty) shrOrig
         else .shared (.left sub_llbc other_llbc_ty) shrOrig)
      else
        (if isOwn then .owned (.right sub_llbc other_llbc_ty) shrOrig
         else .shared (.right sub_llbc other_llbc_ty) shrOrig)))
    (hρ_σ : ρ.vars.lookup? (.sym σ) = some (if isLeft then .inl sub_hv else .inr sub_hv))
    (hS_new_def : S_sym' = S_sym.put σ_new (if isOwn then .owned sub_llbc shrOrig else .shared sub_llbc shrOrig))
    (hρ_old : ∀ σ', ¬ Ω.FreshSym σ' → ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ'))
    (hρ_new : ρ₂.vars.lookup? (.sym σ_new) = some sub_hv)
    (hshr_shared : h.insideSharedValue = Bool.true →
      isOwn = Bool.false ∧
      (if isLeft then SymTyMatchesShr τ₀ sub_llbc sub_hv else SymTyMatchesShr τ₁ sub_llbc sub_hv) ∧
      (if isLeft then other_llbc_ty.sizeof = τ₁.sizeof else other_llbc_ty.sizeof = τ₀.sizeof) ∧
      SymShrTokMatch shrOrig (if isLeft then symShrLeaves τ₀ sub_llbc sub_hv else symShrLeaves τ₁ sub_llbc sub_hv))
    (hsp_sub : (if isLeft then τ₀ else τ₁).hasShrBorrows = Bool.false →
      ShrSpineOK (if isLeft then τ₀ else τ₁) sub_llbc = Bool.true)
    (h_inv : (Ω.abs.map RegionAbs.absId).Nodup ∧
      (stateValSymBs Ω).Nodup ∧
      (∀ σ ∈ stateValSymBs Ω, (S_sym σ).isSome = Bool.true) ∧
      (∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) ∧
      ls_pool.Nodup ∧
      (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
      (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
      (∀ ℓ, (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
        (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut))) ℓ =
          foldEnvFrac Ω.env loanFracsEnv ℓ) ∧
      (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
        optQpLe (fracsReq A.absId ℓ)
          ((FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut))) ℓ)) ∧
      (∀ ℓ q, qTargets ℓ = some q →
        Ω.containsBorrowShrRes ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧
        (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut))) ℓ = some q) ∧
      (∀ ℓ, ((FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut))) ℓ).isSome = Bool.true →
        (S ℓ).isSome = Bool.true) ∧
      (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
        ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
      ShrCtxLocalEvalAgree qTargets Ω ρ.vars S ∧
      (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
        Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
      (∀ ℓ us, S_ext ℓ = some us → (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us) ∧
      (∀ P ∈ Ω.abs,
        (ctx.consumers P.absId).Nodup ∧
        (∀ cid, cid ∈ ctx.consumers P.absId ↔ ∃ C ∈ Ω.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
        (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
        ctx.consumers P.absId = P.consumers))
    (hedges : HandoffEdgesWF Ω edges) :
    let Ω' := if isLeft then Ω_mid.expandSymSumLeftProjs σ σ_new τ₀
      else Ω_mid.expandSymSumRightProjs σ σ_new τ₁
    let f_total' := FracMap.add f_pool
      (FracMap.add (foldEnvFrac Ω'.env fracsEnv) (foldAbsFrac Ω'.abs fracsOut))
    ((Ω'.abs.map RegionAbs.absId).Nodup ∧
      (stateValSymBs Ω').Nodup ∧
      (∀ σ ∈ stateValSymBs Ω', (S_sym' σ).isSome = Bool.true) ∧
      (∀ A ∈ Ω'.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
        ∃ sr, S_sym' p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) ∧
      ls_pool.Nodup ∧
      (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
      (∀ ℓ, Ω'.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
      (∀ ℓ, (∃ id v, Ω' id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
        f_total' ℓ = foldEnvFrac Ω'.env loanFracsEnv ℓ) ∧
      (∀ ℓ, ∀ A ∈ Ω'.abs, A.containsLoanShr ℓ = Bool.true →
        optQpLe (fracsReq A.absId ℓ) (f_total' ℓ)) ∧
      (∀ ℓ q, qTargets ℓ = some q →
        Ω'.containsBorrowShrRes ℓ ∧ ¬ Ω'.containsLoanShr ℓ ∧ f_total' ℓ = some q) ∧
      (∀ ℓ, (f_total' ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
      (∀ ℓ v_shr, Ω'.findSharedLoanVal? ℓ = some v_shr →
        ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ₂.vars v_shr u_pl hv_s S_sym') ∧
      ShrCtxLocalEvalAgree qTargets Ω' ρ₂.vars S ∧
      (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
        Ω'.containsLoan ℓ ∧ ¬ Ω'.containsLoanShr ℓ ∧ ¬ Ω'.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
      (∀ ℓ us, S_ext ℓ = some us → (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us) ∧
      (∀ P ∈ Ω'.abs,
        (ctx.consumers P.absId).Nodup ∧
        (∀ cid, cid ∈ ctx.consumers P.absId ↔ ∃ C ∈ Ω'.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
        (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
        ctx.consumers P.absId = P.consumers)) ∧
      HandoffEdgesWF Ω' edges := by
  rcases h_inv with ⟨habs_nodup, hsb_nd, hsb_dom, hproj_dom, hls_nodup, hpool_mem, hpool_res,
    hshr_env, hshr_abs, hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩
  let w_new : Val := if isLeft then .left (Val.mkSym σ_new τ₀) τ₁ else .right (Val.mkSym σ_new τ₁) τ₀
  let sub_ty := if isLeft then τ₀ else τ₁
  let Ω' := if isLeft then Ω_mid.expandSymSumLeftProjs σ σ_new τ₀ else Ω_mid.expandSymSumRightProjs σ σ_new τ₁
  have hσ_mem : σ ∈ stateValSymBs Ω := mem_stateValSymBs_of_lookup hlook (by simp [valContainsSymB])
  have hS_old_all : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ' := fun σ' hnf => by
    have hns : σ' ≠ σ_new := fun he => hnf (he.symm ▸ hfresh)
    rw [hS_new_def]; exact SymCtx.put_ne S_sym hns _
  have hw_nls : ∀ ℓ, w_new.containsLoanShr ℓ = Bool.false := fun ℓ => by
    have h0 : ∀ s t, (Val.mkSym s t).containsLoanShr ℓ = Bool.false := fun s t => by unfold Val.mkSym; split <;> rfl
    cases isLeft <;> simp [w_new, Val.containsLoanShr, h0]
  have hw_np : ∀ (P : Val → Bool), (∀ s t, P (Val.mkSym s t) = Bool.false) →
      (∀ v, P (.left v τ₁) = P v) → (∀ v, P (.right v τ₀) = P v) → P w_new = Bool.false := fun P h0 hl hr => by
    cases isLeft; exact (hr _).trans (h0 _ _); exact (hl _).trans (h0 _ _)
  have hw_nbr : ∀ ℓ, w_new.containsBorrowShrRes ℓ = Bool.false := fun ℓ =>
    hw_np _ (fun s t => by unfold Val.mkSym; split <;> rfl) (fun _ => rfl) (fun _ => rfl)
  have hw_nlm : ∀ ℓ, w_new.containsLoanMut ℓ = Bool.false := fun ℓ =>
    hw_np _ (fun s t => by unfold Val.mkSym; split <;> rfl) (fun _ => rfl) (fun _ => rfl)
  have hw_nln : ∀ ℓ, w_new.containsLoan ℓ = Bool.false := fun ℓ =>
    hw_np _ (fun s t => by unfold Val.mkSym; split <;> rfl) (fun _ => rfl) (fun _ => rfl)
  have hval_eqs : ∀ {v_r v_r' : Val} {vh : ValHole},
      v_r.lookup vh = some (.symB σ (.sum τ₀ τ₁)) → v_r.update vh w_new = some v_r' →
      (∀ ℓ, v_r'.containsBorrowShrRes ℓ = v_r.containsBorrowShrRes ℓ) ∧
      (∀ ℓ, v_r'.containsLoanShr ℓ = v_r.containsLoanShr ℓ) ∧
      (∀ ℓ, v_r'.containsLoanMut ℓ = v_r.containsLoanMut ℓ) ∧
      (∀ ℓ, v_r'.containsLoan ℓ = v_r.containsLoan ℓ) := fun hvl hvu => by
    obtain ⟨h1, h2, h3, h4⟩ := val_contains_or_of_lookup_update hvl hvu
    exact ⟨fun ℓ => by simpa [Val.containsBorrowShrRes, hw_nbr ℓ] using h1 ℓ rfl,
      fun ℓ => by simpa [Val.containsLoanShr, hw_nls ℓ] using h2 ℓ rfl,
      fun ℓ => by simpa [Val.containsLoanMut, hw_nlm ℓ] using h3 ℓ rfl,
      fun ℓ => by simpa [Val.containsLoan, hw_nln ℓ] using h4 ℓ rfl⟩
  have hmap_ids : Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
    dsimp only [Ω']; cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte, State.expandSymSumRightProjs, List.map_map]
      rw [show (RegionAbs.absId ∘ RegionAbs.expandSymSumRight σ σ_new τ₁) = RegionAbs.absId from funext fun _ => rfl,
        State.abs_map_absId_update hupd]
    · simp only [↓reduceIte, State.expandSymSumLeftProjs, List.map_map]
      rw [show (RegionAbs.absId ∘ RegionAbs.expandSymSumLeft σ σ_new τ₀) = RegionAbs.absId from funext fun _ => rfl,
        State.abs_map_absId_update hupd]
  have hfold_abs : foldAbsFrac Ω'.abs fracsOut = foldAbsFrac Ω.abs fracsOut :=
    foldAbsFrac_congr_absId hmap_ids fun _ _ => rfl
  have hfold_env : foldEnvFrac Ω'.env fracsEnv = foldEnvFrac Ω.env fracsEnv ∧
      foldEnvFrac Ω'.env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv := by
    have h_env_eq : Ω'.env = Ω_mid.env := by cases isLeft <;> rfl
    rw [h_env_eq]; cases hia : h.insideAbs with
    | true => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd; rw [hΩ₁]; exact ⟨rfl, rfl⟩
    | false =>
      obtain ⟨id₀, v_r, v_r', _, hget, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
      have hfold_eq : ∀ f : Ident → FracMap, foldEnvFrac (Ω.set id₀ v_r').env f = foldEnvFrac Ω.env f := fun f => by
        have hf : (fun id' => if id' == id₀ then f id₀ else f id') = f := funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
        dsimp only [State.set]; have h1 := foldEnvFrac_set_of_some f (f id₀) hget (w := v_r')
        rw [hf] at h1; exact h1.trans (foldEnvFrac_delete f hget).symm
      rw [hΩ₁]; exact ⟨hfold_eq fracsEnv, hfold_eq loanFracsEnv⟩
  have hval_sb_eq : stateValSymBs Ω' = stateValSymBs Ω_mid := by
    cases isLeft <;> simp [Ω', stateValSymBs_expandSymSumLeftProjs, stateValSymBs_expandSymSumRightProjs]
  have hfind_eq : ∀ ℓ', Ω'.findSharedLoanVal? ℓ' = Ω_mid.findSharedLoanVal? ℓ' := fun ℓ' => by
    dsimp only [Ω']; cases isLeft
    · exact State.expandSymSumRightProjs_preserves_findSharedLoanVal? Ω_mid σ σ_new τ₁ ℓ'
    · exact State.expandSymSumLeftProjs_preserves_findSharedLoanVal? Ω_mid σ σ_new τ₀ ℓ'
  have hget_mid : ∀ id', Ω'.get? id' = Ω_mid.get? id' := fun id' => by
    show Iris.Std.get? Ω'.env id' = Iris.Std.get? Ω_mid.env id'; cases isLeft <;> rfl
  let stepFn : RegionAbs → RegionAbs :=
    fun A => { A with projs := A.projs.flatMap (expandSumProjStep_es isLeft σ σ_new) }
  have hexp_abs : Ω'.abs = Ω_mid.abs.map stepFn := by
    dsimp only [Ω']; cases isLeft
    · simp [State.expandSymSumRightProjs, RegionAbs.expandSymSumRight, expandSumProjStep_es_eq (τ₀ := τ₀) (τ₁ := τ₁), stepFn]
    · simp [State.expandSymSumLeftProjs, RegionAbs.expandSymSumLeft, expandSumProjStep_es_eq (τ₀ := τ₀) (τ₁ := τ₁), stepFn]
  have hstep_kp : ∀ B ℓ, (stepFn B).containsProjsLoan ℓ = B.containsProjsLoan ℓ := fun B ℓ => by
    dsimp only [RegionAbs.containsProjsLoan, stepFn]
    induction B.projs with
    | nil => rfl
    | cons p ps ih => rw [List.flatMap_cons, List.any_append, absProj_expandSumStep_containsLoan, List.any_cons, ih]
  have hstate_props :
      (∀ ℓ, Ω'.containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ) ∧
      (∀ ℓ, Ω'.containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ) ∧
      (∀ ℓ, Ω'.containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ) ∧
      (∀ ℓ, Ω'.containsLoan ℓ ↔ Ω.containsLoan ℓ) ∧
      (∀ ℓ, (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) ↔
        (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true)) ∧
      (∀ ℓ, (∃ B' ∈ Ω'.abs, B'.containsLoanShr ℓ = Bool.true) ↔
        (∃ B ∈ Ω.abs, B.containsLoanShr ℓ = Bool.true)) := by
    have hexp_ln : ∀ B ℓ, (stepFn B).containsLoan ℓ = B.containsLoan ℓ := fun B ℓ => by
      simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, hstep_kp B ℓ]; rfl
    cases hia : h.insideAbs with
    | false =>
      obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
      obtain ⟨hbr, hls, hlm, hln⟩ := hval_eqs hvl hvu
      have henv_eq : ∀ id', Ω'.get? id' = (Ω.set id₀ v_r').get? id' := fun id' => by rw [hget_mid, hΩ₁]
      have habs_eq : Ω'.abs = Ω.abs.map stepFn := by rw [hexp_abs, hΩ₁]; rfl
      have h_env_P : ∀ (Pv : Val → Bool), Pv v_r' = Pv v_r →
          ((∃ id' u', Ω'.get? id' = some u' ∧ Pv u' = Bool.true) ↔
           (∃ id' u', Ω.get? id' = some u' ∧ Pv u' = Bool.true)) := fun Pv hPv => by
        constructor
        · rintro ⟨id', u', hg', hcu'⟩; rw [henv_eq] at hg'; by_cases he : id' = id₀
          · subst he; rw [State.set_self] at hg'; cases hg'; exact ⟨id', v_r, hget, hPv ▸ hcu'⟩
          · rw [State.set_ne _ _ he] at hg'; exact ⟨id', u', hg', hcu'⟩
        · rintro ⟨id', u', hg, hcu⟩; by_cases he : id' = id₀
          · subst he; rw [hget] at hg; cases hg; exact ⟨id', v_r', by rw [henv_eq, State.set_self], hPv.symm ▸ hcu⟩
          · exact ⟨id', u', by rw [henv_eq, State.set_ne _ _ he]; exact hg, hcu⟩
      have h_abs_P : ∀ (Pa : RegionAbs → Bool), (∀ B, Pa (stepFn B) = Pa B) →
          ((∃ B' ∈ Ω'.abs, Pa B' = Bool.true) ↔ (∃ B ∈ Ω.abs, Pa B = Bool.true)) := fun Pa hPa => by
        simp only [habs_eq, List.mem_map]; constructor
        · rintro ⟨B', ⟨B, hB, rfl⟩, hc⟩; exact ⟨B, hB, hPa B ▸ hc⟩
        · rintro ⟨B, hB, hc⟩; exact ⟨stepFn B, ⟨B, hB, rfl⟩, (hPa B).symm ▸ hc⟩
      exact ⟨fun ℓ => by simp only [State.containsLoanShr]; exact or_congr (h_env_P _ (hls ℓ)) (h_abs_P _ fun _ => rfl),
        fun ℓ => by simp only [State.containsBorrowShrRes]; exact or_congr (h_env_P _ (hbr ℓ)) (h_abs_P _ fun _ => rfl),
        fun ℓ => by simp only [State.containsLoanMut]; exact or_congr (h_env_P _ (hlm ℓ)) (h_abs_P _ fun _ => rfl),
        fun ℓ => by simp only [State.containsLoan]; exact or_congr (h_env_P _ (hln ℓ)) (h_abs_P _ (hexp_ln · ℓ)),
        fun ℓ => h_env_P _ (hls ℓ), fun ℓ => h_abs_P _ fun _ => rfl⟩
    | true =>
      obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
      obtain ⟨hbr, hls, hlm, hln⟩ := hval_eqs hvl hvu
      have hA_h := List.mem_of_find?_eq_some hfA
      have hAid_h : A_h.absId = absId := beq_iff_eq.mp (List.find?_some (p := fun (C : RegionAbs) => C.absId == absId) hfA)
      have henv_eq : ∀ id', Ω'.get? id' = Ω.get? id' := fun id' => by rw [hget_mid, hΩ₁]; rfl
      have habs_eq : Ω'.abs = (Ω.updateAbsVals absId (A_h.vals.set idx v_r')).abs.map stepFn := by rw [hexp_abs, hΩ₁]
      have hset_any := fun (P : Val → Bool) (hP : P v_r' = P v_r) => list_any_set_eq_of_eq_es hidx P hP
      have h_abs_pred : ∀ (P : RegionAbs → Bool) (Pv : Val → Bool),
          (∀ B : RegionAbs, P B = B.vals.any Pv) → Pv v_r' = Pv v_r →
          ((∃ B' ∈ Ω'.abs, P B' = Bool.true) ↔ (∃ B ∈ Ω.abs, P B = Bool.true)) := fun P Pv hP hPv => by
        rw [habs_eq]; dsimp only [State.updateAbsVals]; simp only [List.mem_map]; constructor
        · rintro ⟨B', ⟨B₁, ⟨B₀, hB₀, rfl⟩, rfl⟩, hc'⟩; rw [hP] at hc'
          by_cases he : B₀.absId = absId
          · have hBA := abs_eq_of_nodup_absId habs_nodup hB₀ hA_h (he.trans hAid_h.symm); subst B₀
            simp only [he, beq_self_eq_true, ↓reduceIte] at hc'; rw [hset_any Pv hPv] at hc'; exact ⟨A_h, hB₀, by rw [hP]; exact hc'⟩
          · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hc'; exact ⟨B₀, hB₀, by rw [hP]; exact hc'⟩
        · rintro ⟨B₀, hB₀, hc⟩; rw [hP] at hc
          by_cases he : B₀.absId = absId
          · have hBA := abs_eq_of_nodup_absId habs_nodup hB₀ hA_h (he.trans hAid_h.symm); subst B₀
            refine ⟨stepFn { A_h with vals := A_h.vals.set idx v_r' }, ⟨{ A_h with vals := A_h.vals.set idx v_r' }, ⟨A_h, hB₀, by simp [he]⟩, rfl⟩, ?_⟩
            rw [hP]; dsimp only [stepFn]; rw [hset_any Pv hPv]; exact hc
          · refine ⟨stepFn B₀, ⟨B₀, ⟨B₀, hB₀, by simp [beq_false_of_ne he]⟩, rfl⟩, ?_⟩; rw [hP]; exact hc
      have h_ls := fun ℓ => h_abs_pred (·.containsLoanShr ℓ) (·.containsLoanShr ℓ) (fun _ => rfl) (hls ℓ)
      have h_br := fun ℓ => h_abs_pred (·.containsBorrowShrRes ℓ) (·.containsBorrowShrRes ℓ) (fun _ => rfl) (hbr ℓ)
      have h_lm := fun ℓ => h_abs_pred (·.containsLoanMut ℓ) (·.containsLoanMut ℓ) (fun _ => rfl) (hlm ℓ)
      have h_ln : ∀ ℓ, (∃ B' ∈ Ω'.abs, B'.containsLoan ℓ = Bool.true) ↔ (∃ B ∈ Ω.abs, B.containsLoan ℓ = Bool.true) := fun ℓ => by
        have h_vln := h_abs_pred (·.containsValsLoan ℓ) (·.containsLoan ℓ) (fun _ => rfl) (hln ℓ)
        have h_kpln : (∃ B' ∈ Ω'.abs, B'.containsProjsLoan ℓ = Bool.true) ↔ (∃ B ∈ Ω.abs, B.containsProjsLoan ℓ = Bool.true) := by
          rw [habs_eq]; dsimp only [State.updateAbsVals]; simp only [List.mem_map]; constructor
          · rintro ⟨B', ⟨B₁, ⟨B₀, hB₀, rfl⟩, rfl⟩, hc'⟩; rw [hstep_kp] at hc'
            by_cases he : B₀.absId = absId
            · simp only [he, beq_self_eq_true, ↓reduceIte] at hc'; exact ⟨B₀, hB₀, hc'⟩
            · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hc'; exact ⟨B₀, hB₀, hc'⟩
          · rintro ⟨B₀, hB₀, hc⟩; by_cases he : B₀.absId = absId
            · exact ⟨stepFn { B₀ with vals := A_h.vals.set idx v_r' }, ⟨{ B₀ with vals := A_h.vals.set idx v_r' }, ⟨B₀, hB₀, by simp [he]⟩, rfl⟩, by rw [hstep_kp]; exact hc⟩
            · exact ⟨stepFn B₀, ⟨B₀, ⟨B₀, hB₀, by simp [beq_false_of_ne he]⟩, rfl⟩, by rw [hstep_kp]; exact hc⟩
        simp only [RegionAbs.containsLoan, Bool.or_eq_true]; constructor
        · rintro ⟨B', hB', h1 | h2⟩
          · obtain ⟨B, hB, hBv⟩ := h_vln.mp ⟨B', hB', h1⟩; exact ⟨B, hB, .inl hBv⟩
          · obtain ⟨B, hB, hBk⟩ := h_kpln.mp ⟨B', hB', h2⟩; exact ⟨B, hB, .inr hBk⟩
        · rintro ⟨B, hB, h1 | h2⟩
          · obtain ⟨B', hB', hBv⟩ := h_vln.mpr ⟨B, hB, h1⟩; exact ⟨B', hB', .inl hBv⟩
          · obtain ⟨B', hB', hBk⟩ := h_kpln.mpr ⟨B, hB, h2⟩; exact ⟨B', hB', .inr hBk⟩
      exact ⟨fun ℓ => by simp only [State.containsLoanShr, henv_eq, h_ls ℓ],
        fun ℓ => by simp only [State.containsBorrowShrRes, henv_eq, h_br ℓ],
        fun ℓ => by simp only [State.containsLoanMut, henv_eq, h_lm ℓ],
        fun ℓ => by simp only [State.containsLoan, henv_eq, h_ln ℓ], fun ℓ => by simp only [henv_eq], h_ls⟩
  have hsb_dom' : ∀ σ' ∈ stateValSymBs Ω', (S_sym' σ').isSome = Bool.true := fun σ' hm' => by
    rw [hval_sb_eq] at hm'
    have hor : σ' = σ_new ∨ σ' ∈ stateValSymBs Ω := by
      have hmk : ∀ s₀ t₀, σ' ∈ valAllSymBs (Val.mkSym s₀ t₀) → σ' = s₀ := fun s₀ t₀ hmem => by
        cases hb : t₀.hasBorrows <;> simp [Val.mkSym, hb, valAllSymBs] at hmem; exact hmem
      have hw_sym : σ' ∈ valAllSymBs w_new → σ' = σ_new := fun hm => by
        cases isLeft <;> exact hmk σ_new _ (by simpa [w_new, valAllSymBs] using hm)
      cases hia : h.insideAbs with
      | false =>
        obtain ⟨_, _, _, _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
        rw [hΩ₁] at hm'
        rcases List.mem_append.mp ((stateValSymBs_set_perm_diff hget hvl hvu).mem_iff.mp (List.mem_append.mpr (.inl hm'))) with h1 | h2
        · exact .inr h1
        · exact .inl (hw_sym h2)
      | true =>
        obtain ⟨_, _, _, _, _, _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
        rw [hΩ₁] at hm'
        rcases List.mem_append.mp ((stateValSymBs_updateAbsVals_perm_diff hwf.wf.allUniqueAbs hfA hidx hvl hvu).mem_iff.mp (List.mem_append.mpr (.inl hm'))) with h1 | h2
        · exact .inr h1
        · exact .inl (hw_sym h2)
    rcases hor with rfl | hm_Ω
    · simp [hS_new_def]
    · rw [hS_old_all σ' (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs' hm_Ω))]; exact hsb_dom σ' hm_Ω
  have hproj_dom' : ∀ B' ∈ Ω'.abs, ∀ p ∈ B'.projs, p.isPending = Bool.false →
      ∃ sr, S_sym' p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
    intro B' hB' p hp hnp
    rw [hexp_abs] at hB'; obtain ⟨B₁, hB₁, rfl⟩ := List.mem_map.mp hB'
    have hB₀_orig : ∃ B₀ ∈ Ω.abs, B₁.projs = B₀.projs := by
      cases hia : h.insideAbs with
      | false => obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd; rw [hΩ₁] at hB₁; exact ⟨B₁, hB₁, rfl⟩
      | true =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
        rw [hΩ₁] at hB₁; dsimp only [State.updateAbsVals] at hB₁; rw [List.mem_map] at hB₁; obtain ⟨B₀, hB₀, rfl⟩ := hB₁
        exact ⟨B₀, hB₀, by split <;> rfl⟩
    obtain ⟨B₀, hB₀, hpeq⟩ := hB₀_orig
    have hnot_fresh : ∀ p₀ ∈ B₀.projs, p₀.isPending = Bool.false → ¬ Ω.FreshSym p₀.symId := fun p₀ hp₀ hnp₀ hfr =>
      hfr (Or.inr ⟨B₀, hB₀, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨p₀, hp₀, (AbsProj.containsSym_iff_symId_of_not_pending hnp₀).mpr rfl⟩⟩)
    dsimp only [stepFn] at hp; rw [hpeq, List.mem_flatMap] at hp; obtain ⟨p₀, hp₀, hp_in⟩ := hp
    have hkeep (hp₀_np : p₀.isPending = Bool.false) :
        ∃ sr, S_sym' p₀.symId = some sr ∧ (p₀.ty.hasShrBorrows = Bool.false → ShrSpineOK p₀.ty sr.lv = Bool.true) := by
      rw [hS_old_all _ (hnot_fresh _ hp₀ hp₀_np)]; exact hproj_dom B₀ hB₀ _ hp₀ hp₀_np
    cases p₀ with
    | projLoans s t R_p =>
      cases t with
      | sum a b =>
        dsimp only [expandSumProjStep_es] at hp_in
        by_cases hs : (s == σ) = true
        · simp only [hs, ↓reduceIte] at hp_in
          by_cases hreg : Ty.containsAnyRegion R_p (if isLeft then a else b) = true
          · simp only [hreg, ↓reduceIte, List.mem_singleton] at hp_in; subst hp_in
            simp only [beq_iff_eq] at hs; subst hs
            have hsymB_s : StateSymBType Ω s (.sum τ₀ τ₁) :=
              stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy])
            have heq_ab := hwf.projWF.projLoansEqUpToRegions B₀ hB₀ s (.sum τ₀ τ₁) hsymB_s (.sum a b) R_p hp₀
            cases heq_ab with | sum heq₀ heq₁ =>
            simp only [AbsProj.symId, AbsProj.ty, hS_new_def, SymCtx.put, beq_self_eq_true, ↓reduceIte]
            refine ⟨_, rfl, fun hno => ?_⟩
            cases isLeft
            · simp only [Bool.false_eq_true, ↓reduceIte] at hno hsp_sub ⊢
              rw [shrSpineOK_eq_of_eqUpToRegions heq₁]
              cases isOwn <;> exact hsp_sub (by rw [← hasShrBorrows_eq_of_eqUpToRegions heq₁]; exact hno)
            · simp only [↓reduceIte] at hno hsp_sub ⊢
              rw [shrSpineOK_eq_of_eqUpToRegions heq₀]
              cases isOwn <;> exact hsp_sub (by rw [← hasShrBorrows_eq_of_eqUpToRegions heq₀]; exact hno)
          · simp [hreg] at hp_in
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hp_in; subst hp_in; exact hkeep rfl
      | _ => simp only [expandSumProjStep_es, List.mem_singleton] at hp_in; subst hp_in; exact hkeep rfl
    | projBorrows _ _ _ => simp only [expandSumProjStep_es, List.mem_singleton] at hp_in; subst hp_in; exact hkeep rfl
    | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp only [expandSumProjStep_es, List.mem_singleton] at hp_in; subst hp_in
      simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hnp
  have hw_nls_cnt : ∀ ℓ', w_new.countLoanShr ℓ' = 0 := fun ℓ' =>
    Val.countLoanShr_eq_zero_of_containsLoanShr_false (hw_nls ℓ')
  have huniq₁ : Ω_mid.UniqueLoanShr := fun ℓ' => by
    obtain ⟨h1, h2, h3, h4⟩ := hwf'.uniqueLoanShr ℓ'
    have hsum_eq : absSumCnt (Val.countLoanShr ℓ') Ω'.abs = absSumCnt (Val.countLoanShr ℓ') Ω_mid.abs := by
      dsimp only [absSumCnt]; rw [hexp_abs, List.map_map]; congr 1
    exact ⟨fun id v hg => h1 id v (by rwa [hget_mid]),
      fun id₁ id₂ v₁ v₂ hne hg₁ hg₂ => h2 id₁ id₂ v₁ v₂ hne (by rwa [hget_mid]) (by rwa [hget_mid]),
      hsum_eq ▸ h3,
      fun ⟨⟨id, v, hg, hc⟩, ha⟩ => h4 ⟨⟨id, v, (hget_mid id).symm ▸ hg, hc⟩, hsum_eq ▸ ha⟩⟩
  have hfind_rel : ∀ ℓ' w₀, Ω.findSharedLoanVal? ℓ' = some w₀ →
      ∃ w₁, Ω'.findSharedLoanVal? ℓ' = some w₁ ∧
        (w₁ = w₀ ∨ ∃ vh_w, w₀.lookup vh_w = some (.symB σ (.sum τ₀ τ₁)) ∧ w₀.update vh_w w_new = some w₁) := fun ℓ' w₀ hfw => by
    rw [hfind_eq]
    exact State.findSharedLoanVal?_update_of_countZero' hwf.wf.allUniqueAbs hwf.uniqueLoanShr huniq₁ hlook hupd (fun _ => rfl) hw_nls_cnt hfw
  have hval' : ∀ ℓ v_shr, Ω'.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L S ρ₂.vars v_shr u_pl hv_s S_sym' := by
    intro ℓ' v_shr hf'
    have hf₁ : Ω_mid.findSharedLoanVal? ℓ' = some v_shr := by rwa [← hfind_eq ℓ']
    cases h_inShr' : h.insideSharedValue with
    | false =>
      have hf₀ : Ω.findSharedLoanVal? ℓ' = some v_shr := by
        rwa [← findSharedLoanVal?_eq_of_update_no_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr h_inShr' hlook hupd (fun _ => rfl) hw_nls ℓ']
      obtain ⟨u_pl, hv_s, hSℓ, hnls, hvm⟩ := hval ℓ' v_shr hf₀
      refine ⟨u_pl, hv_s, hSℓ, hnls, ValMatchesLLBCShr.congr_env
        (fun σ' hc => (hρ_old σ' (state_not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hf₀ σ' hc)).symm)
        (ValMatchesLLBCShr.congr_symCtx
          (fun σ' hc => (hS_old_all σ' (state_not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hf₀ σ' (valContainsSym_of_valContainsSymB hc))).symm) hvm)⟩
    | true =>
      obtain ⟨hisOwn_f, hm_sub, hsz_other, htok⟩ := hshr_shared h_inShr'
      have hc_Ω : Ω.containsLoanShr ℓ' := (hstate_props.1 ℓ').mp (State.containsLoanShr_of_findSharedLoanVal?_self' hwf'.uniqueLoanShr hf')
      obtain ⟨w, hfw⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hwf.uniqueLoanShr ℓ') hc_Ω
      obtain ⟨w', hfw', hrel⟩ := State.findSharedLoanVal?_update_of_countZero' hwf.wf.allUniqueAbs hwf.uniqueLoanShr huniq₁ hlook hupd (fun _ => rfl) hw_nls_cnt hfw
      rw [hf₁] at hfw'; cases hfw'
      obtain ⟨u_pl, hv_s, hSℓ, hnls_w, hvm⟩ := hval ℓ' w hfw
      have hvm' : ValMatchesLLBCShr L S ρ₂.vars w u_pl hv_s S_sym' := ValMatchesLLBCShr.congr_env
        (fun σ' hc => (hρ_old σ' (state_not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hfw σ' hc)).symm)
        (ValMatchesLLBCShr.congr_symCtx
          (fun σ' hc => (hS_old_all σ' (state_not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hfw σ' (valContainsSym_of_valContainsSymB hc))).symm) hvm)
      rcases hrel with rfl | ⟨vh_w, hlk_w, hup_w⟩
      · exact ⟨u_pl, hv_s, hSℓ, hnls_w, hvm'⟩
      · refine ⟨u_pl, hv_s, hSℓ, hnls_w, ?_⟩
        have hρ_σ' : ρ₂.vars.lookup? (.sym σ) = some (if isLeft then .inl sub_hv else .inr sub_hv) :=
          (hρ_old σ (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs' hσ_mem))).trans hρ_σ
        have hS_σ' : S_sym' σ = S_sym σ := hS_old_all σ (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs' hσ_mem))
        have hS_new_val : S_sym' σ_new = some (.shared sub_llbc shrOrig) := by rw [hS_new_def, hisOwn_f]; simp
        cases isLeft with
        | true =>
          simp only [↓reduceIte, hisOwn_f] at hm_sub hsz_other htok hρ_σ' hS_σ hlk_w hup_w; rw [hS_σ] at hS_σ'
          exact ValMatchesLLBCShr.update_at_hole (fun hvm_u =>
            ValMatchesLLBCShr.expandSymSum_left hρ_σ' hS_σ' hm_sub hsz_other htok hρ_new hS_new_val hvm_u) hlk_w hup_w hvm'
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hisOwn_f] at hm_sub hsz_other htok hρ_σ' hS_σ hlk_w hup_w; rw [hS_σ] at hS_σ'
          exact ValMatchesLLBCShr.update_at_hole (fun hvm_u =>
            ValMatchesLLBCShr.expandSymSum_right hρ_σ' hS_σ' hm_sub hsz_other htok hρ_new hS_new_val hvm_u) hlk_w hup_w hvm'
  have hw_eval : EvalValData Ω' ρ₂.vars w_new (some (if isLeft then .inl sub_hv else .inr sub_hv)) := by
    have hev_mk : ∀ s t hv, ρ₂.vars.lookup? (.sym s) = some hv → EvalValData Ω' ρ₂.vars (Val.mkSym s t) (some hv) := fun s t hv hlk => by
      cases hb : t.hasBorrows <;> dsimp only [Val.mkSym] <;> simp only [hb, Bool.false_eq_true, ↓reduceIte]
      · rw [← hlk]; exact .sym s t
      · rw [← hlk]; exact .symB s t
    cases isLeft with
    | true => exact .left τ₁ (hev_mk σ_new τ₀ sub_hv hρ_new)
    | false => exact .right τ₀ (hev_mk σ_new τ₁ sub_hv hρ_new)
  have hagree' : ShrCtxLocalEvalAgree qTargets Ω' ρ₂.vars S :=
    ShrCtxLocalEvalAgree.update_sym_hole hwf.uniqueLoanShr hagree hρ_σ hρ_old hw_eval hfind_rel
  have hshr_abs' : ∀ ℓ B', B' ∈ Ω'.abs → B'.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsReq B'.absId ℓ) (f_pool.add ((foldEnvFrac Ω'.env fracsEnv).add (foldAbsFrac Ω'.abs fracsOut)) ℓ) := by
    intro ℓ B' hB' hc'; rw [hfold_env.1, hfold_abs]
    have horig : ∃ B ∈ Ω.abs, B.absId = B'.absId ∧ B.containsLoanShr ℓ = Bool.true := by
      rw [hexp_abs, List.mem_map] at hB'; obtain ⟨B₁, hB₁, rfl⟩ := hB'
      have hc₁ : B₁.containsLoanShr ℓ = Bool.true := hc'
      cases hia : h.insideAbs with
      | false => obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd; rw [hΩ₁] at hB₁; exact ⟨B₁, hB₁, rfl, hc₁⟩
      | true =>
        obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
        have hls := (hval_eqs hvl hvu).2.1 ℓ
        rw [hΩ₁] at hB₁; dsimp only [State.updateAbsVals] at hB₁; rw [List.mem_map] at hB₁; obtain ⟨B₀, hB₀, rfl⟩ := hB₁
        by_cases he : B₀.absId = absId
        · have hA_h := List.mem_of_find?_eq_some hfA
          have hAid_h : A_h.absId = absId := beq_iff_eq.mp (List.find?_some (p := fun (C : RegionAbs) => C.absId == absId) hfA)
          have hBA := abs_eq_of_nodup_absId habs_nodup hB₀ hA_h (he.trans hAid_h.symm); subst B₀
          simp only [he, beq_self_eq_true, ↓reduceIte, RegionAbs.containsLoanShr, List.any_eq_true] at hc₁ ⊢
          obtain ⟨z, hz, hzc⟩ := hc₁; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
          by_cases hj : j = idx
          · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
            exact ⟨A_h, hA_h, hAid_h, ⟨v_r, List.mem_of_getElem? hidx, hls ▸ hzc⟩⟩
          · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
            exact ⟨A_h, hA_h, hAid_h, ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hzc⟩⟩
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hc₁ ⊢; exact ⟨B₀, hB₀, rfl, hc₁⟩
    obtain ⟨B, hB, hBid, hc⟩ := horig; rw [← hBid]; exact hshr_abs ℓ B hB hc
  have hsb_nd' : (stateValSymBs Ω').Nodup := by
    have hperm_sb : (stateValSymBs Ω').Perm (valAllSymBs (Val.mkSym σ_new sub_ty) ++ (stateValSymBs Ω).erase σ) := by
      rw [hval_sb_eq]
      have h3 : (stateValSymBs Ω).Perm ([σ] ++ (stateValSymBs Ω).erase σ) := by simpa using (List.perm_cons_erase hσ_mem)
      have hd : ∀ {Ωx : State},
          (stateValSymBs Ωx ++ valAllSymBs (.symB σ (.sum τ₀ τ₁))).Perm (stateValSymBs Ω ++ valAllSymBs w_new) →
          (stateValSymBs Ωx).Perm (valAllSymBs (Val.mkSym σ_new sub_ty) ++ (stateValSymBs Ω).erase σ) := by
        intro Ωx hp1; rw [List.perm_iff_count]; intro s
        have hc1 := List.perm_iff_count.mp hp1 s; have hc3 := List.perm_iff_count.mp h3 s
        have hcw : valAllSymBs w_new = valAllSymBs (Val.mkSym σ_new sub_ty) := by cases isLeft <;> simp [w_new, sub_ty, valAllSymBs]
        rw [hcw] at hc1; simp only [List.count_append, List.count_cons, List.count_nil, valAllSymBs] at hc1 hc3 ⊢; omega
      cases hia : h.insideAbs with
      | false =>
        obtain ⟨_, _, _, _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
        rw [hΩ₁]; exact hd (stateValSymBs_set_perm_diff hget hvl hvu)
      | true =>
        obtain ⟨_, _, _, _, _, _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
        rw [hΩ₁]; exact hd (stateValSymBs_updateAbsVals_perm_diff hwf.wf.allUniqueAbs hfA hidx hvl hvu)
    rw [hperm_sb.nodup_iff]; have hnd_er := hsb_nd.erase σ
    have hsub_l : valAllSymBs (Val.mkSym σ_new sub_ty) = [σ_new] ∨ valAllSymBs (Val.mkSym σ_new sub_ty) = [] := by
      cases hb : sub_ty.hasBorrows <;> simp [Val.mkSym, hb, valAllSymBs]
    have hnotin : σ_new ∉ (stateValSymBs Ω).erase σ := fun hm =>
      hfresh (stateContainsSym_of_mem_stateValSymBs' (List.mem_of_mem_erase hm))
    rcases hsub_l with h0 | h0 <;> simp [h0, hnd_er, hnotin]
  have hedges' : HandoffEdgesWF Ω' edges := hedges.of_map fun B hB => by
    cases hia : h.insideAbs with
    | false =>
      obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
      refine ⟨stepFn B, hexp_abs ▸ List.mem_map_of_mem (by rw [hΩ₁]; exact hB), rfl, rfl⟩
    | true =>
      obtain ⟨absId, idx, A_h, v_r, v_r', _, _, _, _, _, _, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
      refine ⟨stepFn (if B.absId == absId then { B with vals := A_h.vals.set idx v_r' } else B),
        hexp_abs ▸ List.mem_map_of_mem (by rw [hΩ₁]; exact List.mem_map_of_mem hB), ?_, ?_⟩ <;> (dsimp only [stepFn]; split <;> rfl)
  have hdag' : ∀ P' ∈ Ω'.abs,
      (ctx.consumers P'.absId).Nodup ∧
      (∀ cid, cid ∈ ctx.consumers P'.absId ↔ ∃ C' ∈ Ω'.abs, C'.absId = cid ∧ P'.absId ∈ C'.waitsOn) ∧
      (∀ cid, ctx.edgeChildTys P'.absId cid = P'.edgeOutTysFor cid) ∧
      ctx.consumers P'.absId = P'.consumers := by
    have hbij : ∃ g : RegionAbs → RegionAbs, Ω'.abs = Ω.abs.map g ∧
        ∀ B, (g B).absId = B.absId ∧ (g B).waitsOn = B.waitsOn ∧
          (g B).edgeOutTys = B.edgeOutTys ∧ (g B).consumers = B.consumers := by
      cases hia : h.insideAbs with
      | false =>
        obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
        refine ⟨stepFn, by rw [hexp_abs, hΩ₁]; rfl, fun B => ⟨rfl, rfl, rfl, rfl⟩⟩
      | true =>
        obtain ⟨absId, idx, A_h, v_r, v_r', _, _, _, _, _, _, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
        refine ⟨fun B => stepFn (if B.absId == absId then { B with vals := A_h.vals.set idx v_r' } else B),
          by rw [hexp_abs, hΩ₁]; dsimp only [State.updateAbsVals]; rw [List.map_map]; rfl,
          fun B => by dsimp only [stepFn]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩⟩
    obtain ⟨g, hmap_g, hg_eq⟩ := hbij
    intro P' hP'
    rw [hmap_g, List.mem_map] at hP'; obtain ⟨P, hP, rfl⟩ := hP'
    obtain ⟨hPid, hPw, hPeo, hPc⟩ := hg_eq P
    have hP0 := hdag P hP
    refine ⟨hPid ▸ hP0.1, fun cid => ?_, fun cid => ?_, ?_⟩
    · rw [hPid, hP0.2.1 cid]; constructor
      · rintro ⟨C, hC, hCid, hCw⟩
        exact ⟨g C, hmap_g ▸ List.mem_map_of_mem hC, (hg_eq C).1.trans hCid, (hg_eq C).2.1.symm ▸ hCw⟩
      · rintro ⟨C', hC', hCid, hCw⟩
        rw [hmap_g, List.mem_map] at hC'; obtain ⟨C, hC, rfl⟩ := hC'
        exact ⟨C, hC, (hg_eq C).1.symm.trans hCid, (hg_eq C).2.1 ▸ hCw⟩
    · rw [hPid, hP0.2.2.1 cid]
      dsimp only [RegionAbs.edgeOutTysFor]; rw [hPeo]
    · rw [hPid, hPc]; exact hP0.2.2.2
  refine ⟨⟨hmap_ids ▸ habs_nodup,
    hsb_nd', hsb_dom', hproj_dom', hls_nodup, hpool_mem,
    fun ℓ hc' => hpool_res ℓ ((hstate_props.1 ℓ).mp hc'),
    fun ℓ hex => by rw [hfold_env.1, hfold_env.2, hfold_abs]; exact hshr_env ℓ ((hstate_props.2.2.2.2.1 ℓ).mp hex),
    hshr_abs',
    fun ℓ q hqf => ⟨(hstate_props.2.1 ℓ).mpr (hqt ℓ q hqf).1, fun hc => (hqt ℓ q hqf).2.1 ((hstate_props.1 ℓ).mp hc),
      by rw [hfold_env.1, hfold_abs]; exact (hqt ℓ q hqf).2.2⟩,
    fun ℓ hs => by rw [hfold_env.1, hfold_abs] at hs; exact hS ℓ hs,
    hval', hagree',
    fun ℓ ℓ_pl hLe => ⟨(hstate_props.2.2.2.1 ℓ).mpr (hL_ext ℓ ℓ_pl hLe).1,
      fun hc => (hL_ext ℓ ℓ_pl hLe).2.1 ((hstate_props.1 ℓ).mp hc),
      fun hc => (hL_ext ℓ ℓ_pl hLe).2.2.1 ((hstate_props.2.2.1 ℓ).mp hc), (hL_ext ℓ ℓ_pl hLe).2.2.2⟩,
    hS_ext, hdag'⟩, hedges'⟩

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem expandSymSum_env_rest_transport {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym S_sym' : SymCtx} {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {Ω : State} {ρ ρ₂ : SemEnv Eff}
    {σ_new : SymId} {id₀ : Ident}
    (hfresh : Ω.FreshSym σ_new)
    (hρ₂_vars : ρ₂.vars = (ρ.setVar (.sym σ_new) sub_hv).vars)
    (hS_old : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ') :
    ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := StateF) Ω.env id₀,
      OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' w') ⊢
    ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := StateF) Ω.env id₀,
      OwnIdEntry γt L S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') := by
  refine BI.BigSepM.bigSepM_mono fun {id' w'} hg => ?_
  by_cases hne_id : id' = id₀
  · subst hne_id; simp [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hg
  · rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hg
    have hg' : Ω id' = some w' := by show Iris.Std.get? Ω.env id' = some w'; simpa [Ne.symm hne_id] using hg
    refine (OwnIdEntry.congr_env (ρ₁ := ρ₂.vars)
      (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
      (fun σ' hc => by
        have hne : σ' ≠ σ_new := fun he => hfresh (Or.inl ⟨id', w', hg', he ▸ hc⟩)
        rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne])).trans ?_
    exact OwnIdEntry.congr_symCtx fun σ' hc =>
      (hS_old σ' fun hfr => hfr (Or.inl ⟨id', w', hg', hc⟩)).symm

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem expandSymSum_env_updateAbs_transport {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym S_sym' : SymCtx} {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {Ω : State} {ρ ρ₂ : SemEnv Eff} {σ_new : SymId}
    (hfresh : Ω.FreshSym σ_new)
    (hρ₂_vars : ρ₂.vars = (ρ.setVar (.sym σ_new) sub_hv).vars)
    (hS_old : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ') :
    ([∗map] id' ↦ w' ∈ Ω.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' w') ⊢
    ([∗map] id' ↦ w' ∈ Ω.env, OwnIdEntry γt L S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') := by
  refine BI.BigSepM.bigSepM_mono fun {id' w'} hg => ?_
  refine (OwnIdEntry.congr_env (ρ₁ := ρ₂.vars)
    (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
    (fun σ' hc => by
      have hne : σ' ≠ σ_new := fun he => hfresh (Or.inl ⟨id', w', hg, he ▸ hc⟩)
      rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne])).trans ?_
  exact OwnIdEntry.congr_symCtx fun σ' hc =>
    (hS_old σ' fun hfr => hfr (Or.inl ⟨id', w', hg, hc⟩)).symm

private theorem expandSymSum_symBag_transport {γt : LLBC.ThreadId} {S_sym S_sym' : SymCtx}
    {Ω Ω_mid : State} {σ σ_new : SymId} {τ_sub : Ty} {shrOrig : ShrList} {r_new : SymReal}
    (_hfresh : Ω.FreshSym σ_new)
    (hS_new : S_sym' σ_new = some r_new) (hr_shr : r_new.shrOrig = shrOrig)
    (hS_old : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ')
    (hperm : (stateValSymBs Ω_mid).Perm (valAllSymBs (Val.mkSym σ_new τ_sub) ++ (stateValSymBs Ω).erase σ)) :
    iprop(symRawShrTokBag (GF := GF) γt shrOrig ∗ symRawShrBagOf γt S_sym ((stateValSymBs Ω).erase σ)) ⊢
      symRawShrBagOf γt S_sym' (stateValSymBs Ω_mid) := by
  iintro ⟨Htok, Hsb_rem⟩
  iapply (symRawShrBagOf_perm hperm.symm)
  iapply (symRawShrBagOf_append _ _).mpr
  isplitl [Htok]
  · iapply (symRawShrBagOf_mkSym (γt := γt) τ_sub hS_new); rw [hr_shr]; iexact Htok
  · iapply (symRawShrBagOf_congr_symCtx (γt := γt) fun σ' hm' =>
      hS_old σ' fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs' (List.mem_of_mem_erase hm')))
    iexact Hsb_rem

private theorem expandSymSum_abs_branch_step {isLeft : Bool} {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap} {edges : List (HandoffEdge GF)}
    {Ω : State} {ρ ρ₂ : SemEnv Eff}
    {σ σ_new : SymId} {τ₀ τ₁ : Ty}
    {sub_llbc : LLBC.Val} {other_llbc_ty : LLBC.Ty} {shrOrig : ShrList} {isOwn : Bool}
    {As : List RegionAbs}
    (hwf : NestedReorgBaseWF Ω ρ)
    (hsymB_τ : StateSymBType Ω σ (.sum τ₀ τ₁))
    (hσ_mem : σ ∈ stateValSymBs Ω) (hne : σ_new ≠ σ)
    (hloanChild : ∀ ℓ₁ k₁, ctx.loanChildSlot? ℓ₁ = some k₁ → ∃ pid cid i, k₁ = .childOut pid cid i)
    (hbacks : ∀ B ∈ Ω.abs, (ρ.getBack B.absId).isSome = Bool.true)
    (hS_old_eq : S_sym σ = some (if isLeft then
        (if isOwn then .owned (.left sub_llbc other_llbc_ty) shrOrig else .shared (.left sub_llbc other_llbc_ty) shrOrig)
      else
        (if isOwn then .owned (.right sub_llbc other_llbc_ty) shrOrig else .shared (.right sub_llbc other_llbc_ty) shrOrig)))
    (hS_new : S_sym' σ_new = some (if isOwn then .owned sub_llbc shrOrig else .shared sub_llbc shrOrig))
    (hS_old_all : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ')
    (hshr_none : ∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.sum τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
      (if isLeft then τ₀' else τ₁').containsAnyRegion R_p = Bool.false →
      (emp : IProp GF) ⊢ ProjResShr γt R_p shrOrig (if isLeft then τ₀' else τ₁') sub_llbc)
    (hρ₂_back : ∀ B ∈ Ω.abs, ρ₂.getBack B.absId =
      if B.projs.any (fun p => p.isProjLoans && (p.symId == σ))
      then match ρ.getBack B.absId with
        | some backB => some (if isLeft then wrapBackExpandSumLeft σ σ_new τ₀ τ₁ B backB else wrapBackExpandSumRight σ σ_new τ₀ τ₁ B backB)
        | none => none
      else ρ.getBack B.absId)
    (hAs : ∀ B ∈ As, ∃ B₀ ∈ Ω.abs, B.absId = B₀.absId ∧ B.projs = B₀.projs ∧
      B.inSlotData = B₀.inSlotData ∧ B.waitsOn = B₀.waitsOn ∧ B.pendingProjLoansData = B₀.pendingProjLoansData)
    (hnd_exp : ∀ B ∈ As, (if isLeft then B.expandSymSumLeft σ σ_new τ₀ else B.expandSymSumRight σ σ_new τ₁).inSlotData.Nodup) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut As
        (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ⊢
      OwnAbsListNested γt M L S S_sym' ρ₂ ctx fracsReq fracsOut
        (As.map fun B => if isLeft then B.expandSymSumLeft σ σ_new τ₀ else B.expandSymSumRight σ σ_new τ₁)
        (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) := by
  dsimp only [OwnAbsListNested]; rw [BI.BigSepL.bigSepL_map]
  refine BI.BigSepL.bigSepL_mono fun {k B} hgetB => ?_
  have hB := List.mem_of_getElem? hgetB
  obtain ⟨B₀, hB₀, hBid, hBprojs, hBin, _, _⟩ := hAs B hB
  have hno_pb : ∀ τ' R_p, AbsProj.projBorrows σ τ' R_p ∈ B.projs → False := fun τ' R_p hp =>
    hwf.projWF.noProjBorrowsInValSymBs B₀ hB₀ σ τ' R_p (hBprojs ▸ hp) hσ_mem
  have hS_other : ∀ p ∈ B.projs, p.isPending = Bool.false → p.symId ≠ σ → S_sym' p.symId = S_sym p.symId :=
    fun p hp hp_np _ => hS_old_all p.symId fun hfr => hfr (Or.inr ⟨B₀, hB₀, by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨p, hBprojs ▸ hp, (AbsProj.containsSym_iff_symId_of_not_pending hp_np).mpr rfl⟩⟩)
  by_cases hany : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
  · have hany₀ : B₀.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true := hBprojs ▸ hany
    obtain ⟨backB, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B₀ hB₀)
    have hbk₀ : ρ.getBack B.absId = some backB := hBid ▸ hbk
    have hbk' : ρ₂.getBack B.absId = some (if isLeft then wrapBackExpandSumLeft σ σ_new τ₀ τ₁ B backB
        else wrapBackExpandSumRight σ σ_new τ₀ τ₁ B backB) := by
      have hb2 := hBid ▸ hρ₂_back B₀ hB₀; simp only [hany₀, ↓reduceIte] at hb2; rw [hbk₀] at hb2
      rwa [wrapBackExpandSum_congr_inSlotData_es hBin hBprojs]
    have h_aid : (if isLeft then B.expandSymSumLeft σ σ_new τ₀ else B.expandSymSumRight σ σ_new τ₁).absId = B.absId := by
      cases isLeft <;> rfl
    rw [h_aid]
    exact OwnAbsEntryNested.expandSymSum_branch (isLeft := isLeft) (shrOrig := shrOrig) (isOwn := isOwn)
      hS_old_eq ⟨_, hS_new, by cases isOwn <;> rfl, by cases isOwn <;> rfl⟩ hS_other
      (fun τ' R_p hp => hwf.projWF.projLoansEqUpToRegions B₀ hB₀ σ (.sum τ₀ τ₁) hsymB_τ τ' R_p (hBprojs ▸ hp))
      hno_pb (hBin ▸ hwf.projWF.inSlotNodup B₀ hB₀) (hnd_exp B hB) hne
      (fun τ₀' τ₁' R_p hp hnc => hshr_none τ₀' τ₁' R_p (List.mem_flatMap.mpr ⟨B₀, hB₀, hBprojs ▸ hp⟩) hnc)
      hloanChild hbk₀ hbk'
  · have hany_f : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false := Bool.eq_false_iff.mpr hany
    have hany_f₀ : B₀.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false := hBprojs ▸ hany_f
    have hself : (if isLeft then B.expandSymSumLeft σ σ_new τ₀ else B.expandSymSumRight σ σ_new τ₁) = B := by
      cases isLeft
      · exact RegionAbs.expandSymSumRight_eq_self_of_no_projLoans B σ σ_new τ₁ hany_f
      · exact RegionAbs.expandSymSumLeft_eq_self_of_no_projLoans B σ σ_new τ₀ hany_f
    rw [hself]
    have hbk_eq : ρ₂.getBack B.absId = ρ.getBack B.absId := by
      have hb2 := hBid ▸ hρ₂_back B₀ hB₀; simp only [hany_f₀, Bool.false_eq_true, ↓reduceIte] at hb2; exact hb2
    refine (OwnAbsEntryNested.congr_env hbk_eq).trans (OwnAbsEntryNested.congr_symCtx fun σ' hc => ?_)
    simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc; obtain ⟨p, hp, hps⟩ := hc
    have hps_id : p.symId = σ' := by cases p <;> simp_all [AbsProj.symId, AbsProj.containsSym]
    subst hps_id
    have hnp : p.isPending = Bool.false := by
      cases p with
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.containsSym] at hps
      | _ => rfl
    have hne_σ : p.symId ≠ σ := fun he => by
      cases p with
      | projLoans s t r' =>
        simp only [AbsProj.symId] at he
        have hfl := List.any_eq_false.mp hany_f (.projLoans s t r') hp
        simp [AbsProj.isProjLoans, AbsProj.symId, he] at hfl
      | projBorrows s t r' => exact hno_pb t r' (he ▸ hp)
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.containsSym] at hps
    exact hS_other p hp hnp hne_σ

private theorem expandSymSum_insideAbs_mid_step {isLeft : Bool} {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ctx : NestedResCtx GF}
    {fracsReq fracsOut : AbsId → FracMap} {edges : List (HandoffEdge GF)}
    {Ω : State} {ρ : SemEnv Eff} {absId : AbsId} {idx : Nat} {A_h : RegionAbs} {v_r v_r' : Val}
    {σ σ_new : SymId} {τ₀ τ₁ : Ty}
    (habs_nodup : (Ω.abs.map RegionAbs.absId).Nodup)
    (hfA : Ω.findAbs? absId = some A_h) (hidx : A_h.vals[idx]? = some v_r)
    (hvl : v_r.lookup (holeToValHole h) = some (.symB σ (.sum τ₀ τ₁)))
    (hvu : v_r.update (holeToValHole h) (if isLeft then .left (Val.mkSym σ_new τ₀) τ₁
      else .right (Val.mkSym σ_new τ₁) τ₀) = some v_r') :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut Ω.abs
        (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut
        (Ω.abs.map fun B => if B.absId == absId then { B with vals := A_h.vals.set idx v_r' } else B)
        (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) := by
  let w_new : Val := if isLeft then .left (Val.mkSym σ_new τ₀) τ₁ else .right (Val.mkSym σ_new τ₁) τ₀
  have hw_nil {α : Type} (f : Val → List α) (h0 : ∀ s t, f (Val.mkSym s t) = [])
      (hl : ∀ v, f (.left v τ₁) = f v) (hr : ∀ v, f (.right v τ₀) = f v) : f w_new = [] := by
    cases isLeft; exact (hr _).trans (h0 _ _); exact (hl _).trans (h0 _ _)
  have hw_bf (P : Val → Bool) (h0 : ∀ s t, P (Val.mkSym s t) = Bool.false)
      (hl : ∀ v, P (.left v τ₁) = P v) (hr : ∀ v, P (.right v τ₀) = P v) : P w_new = Bool.false := by
    cases isLeft; exact (hr _).trans (h0 _ _); exact (hl _).trans (h0 _ _)
  have hw_ty : w_new.ty = (Val.symB σ (.sum τ₀ τ₁)).ty := by
    have hm : ∀ s t, (Val.mkSym s t).ty = t := fun s t => by cases hb : t.hasBorrows <;> simp [Val.mkSym, hb, Val.ty]
    cases isLeft <;> simp [w_new, Val.ty, hm]
  have hw_lm : activeLoanMutTys w_new = [] := hw_nil _ (fun _ _ => by unfold Val.mkSym; split <;> rfl) (fun _ => rfl) (fun _ => rfl)
  have hw_bm : activeBorrowMutTys w_new = [] := hw_nil _ (fun _ _ => by unfold Val.mkSym; split <;> rfl) (fun _ => rfl) (fun _ => rfl)
  have hw_lmd : w_new.activeLoansMutData = [] := hw_nil _ (fun _ _ => by unfold Val.mkSym; split <;> rfl) (fun _ => rfl) (fun _ => rfl)
  have hw_bmd : w_new.activeBorrowsMutData = [] := hw_nil _ (fun _ _ => by unfold Val.mkSym; split <;> rfl) (fun _ => rfl) (fun _ => rfl)
  have hw_nls : ∀ ℓ, w_new.containsLoanShr ℓ = Bool.false := fun _ => hw_bf _ (fun _ _ => by unfold Val.mkSym; split <;> rfl) (fun _ => rfl) (fun _ => rfl)
  have hw_nbr : ∀ ℓ, w_new.containsBorrowShrRes ℓ = Bool.false := fun _ => hw_bf _ (fun _ _ => by unfold Val.mkSym; split <;> rfl) (fun _ => rfl) (fun _ => rfl)
  have hA_h := List.mem_of_find?_eq_some hfA
  have hAid_h : A_h.absId = absId := beq_iff_eq.mp (List.find?_some (p := fun (B : RegionAbs) => B.absId == absId) hfA)
  obtain ⟨hbr_v, hls_v, _, _⟩ := val_contains_or_of_lookup_update hvl hvu
  obtain ⟨hlm_v, hbm_v, hlmd_v, hbmd_v⟩ := val_mutLists_update_of_ty_eq hw_ty rfl hw_lm rfl hw_bm rfl hw_lmd rfl hw_bmd hvl hvu
  have hw_ntbr : ∀ ℓ, w_new.containsTopBorrowShrRes ℓ = Bool.false := fun _ =>
    hw_bf _ (fun _ _ => by unfold Val.mkSym; split <;> rfl) (fun _ => rfl) (fun _ => rfl)
  have h_tbr_upd : ∀ {vh : ValHole} {z u w z' : Val} {ℓ : Loan},
      z.lookup vh = some u → z.update vh w = some z' →
      w.containsTopBorrowShrRes ℓ = u.containsTopBorrowShrRes ℓ →
      z'.containsTopBorrowShrRes ℓ = z.containsTopBorrowShrRes ℓ := by
    intro vh z u w z' ℓ hl hu heq
    induction vh generalizing z u w z' with
    | here => simp only [Val.lookup, Val.update, Option.some.injEq] at hl hu; subst hl; subst hu; exact heq
    | step vh₀ δ ih =>
      cases δ <;> simp only [Val.lookup] at hl <;> simp only [Val.update] at hu
      all_goals
        rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hl hu
        · cases hl
        · cases q <;> cases hl
          exact ih hq hu (by simp [Val.containsTopBorrowShrRes, heq])
  have hbr_A : ∀ ℓ, ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).containsTopBorrowShrRes ℓ =
      A_h.containsTopBorrowShrRes ℓ := fun ℓ =>
    list_any_set_eq_of_eq_es hidx (·.containsTopBorrowShrRes ℓ)
      (h_tbr_upd hvl hvu (by simpa [Val.containsTopBorrowShrRes] using hw_ntbr ℓ))
  have hls_A : ∀ ℓ, ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).containsLoanShr ℓ = A_h.containsLoanShr ℓ := fun ℓ =>
    list_any_set_eq_of_eq_es hidx (·.containsLoanShr ℓ) (by rw [hls_v ℓ rfl, hw_nls ℓ, Bool.or_false])
  have hmut_A := flatMap_list_set_eq' hidx hlm_v
  have hbor_A := flatMap_list_set_eq' hidx hbm_v
  have htrip_A : ∀ ℓ_s p ℓ', NestedShrTriple (A_h.vals.set idx v_r') ℓ_s p ℓ' → NestedShrTriple A_h.vals ℓ_s p ℓ' := by
    intro ℓ_s p ℓ' ⟨z, hz, hzt⟩; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
    by_cases hj : j = idx
    · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
      exact ⟨v_r, List.mem_of_getElem? hidx, val_update_noLoanShr_triples hw_nls hvl hvu ℓ_s p ℓ' hzt⟩
    · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
      exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hzt⟩
  dsimp only [OwnAbsListNested]; rw [BI.BigSepL.bigSepL_map]
  refine BI.BigSepL.bigSepL_mono fun {k B} hgetB => ?_
  have hB := List.mem_of_getElem? hgetB
  by_cases hBid : B.absId = absId
  · have hBA : B = A_h := abs_eq_of_nodup_absId habs_nodup hB hA_h (hBid.trans hAid_h.symm)
    subst B; simp only [beq_iff_eq.mpr hBid, ↓reduceIte]
    exact OwnAbsEntryNested.update_insideSharedValue_eq (GF := GF) (Eff := Eff) (ρ := ρ)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) rfl hmut_A hbor_A hbr_A hls_A htrip_A
      (fun _ hwfA => False.elim (not_isStaticAbsVal_of_lookup_symB hvl
        (((RegionAbs.staticWFExt_iff A_h).mp hwfA).2.2.2.2 v_r (List.mem_of_getElem? hidx))))
  · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte]; exact .rfl

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem expandSymSum_id_shared_step {isLeft : Bool} {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym S_sym' : SymCtx} {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {Ω : State} {ρ ρ₂ : SemEnv Eff}
    {h : Hole} {id₀ : Ident} {v_r v_r' : Val} {σ σ_new : SymId} {τ₀ τ₁ : Ty}
    {sub_llbc : LLBC.Val} {other_llbc_ty : LLBC.Ty} {sub_hv : DataVal} {shrOrig : ShrList}
    (hget : Ω.get? id₀ = some v_r)
    (hvl : v_r.lookup (holeToValHole h) = some (.symB σ (.sum τ₀ τ₁)))
    (hvu : v_r.update (holeToValHole h) (if isLeft then .left (Val.mkSym σ_new τ₀) τ₁
      else .right (Val.mkSym σ_new τ₁) τ₀) = some v_r')
    (hvh_in : (holeToValHole h).insideSharedValue = Bool.true)
    (hfresh : Ω.FreshSym σ_new)
    (hρ_σ : ρ.vars.lookup? (.sym σ) = some (if isLeft then .inl sub_hv else .inr sub_hv))
    (hS_σ : S_sym σ = some (if isLeft then .shared (.left sub_llbc other_llbc_ty) shrOrig
      else .shared (.right sub_llbc other_llbc_ty) shrOrig))
    (hm_sub : if isLeft then SymTyMatchesShr τ₀ sub_llbc sub_hv else SymTyMatchesShr τ₁ sub_llbc sub_hv)
    (hsz_other : if isLeft then other_llbc_ty.sizeof = τ₁.sizeof else other_llbc_ty.sizeof = τ₀.sizeof)
    (htok : SymShrTokMatch shrOrig (if isLeft then symShrLeaves τ₀ sub_llbc sub_hv else symShrLeaves τ₁ sub_llbc sub_hv))
    (hρ₂_vars : ρ₂.vars = (ρ.setVar (.sym σ_new) sub_hv).vars)
    (hS_new : S_sym' σ_new = some (.shared sub_llbc shrOrig))
    (hS_old : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ') :
    OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id₀ v_r ⊢
      OwnIdEntry γt L S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id₀ v_r' := by
  have hρ_id_vars : ∀ σ', v_r.containsSym σ' = Bool.true →
      ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hc => by
    have hne : σ' ≠ σ_new := fun he => hfresh (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
    rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne]
  have hS_id_sym : ∀ σ', v_r.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ' := fun σ' hc =>
    hS_old σ' fun hfr => hfr (Or.inl ⟨id₀, v_r, hget, hc⟩)
  have hρ_var : ρ₂.vars.lookup? (.sym σ_new) = some sub_hv := by
    rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set]
  have hfe_id : (if id₀ == id₀ then FracMap.add FracMap.empty (fracsEnv id₀) else fracsEnv id₀) = fracsEnv id₀ := by
    simp [FracMap.empty_add]
  have hnb : v_r'.isBot = v_r.isBot := by
    rw [val_isBot_false_of_update_ne_bot' hvu (by cases isLeft <;> rfl), val_isBot_false_of_lookup_ne_bot' hvl rfl]
  have hno_bml : valHasNoBorrowMutAndLoans v_r = Bool.true → valHasNoBorrowMutAndLoans v_r' = Bool.true := fun hno =>
    False.elim (by have hnv := valHasNoBorrowMutAndLoans_of_lookup hno hvl; simp [valHasNoBorrowMutAndLoans] at hnv)
  have h_upd_sh := OwnIdEntry.update_at_shared_hole (γt := γt) (L := L) (L' := L) (S := S) (S' := S)
    (uMap := uMap) (bMap := bMap) (fracs := fracsEnv) (loanFracs := loanFracsEnv) (id := id₀)
    (P_tok := (emp : IProp GF)) (f_w := FracMap.empty)
    hvl hvu hvh_in hnb hno_bml (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
    (fun _ _ => rfl) (fun _ _ => rfl) hρ_id_vars hS_id_sym
    (fun {q_amb a f_b f_l u_llbc hu} => by
      iintro ⟨Hsp, _⟩
      cases isLeft with
      | true =>
        simp only [↓reduceIte] at hρ_σ hS_σ hm_sub hsz_other htok ⊢
        iapply (OwnShrPayload.expandSymSum_left hρ_σ hS_σ hm_sub hsz_other htok hρ_var hS_new) $$ Hsp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hρ_σ hS_σ hm_sub hsz_other htok ⊢
        iapply (OwnShrPayload.expandSymSum_right hρ_σ hS_σ hm_sub hsz_other htok hρ_var hS_new) $$ Hsp)
  refine .trans ?_ (OwnIdEntry.congr_frac (fracs := fun id' => if id' == id₀ then FracMap.add FracMap.empty (fracsEnv id₀) else fracsEnv id') hfe_id.symm rfl)
  refine .trans ?_ h_upd_sh
  iintro Hid; isplitl [Hid]; · iexact Hid
  · ipureintro; trivial

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem val_activeLoansMutData_expandSum {isLeft : Bool} {σ σ_new : SymId} {τ₀ τ₁ : Ty}
    {v_r v_r' : Val} {vh : ValHole}
    (hvl : v_r.lookup vh = some (.symB σ (.sum τ₀ τ₁)))
    (hvu : v_r.update vh (if isLeft then (Val.mkSym σ_new τ₀).left τ₁ else (Val.mkSym σ_new τ₁).right τ₀) = some v_r') :
    v_r'.activeLoansMutData = v_r.activeLoansMutData := by
  have hmk_ty : ∀ s t, (Val.mkSym s t).ty = t := fun s t => by unfold Val.mkSym; split <;> rfl
  have hmk_lmt : ∀ s t, activeLoanMutTys (Val.mkSym s t) = [] := fun s t => by unfold Val.mkSym; split <;> rfl
  have hmk_bmt : ∀ s t, activeBorrowMutTys (Val.mkSym s t) = [] := fun s t => by unfold Val.mkSym; split <;> rfl
  have hmk_lmd : ∀ s t, (Val.mkSym s t).activeLoansMutData = [] := fun s t => by unfold Val.mkSym; split <;> rfl
  have hmk_bmd : ∀ s t, (Val.mkSym s t).activeBorrowsMutData = [] := fun s t => by unfold Val.mkSym; split <;> rfl
  cases isLeft <;> exact (val_mutLists_update_of_ty_eq (by simp [Val.ty, hmk_ty]) rfl
    (by simp [activeLoanMutTys, hmk_lmt]) rfl (by simp [activeBorrowMutTys, hmk_bmt]) rfl
    (by simp [Val.activeLoansMutData, hmk_lmd]) rfl (by simp [Val.activeBorrowsMutData, hmk_bmd]) hvl hvu).2.2.1

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem perm_expandSum_symBs {isLeft : Bool} {s_new s_old : List SymId} {σ σ_new : SymId} {τ₀ τ₁ : Ty}
    (hσ : σ ∈ s_old) (h1 : (s_new ++ valAllSymBs (.symB σ (.sum τ₀ τ₁))).Perm
      (s_old ++ valAllSymBs (if isLeft then (Val.mkSym σ_new τ₀).left τ₁ else (Val.mkSym σ_new τ₁).right τ₀))) :
    s_new.Perm (valAllSymBs (Val.mkSym σ_new (if isLeft then τ₀ else τ₁)) ++ s_old.erase σ) := by
  have h3 := List.perm_cons_erase hσ
  rw [List.perm_iff_count]; intro s; have hc1 := List.perm_iff_count.mp h1 s; have hc3 := List.perm_iff_count.mp h3 s
  cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte, List.count_append, List.count_cons, List.count_nil, valAllSymBs] at hc1 hc3 ⊢ <;> omega

private theorem expandSymSum_abs_sb_close {isLeft isOwn : Bool} {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {fracsReq fracsOut : AbsId → FracMap} {edges : List (HandoffEdge GF)} {ctx : NestedResCtx GF}
    {Ω Ω_mid : State} {ρ ρ₂ : SemEnv Eff} {h : Hole} {σ σ_new : SymId} {τ₀ τ₁ : Ty}
    {sub_llbc : LLBC.Val} {other_llbc_ty : LLBC.Ty} {shrOrig : ShrList} {As : List RegionAbs}
    (hwf : NestedReorgBaseWF Ω ρ) (hsymB_τ : StateSymBType Ω σ (.sum τ₀ τ₁))
    (hσ_mem : σ ∈ stateValSymBs Ω) (hne_σ : σ_new ≠ σ)
    (hloanChild : ∀ ℓ₁ k₁, ctx.loanChildSlot? ℓ₁ = some k₁ → ∃ pid cid i, k₁ = .childOut pid cid i)
    (hbacks : ∀ B ∈ Ω.abs, (ρ.getBack B.absId).isSome = Bool.true)
    (hlook : Ω.lookup h = some (.symB σ (.sum τ₀ τ₁))) (hfresh : Ω.FreshSym σ_new)
    (hupd : Ω.update h (if isLeft then (Val.mkSym σ_new τ₀).left τ₁ else (Val.mkSym σ_new τ₁).right τ₀) = some Ω_mid)
    (huniq : h.UniqueAbsIn Ω)
    (hS_σ' : S_sym σ = some (if isLeft
        then (if isOwn then .owned (sub_llbc.left other_llbc_ty) shrOrig else .shared (sub_llbc.left other_llbc_ty) shrOrig)
        else (if isOwn then .owned (sub_llbc.right other_llbc_ty) shrOrig else .shared (sub_llbc.right other_llbc_ty) shrOrig)))
    (hshr_none : ∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.sum τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
      (if isLeft then τ₀' else τ₁').containsAnyRegion R_p = Bool.false →
      (emp : IProp GF) ⊢ ProjResShr γt R_p shrOrig (if isLeft then τ₀' else τ₁') sub_llbc)
    (hρ₂_back : ∀ B ∈ Ω.abs, ρ₂.getBack B.absId =
        if B.projs.any (fun p => p.isProjLoans && (p.symId == σ))
        then match ρ.getBack B.absId with
          | some backB => some (if isLeft then wrapBackExpandSumLeft σ σ_new τ₀ τ₁ B backB
              else wrapBackExpandSumRight σ σ_new τ₀ τ₁ B backB)
          | none => none
        else ρ.getBack B.absId)
    (h_abs : (if isLeft then Ω_mid.expandSymSumLeftProjs σ σ_new τ₀ else Ω_mid.expandSymSumRightProjs σ σ_new τ₁).abs =
        As.map (fun B => if isLeft then B.expandSymSumLeft σ σ_new τ₀ else B.expandSymSumRight σ σ_new τ₁))
    (h_sb : stateValSymBs (if isLeft then Ω_mid.expandSymSumLeftProjs σ σ_new τ₀ else Ω_mid.expandSymSumRightProjs σ σ_new τ₁) =
        stateValSymBs Ω_mid)
    (h_As_rel : ∀ B ∈ As, ∃ B₀ ∈ Ω.abs, B.absId = B₀.absId ∧ B.projs = B₀.projs ∧
        B.inSlotData = B₀.inSlotData ∧ B.waitsOn = B₀.waitsOn ∧ B.pendingProjLoansData = B₀.pendingProjLoansData)
    (hperm : (stateValSymBs Ω_mid).Perm (valAllSymBs (Val.mkSym σ_new (if isLeft then τ₀ else τ₁)) ++ (stateValSymBs Ω).erase σ)) :
    let S_sym' := S_sym.put σ_new (if isOwn then .owned sub_llbc shrOrig else .shared sub_llbc shrOrig)
    let Ω_out := if isLeft then Ω_mid.expandSymSumLeftProjs σ σ_new τ₀ else Ω_mid.expandSymSumRightProjs σ σ_new τ₁
    iprop(OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut As
        (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ∗
      symRawShrTokBag γt shrOrig ∗ symRawShrBagOf γt S_sym ((stateValSymBs Ω).erase σ)) ⊢
      OwnAbsListNested γt M L S S_sym' ρ₂ ctx fracsReq fracsOut Ω_out.abs
        (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ∗
      symRawShrBagOf γt S_sym' (stateValSymBs Ω_out) := by
  intro S_sym' Ω_out
  have hS_new : S_sym' σ_new = some (if isOwn then .owned sub_llbc shrOrig else .shared sub_llbc shrOrig) := by simp [S_sym']
  have hS_old : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ' := fun σ' hnf =>
    SymCtx.put_ne S_sym (by intro he; exact hnf (by subst he; exact hfresh)) _
  have hwf_p : StateProjWF Ω_out := by
    cases isLeft
    · exact StateProjWF.preserves_expandSymSumRight hwf.wf.allUniqueAbs hwf.wf.uniqueSym hwf.projWF hlook hfresh hupd huniq
    · exact StateProjWF.preserves_expandSymSumLeft hwf.wf.allUniqueAbs hwf.wf.uniqueSym hwf.projWF hlook hfresh hupd huniq
  iintro ⟨Habs, Htok, Hsb_rem⟩
  isplitl [Habs]
  · dsimp only [Ω_out]; rw [h_abs]
    have hstep := expandSymSum_abs_branch_step (isLeft := isLeft) (isOwn := isOwn)
      (M := M) (L := L) (S := S) (fracsReq := fracsReq) (fracsOut := fracsOut) (edges := edges)
      hwf hsymB_τ hσ_mem hne_σ hloanChild hbacks hS_σ' hS_new hS_old hshr_none hρ₂_back h_As_rel
      (fun B hB => hwf_p.inSlotNodup _ (h_abs ▸ List.mem_map_of_mem hB))
    iapply hstep; iexact Habs
  · dsimp only [Ω_out]; rw [h_sb]
    iapply (expandSymSum_symBag_transport (shrOrig := shrOrig) hfresh hS_new (by cases isOwn <;> rfl) hS_old hperm)
    isplitl [Htok]; · iexact Htok
    · iexact Hsb_rem

private theorem expandSymSum_own_branch_step {isLeft : Bool} {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsReq fracsOut : AbsId → FracMap}
    {edges : List (HandoffEdge GF)} {ctx : NestedResCtx GF}
    {Ω Ω_mid : State} {ρ : SemEnv Eff} {h : Hole} {id₀ : Ident} {v_r v_r' : Val}
    {v_llbc : LLBC.Val} {hv_r : DataVal} {loc? : Option RtLoc}
    {fb_ctx fl_ctx : FracMap}
    {σ σ_new : SymId} {τ₀ τ₁ : Ty}
    {sub_llbc : LLBC.Val} {other_llbc_ty : LLBC.Ty} {sub_hv : DataVal} {shrOrig : ShrList}
    (hwf : NestedReorgBaseWF Ω ρ)
    (hsymB_τ : StateSymBType Ω σ (.sum τ₀ τ₁))
    (hσ_mem : σ ∈ stateValSymBs Ω) (hne_σ : σ_new ≠ σ)
    (hloanChild : ∀ ℓ₁ k₁, ctx.loanChildSlot? ℓ₁ = some k₁ → ∃ pid cid i, k₁ = .childOut pid cid i)
    (hbacks : ∀ B ∈ Ω.abs, (ρ.getBack B.absId).isSome = Bool.true)
    (hlook : Ω.lookup h = some (.symB σ (.sum τ₀ τ₁)))
    (hfresh : Ω.FreshSym σ_new)
    (hupd : Ω.update h (if isLeft then (Val.mkSym σ_new τ₀).left τ₁ else (Val.mkSym σ_new τ₁).right τ₀) = some Ω_mid)
    (huniq : h.UniqueAbsIn Ω)
    (hvar : match id₀ with | .var _ => loc?.isSome = Bool.true | .unnamed _ => True)
    (hloc : loc? = idRtLoc? uMap bMap id₀)
    (hget : Ω.get? id₀ = some v_r)
    (hvl : v_r.lookup (holeToValHole h) = some (.symB σ (.sum τ₀ τ₁)))
    (hvu : v_r.update (holeToValHole h) (if isLeft then (Val.mkSym σ_new τ₀).left τ₁ else (Val.mkSym σ_new τ₁).right τ₀) = some v_r')
    (hΩ_mid : Ω_mid = Ω.set id₀ v_r')
    (hρ_r : v_r.isBot = Bool.false → ρ.vars.lookup? (identKey id₀) = some hv_r)
    (hno_r : loc? = none → valHasNoBorrowMutAndLoans v_r = Bool.true)
    (hfb_e : fracsEnv id₀ = FracMap.add FracMap.empty fb_ctx)
    (hfl_e : loanFracsEnv id₀ = FracMap.add FracMap.empty fl_ctx)
    (hvl_l : v_llbc.lookup (toLLBCValHole (holeToValHole h)) =
      some (if isLeft then sub_llbc.left other_llbc_ty else sub_llbc.right other_llbc_ty))
    (hhl_l : dataValLookup? hv_r (holeToValHole h) = some (if isLeft then .inl sub_hv else .inr sub_hv))
    (hS_σ : S_sym σ = some (.owned (if isLeft then sub_llbc.left other_llbc_ty else sub_llbc.right other_llbc_ty) shrOrig))
    (hρ_σ : ρ.vars.lookup? (.sym σ) = some (if isLeft then .inl sub_hv else .inr sub_hv))
    (hwt_sub : DataValHasTy sub_hv (eraseTyData (if isLeft then τ₀ else τ₁)))
    (hshr_none : ∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.sum τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
      (if isLeft then τ₀' else τ₁').containsAnyRegion R_p = Bool.false →
      (emp : IProp GF) ⊢ ProjResShr γt R_p shrOrig (if isLeft then τ₀' else τ₁') sub_llbc) :
    iprop(optPointsToLoc γt loc? v_llbc ∗
      OwnValLoanFrac γt L S (ρ.vars.set (.sym σ_new) sub_hv) FracMap.empty FracMap.empty
        (if isLeft then (Val.mkSym σ_new τ₀).left τ₁ else (Val.mkSym σ_new τ₁).right τ₀)
        (if isLeft then sub_llbc.left other_llbc_ty else sub_llbc.right other_llbc_ty)
        (if isLeft then .inl sub_hv else .inr sub_hv) (S_sym.put σ_new (.owned sub_llbc shrOrig)) ∗
      (∀ (L' : Loan → LLBC.Loan) (S' : ShrCtx) (ρ' : DataEnv) (S_sym' : SymCtx) w w_llbc hw fb_w fl_w v',
        ⌜v_r.update (holeToValHole h) w = some v' ∧
         (∀ ℓ, v_r.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) ∧
         (∀ ℓ, v_r.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) ∧
         (∀ σ, v_r.containsSym σ = Bool.true → ρ'.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) ∧
         (∀ σ, v_r.containsSym σ = Bool.true → S_sym' σ = S_sym σ)⌝ -∗
        OwnValLoanFrac γt L' S' ρ' fb_w fl_w w w_llbc hw S_sym' -∗
        ∃ v_llbc' hv',
          ⌜v_llbc.update (toLLBCValHole (holeToValHole h)) w_llbc = some v_llbc' ∧
           dataValUpdate? hv_r (holeToValHole h) hw = some hv'⌝ ∗
          OwnValLoanFrac γt L' S' ρ' (FracMap.add fb_w fb_ctx) (FracMap.add fl_w fl_ctx) v' v_llbc' hv' S_sym') ∗
      ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := StateF) Ω.env id₀,
        OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' w') ∗
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut Ω.abs
        (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ∗
      symRawShrTokBag γt shrOrig ∗
      symRawShrBagOf γt S_sym ((stateValSymBs Ω).erase σ)) ⊢
      let S_sym' := S_sym.put σ_new (.owned sub_llbc shrOrig)
      let Ω_out := if isLeft then Ω_mid.expandSymSumLeftProjs σ σ_new τ₀ else Ω_mid.expandSymSumRightProjs σ σ_new τ₁
      let ρ₁ := ρ.setVar (.sym σ_new) sub_hv
      iprop(∀ (ρ₂ : SemEnv Eff), ⌜ρ₂.vars = ρ₁.vars ∧ ∀ B ∈ Ω.abs,
          ρ₂.getBack B.absId =
            if B.projs.any (fun p => p.isProjLoans && (p.symId == σ))
            then match ρ.getBack B.absId with
              | some backB => some (if isLeft
                  then wrapBackExpandSumLeft σ σ_new τ₀ τ₁ B backB
                  else wrapBackExpandSumRight σ σ_new τ₀ τ₁ B backB)
              | none => none
            else ρ.getBack B.absId⌝ -∗
        ([∗map] id' ↦ w' ∈ Ω_out.env, OwnIdEntry γt L S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') ∗
        OwnAbsListNested γt M L S S_sym' ρ₂ ctx fracsReq fracsOut Ω_out.abs
          (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ∗
        symRawShrBagOf γt S_sym' (stateValSymBs Ω_out)) := by
  iintro ⟨Hpt, Hsub_vf, Hclose_vf, Hrest, Habs, Htok, Hsb_rem⟩ %ρ₂ ⟨%hρ₂_vars, %hρ₂_back⟩
  have hS_new : S_sym.put σ_new (.owned sub_llbc shrOrig) σ_new = some (.owned sub_llbc shrOrig) := by simp
  have hS_old_all : ∀ σ', ¬ Ω.FreshSym σ' → S_sym.put σ_new (.owned sub_llbc shrOrig) σ' = S_sym σ' := fun σ' hnf =>
    SymCtx.put_ne S_sym (by intro he; exact hnf (by subst he; exact hfresh)) _
  have hρ_id_vars : ∀ σ', v_r.containsSym σ' = Bool.true → ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hc => by
    have hne : σ' ≠ σ_new := fun he => hfresh (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
    rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne]
  have hS_id_sym : ∀ σ', v_r.containsSym σ' = Bool.true → S_sym.put σ_new (.owned sub_llbc shrOrig) σ' = S_sym σ' := fun σ' hc =>
    hS_old_all σ' fun hfr => hfr (Or.inl ⟨id₀, v_r, hget, hc⟩)
  dsimp only [SemEnv.setVar] at hρ₂_vars
  irevert Hsub_vf; rw [← hρ₂_vars]; iintro Hsub_vf
  icases Hclose_vf $$ %L %S %ρ₂.vars %(S_sym.put σ_new (.owned sub_llbc shrOrig)) %_ %_ %_
      %FracMap.empty %FracMap.empty %v_r' %⟨hvu, (fun _ _ => rfl), (fun _ _ => rfl), hρ_id_vars, hS_id_sym⟩ Hsub_vf with
    ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hvf'⟩
  have hv'_eq : hv' = hv_r := (Option.some.inj ((dataValUpdate?_self hv_r (holeToValHole h) hhl_l).symm.trans hh_upd')).symm
  subst hv'; rw [LLBC.Val.update_self_of_lookup hvl_l] at hv_upd'; injection hv_upd' with hveq; subst hveq
  have hfb_id : FracMap.add FracMap.empty fb_ctx = fracsEnv id₀ := by rw [hfb_e, FracMap.empty_add]
  have hfl_id : FracMap.add FracMap.empty fl_ctx = loanFracsEnv id₀ := by rw [hfl_e, FracMap.empty_add]
  ihave Hid' : OwnIdEntry (GF := GF) γt L S (S_sym.put σ_new (.owned sub_llbc shrOrig)) ρ₂.vars uMap bMap fracsEnv loanFracsEnv id₀ v_r' $$ [Hpt Hvf']
  · iapply (OwnIdEntry_equiv id₀ v_r').mpr; iexists v_llbc, hv_r
    isplitl []
    · ipureintro; refine ⟨hloc ▸ hvar, fun hn => False.elim (by
        have hnv := valHasNoBorrowMutAndLoans_of_lookup (hno_r (hloc ▸ hn)) hvl; simp [valHasNoBorrowMutAndLoans] at hnv), fun _ => ?_⟩
      have hρ_id := hρ_r (val_isBot_false_of_lookup_ne_bot' hvl rfl)
      rw [hρ₂_vars]; cases id₀ <;> simp [identKey] at hρ_id ⊢ <;> simp [hρ_id]
    · isplitl [Hpt]; · rw [hloc]; iexact Hpt
      · rw [← hfb_id, ← hfl_id]; iexact Hvf'
  ihave Hrest' := (expandSymSum_env_rest_transport (id₀ := id₀) hfresh hρ₂_vars hS_old_all) $$ Hrest
  isplitl [Hid' Hrest']
  · rw [hΩ_mid]; have h_env : (if isLeft then (Ω.set id₀ v_r').expandSymSumLeftProjs σ σ_new τ₀
      else (Ω.set id₀ v_r').expandSymSumRightProjs σ σ_new τ₁).env = (Ω.set id₀ v_r').env := by cases isLeft <;> rfl
    rw [h_env]; dsimp only [State.set]
    iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF) (m := Ω.env) (i := id₀) (x := v_r')).2; iframe Hid' Hrest'
  rw [hΩ_mid]
  have h_abs : (if isLeft then (Ω.set id₀ v_r').expandSymSumLeftProjs σ σ_new τ₀
      else (Ω.set id₀ v_r').expandSymSumRightProjs σ σ_new τ₁).abs =
      Ω.abs.map (fun B => if isLeft then B.expandSymSumLeft σ σ_new τ₀ else B.expandSymSumRight σ σ_new τ₁) := by
    cases isLeft <;> rfl
  have h_sb : stateValSymBs (if isLeft then (Ω.set id₀ v_r').expandSymSumLeftProjs σ σ_new τ₀
      else (Ω.set id₀ v_r').expandSymSumRightProjs σ σ_new τ₁) = stateValSymBs (Ω.set id₀ v_r') := by
    cases isLeft <;> simp [stateValSymBs_expandSymSumLeftProjs, stateValSymBs_expandSymSumRightProjs]
  have hS_σ' : S_sym σ = some (if isLeft then .owned (sub_llbc.left other_llbc_ty) shrOrig
      else .owned (sub_llbc.right other_llbc_ty) shrOrig) := by cases isLeft <;> exact hS_σ
  have hstep := expandSymSum_abs_sb_close (isLeft := isLeft) (isOwn := Bool.true)
    (M := M) (L := L) (S := S) (fracsReq := fracsReq) (fracsOut := fracsOut) (edges := edges)
    hwf hsymB_τ hσ_mem hne_σ hloanChild hbacks
    hlook hfresh (hΩ_mid ▸ hupd) huniq hS_σ' hshr_none hρ₂_back h_abs h_sb (fun B hB => ⟨B, hB, rfl, rfl, rfl, rfl, rfl⟩)
    (perm_expandSum_symBs hσ_mem (stateValSymBs_set_perm_diff hget hvl hvu))
  simp only [↓reduceIte] at hstep; iapply hstep; iframe Habs Htok Hsb_rem

private theorem expandSymSum_shared_branch_step {isLeft : Bool} {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsReq fracsOut : AbsId → FracMap}
    {edges : List (HandoffEdge GF)} {ctx : NestedResCtx GF}
    {Ω Ω_mid : State} {ρ : SemEnv Eff} {h : Hole}
    {σ σ_new : SymId} {τ₀ τ₁ : Ty}
    {sub_llbc : LLBC.Val} {other_llbc_ty : LLBC.Ty} {sub_hv : DataVal} {shrOrig : ShrList}
    (hwf : NestedReorgBaseWF Ω ρ)
    (hsymB_τ : StateSymBType Ω σ (.sum τ₀ τ₁))
    (hσ_mem : σ ∈ stateValSymBs Ω) (hne_σ : σ_new ≠ σ)
    (hloanChild : ∀ ℓ₁ k₁, ctx.loanChildSlot? ℓ₁ = some k₁ → ∃ pid cid i, k₁ = .childOut pid cid i)
    (hbacks : ∀ B ∈ Ω.abs, (ρ.getBack B.absId).isSome = Bool.true)
    (hlook : Ω.lookup h = some (.symB σ (.sum τ₀ τ₁)))
    (h_inShr : h.insideSharedValue = Bool.true)
    (hfresh : Ω.FreshSym σ_new)
    (hupd : Ω.update h (if isLeft then (Val.mkSym σ_new τ₀).left τ₁ else (Val.mkSym σ_new τ₁).right τ₀) = some Ω_mid)
    (huniq : h.UniqueAbsIn Ω)
    (hS_σ : S_sym σ = some (.shared (if isLeft then sub_llbc.left other_llbc_ty else sub_llbc.right other_llbc_ty) shrOrig))
    (hρ_σ : ρ.vars.lookup? (.sym σ) = some (if isLeft then .inl sub_hv else .inr sub_hv))
    (hm_sub : if isLeft then SymTyMatchesShr τ₀ sub_llbc sub_hv else SymTyMatchesShr τ₁ sub_llbc sub_hv)
    (hsz_other : if isLeft then other_llbc_ty.sizeof = τ₁.sizeof else other_llbc_ty.sizeof = τ₀.sizeof)
    (htok : SymShrTokMatch shrOrig (if isLeft then symShrLeaves τ₀ sub_llbc sub_hv else symShrLeaves τ₁ sub_llbc sub_hv))
    (hshr_none : ∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.sum τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
      (if isLeft then τ₀' else τ₁').containsAnyRegion R_p = Bool.false →
      (emp : IProp GF) ⊢ ProjResShr γt R_p shrOrig (if isLeft then τ₀' else τ₁') sub_llbc) :
    iprop(([∗map] id' ↦ w' ∈ Ω.env, OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' w') ∗
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut Ω.abs
        (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ∗
      symRawShrTokBag γt shrOrig ∗
      symRawShrBagOf γt S_sym ((stateValSymBs Ω).erase σ)) ⊢
      let S_sym' := S_sym.put σ_new (.shared sub_llbc shrOrig)
      let Ω_out := if isLeft then Ω_mid.expandSymSumLeftProjs σ σ_new τ₀ else Ω_mid.expandSymSumRightProjs σ σ_new τ₁
      let ρ₁ := ρ.setVar (.sym σ_new) sub_hv
      iprop(∀ (ρ₂ : SemEnv Eff), ⌜ρ₂.vars = ρ₁.vars ∧ ∀ B ∈ Ω.abs,
          ρ₂.getBack B.absId =
            if B.projs.any (fun p => p.isProjLoans && (p.symId == σ))
            then match ρ.getBack B.absId with
              | some backB => some (if isLeft
                  then wrapBackExpandSumLeft σ σ_new τ₀ τ₁ B backB
                  else wrapBackExpandSumRight σ σ_new τ₀ τ₁ B backB)
              | none => none
            else ρ.getBack B.absId⌝ -∗
        ([∗map] id' ↦ w' ∈ Ω_out.env, OwnIdEntry γt L S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') ∗
        OwnAbsListNested γt M L S S_sym' ρ₂ ctx fracsReq fracsOut Ω_out.abs
          (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ∗
        symRawShrBagOf γt S_sym' (stateValSymBs Ω_out)) := by
  iintro ⟨Henv, Habs, Htok, Hsb_rem⟩ %ρ₂ ⟨%hρ₂_vars, %hρ₂_back⟩
  have hS_new : S_sym.put σ_new (.shared sub_llbc shrOrig) σ_new = some (.shared sub_llbc shrOrig) := by simp
  have hS_old_all : ∀ σ', ¬ Ω.FreshSym σ' → S_sym.put σ_new (.shared sub_llbc shrOrig) σ' = S_sym σ' := fun σ' hnf =>
    SymCtx.put_ne S_sym (by intro he; exact hnf (by subst he; exact hfresh)) _
  have hS_σ' : S_sym σ = some (if isLeft then .shared (.left sub_llbc other_llbc_ty) shrOrig
      else .shared (.right sub_llbc other_llbc_ty) shrOrig) := by cases isLeft <;> exact hS_σ
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ_mid⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    have hvh_in : (holeToValHole h).insideSharedValue = Bool.true := by rw [holeToValHole_insideSharedValue]; exact h_inShr
    icases (BI.BigSepM.bigSepM_delete (M := StateF) (m := Ω.env) (i := id₀) (x := v_r) hget).mp $$ Henv with ⟨Hid, Hrest⟩
    ihave Hid' := (expandSymSum_id_shared_step (isLeft := isLeft) hget hvl hvu hvh_in hfresh
      hρ_σ hS_σ' hm_sub hsz_other htok hρ₂_vars hS_new hS_old_all) $$ Hid
    ihave Hrest' := (expandSymSum_env_rest_transport (id₀ := id₀) hfresh hρ₂_vars hS_old_all) $$ Hrest
    isplitl [Hid' Hrest']
    · rw [hΩ_mid]
      have h_env : (if isLeft then (Ω.set id₀ v_r').expandSymSumLeftProjs σ σ_new τ₀
          else (Ω.set id₀ v_r').expandSymSumRightProjs σ σ_new τ₁).env = (Ω.set id₀ v_r').env := by cases isLeft <;> rfl
      rw [h_env]; dsimp only [State.set]
      iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF) (m := Ω.env) (i := id₀) (x := v_r')).2; iframe Hid' Hrest'
    rw [hΩ_mid]
    have h_abs : (if isLeft then (Ω.set id₀ v_r').expandSymSumLeftProjs σ σ_new τ₀
        else (Ω.set id₀ v_r').expandSymSumRightProjs σ σ_new τ₁).abs =
        Ω.abs.map (fun B => if isLeft then B.expandSymSumLeft σ σ_new τ₀ else B.expandSymSumRight σ σ_new τ₁) := by
      cases isLeft <;> rfl
    have h_sb : stateValSymBs (if isLeft then (Ω.set id₀ v_r').expandSymSumLeftProjs σ σ_new τ₀
        else (Ω.set id₀ v_r').expandSymSumRightProjs σ σ_new τ₁) = stateValSymBs (Ω.set id₀ v_r') := by
      cases isLeft <;> simp [stateValSymBs_expandSymSumLeftProjs, stateValSymBs_expandSymSumRightProjs]
    have hstep := expandSymSum_abs_sb_close (isLeft := isLeft) (isOwn := Bool.false)
      (M := M) (L := L) (S := S) (fracsReq := fracsReq) (fracsOut := fracsOut) (edges := edges)
      hwf hsymB_τ hσ_mem hne_σ hloanChild hbacks
      hlook hfresh (hΩ_mid ▸ hupd) huniq hS_σ' hshr_none hρ₂_back h_abs h_sb (fun B hB => ⟨B, hB, rfl, rfl, rfl, rfl, rfl⟩)
      (perm_expandSum_symBs hσ_mem (stateValSymBs_set_perm_diff hget hvl hvu))
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep; iapply hstep; iframe Habs Htok Hsb_rem
  | true =>
    obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ_mid⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
    have hA_h := List.mem_of_find?_eq_some hfA
    have hAid_h : A_h.absId = absId := beq_iff_eq.mp (List.find?_some (p := fun (B : RegionAbs) => B.absId == absId) hfA)
    isplitl [Henv]
    · rw [hΩ_mid]
      have h_env : (if isLeft then (Ω.updateAbsVals absId (A_h.vals.set idx v_r')).expandSymSumLeftProjs σ σ_new τ₀
          else (Ω.updateAbsVals absId (A_h.vals.set idx v_r')).expandSymSumRightProjs σ σ_new τ₁).env = Ω.env := by
        cases isLeft <;> rfl
      rw [h_env]; iapply (expandSymSum_env_updateAbs_transport hfresh hρ₂_vars hS_old_all); iexact Henv
    rw [hΩ_mid]
    ihave Habs_mid := (expandSymSum_insideAbs_mid_step (isLeft := isLeft) hwf.wf.allUniqueAbs hfA hidx hvl hvu) $$ Habs
    have h_abs : (if isLeft then (Ω.updateAbsVals absId (A_h.vals.set idx v_r')).expandSymSumLeftProjs σ σ_new τ₀
        else (Ω.updateAbsVals absId (A_h.vals.set idx v_r')).expandSymSumRightProjs σ σ_new τ₁).abs =
        (Ω.abs.map fun B => if B.absId == absId then { B with vals := A_h.vals.set idx v_r' } else B).map
          (fun B => if isLeft then B.expandSymSumLeft σ σ_new τ₀ else B.expandSymSumRight σ σ_new τ₁) := by
      cases isLeft <;> rfl
    have h_sb : stateValSymBs (if isLeft then (Ω.updateAbsVals absId (A_h.vals.set idx v_r')).expandSymSumLeftProjs σ σ_new τ₀
        else (Ω.updateAbsVals absId (A_h.vals.set idx v_r')).expandSymSumRightProjs σ σ_new τ₁) =
        stateValSymBs (Ω.updateAbsVals absId (A_h.vals.set idx v_r')) := by
      cases isLeft <;> simp [stateValSymBs_expandSymSumLeftProjs, stateValSymBs_expandSymSumRightProjs]
    have hAs_rel : ∀ B ∈ (Ω.abs.map fun B => if B.absId == absId then { B with vals := A_h.vals.set idx v_r' } else B),
        ∃ B₀ ∈ Ω.abs, B.absId = B₀.absId ∧ B.projs = B₀.projs ∧
        B.inSlotData = B₀.inSlotData ∧ B.waitsOn = B₀.waitsOn ∧ B.pendingProjLoansData = B₀.pendingProjLoansData := by
      intro B hB; rw [List.mem_map] at hB; obtain ⟨B₀, hB₀, rfl⟩ := hB; by_cases hBid : B₀.absId = absId
      · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB₀ hA_h (hBid.trans hAid_h.symm); subst B₀
        simp only [hAid_h, beq_self_eq_true, ↓reduceIte]; refine ⟨A_h, hB₀, hAid_h.symm, rfl, ?_, rfl, rfl⟩
        have hmut_d := flatMap_list_set_eq' hidx (val_activeLoansMutData_expandSum (isLeft := isLeft) hvl hvu)
        simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData, hmut_d]
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte]; exact ⟨B₀, hB₀, rfl, rfl, rfl, rfl, rfl⟩
    have hstep := expandSymSum_abs_sb_close (isLeft := isLeft) (isOwn := Bool.false)
      (M := M) (L := L) (S := S) (fracsReq := fracsReq) (fracsOut := fracsOut) (edges := edges)
      hwf hsymB_τ hσ_mem hne_σ hloanChild hbacks
      hlook hfresh (hΩ_mid ▸ hupd) huniq hS_σ' hshr_none hρ₂_back h_abs h_sb hAs_rel
      (perm_expandSum_symBs hσ_mem (stateValSymBs_updateAbsVals_perm_diff hwf.wf.allUniqueAbs hfA hidx hvl hvu))
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep; iapply hstep; iframe Habs_mid Htok Hsb_rem

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projLoans_shr_none_es {isLeft isOwn : Bool} {γt : LLBC.ThreadId}
    {σ : SymId} {τ₀ τ₁ : Ty} {Ω : State}
    {v : LLBC.Val} {hv : DataVal} {shrOrig : ShrList}
    (hpw : StateProjWF Ω) (hsymB : StateSymBType Ω σ (.sum τ₀ τ₁))
    (hm : if isOwn then SymTyMatchesOwn (if isLeft then τ₀ else τ₁) v hv
      else SymTyMatchesShr (if isLeft then τ₀ else τ₁) v hv)
    (htok : SymShrTokMatch shrOrig (symShrLeaves (if isLeft then τ₀ else τ₁) v hv)) :
    ∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.sum τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
      (if isLeft then τ₀' else τ₁').containsAnyRegion R_p = Bool.false →
      (emp : IProp GF) ⊢ ProjResShr γt R_p shrOrig (if isLeft then τ₀' else τ₁') v := by
  intro τ₀' τ₁' R_p hm_p hnc; rw [List.mem_flatMap] at hm_p; obtain ⟨A_p, hA_p, hp_in⟩ := hm_p
  cases hpw.projLoansEqUpToRegions A_p hA_p σ (.sum τ₀ τ₁) hsymB (.sum τ₀' τ₁') R_p hp_in with
  | sum heq₀ heq₁ =>
    cases isOwn <;> cases isLeft
    · exact ProjResShr_of_not_containsAnyRegion_shr hm heq₁ hnc shrOrig htok
    · exact ProjResShr_of_not_containsAnyRegion_shr hm heq₀ hnc shrOrig htok
    · exact ProjResShr_of_not_containsAnyRegion_own hm heq₁ hnc shrOrig htok
    · exact ProjResShr_of_not_containsAnyRegion_own hm heq₀ hnc shrOrig htok

theorem ownStateNested_expandSymSum {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF}
    {Ω Ω_mid₀ Ω_mid₁ : State} {ρ : SemEnv Eff}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {R : Type} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {k₀ k₁ : ContITree Eff R} {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω ρ)
    (hlook : Ω.lookup h = some (.symB σ (.sum τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
    (hupd₀ : Ω.update h (.left (Val.mkSym σ₀ τ₀) τ₁) = some Ω_mid₀)
    (hupd₁ : Ω.update h (.right (Val.mkSym σ₁ τ₁) τ₀) = some Ω_mid₁)
    (huniq : h.UniqueAbsIn Ω)
    (habsShr : h.insideAbs = Bool.true → h.insideSharedValue = Bool.true)
    (hloanChild : ∀ ℓ₁ k₁, ctx.loanChildSlot? ℓ₁ = some k₁ → ∃ pid cid i, k₁ = .childOut pid cid i) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail (applyExpandSymSumITree Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁ ρ) Φ -∗
      ∃ (isLeft : Bool),
        if isLeft then
          ∃ ρ₂, ⌜NestedReorgBaseWF (Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀) ρ₂⌝ ∗
            OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
              (Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀) ρ₂ S_sym_ext ∗
            LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k₀ ρ₂) Φ
        else
          ∃ ρ₂, ⌜NestedReorgBaseWF (Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁) ρ₂⌝ ∗
            OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
              (Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁) ρ₂ S_sym_ext ∗
            LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k₁ ρ₂) Φ := by
  have hsymB_τ : StateSymBType Ω σ (.sum τ₀ τ₁) :=
    stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy])
  have hσ_mem : σ ∈ stateValSymBs Ω := mem_stateValSymBs_of_lookup hlook (by simp [valContainsSymB])
  have hne₀_σ : σ₀ ≠ σ := fun he => hfresh₀ (he ▸ stateContainsSym_of_mem_stateValSymBs' hσ_mem)
  have hne₁_σ : σ₁ ≠ σ := fun he => hfresh₁ (he ▸ stateContainsSym_of_mem_stateValSymBs' hσ_mem)
  iintro Hframe Hwp
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %edges,
      %hExt, ⟨⟨%habs_nodup, %hsb_nd, %hsb_dom, %hproj_dom, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env, %hshr_abs,
       %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
      Henv, Habs, Hpool, Hsb⟩
  have h_inv_tup := And.intro habs_nodup (And.intro hsb_nd (And.intro hsb_dom (And.intro hproj_dom
    (And.intro hls_nodup (And.intro hpool_mem (And.intro hpool_res (And.intro hshr_env (And.intro hshr_abs
    (And.intro hqt (And.intro hS (And.intro hval (And.intro hagree (And.intro hL_ext
      (And.intro hS_ext hdag))))))))))))))
  icases OwnAbsListNested.extract_hasBack $$ Habs with ⟨%hbacks, Habs⟩
  ihave Hprep : iprop(∃ (isLeft : Bool) (sub_llbc : LLBC.Val) (other_llbc_ty : LLBC.Ty)
      (sub_hv : DataVal) (shrOrig : ShrList) (isOwn : Bool),
      ⌜S_sym σ = some (if isLeft then
          (if isOwn then .owned (.left sub_llbc other_llbc_ty) shrOrig
           else .shared (.left sub_llbc other_llbc_ty) shrOrig)
        else
          (if isOwn then .owned (.right sub_llbc other_llbc_ty) shrOrig
           else .shared (.right sub_llbc other_llbc_ty) shrOrig)) ∧
       ρ.vars.lookup? (.sym σ) = some (if isLeft then .inl sub_hv else .inr sub_hv) ∧
       DataValHasTy sub_hv (eraseTyData (if isLeft then τ₀ else τ₁)) ∧
       ((if isLeft then τ₀ else τ₁).hasShrBorrows = Bool.false → ShrSpineOK (if isLeft then τ₀ else τ₁) sub_llbc = Bool.true) ∧
       (h.insideSharedValue = Bool.true →
         isOwn = Bool.false ∧
         (if isLeft then SymTyMatchesShr τ₀ sub_llbc sub_hv else SymTyMatchesShr τ₁ sub_llbc sub_hv) ∧
         (if isLeft then other_llbc_ty.sizeof = τ₁.sizeof else other_llbc_ty.sizeof = τ₀.sizeof) ∧
         SymShrTokMatch shrOrig (if isLeft then symShrLeaves τ₀ sub_llbc sub_hv else symShrLeaves τ₁ sub_llbc sub_hv))⌝ ∗
      let S_sym' := S_sym.put (if isLeft then σ₀ else σ₁)
        (if isOwn then .owned sub_llbc shrOrig else .shared sub_llbc shrOrig)
      let Ω_out := if isLeft then Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀
        else Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁
      let ρ₁ := ρ.setVar (.sym (if isLeft then σ₀ else σ₁)) sub_hv
      iprop(∀ (ρ₂ : SemEnv Eff), ⌜ρ₂.vars = ρ₁.vars ∧ ∀ B ∈ Ω.abs,
          ρ₂.getBack B.absId =
            if B.projs.any (fun p => p.isProjLoans && (p.symId == σ))
            then match ρ.getBack B.absId with
              | some backB => some (if isLeft
                  then wrapBackExpandSumLeft σ σ₀ τ₀ τ₁ B backB
                  else wrapBackExpandSumRight σ σ₁ τ₀ τ₁ B backB)
              | none => none
            else ρ.getBack B.absId⌝ -∗
        ([∗map] id' ↦ w' ∈ Ω_out.env, OwnIdEntry γt L S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') ∗
        OwnAbsListNested γt M L S S_sym' ρ₂ ctx fracsReq fracsOut Ω_out.abs
          (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ∗
        symRawShrBagOf γt S_sym' (stateValSymBs Ω_out))) $$ [Henv Habs Hsb]
  · cases h_inShr : h.insideSharedValue with
    | false =>
      have hna : h.insideAbs = Bool.false := by
        cases hia : h.insideAbs
        · rfl
        · rw [habsShr hia] at h_inShr; cases h_inShr
      obtain ⟨id₀, v_r, v_r', hr₀, hget, hvl, hvu, hΩ₁_0⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd₀
      obtain ⟨id₁, _, v_r'₁, hr₁, hget₁, hvl₁, hvu₁, hΩ₁_1⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd₁
      have hid_eq : id₁ = id₀ := by rw [hr₀] at hr₁; cases hr₁; rfl
      subst id₁; rw [hget] at hget₁; cases hget₁; rw [hvl] at hvl₁; cases hvl₁
      have hvh_ns : (holeToValHole h).insideSharedValue = Bool.false := by rw [holeToValHole_insideSharedValue]; exact h_inShr
      have hget_m : Iris.Std.get? Ω.env id₀ = some v_r := hget
      icases (BI.BigSepM.bigSepM_delete (M := StateF) (m := Ω.env) (i := id₀) (x := v_r) hget_m).mp $$ Henv with ⟨Hid, Hrest⟩
      icases OwnIdEntry.open_raw $$ Hid with ⟨%v_llbc, %hv_r, %loc?, ⟨%hloc, %hvar, %hρ_r, %hno_r⟩, Hpt, Hvf, Hclose_id⟩
      icases (OwnValLoanFrac.lookup_update_acc_sym hvl hvh_ns) $$ Hvf with
        ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl_l, %hhl_l, %hfb_e, %hfl_e, _⟩, Hsub, Hclose_vf⟩
      ihave Hsub_pure : iprop(⌜∃ shrOrig_e, ρ.vars.lookup? (.sym σ) = some hu ∧
          S_sym σ = some (.owned u_llbc shrOrig_e) ∧ SymTyMatchesOwn (Ty.sum τ₀ τ₁) u_llbc hu ∧
          SymShrTokMatch shrOrig_e (symShrLeaves (Ty.sum τ₀ τ₁) u_llbc hu) ∧
          u_llbc.sizeof = (Ty.sum τ₀ τ₁).sizeof ∧ fb_u = FracMap.empty ∧ fl_u = FracMap.empty⌝ ∗
          OwnValLoanFrac γt L S ρ.vars fb_u fl_u (.symB σ (.sum τ₀ τ₁)) u_llbc hu S_sym) $$ [Hsub]
      · dsimp only [OwnValLoanFrac]; icases Hsub with ⟨%shrOrig_e, %hp⟩
        isplitl []; · ipureintro; exact ⟨shrOrig_e, hp⟩
        · iexists shrOrig_e; ipureintro; exact hp
      icases Hsub_pure with ⟨⟨%shrOrig_e, %hρ_σ, %hS_σ_e, %hm_own, %htok_e, _, %hfb_u, %hfl_u⟩, Hsub⟩
      subst fb_u fl_u
      rw [FracMap.empty_add] at hfb_e hfl_e
      cases hm_own with
      | @left _ _ v₀ τ₁_llbc hv₀ hm₀ hsz₁ =>
        icases OwnValLoanFrac.expandSymSum_left (σ₀ := σ₀) $$ Hsub with ⟨%shrOrig, ⟨%hS_σ, _, _, _, _, _⟩, Hleft_vf⟩
        have htok₀ : SymShrTokMatch shrOrig (symShrLeaves τ₀ v₀ hv₀) := by
          rw [hS_σ_e] at hS_σ; cases hS_σ; simpa [symShrLeaves] using htok_e
        icases (symRawShrBagOf_erase_acc (GF := GF) (γt := γt) hσ_mem hsb_nd hS_σ).mp $$ Hsb with ⟨Htok_σ, Hsb_rem⟩
        ihave Htok₀ : symRawShrTokBag γt shrOrig $$ [Htok_σ]; · istop; dsimp only [SymReal.shrOrig]; exact .rfl
        iexists Bool.true, v₀, τ₁_llbc, hv₀, shrOrig, Bool.true
        isplitl []; · ipureintro; exact ⟨hS_σ, hρ_σ, hm₀.valHasType, fun hno => ShrSpineOK_of_SymTyMatchesOwn hm₀ hno, fun hc => by cases hc⟩
        simp only [↓reduceIte]
        have h_step := expandSymSum_own_branch_step (isLeft := Bool.true)
          (M := M) (L := L) (S := S) (uMap := uMap) (bMap := bMap)
          (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv) (fracsReq := fracsReq) (fracsOut := fracsOut) (edges := edges)
          hwf hsymB_τ hσ_mem hne₀_σ hloanChild hbacks hlook hfresh₀ hupd₀ huniq
          hvar hloc hget hvl hvu hΩ₁_0 hρ_r hno_r hfb_e hfl_e hvl_l hhl_l hS_σ hρ_σ hm₀.valHasType
          (projLoans_shr_none_es (γt := γt) (isLeft := Bool.true) (isOwn := Bool.true) hwf.projWF hsymB_τ hm₀ htok₀)
        simp only [↓reduceIte] at h_step; iapply h_step; iframe Hpt Hleft_vf Hclose_vf Hrest Habs Htok₀ Hsb_rem
      | @right _ _ v₁ τ₀_llbc hv₁ hm₁ hsz₀ =>
        icases OwnValLoanFrac.expandSymSum_right (σ₁ := σ₁) $$ Hsub with ⟨%shrOrig, ⟨%hS_σ, _, _, _, _, _⟩, Hright_vf⟩
        have htok₁ : SymShrTokMatch shrOrig (symShrLeaves τ₁ v₁ hv₁) := by
          rw [hS_σ_e] at hS_σ; cases hS_σ; simpa [symShrLeaves] using htok_e
        icases (symRawShrBagOf_erase_acc (GF := GF) (γt := γt) hσ_mem hsb_nd hS_σ).mp $$ Hsb with ⟨Htok_σ, Hsb_rem⟩
        ihave Htok₁ : symRawShrTokBag γt shrOrig $$ [Htok_σ]; · istop; dsimp only [SymReal.shrOrig]; exact .rfl
        iexists Bool.false, v₁, τ₀_llbc, hv₁, shrOrig, Bool.true
        isplitl []; · ipureintro; exact ⟨hS_σ, hρ_σ, hm₁.valHasType, fun hno => ShrSpineOK_of_SymTyMatchesOwn hm₁ hno, fun hc => by cases hc⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h_step := expandSymSum_own_branch_step (isLeft := Bool.false)
          (M := M) (L := L) (S := S) (uMap := uMap) (bMap := bMap)
          (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv) (fracsReq := fracsReq) (fracsOut := fracsOut) (edges := edges)
          hwf hsymB_τ hσ_mem hne₁_σ hloanChild hbacks hlook hfresh₁ hupd₁ huniq
          hvar hloc hget hvl hvu₁ hΩ₁_1 hρ_r hno_r hfb_e hfl_e hvl_l hhl_l hS_σ hρ_σ hm₁.valHasType
          (projLoans_shr_none_es (γt := γt) (isLeft := Bool.false) (isOwn := Bool.true) hwf.projWF hsymB_τ hm₁ htok₁)
        simp only [Bool.false_eq_true, ↓reduceIte] at h_step; iapply h_step; iframe Hpt Hright_vf Hclose_vf Hrest Habs Htok₁ Hsb_rem
    | true =>
      obtain ⟨ℓ_shr, v_shr, vh_sub, hfind, hvl_s⟩ :=
        State.exists_findSharedLoanVal?_of_lookup hwf.wf.allUniqueAbs hwf.uniqueLoanShr hlook h_inShr
      obtain ⟨u_pl, hv_s, _, _, hvm⟩ := hval ℓ_shr v_shr hfind
      obtain ⟨u_llbc, hu_shr, hvm_u⟩ := valMatchesLLBCShr_lookup' hvl_s hvm
      dsimp only [ValMatchesLLBCShr] at hvm_u
      rcases hvm_u with ⟨shrOrig, hρ_σ, hS_σ, hm_shr, htok_shr, _⟩
      icases (symRawShrBagOf_erase_acc (GF := GF) (γt := γt) hσ_mem hsb_nd hS_σ).mp $$ Hsb with ⟨Htok_σ, Hsb_rem⟩
      ihave Htok₀ : symRawShrTokBag γt shrOrig $$ [Htok_σ]; · istop; dsimp only [SymReal.shrOrig]; exact .rfl
      cases hm_shr with
      | @left _ _ v₀ τ₁_llbc hv₀ hm₀ hsz₁ =>
        have htok₀ : SymShrTokMatch shrOrig (symShrLeaves τ₀ v₀ hv₀) := by simpa [symShrLeaves] using htok_shr
        iexists Bool.true, v₀, τ₁_llbc, hv₀, shrOrig, Bool.false
        isplitl []; · ipureintro; exact ⟨hS_σ, hρ_σ, hm₀.valHasType, fun hno => ShrSpineOK_of_SymTyMatchesShr hm₀ hno, fun _ => ⟨rfl, hm₀, hsz₁, htok₀⟩⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h_step := expandSymSum_shared_branch_step (isLeft := Bool.true)
          (M := M) (L := L) (S := S) (uMap := uMap) (bMap := bMap)
          (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv) (fracsReq := fracsReq) (fracsOut := fracsOut) (edges := edges)
          hwf hsymB_τ hσ_mem hne₀_σ hloanChild hbacks hlook h_inShr hfresh₀ hupd₀ huniq
          hS_σ hρ_σ hm₀ hsz₁ htok₀ (projLoans_shr_none_es (γt := γt) (isLeft := Bool.true) (isOwn := Bool.false) hwf.projWF hsymB_τ hm₀ htok₀)
        simp only [↓reduceIte] at h_step; iapply h_step; iframe Henv Habs Htok₀ Hsb_rem
      | @right _ _ v₁ τ₀_llbc hv₁ hm₁ hsz₀ =>
        have htok₁ : SymShrTokMatch shrOrig (symShrLeaves τ₁ v₁ hv₁) := by simpa [symShrLeaves] using htok_shr
        iexists Bool.false, v₁, τ₀_llbc, hv₁, shrOrig, Bool.false
        isplitl []; · ipureintro; exact ⟨hS_σ, hρ_σ, hm₁.valHasType, fun hno => ShrSpineOK_of_SymTyMatchesShr hm₁ hno, fun _ => ⟨rfl, hm₁, hsz₀, htok₁⟩⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h_step := expandSymSum_shared_branch_step (isLeft := Bool.false)
          (M := M) (L := L) (S := S) (uMap := uMap) (bMap := bMap)
          (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv) (fracsReq := fracsReq) (fracsOut := fracsOut) (edges := edges)
          hwf hsymB_τ hσ_mem hne₁_σ hloanChild hbacks hlook h_inShr hfresh₁ hupd₁ huniq
          hS_σ hρ_σ hm₁ hsz₀ htok₁ (projLoans_shr_none_es (γt := γt) (isLeft := Bool.false) (isOwn := Bool.false) hwf.projWF hsymB_τ hm₁ htok₁)
        simp only [Bool.false_eq_true, ↓reduceIte] at h_step; iapply h_step; iframe Henv Habs Htok₀ Hsb_rem
  icases Hprep with ⟨%isLeft, %sub_llbc, %other_llbc_ty, %sub_hv, %shrOrig, %isOwn,
      ⟨%hS_σ, %hρ_σ, %hwt_sub, %hsp_sub, %hshr_shared⟩, Hcont⟩
  have hrd : readHoleStateData? Ω ρ.vars h = some (if isLeft then .inl sub_hv else .inr sub_hv) := by
    have hmap : (Ω.lookup h).map Val.stripLoans = some (.symB σ (.sum τ₀ τ₁)) := by simp [hlook, Val.stripLoans]
    simpa [readHoleStateData?, hmap] using hρ_σ
  obtain ⟨f_h, hf_h⟩ := holeToITreeState_isSome_of_readHoleStateData (E := Eff) hrd
  have hfρ := holeToITreeState_eq_ret hf_h hrd
  let σ_new := if isLeft then σ₀ else σ₁
  let Ω_mid := if isLeft then Ω_mid₀ else Ω_mid₁
  let S_sym' := S_sym.put σ_new (if isOwn then .owned sub_llbc shrOrig else .shared sub_llbc shrOrig)
  let ρ₁ := ρ.setVar (.sym σ_new) sub_hv
  let wrapFn := if isLeft then wrapBackExpandSumLeft (E := Eff) σ σ₀ τ₀ τ₁ else wrapBackExpandSumRight (E := Eff) σ σ₁ τ₀ τ₁
  have hfresh_n : Ω.FreshSym σ_new := by cases isLeft; exact hfresh₁; exact hfresh₀
  have hupd_n : Ω.update h (if isLeft then (Val.mkSym σ_new τ₀).left τ₁ else (Val.mkSym σ_new τ₁).right τ₀) = some Ω_mid := by
    cases isLeft; exact hupd₁; exact hupd₀
  obtain ⟨ρ₂, hwrap⟩ := applyAbsBackWrap?_exists_of_all_backs σ wrapFn Ω.abs ρ₁ (fun B hB => hbacks B hB)
  have hρ₂_vars : ρ₂.vars = ρ₁.vars := applyAbsBackWrap?_vars hwrap
  have hρ₂_back : ∀ B ∈ Ω.abs, ρ₂.getBack B.absId =
      if B.projs.any (fun p => p.isProjLoans && (p.symId == σ))
      then match ρ.getBack B.absId with | some backB => some (wrapFn B backB) | none => none
      else ρ.getBack B.absId := fun B hB => by
    by_cases hany : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
    · obtain ⟨backB, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B hB)
      simp only [hany, ↓reduceIte, hbk]; exact getBack_applyAbsBackWrap?_of_nodup hwrap habs_nodup hB hany hbk
    · have hany_f : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false := Bool.eq_false_iff.mpr hany
      simp only [hany_f, Bool.false_eq_true, ↓reduceIte]
      exact getBack_applyAbsBackWrap?_of_no_projLoans hwrap fun A hA he => by
        have hEq := abs_eq_of_nodup_absId habs_nodup hA hB he; subst hEq; exact hany_f
  have hρ_old_sym : ∀ σ', ¬ Ω.FreshSym σ' → ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hnf => by
    have hne : σ' ≠ σ_new := fun he => hnf (he ▸ hfresh_n)
    rw [hρ₂_vars]; simp [ρ₁, SemEnv.setVar, DataEnv.lookup?_set, hne]
  have hρ_new_get : ρ₂.vars.lookup? (.sym σ_new) = some sub_hv := by rw [hρ₂_vars]; simp [ρ₁, SemEnv.setVar, DataEnv.lookup?_set]
  have hwf' := NestedReorgBaseWF.preserves_expandSymSum_branch (isLeft := isLeft) hwf hlook hfresh_n hupd_n huniq
    (fun σ' hc => hρ_old_sym σ' fun hfr => hfr hc) ⟨sub_hv, hρ_new_get, hwt_sub⟩
  have hp_inv' := ownStateNested_pure_expandSymSum_branch (isLeft := isLeft) hwf hwf' hlook hfresh_n hupd_n
    hS_σ hρ_σ rfl hρ_old_sym hρ_new_get hshr_shared hsp_sub h_inv_tup hedges
  irevert Hwp; dsimp only [LeanDev.ITree.Iris.wpMWithFail]
  have h_itree : applyExpandSymSumITree Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁ ρ = (if isLeft then k₀ ρ₂ else k₁ ρ₂) := by
    cases isLeft
    · exact applyExpandSymSumITree_inr Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁ ρ hf_h hfρ hwrap
    · exact applyExpandSymSumITree_inl Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁ ρ hf_h hfρ hwrap
  rw [h_itree]; iintro Hwp
  icases Hcont $$ %ρ₂ %⟨hρ₂_vars, fun B hB => (hρ₂_back B hB).trans (by cases isLeft <;> rfl)⟩ with ⟨Henv', Habs', Hsb'⟩
  iexists isLeft
  ihave Hpost : iprop(∃ ρ₂', ⌜NestedReorgBaseWF (if isLeft then Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀
      else Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁) ρ₂'⌝ ∗
      OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx (if isLeft then Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀
      else Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁) ρ₂' S_sym_ext ∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail (if isLeft then k₀ ρ₂' else k₁ ρ₂') Φ) $$ [Henv' Habs' Hpool Hsb' Hwp]
  · iexists ρ₂; isplitl []; · ipureintro; cases isLeft <;> exact hwf'
    isplitr [Hwp]
    · dsimp only [OwnStateNestedBaseFrameAt]; iexists L, S, S_sym', uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
      isplitl []
      · ipureintro; have hpin := ExtSymCtxPin.of_expandSymSum_branch (isLeft := isLeft) (σ := σ) (σ_new := σ_new) (S_sym' := S_sym')
          hExt hfresh_n hupd_n (fun σ' hnf => SymCtx.put_ne (σ := σ_new) (σ' := σ') S_sym (fun he => hnf (he.symm ▸ hfresh_n)) _)
        cases isLeft <;> exact hpin
      · unfold OwnStateNested; iexists edges; isplitl []; · ipureintro; cases isLeft <;> exact hp_inv'
        · cases isLeft <;> iframe Henv' Habs' Hpool Hsb'
    · iexact Hwp
  cases isLeft
  · irevert Hpost; simp only [Bool.false_eq_true, ↓reduceIte]; iintro Hpost; iexact Hpost
  · irevert Hpost; simp only [↓reduceIte]; iintro Hpost; iexact Hpost

end StateExpandSumNested

/-! ## Section 4: `expandSymSum_nested_sound` -/

section DriverExpandSumNested

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem BranchPostNested.mono_append_left_es {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {E : CoPset} {bMap : Var → Option PL.BlockId}
    {qTargets : FracMap} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {S₀ S₁ : List (Outcome × State)} {K₀ K₁ : List (ContITree Eff R)}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Ψ : R → IProp GF} {w : PL.Iris.RtVal} :
    BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext S₀ K₀ Φ_fail Ψ w ⊢
      BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext (S₀ ++ S₁) (K₀ ++ K₁) Φ_fail Ψ w := by
  dsimp only [BranchPostNested]
  iintro (Hpan | ⟨%i, %hi, %hk, %ρ', %ctx', %hp, Hfr, Hwp⟩)
  · ileft; iexact Hpan
  · iright
    have hi' : i < (S₀ ++ S₁).length := by simp only [List.length_append]; omega
    have hk' : i < (K₀ ++ K₁).length := by simp only [List.length_append]; omega
    have hsi : (S₀ ++ S₁)[i]'hi' = S₀[i]'hi := List.getElem_append_left hi
    have hki : (K₀ ++ K₁)[i]'hk' = K₀[i]'hk := List.getElem_append_left hk
    iexists i, hi', hk', ρ', ctx'; rw [hsi, hki]; iframe Hfr Hwp; ipureintro; exact hp

private theorem BranchPostNested.mono_append_right_es {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {E : CoPset} {bMap : Var → Option PL.BlockId}
    {qTargets : FracMap} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {S₀ S₁ : List (Outcome × State)} {K₀ K₁ : List (ContITree Eff R)}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Ψ : R → IProp GF} {w : PL.Iris.RtVal}
    (hlen : S₀.length = K₀.length) :
    BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext S₁ K₁ Φ_fail Ψ w ⊢
      BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext (S₀ ++ S₁) (K₀ ++ K₁) Φ_fail Ψ w := by
  dsimp only [BranchPostNested]
  iintro (Hpan | ⟨%i, %hi, %hk, %ρ', %ctx', %hp, Hfr, Hwp⟩)
  · ileft; iexact Hpan
  · iright
    have hi' : S₀.length + i < (S₀ ++ S₁).length := by simp only [List.length_append]; omega
    have hk' : S₀.length + i < (K₀ ++ K₁).length := by simp only [List.length_append]; rw [← hlen]; omega
    have hsi : (S₀ ++ S₁)[S₀.length + i]'hi' = S₁[i]'hi := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp [Nat.add_sub_cancel_left]
    have hki : (K₀ ++ K₁)[S₀.length + i]'hk' = K₁[i]'hk := by
      rw [List.getElem_append_right (by omega)]; simp [hlen]
    iexists S₀.length + i, hi', hk', ρ', ctx'; rw [hsi, hki]; iframe Hfr Hwp; ipureintro; exact hp

/-- Stage 1b nested soundness of symbolic sum expansion (`SymEvalStmtITree.expandSymSum`),
    discharging `ExpandSymSumNestedSoundProp` under `hCtxWF`. -/
theorem expandSymSum_nested_sound {CtxWF : NestedResCtx GF → Prop}
    (hCtxWF : ∀ ctx, CtxWF ctx → ∀ ℓ₁ k₁, ctx.loanChildSlot? ℓ₁ = some k₁ → ∃ pid cid i, k₁ = .childOut pid cid i)
    {R : Type} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {prog : Prog} {fnEnv : FnEnv Eff} {env : PL.Iris.VarEnv}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω Ω_mid₀ Ω_mid₁ : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {s : Stmt} {S₀ S₁ : List (Outcome × State)} {K₀ K₁ : List (ContITree Eff R)} {k₀ k₁ : ContITree Eff R}
    (_hsub : ↑LLBC.Iris.syncN ⊆ E) (_hb : EnvMatchesBMap bMap env)
    (hlook : Ω.lookup h = some (.symB σ (.sum τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
    (hupd₀ : Ω.update h (.left (Val.mkSym σ₀ τ₀) τ₁) = some Ω_mid₀)
    (hupd₁ : Ω.update h (.right (Val.mkSym σ₁ τ₁) τ₀) = some Ω_mid₁)
    (huniq : h.UniqueAbsIn Ω)
    (habsShr : h.insideAbs = Bool.true → h.insideSharedValue = Bool.true)
    (heval₀ : SymEvalStmtITree prog fnEnv (Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀) s S₀ K₀ k₀)
    (_heval₁ : SymEvalStmtITree prog fnEnv (Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁) s S₁ K₁ k₁)
    (Hih₀ : ⊢ StmtGoalNested (GF := GF) (Eff := Eff) CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        (Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀) s S₀ K₀ k₀)
    (Hih₁ : ⊢ StmtGoalNested (GF := GF) (Eff := Eff) CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        (Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁) s S₁ K₁ k₁) :
    ⊢ StmtGoalNested (GF := GF) (Eff := Eff) CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        Ω s (S₀ ++ S₁) (K₀ ++ K₁) (applyExpandSymSumITree Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁) := by
  dsimp only [StmtGoalNested] at Hih₀ Hih₁ ⊢
  iintro #HAll %ρ %ctx %Φ_fail %Ψ ⟨%hwf, %hctx⟩ Hfr Hwp
  have hlen₀ : S₀.length = K₀.length := heval₀.length_eq
  have Hstep := ownStateNested_expandSymSum (GF := GF) (M := E) (γt := γt) (R := R) (bMap := bMap) (qTargets := qTargets)
    (L_ext := L_ext) (S_ext := S_ext) (S_sym_ext := S_sym_ext) (ctx := ctx)
    (k₀ := k₀) (k₁ := k₁) (Φ_fail := Φ_fail) (Φ := Ψ)
    hwf hlook hfresh₀ hfresh₁ hupd₀ hupd₁ huniq habsShr (hCtxWF ctx hctx)
  icases Hstep $$ Hfr Hwp with ⟨%isLeft, Hbranch⟩
  cases isLeft with
  | false =>
    irevert Hbranch; simp only [Bool.false_eq_true, ↓reduceIte]; iintro Hbranch
    icases Hbranch with ⟨%ρ₂, %hwf₂, Hfr', Hwp'⟩
    ihave Hw := Hih₁ $$ HAll %ρ₂ %ctx %Φ_fail %Ψ %⟨hwf₂, hctx⟩ Hfr' Hwp'
    iapply LLBC.Iris.lwp_wand $$ Hw
    iintro %w Hpost; iapply (BranchPostNested.mono_append_right_es hlen₀); iexact Hpost
  | true =>
    irevert Hbranch; simp only [↓reduceIte]; iintro Hbranch
    icases Hbranch with ⟨%ρ₂, %hwf₂, Hfr', Hwp'⟩
    ihave Hw := Hih₀ $$ HAll %ρ₂ %ctx %Φ_fail %Ψ %⟨hwf₂, hctx⟩ Hfr' Hwp'
    iapply LLBC.Iris.lwp_wand $$ Hw
    iintro %w Hpost; iapply BranchPostNested.mono_append_left_es; iexact Hpost

end DriverExpandSumNested

end LeanDev.LLBCSharp.IrisWP
