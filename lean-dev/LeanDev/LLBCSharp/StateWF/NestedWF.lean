/-
  Stage 1b Nested-Borrow Well-Formedness (`State.WaitsOnWF`, `State.PendingProjWF`)
  and Preservation Across Operational, Reorganization, Signature, and Refinement Rules.
-/
import LeanDev.LLBCSharp.StateWF.Refinement
import LeanDev.LLBCSharp.StateWF.SemanticsLoanShr

namespace LeanDev.LLBCSharp

/-! ## 1. Abstraction Dependency Acyclicity (`State.WaitsOnWF`) -/

/-- Well-formedness of the `waitsOn` dependency DAG across region abstractions in `Ω`:
    1. every dependency target exists in `Ω.abs`;
    2. no self-dependency (`C.absId ∉ C.waitsOn`);
    3. no duplicate dependencies (`C.waitsOn.Nodup`);
    4. global topological ranking strictly decreases along `waitsOn` edges (`acyclic`). -/
structure State.WaitsOnWF (Ω : State) : Prop where
  targets_exist : ∀ C ∈ Ω.abs, ∀ w ∈ C.waitsOn, ∃ B ∈ Ω.abs, B.absId = w
  irrefl        : ∀ C ∈ Ω.abs, C.absId ∉ C.waitsOn
  nodup         : ∀ C ∈ Ω.abs, C.waitsOn.Nodup
  acyclic       : ∃ rank : AbsId → Nat, ∀ C ∈ Ω.abs, ∀ w ∈ C.waitsOn, rank w < rank C.absId

/-- Any state whose abstractions all have `waitsOn = []` satisfies `WaitsOnWF`. -/
theorem State.WaitsOnWF.of_all_nil {Ω : State}
    (hnil : ∀ C ∈ Ω.abs, C.waitsOn = []) : Ω.WaitsOnWF where
  targets_exist := fun C hC w hw => by rw [hnil C hC] at hw; cases hw
  irrefl := fun C hC hc => by rw [hnil C hC] at hc; cases hc
  nodup := fun C hC => by rw [hnil C hC]; exact .nil
  acyclic := ⟨fun _ => 0, fun C hC w hw => by rw [hnil C hC] at hw; cases hw⟩

/-- Transfer `WaitsOnWF` across any transformation preserving the set of `(absId, waitsOn)` pairs. -/
theorem State.WaitsOnWF.of_abs_waitsOn_preserved {Ω Ω' : State} (hwf : Ω.WaitsOnWF)
    (hfwd : ∀ C' ∈ Ω'.abs, ∃ C ∈ Ω.abs, C.absId = C'.absId ∧ C.waitsOn = C'.waitsOn)
    (hbwd : ∀ C ∈ Ω.abs, ∃ C' ∈ Ω'.abs, C'.absId = C.absId) :
    Ω'.WaitsOnWF where
  targets_exist := by
    intro C' hC' w hw
    obtain ⟨C, hC, _, hwaits⟩ := hfwd C' hC'
    obtain ⟨B, hB, hBid⟩ := hwf.targets_exist C hC w (hwaits ▸ hw)
    obtain ⟨B', hB', hB'id⟩ := hbwd B hB
    exact ⟨B', hB', hB'id.trans hBid⟩
  irrefl := by
    intro C' hC' hc
    obtain ⟨C, hC, hid, hwaits⟩ := hfwd C' hC'
    exact hwf.irrefl C hC (hid ▸ hwaits ▸ hc)
  nodup := by
    intro C' hC'
    obtain ⟨C, hC, _, hwaits⟩ := hfwd C' hC'
    exact hwaits ▸ hwf.nodup C hC
  acyclic := by
    obtain ⟨rank, hrank⟩ := hwf.acyclic
    refine ⟨rank, fun C' hC' w hw => ?_⟩
    obtain ⟨C, hC, hid, hwaits⟩ := hfwd C' hC'
    exact hid ▸ hrank C hC w (hwaits ▸ hw)

/-- Transfer `WaitsOnWF` across a map `f : RegionAbs → RegionAbs` that leaves `absId` and `waitsOn` fixed. -/
theorem State.WaitsOnWF.of_map_abs {Ω : State} {f : RegionAbs → RegionAbs}
    (hwf : Ω.WaitsOnWF) (hid : ∀ A, (f A).absId = A.absId)
    (hwaits : ∀ A, (f A).waitsOn = A.waitsOn) :
    { Ω with abs := Ω.abs.map f }.WaitsOnWF :=
  hwf.of_abs_waitsOn_preserved
    (fun C' hC' => by
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
      exact ⟨C, hC, (hid C).symm, (hwaits C).symm⟩)
    (fun C hC => ⟨f C, List.mem_map.mpr ⟨C, hC, rfl⟩, hid C⟩)

theorem State.WaitsOnWF.of_abs_eq_map {Ω Ω' : State} {f : RegionAbs → RegionAbs}
    (hwf : Ω.WaitsOnWF) (habs : Ω'.abs = Ω.abs.map f)
    (hid : ∀ A, (f A).absId = A.absId) (hwaits : ∀ A, (f A).waitsOn = A.waitsOn) :
    Ω'.WaitsOnWF :=
  hwf.of_abs_waitsOn_preserved
    (fun C' hC' => by
      rw [habs] at hC'
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
      exact ⟨C, hC, (hid C).symm, (hwaits C).symm⟩)
    (fun C hC => ⟨f C, habs ▸ List.mem_map.mpr ⟨C, hC, rfl⟩, hid C⟩)

theorem State.WaitsOnWF.set {Ω : State} (hwf : Ω.WaitsOnWF) (id : Ident) (v : Val) :
    (Ω.set id v).WaitsOnWF :=
  hwf.of_abs_waitsOn_preserved (fun C hC => ⟨C, hC, rfl, rfl⟩) (fun C hC => ⟨C, hC, rfl⟩)

theorem State.WaitsOnWF.erase {Ω : State} (hwf : Ω.WaitsOnWF) (id : Ident) :
    (Ω.erase id).WaitsOnWF :=
  hwf.of_abs_waitsOn_preserved (fun C hC => ⟨C, hC, rfl, rfl⟩) (fun C hC => ⟨C, hC, rfl⟩)

theorem State.WaitsOnWF.updateAbsVals {Ω : State} (hwf : Ω.WaitsOnWF) (absId : AbsId)
    (vals' : List Val) : (Ω.updateAbsVals absId vals').WaitsOnWF :=
  hwf.of_map_abs (fun A => by split <;> rfl) (fun A => by split <;> rfl)

theorem State.WaitsOnWF.updateAbsProjs {Ω : State} (hwf : Ω.WaitsOnWF) (absId : AbsId)
    (projs' : List AbsProj) : (Ω.updateAbsProjs absId projs').WaitsOnWF :=
  hwf.of_map_abs (fun A => by split <;> rfl) (fun A => by split <;> rfl)

theorem State.WaitsOnWF.updateAbs {Ω : State} (hwf : Ω.WaitsOnWF) (absId : AbsId)
    (vals' : List Val) (projs' : List AbsProj) :
    (Ω.updateAbs absId vals' projs').WaitsOnWF :=
  hwf.of_map_abs (fun A => by split <;> rfl) (fun A => by split <;> rfl)

theorem State.WaitsOnWF.updateAbsNoPureShr {Ω : State} (hwf : Ω.WaitsOnWF) (absId : AbsId)
    (b : Bool) : (Ω.updateAbsNoPureShr absId b).WaitsOnWF :=
  hwf.of_map_abs (fun A => by split <;> rfl) (fun A => by split <;> rfl)

theorem State.WaitsOnWF.of_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hwf : Ω.WaitsOnWF) (hupd : Ω.update h w = some Ω') : Ω'.WaitsOnWF := by
  induction h generalizing Ω Ω' w with
  | id id₀ =>
    cases hupd
    exact hwf.set id₀ w
  | abs absId idx =>
    dsimp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => rw [hfind] at hupd; cases hupd
    | some A =>
      rw [hfind] at hupd
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd
        subst hupd; exact hwf.updateAbsVals absId (A.vals.set idx w)
      · simp only [hlt, ↓reduceIte] at hupd; cases hupd
  | step h' δ ih =>
    cases δ <;>
    (cases hlook : Ω.lookup h' with
     | none => simp [State.update, hlook] at hupd
     | some v =>
       cases v <;> simp [State.update, hlook] at hupd
       exact ih hwf hupd)

theorem State.WaitsOnWF.substLoan {Ω : State} (hwf : Ω.WaitsOnWF) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).WaitsOnWF :=
  hwf.of_abs_eq_map (f := RegionAbs.substLoan ℓ_new ℓ_old) rfl (fun _ => rfl) (fun _ => rfl)

theorem State.WaitsOnWF.substSymB {Ω : State} (hwf : Ω.WaitsOnWF) (σ_new σ_old : SymId) :
    (Ω.substSymB σ_new σ_old).WaitsOnWF :=
  hwf.of_abs_eq_map (f := RegionAbs.substSymB σ_new σ_old) rfl (fun _ => rfl) (fun _ => rfl)

theorem State.WaitsOnWF.resolvePendingLoanProjs {Ω : State} (hwf : Ω.WaitsOnWF)
    (ℓ : Loan) (σ_new : SymId) : (Ω.resolvePendingLoanProjs ℓ σ_new).WaitsOnWF :=
  hwf.of_map_abs (fun _ => rfl) (fun _ => rfl)

theorem State.WaitsOnWF.expandSymPairProjs {Ω : State} (hwf : Ω.WaitsOnWF)
    (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) :
    (Ω.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁).WaitsOnWF :=
  hwf.of_map_abs (fun _ => rfl) (fun _ => rfl)

theorem State.WaitsOnWF.expandSymSumLeftProjs {Ω : State} (hwf : Ω.WaitsOnWF)
    (σ σ₀ : SymId) (τ₀ : Ty) :
    (Ω.expandSymSumLeftProjs σ σ₀ τ₀).WaitsOnWF :=
  hwf.of_map_abs (fun _ => rfl) (fun _ => rfl)

theorem State.WaitsOnWF.expandSymSumRightProjs {Ω : State} (hwf : Ω.WaitsOnWF)
    (σ σ₁ : SymId) (τ₁ : Ty) :
    (Ω.expandSymSumRightProjs σ σ₁ τ₁).WaitsOnWF :=
  hwf.of_map_abs (fun _ => rfl) (fun _ => rfl)

theorem State.WaitsOnWF.expandSymRefProjs {Ω : State} (hwf : Ω.WaitsOnWF)
    (ownerId : AbsId) (ℓ : Loan) (σ σ₀ : SymId) (r : RegionVar) (τ₀ : Ty) :
    (Ω.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).WaitsOnWF :=
  hwf.of_map_abs
    (fun A => by dsimp only; split <;> rfl)
    (fun A => by dsimp only; split <;> rfl)

theorem State.WaitsOnWF.pushAbs_nil {Ω : State} (hwf : Ω.WaitsOnWF) {A : RegionAbs}
    (hwaits : A.waitsOn = []) : (Ω.pushAbs A).WaitsOnWF where
  targets_exist := by
    intro C hC w hw
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
    rcases hC with hC₀ | rfl
    · obtain ⟨B, hB, hBid⟩ := hwf.targets_exist C hC₀ w hw
      exact ⟨B, List.mem_append_left _ hB, hBid⟩
    · rw [hwaits] at hw; cases hw
  irrefl := by
    intro C hC hc
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
    rcases hC with hC₀ | rfl
    · exact hwf.irrefl C hC₀ hc
    · rw [hwaits] at hc; cases hc
  nodup := by
    intro C hC
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
    rcases hC with hC₀ | rfl
    · exact hwf.nodup C hC₀
    · rw [hwaits]; exact .nil
  acyclic := by
    obtain ⟨rank, hrank⟩ := hwf.acyclic
    refine ⟨rank, fun C hC w hw => ?_⟩
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
    rcases hC with hC₀ | rfl
    · exact hrank C hC₀ w hw
    · rw [hwaits] at hw; cases hw

theorem State.WaitsOnWF.removeAbs_noWaiter {Ω : State} (hwf : Ω.WaitsOnWF) {aid : AbsId}
    (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.waitsOn) :
    (Ω.removeAbs aid).WaitsOnWF where
  targets_exist := by
    intro C hC w hw
    have hC₀ := (List.mem_filter.mp hC).1
    obtain ⟨B, hB, rfl⟩ := hwf.targets_exist C hC₀ w hw
    have hne : B.absId ≠ aid := fun he => hnoWaiter C hC₀ (he ▸ hw)
    exact ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, hne]⟩, rfl⟩
  irrefl := fun C hC => hwf.irrefl C (List.mem_filter.mp hC).1
  nodup := fun C hC => hwf.nodup C (List.mem_filter.mp hC).1
  acyclic := by
    obtain ⟨rank, hrank⟩ := hwf.acyclic
    exact ⟨rank, fun C hC w hw => hrank C (List.mem_filter.mp hC).1 w hw⟩

theorem State.WaitsOnWF.removeAbs_removeWaitsOnAll {Ω : State} (hwf : Ω.WaitsOnWF) (aid : AbsId) :
    ((Ω.removeAbs aid).removeWaitsOnAll aid).WaitsOnWF where
  targets_exist := by
    intro C hC w hw
    simp only [State.removeWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter] at hC
    obtain ⟨C₀, ⟨hC₀, _⟩, rfl⟩ := hC
    simp only [RegionAbs.removeWaitsOn, List.mem_filter, bne_iff_ne, ne_eq] at hw
    obtain ⟨B, hB, hBid⟩ := hwf.targets_exist C₀ hC₀ w hw.1
    have hne : B.absId ≠ aid := hBid.symm ▸ hw.2
    exact ⟨B.removeWaitsOn aid, List.mem_map.mpr
      ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, hne]⟩, rfl⟩, hBid⟩
  irrefl := by
    intro C hC hc
    simp only [State.removeWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter] at hC
    obtain ⟨C₀, ⟨hC₀, _⟩, rfl⟩ := hC
    simp only [RegionAbs.removeWaitsOn, List.mem_filter] at hc
    exact hwf.irrefl C₀ hC₀ hc.1
  nodup := by
    intro C hC
    simp only [State.removeWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter] at hC
    obtain ⟨C₀, ⟨hC₀, _⟩, rfl⟩ := hC
    exact (hwf.nodup C₀ hC₀).filter _
  acyclic := by
    obtain ⟨rank, hrank⟩ := hwf.acyclic
    refine ⟨rank, fun C hC w hw => ?_⟩
    simp only [State.removeWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter] at hC
    obtain ⟨C₀, ⟨hC₀, _⟩, rfl⟩ := hC
    simp only [RegionAbs.removeWaitsOn, List.mem_filter] at hw
    exact hrank C₀ hC₀ w hw.1

theorem ReleaseAbsValsI.preserves_waitsOnWF {Ω₀ Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsI Ω₀ vs Ω' pairs shrPairs) (hwf : Ω₀.WaitsOnWF) :
    Ω'.WaitsOnWF :=
  hwf.of_abs_waitsOn_preserved
    (fun C hC => ⟨C, hrel.abs_eq ▸ hC, rfl, rfl⟩)
    (fun C hC => ⟨C, hrel.abs_eq.symm ▸ hC, rfl⟩)

theorem ReleaseAbsValsNestedI.preserves_waitsOnWF {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs)
    (hwf : Ω₀.WaitsOnWF) : Ω'.WaitsOnWF := by
  induction hrel with
  | nil => exact hwf
  | plain _ _ ih => exact ih hwf
  | sharedBorrow _ _ ih => exact ih (hwf.set _ _)
  | mutBorrow _ _ _ _ _ _ _ ih => exact ih (hwf.set _ _)
  | @mutBorrowPending _ _ ℓ _ σ_new _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact ih ((hwf.set _ _).resolvePendingLoanProjs ℓ σ_new)

theorem ReleaseAbsProjsI.preserves_waitsOnWF {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (hrel : ReleaseAbsProjsI Ω ps Ω' links) (hwf : Ω.WaitsOnWF) :
    Ω'.WaitsOnWF := by
  induction hrel with
  | nil _ => exact hwf
  | projBorrows _ _ _ _ _ _ _ _ _ _ ih => exact ih (hwf.updateAbsProjs _ _)
  | projBorrowsEmpty _ _ _ _ _ _ _ _ _ _ ih => exact ih (hwf.updateAbsProjs _ _)

/-! ## 2. `State.WaitsOnWF` Across `ReorgITreeM`, `Eval*`, and `StateRelITree` -/

theorem EvalOp.preserves_waitsOnWF {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') (hwf : Ω.WaitsOnWF) : Ω'.WaitsOnWF := by
  induction heval with
  | move _ _ _ hupd => exact hwf.of_update hupd
  | copy _ _ | const _ => exact hwf
  | sumLeft _ ih | sumRight _ ih => exact ih hwf
  | pair _ _ _ ih₀ ih₁ => exact ih₁ (ih₀ hwf)

theorem EvalArgs.preserves_waitsOnWF {m : SymMode} {Ω Ω' : State} {ops : List Operand}
    {vs : List Val} (heval : EvalArgs m Ω ops vs Ω') (hwf : Ω.WaitsOnWF) : Ω'.WaitsOnWF := by
  induction heval with
  | nil => exact hwf
  | cons hhead _ ih => exact ih (hhead.preserves_waitsOnWF hwf)

theorem EvalRval.preserves_waitsOnWF {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (heval : EvalRval m Ω rv v Ω') (hwf : Ω.WaitsOnWF) : Ω'.WaitsOnWF := by
  cases heval with
  | op h => exact h.preserves_waitsOnWF hwf
  | unOpNeg h | unOpNot h | unOpNegSym _ h _ | unOpNotSym _ h _ => exact h.preserves_waitsOnWF hwf
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ =>
    exact h₁.preserves_waitsOnWF (h₀.preserves_waitsOnWF hwf)
  | mutBorrow _ _ _ _ hupd _ _ | sharedBorrow _ _ _ _ hupd _ | reservedBorrow _ _ _ _ hupd =>
    exact hwf.of_update hupd

theorem ReorgITreeM.endAbstraction_preserves_waitsOnWF {E : LeanDev.ITree.Effect} {R : Type}
    {Ω Ω_mid Ω' : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {links : List ProjReleaseLink}
    {k k_shr : ContITree E R}
    (hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn)
    (hrel : ReleaseAbsValsI (Ω.removeAbs A.absId) A.vals Ω_mid pairs shrPairs)
    (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs Ω' links)
    (_ : BindShrReleasesITree (Ω.removeAbs A.absId) shrPairs k k_shr)
    (hwf : Ω.WaitsOnWF) : Ω'.WaitsOnWF :=
  hrelProjs.preserves_waitsOnWF (hrel.preserves_waitsOnWF (hwf.removeAbs_noWaiter hnoWaiter))

private theorem ReleaseAbsValsNestedI.abs_waitsOn_inv {projs : List AbsProj} {Ω₀ Ω_mid : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω_mid pairs nestedPairs shrPairs) :
    (∀ C' ∈ Ω_mid.abs, ∃ C ∈ Ω₀.abs, C.absId = C'.absId ∧ C.waitsOn = C'.waitsOn) ∧
    (∀ C ∈ Ω₀.abs, ∃ C' ∈ Ω_mid.abs, C'.absId = C.absId) := by
  induction hrel with
  | nil => exact ⟨fun C' hC' => ⟨C', hC', rfl, rfl⟩, fun C hC => ⟨C, hC, rfl⟩⟩
  | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ ih =>
    exact ih
  | mutBorrowPending _ _ _ _ _ _ _ ih =>
    rcases ih with ⟨hfwd, hbwd⟩
    refine ⟨fun C' hC' => ?_, fun C hC => ?_⟩
    · obtain ⟨C₁, hC₁, hid₁, hw₁⟩ := hfwd C' hC'
      simp only [State.resolvePendingLoanProjs, List.mem_map] at hC₁
      obtain ⟨C, hC, rfl⟩ := hC₁
      exact ⟨C, hC, hid₁, hw₁⟩
    · obtain ⟨C', hC', hid'⟩ := hbwd _ (List.mem_map.mpr ⟨C, hC, rfl⟩)
      exact ⟨C', hC', hid'⟩

private theorem ReleaseAbsProjsI.abs_waitsOn_inv {Ω₀ Ω' : State} {projs : List AbsProj}
    {links : List ProjReleaseLink}
    (hrelProjs : ReleaseAbsProjsI Ω₀ projs Ω' links) :
    (∀ C' ∈ Ω'.abs, ∃ C ∈ Ω₀.abs, C.absId = C'.absId ∧ C.waitsOn = C'.waitsOn) ∧
    (∀ C ∈ Ω₀.abs, ∃ C' ∈ Ω'.abs, C'.absId = C.absId) := by
  induction hrelProjs with
  | nil => exact ⟨fun C' hC' => ⟨C', hC', rfl, rfl⟩, fun C hC => ⟨C, hC, rfl⟩⟩
  | projBorrows _ _ _ _ _ _ _ _ _ _ ih
  | projBorrowsEmpty _ _ _ _ _ _ _ _ _ _ ih =>
    rcases ih with ⟨hfwd, hbwd⟩
    refine ⟨fun C' hC' => ?_, fun C hC => ?_⟩
    · obtain ⟨C₁, hC₁, hid₁, hw₁⟩ := hfwd C' hC'
      simp only [State.updateAbsProjs, List.mem_map] at hC₁
      obtain ⟨C, hC, rfl⟩ := hC₁
      refine ⟨C, hC, ?_, ?_⟩
      · split at hid₁ <;> exact hid₁
      · split at hw₁ <;> exact hw₁
    · obtain ⟨C', hC', hid'⟩ := hbwd _ (List.mem_map.mpr ⟨C, hC, rfl⟩)
      refine ⟨C', hC', ?_⟩
      rw [hid']; split <;> rfl

theorem ReorgITreeM.endAbstractionNested_preserves_waitsOnWF {E : LeanDev.ITree.Effect} {R : Type}
    {Ω Ω_mid Ω_p : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    {links : List ProjReleaseLink} {k k_shr : ContITree E R}
    (hrel : ReleaseAbsValsNestedI A.projs (Ω.removeAbs A.absId) A.vals Ω_mid
      pairs nestedPairs shrPairs)
    (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs Ω_p links)
    (_ : BindShrReleasesITree (Ω.removeAbs A.absId) shrPairs k k_shr)
    (hwf : Ω.WaitsOnWF) : (Ω_p.removeWaitsOnAll A.absId).WaitsOnWF := by
  rcases hrel.abs_waitsOn_inv with ⟨hinv_vals, hbwd_vals⟩
  rcases hrelProjs.abs_waitsOn_inv with ⟨hinv_projs, hbwd_projs⟩
  have hbase := hwf.removeAbs_removeWaitsOnAll A.absId
  refine hbase.of_abs_waitsOn_preserved (fun C' hC' => ?_) (fun C hC => ?_)
  · simp only [State.removeWaitsOnAll, List.mem_map] at hC'
    obtain ⟨Cp, hCp, rfl⟩ := hC'
    obtain ⟨Cm, hCm, hidm, hwm⟩ := hinv_projs Cp hCp
    obtain ⟨Cr, hCr, hidr, hwr⟩ := hinv_vals Cm hCm
    refine ⟨Cr.removeWaitsOn A.absId, List.mem_map.mpr ⟨Cr, hCr, rfl⟩,
      by simp [hidr, hidm], by simp [RegionAbs.removeWaitsOn, hwr, hwm]⟩
  · simp only [State.removeWaitsOnAll, List.mem_map] at hC
    obtain ⟨Cr, hCr, rfl⟩ := hC
    obtain ⟨Cm, hCm, hidm⟩ := hbwd_vals Cr hCr
    obtain ⟨Cp, hCp, hidp⟩ := hbwd_projs Cm hCm
    exact ⟨Cp.removeWaitsOn A.absId, List.mem_map.mpr ⟨Cp, hCp, rfl⟩,
      by simp [hidp, hidm]⟩

theorem ReorgITreeM.preserves_waitsOnWF {E : LeanDev.ITree.Effect} {R : Type}
    {m : SymMode} {Ω Ω' : State} {k e : ContITree E R}
    (hreorg : ReorgITreeM m Ω Ω' k e) (hwf : Ω.WaitsOnWF) : Ω'.WaitsOnWF := by
  induction hreorg with
  | none => exact hwf
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hwf)
  | congr _ _ ih => exact ih hwf
  | endMutBorrow _ _ _ _ _ hupd₁ hupd₂ _ _ _ _ => exact (hwf.of_update hupd₁).of_update hupd₂
  | endSharedReservedBorrow _ _ _ _ _ hupd => exact hwf.of_update hupd
  | endSharedLoan _ _ hupd _ _ => exact hwf.of_update hupd
  | activateReserved _ _ _ _ _ _ _ _ _ hupd₁ hupd₂ _ _ => exact (hwf.of_update hupd₁).of_update hupd₂
  | expandPair _ _ _ _ _ hupd => exact hwf.of_update hupd
  | expandSymPair _ _ _ _ _ hupd => exact (hwf.of_update hupd).expandSymPairProjs _ _ _ _ _
  | expandSymRefMut _ _ _ _ _ hupd => exact (hwf.of_update hupd).updateAbs _ _ _
  | expandSymRefMutNested _ _ _ _ _ _ _ _ _ hupd _ _ _ _ _ _ _ _ =>
    exact (hwf.of_update hupd).of_abs_waitsOn_preserved
      (fun C' hC' => by obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'; exact ⟨C, hC, by split <;> rfl, by split <;> rfl⟩)
      (fun C hC => ⟨_, List.mem_map.mpr ⟨C, hC, rfl⟩, by split <;> rfl⟩)
  | expandSymRef _ _ _ _ _ _ hupd => exact (hwf.of_update hupd).expandSymRefProjs _ _ _ _ _ _
  | endAbstraction _ _ _ _ hnoWaiter hrel hrelProjs hshr _ =>
    exact ReorgITreeM.endAbstraction_preserves_waitsOnWF hnoWaiter hrel hrelProjs hshr hwf
  | endAbstractionNested _ _ _ _ hrel hrelProjs hshr _ =>
    exact ReorgITreeM.endAbstractionNested_preserves_waitsOnWF hrel hrelProjs hshr hwf
  | splitPendingMutBorrow _ _ _ _ _ _ _ hupd₁ hupd₂ _ _ _ _ _ _ _ =>
    exact (((hwf.of_update hupd₁).of_update hupd₂).updateAbs _ _ _).updateAbsNoPureShr _ _
  | splitPendingMutBorrowMulti _ _ _ _ _ _ _ _ _ _ hupd₁ hupd₂ _ _ _ _ _ _ =>
    exact ((hwf.of_update hupd₁).of_update hupd₂).of_abs_waitsOn_preserved
      (fun C' hC' => by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
        exact ⟨C, hC, by dsimp only; split <;> rfl, by dsimp only; split <;> rfl⟩)
      (fun C hC => ⟨_, List.mem_map.mpr ⟨C, hC, rfl⟩, by dsimp only; split <;> rfl⟩)
  | dropStaticMut _ _ _ _ _ _ _ _ _ hupd => exact hwf.of_update hupd
  | dropStaticLoanMut => exact hwf.updateAbsVals _ _
  | freezeStatic _ _ _ _ hupd => exact (hwf.of_update hupd).updateAbsVals _ _
  | clearStaticAbs _ _ _ _ hnoWaiter => exact hwf.removeAbs_noWaiter hnoWaiter

theorem StateRelITree.clearAbs_preserves_waitsOnWF {Ω_l : State} {A : RegionAbs}
    (hnoWaiter : ∀ C ∈ Ω_l.abs, A.absId ∉ C.waitsOn) (hwf : Ω_l.WaitsOnWF) :
    (Ω_l.removeAbs A.absId).WaitsOnWF :=
  hwf.removeAbs_noWaiter hnoWaiter

theorem StateRelITree.mergeAbs_preserves_waitsOnWF {Ω_l : State} {A₀ A₁ A : RegionAbs}
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hm : MergeAbs A₀ A₁ A)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoWaiter : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
      A₀.absId ∉ C.waitsOn ∧ A₁.absId ∉ C.waitsOn)
    (hwf : Ω_l.WaitsOnWF) :
    (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).WaitsOnWF where
  targets_exist := by
    intro C hC w hw
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
    rcases hC with hC_rem | rfl
    · simp only [State.removeAbs, List.mem_filter, bne_iff_ne, ne_eq] at hC_rem
      rcases hC_rem with ⟨⟨hC₀, hne₀⟩, hne₁⟩
      obtain ⟨B, hB, rfl⟩ := hwf.targets_exist C hC₀ w hw
      have hnw := hnoWaiter C hC₀ hne₀ hne₁
      have hw0 : B.absId ≠ A₀.absId := fun he => hnw.1 (he ▸ hw)
      have hw1 : B.absId ≠ A₁.absId := fun he => hnw.2 (he ▸ hw)
      exact ⟨B, List.mem_append_left _ (List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨hB, by simp [bne, hw0]⟩, by simp [bne, hw1]⟩), rfl⟩
    · obtain ⟨hw_mem, hne₀, hne₁, _⟩ := hm.waitsOn_subset hw
      have hA₀m := List.mem_of_find?_eq_some hA₀
      have hA₁m := List.mem_of_find?_eq_some hA₁
      obtain ⟨B, hB, rfl⟩ := hw_mem.elim
        (fun h => hwf.targets_exist A₀ hA₀m w h)
        (fun h => hwf.targets_exist A₁ hA₁m w h)
      exact ⟨B, List.mem_append_left _ (List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨hB, by simp [bne, hne₀]⟩, by simp [bne, hne₁]⟩), rfl⟩
  irrefl := by
    intro C hC hc
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
    rcases hC with hC_rem | rfl
    · simp only [State.removeAbs, List.mem_filter] at hC_rem
      exact hwf.irrefl C hC_rem.1.1 hc
    · exact (hm.waitsOn_subset hc).2.2.2 rfl
  nodup := by
    intro C hC
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
    rcases hC with hC_rem | rfl
    · simp only [State.removeAbs, List.mem_filter] at hC_rem
      exact hwf.nodup C hC_rem.1.1
    · exact hm.waitsOn_nodup
  acyclic := by
    obtain ⟨rank, hrank⟩ := hwf.acyclic
    refine ⟨fun id => if id == A.absId then max (rank A₀.absId) (rank A₁.absId) else rank id,
      fun C hC w hw => ?_⟩
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
    rcases hC with hC_rem | rfl
    · simp only [State.removeAbs, List.mem_filter, bne_iff_ne, ne_eq] at hC_rem
      rcases hC_rem with ⟨⟨hC₀, hne₀⟩, hne₁⟩
      have hC_neA : (C.absId == A.absId) = Bool.false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro he
        exact hfreshAbs ⟨C, List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨hC₀, by simp [bne, hne₀]⟩, by simp [bne, hne₁]⟩, he⟩
      have hw_neA : (w == A.absId) = Bool.false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro he
        obtain ⟨B, hB, rfl⟩ := hwf.targets_exist C hC₀ w hw
        have hnw := hnoWaiter C hC₀ hne₀ hne₁
        have hw0 : B.absId ≠ A₀.absId := fun he0 => hnw.1 (he0 ▸ hw)
        have hw1 : B.absId ≠ A₁.absId := fun he1 => hnw.2 (he1 ▸ hw)
        exact hfreshAbs ⟨B, List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨hB, by simp [bne, hw0]⟩, by simp [bne, hw1]⟩, he⟩
      simp only [hC_neA, hw_neA, Bool.false_eq_true, ↓reduceIte]
      exact hrank C hC₀ w hw
    · obtain ⟨hw_mem, _, _, hneA⟩ := hm.waitsOn_subset hw
      have hw_neA : (w == C.absId) = Bool.false := beq_false_of_ne hneA
      simp only [beq_self_eq_true, ↓reduceIte, hw_neA, Bool.false_eq_true]
      rcases hw_mem with hw₀ | hw₁
      · exact Nat.lt_of_lt_of_le (hrank A₀ (List.mem_of_find?_eq_some hA₀) w hw₀) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (hrank A₁ (List.mem_of_find?_eq_some hA₁) w hw₁) (Nat.le_max_right _ _)

private theorem nodup_map_on {α β : Type _} {f : α → β} {xs : List α}
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) (hnd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨fun ⟨y, hy, hxy⟩ => hnd.1 ((hinj y (.tail x hy) x (.head _) hxy) ▸ hy), ?_⟩
    exact ih (fun a ha b hb hab => hinj a (.tail x ha) b (.tail x hb) hab) hnd.2

private theorem findAbs?_eq_some_of_mem_nodup {abs : List RegionAbs}
    (hnd : (abs.map RegionAbs.absId).Nodup) {C : RegionAbs} (hC : C ∈ abs) :
    abs.find? (fun X => X.absId == C.absId) = some C := by
  induction abs with
  | nil => cases hC
  | cons X xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?]
    rcases List.mem_cons.mp hC with rfl | hC'
    · simp
    · have hne : (X.absId == C.absId) = Bool.false :=
        beq_false_of_ne fun he => hnd.1 (he ▸ List.mem_map_of_mem hC')
      simp [hne, ih hnd.2 hC']

private theorem waitsReachableAux_mono {abs : List RegionAbs} {m n : Nat} {x dst : AbsId}
    (hle : m ≤ n) (hr : State.waitsReachableAux abs m x dst = Bool.true) :
    State.waitsReachableAux abs n x dst = Bool.true := by
  induction m generalizing n x with
  | zero => simp [State.waitsReachableAux] at hr
  | succ m' ih =>
    have hne : n ≠ 0 := by omega
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
    dsimp only [State.waitsReachableAux] at hr ⊢
    cases hf : abs.find? (fun C => C.absId == x) with
    | none => rw [hf] at hr; cases hr
    | some C =>
      rw [hf] at hr
      simp only [Bool.or_eq_true, List.any_eq_true] at hr ⊢
      rcases hr with hd | ⟨w, hw, hrw⟩
      · exact .inl hd
      · exact .inr ⟨w, hw, ih (Nat.le_of_succ_le_succ hle) hrw⟩

private inductive WaitsPath (abs : List RegionAbs) : List RegionAbs → AbsId → AbsId → Prop where
  | single {C : RegionAbs} {x dst : AbsId} (hC : C ∈ abs) (hx : C.absId = x)
      (hdst : dst ∈ C.waitsOn) :
      WaitsPath abs [C] x dst
  | step {C : RegionAbs} {x y dst : AbsId} {p : List RegionAbs}
      (hC : C ∈ abs) (hx : C.absId = x) (hp : WaitsPath abs p y dst) (hy : y ∈ C.waitsOn) :
      WaitsPath abs (C :: p) x dst

private theorem WaitsPath.of_waitsReachableAux {abs : List RegionAbs} {k : Nat} {x dst : AbsId}
    (hr : State.waitsReachableAux abs k x dst = Bool.true) :
    ∃ p, WaitsPath abs p x dst ∧ p.length ≤ k := by
  induction k generalizing x with
  | zero => simp [State.waitsReachableAux] at hr
  | succ k' ih =>
    dsimp only [State.waitsReachableAux] at hr
    cases hf : abs.find? (fun C => C.absId == x) with
    | none => rw [hf] at hr; cases hr
    | some C =>
      rw [hf] at hr
      have hCx : C.absId = x := beq_iff_eq.mp (List.find?_some (p := fun C : RegionAbs => C.absId == x) hf)
      have hCm : C ∈ abs := List.mem_of_find?_eq_some hf
      simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at hr
      rcases hr with hdst | ⟨w, hw, hrw⟩
      · exact ⟨[C], .single hCm hCx hdst, Nat.succ_le_succ (Nat.zero_le _)⟩
      · obtain ⟨p, hp, hlen⟩ := ih hrw
        exact ⟨C :: p, .step hCm hCx hp hw, Nat.succ_le_succ hlen⟩

private theorem WaitsPath.to_waitsReachableAux {abs : List RegionAbs}
    (hnd : (abs.map RegionAbs.absId).Nodup) {p : List RegionAbs} {x dst : AbsId}
    (hp : WaitsPath abs p x dst) :
    State.waitsReachableAux abs p.length x dst = Bool.true := by
  induction hp with
  | @single C x dst hC hx hdst =>
    subst hx
    simp only [List.length_singleton, State.waitsReachableAux, findAbs?_eq_some_of_mem_nodup hnd hC,
      Bool.or_eq_true, List.contains_iff_mem]
    exact .inl hdst
  | @step C x y dst p' hC hx hp' hy ih =>
    subst hx
    simp only [List.length_cons, State.waitsReachableAux, findAbs?_eq_some_of_mem_nodup hnd hC,
      Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨y, hy, ih⟩

private theorem WaitsPath.mem_rank_le {abs : List RegionAbs} {rank : AbsId → Nat}
    (hrank : ∀ C ∈ abs, ∀ w ∈ C.waitsOn, rank w < rank C.absId)
    {p : List RegionAbs} {x dst : AbsId} (hp : WaitsPath abs p x dst) :
    ∀ B ∈ p, rank B.absId ≤ rank x := by
  induction hp with
  | single _ hx _ =>
    intro B hB; rw [List.mem_singleton.mp hB, hx]; exact Nat.le_refl _
  | step hC hx hp' hy ih =>
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB'
    · rw [hx]; exact Nat.le_refl _
    · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih B hB') (hx ▸ hrank _ hC _ hy))

private theorem WaitsPath.pairwise_rank_gt {abs : List RegionAbs} {rank : AbsId → Nat}
    (hrank : ∀ C ∈ abs, ∀ w ∈ C.waitsOn, rank w < rank C.absId)
    {p : List RegionAbs} {x dst : AbsId} (hp : WaitsPath abs p x dst) :
    (p.map (fun C => rank C.absId)).Pairwise (· > ·) := by
  induction hp with
  | single => simp
  | step hC _ hp' hy ih =>
    exact List.pairwise_cons.mpr ⟨fun r hr => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hr
      exact Nat.lt_of_le_of_lt (hp'.mem_rank_le hrank B hB) (hrank _ hC _ hy), ih⟩

private theorem WaitsPath.mem_abs {abs : List RegionAbs} {p : List RegionAbs} {x dst : AbsId}
    (hp : WaitsPath abs p x dst) : ∀ B ∈ p, B ∈ abs := by
  induction hp with
  | single hC _ _ => intro B hB; rw [List.mem_singleton.mp hB]; exact hC
  | step hC _ _ _ ih =>
    intro B hB; rcases List.mem_cons.mp hB with rfl | hB'
    · exact hC
    · exact ih B hB'

private theorem nodup_of_pairwise_rank_gt {p : List RegionAbs} {rank : AbsId → Nat}
    (hpw : (p.map (fun C => rank C.absId)).Pairwise (· > ·)) :
    (p.map RegionAbs.absId).Nodup := by
  induction p with
  | nil => exact .nil
  | cons C cs ih =>
    rw [List.map_cons, List.pairwise_cons] at hpw
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hpw.2⟩
    obtain ⟨B, hB, hBid⟩ := List.mem_map.mp hm
    have hlt := hpw.1 (rank B.absId) (List.mem_map_of_mem hB)
    rw [hBid] at hlt
    exact Nat.lt_irrefl _ hlt

private theorem nodup_length_le_of_subset {α : Type _} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx := hsub x List.mem_cons_self
    have hle := ih hnd.2 (ys := ys.erase x) (fun z hz =>
      (List.mem_erase_of_ne (fun hzx : z = x => hnd.1 (hzx ▸ hz))).mpr (hsub z (List.mem_cons_of_mem _ hz)))
    have hlen : (ys.erase x).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hx, Nat.sub_add_cancel (List.length_pos_of_mem hx)]
    simp only [List.length_cons]
    omega

private theorem waitsReachable_step {Ω : State} (hall : Ω.AllUniqueAbs) (hwf : Ω.WaitsOnWF)
    {C : RegionAbs} (hC : C ∈ Ω.abs) {w dst : AbsId} (hw : w ∈ C.waitsOn)
    (hreach : w = dst ∨ Ω.waitsReachable w dst = Bool.true) :
    Ω.waitsReachable C.absId dst = Bool.true := by
  have hpos : 0 < Ω.abs.length := List.length_pos_of_mem hC
  rcases hreach with rfl | hr
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [State.waitsReachable, hn, State.waitsReachableAux, findAbs?_eq_some_of_mem_nodup hall hC]
    simp only [Bool.or_eq_true, List.contains_iff_mem]
    exact .inl hw
  · obtain ⟨rank, hrank⟩ := hwf.acyclic
    obtain ⟨p, hp, _⟩ := WaitsPath.of_waitsReachableAux hr
    have hstep : WaitsPath Ω.abs (C :: p) C.absId dst := .step hC rfl hp hw
    have hnd_Cp : ((C :: p).map RegionAbs.absId).Nodup :=
      nodup_of_pairwise_rank_gt (hstep.pairwise_rank_gt hrank)
    have hlen_le := nodup_length_le_of_subset hnd_Cp (fun id hid => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hid
      exact List.mem_map_of_mem (hstep.mem_abs B hB))
    simp only [List.length_map, List.length_cons] at hlen_le
    have hp_aux := waitsReachableAux_mono (n := Ω.abs.length - 1) (by omega)
      (hp.to_waitsReachableAux hall)
    have hsucc : Ω.abs.length = (Ω.abs.length - 1) + 1 := by omega
    rw [State.waitsReachable, hsucc, State.waitsReachableAux, findAbs?_eq_some_of_mem_nodup hall hC]
    simp only [Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨w, hw, hp_aux⟩

theorem waitsReachable_sameRank_of_noReach {Ω_l : State} {A₀ A₁ : RegionAbs}
    (hall : Ω_l.AllUniqueAbs) (hwf : Ω_l.WaitsOnWF) (hne : A₀.absId ≠ A₁.absId)
    (hnoReach : Ω_l.waitsReachable A₀.absId A₁.absId = Bool.false ∧
      Ω_l.waitsReachable A₁.absId A₀.absId = Bool.false) :
    ∃ rank : AbsId → Nat,
      (∀ C ∈ Ω_l.abs, ∀ w ∈ C.waitsOn, rank w < rank C.absId) ∧ rank A₀.absId = rank A₁.absId := by
  obtain ⟨rank, hrank⟩ := hwf.acyclic
  have shift : ∀ {a b : AbsId}, a ≠ b → rank b ≤ rank a →
      Ω_l.waitsReachable a b = Bool.false →
      ∃ rank' : AbsId → Nat,
        (∀ C ∈ Ω_l.abs, ∀ w ∈ C.waitsOn, rank' w < rank' C.absId) ∧ rank' a = rank' b := by
    intro a b hab hle hnr
    let Δ := rank a - rank b
    let inS : AbsId → Bool := fun x => (x == b) || Ω_l.waitsReachable x b
    refine ⟨fun x => if inS x then rank x + Δ else rank x, fun C hC w hw => ?_, ?_⟩
    · have hlt := hrank C hC w hw
      by_cases hwin : inS w = Bool.true
      · have hreach : w = b ∨ Ω_l.waitsReachable w b = Bool.true := by
          simpa [inS, Bool.or_eq_true, beq_iff_eq] using hwin
        have hCin : inS C.absId = Bool.true := by
          simp only [inS, Bool.or_eq_true]
          exact .inr (waitsReachable_step hall hwf hC hw hreach)
        simp only [hwin, hCin, ↓reduceIte]; omega
      · have hw_f : inS w = Bool.false := Bool.eq_false_iff.mpr hwin
        simp only [hw_f, Bool.false_eq_true, ↓reduceIte]
        split <;> omega
    · have ha_f : inS a = Bool.false := by
        simp [inS, hab, hnr]
      have hb_t : inS b = Bool.true := by simp [inS]
      simp only [ha_f, hb_t, Bool.false_eq_true, ↓reduceIte]
      omega
  by_cases hle : rank A₁.absId ≤ rank A₀.absId
  · exact shift hne hle hnoReach.1
  · obtain ⟨r', hr', heq⟩ := shift hne.symm (Nat.le_of_not_ge hle) hnoReach.2
    exact ⟨r', hr', heq.symm⟩

/-- `StateRelITree.mergeAbsWaits` preserves `WaitsOnWF` whenever no surviving abstraction waits on
    both `A₀` and `A₁` (so `rewriteWaitsOnAll` keeps `waitsOn` duplicate-free) and neither of `A₀, A₁`
    is reachable from the other via `waitsOn` edges. -/
theorem StateRelITree.mergeAbsWaits_preserves_waitsOnWF {Ω_l : State} {A₀ A₁ A : RegionAbs}
    (hall : Ω_l.AllUniqueAbs)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hm : MergeAbs A₀ A₁ A)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoBoth : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
      ¬ (A₀.absId ∈ C.waitsOn ∧ A₁.absId ∈ C.waitsOn))
    (hnoReach : Ω_l.waitsReachable A₀.absId A₁.absId = Bool.false ∧
      Ω_l.waitsReachable A₁.absId A₀.absId = Bool.false)
    (hwf : Ω_l.WaitsOnWF) :
    (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A.absId A₀.absId).rewriteWaitsOnAll
      A.absId A₁.absId).pushAbs A).WaitsOnWF where
  targets_exist := by
    intro C hC w hw
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
    rcases hC with hC_rem | rfl
    · simp only [State.rewriteWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter,
        bne_iff_ne, ne_eq] at hC_rem
      obtain ⟨C₁, ⟨C₀, ⟨⟨hC₀, hne₀⟩, hne₁⟩, rfl⟩, rfl⟩ := hC_rem
      simp only [RegionAbs.rewriteWaitsOn, List.mem_map] at hw
      obtain ⟨w₁, hw₁, rfl⟩ := hw
      obtain ⟨w₀, hw₀, hw₁_eq⟩ := hw₁
      by_cases heq : (if w₁ == A₁.absId then A.absId else w₁) = A.absId
      · rw [heq]
        exact ⟨A, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
      · have hw₁_ne1 : w₁ ≠ A₁.absId := fun h => heq (by simp [h])
        have hw₁_neA : w₁ ≠ A.absId := fun h => heq (by simp [h])
        have hw₀_ne0 : w₀ ≠ A₀.absId := fun h => by subst h; simp at hw₁_eq; exact hw₁_neA hw₁_eq.symm
        have hw₀_eq : w₁ = w₀ := by
          simp only [beq_false_of_ne hw₀_ne0, Bool.false_eq_true, ↓reduceIte] at hw₁_eq
          exact hw₁_eq.symm
        subst hw₀_eq
        obtain ⟨B, hB, rfl⟩ := hwf.targets_exist C₀ hC₀ w₁ hw₀
        refine ⟨(B.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId,
          List.mem_append_left _ (List.mem_map.mpr
            ⟨B.rewriteWaitsOn A.absId A₀.absId, List.mem_map.mpr
              ⟨B, List.mem_filter.mpr ⟨List.mem_filter.mpr
                ⟨hB, by simp [bne, hw₀_ne0]⟩, by simp [bne, hw₁_ne1]⟩, rfl⟩, rfl⟩), ?_⟩
        simp [beq_false_of_ne hw₁_ne1]
    · obtain ⟨hw_mem, hne₀, hne₁, _⟩ := hm.waitsOn_subset hw
      have hA₀m := List.mem_of_find?_eq_some hA₀
      have hA₁m := List.mem_of_find?_eq_some hA₁
      obtain ⟨B, hB, rfl⟩ := hw_mem.elim
        (fun h => hwf.targets_exist A₀ hA₀m w h)
        (fun h => hwf.targets_exist A₁ hA₁m w h)
      exact ⟨(B.rewriteWaitsOn C.absId A₀.absId).rewriteWaitsOn C.absId A₁.absId,
        List.mem_append_left _ (List.mem_map.mpr
          ⟨B.rewriteWaitsOn C.absId A₀.absId, List.mem_map.mpr
            ⟨B, List.mem_filter.mpr ⟨List.mem_filter.mpr
              ⟨hB, by simp [bne, hne₀]⟩, by simp [bne, hne₁]⟩, rfl⟩, rfl⟩), rfl⟩
  irrefl := by
    intro C hC hc
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
    rcases hC with hC_rem | rfl
    · simp only [State.rewriteWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter,
        bne_iff_ne, ne_eq] at hC_rem
      obtain ⟨C₁, ⟨C₀, ⟨⟨hC₀, hne₀⟩, hne₁⟩, rfl⟩, rfl⟩ := hC_rem
      simp only [RegionAbs.rewriteWaitsOn, List.mem_map] at hc
      obtain ⟨w₁, hw₁, hw_eq⟩ := hc
      obtain ⟨w₀, hw₀, hw₁_eq⟩ := hw₁
      have hC_neA : C₀.absId ≠ A.absId := fun he =>
        hfreshAbs ⟨C₀, List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨hC₀, by simp [bne, hne₀]⟩, by simp [bne, hne₁]⟩, he⟩
      by_cases h1 : (w₁ == A₁.absId) = Bool.true
      · simp only [h1, ↓reduceIte] at hw_eq; exact hC_neA hw_eq.symm
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hw_eq
        subst hw_eq
        by_cases h0 : (w₀ == A₀.absId) = Bool.true
        · simp only [h0, ↓reduceIte] at hw₁_eq; exact hC_neA hw₁_eq.symm
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hw₁_eq
          subst hw₁_eq; exact hwf.irrefl C₀ hC₀ hw₀
    · exact (hm.waitsOn_subset hc).2.2.2 rfl
  nodup := by
    intro C hC
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
    rcases hC with hC_rem | rfl
    · simp only [State.rewriteWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter,
        bne_iff_ne, ne_eq] at hC_rem
      obtain ⟨C₁, ⟨C₀, ⟨⟨hC₀, hne₀⟩, hne₁⟩, rfl⟩, rfl⟩ := hC_rem
      simp only [RegionAbs.rewriteWaitsOn, List.map_map, Function.comp_def]
      refine nodup_map_on (fun x hx y hy he => ?_) (hwf.nodup C₀ hC₀)
      have hnw := hnoBoth C₀ hC₀ hne₀ hne₁
      have hmap : ∀ z ∈ C₀.waitsOn,
          (if (if z == A₀.absId then A.absId else z) == A₁.absId then A.absId
           else (if z == A₀.absId then A.absId else z)) =
          (if z == A₀.absId ∨ z == A₁.absId then A.absId else z) := by
        intro z _
        by_cases hz0 : z = A₀.absId
        · subst hz0; simp only [beq_self_eq_true, true_or, ↓reduceIte]; split <;> rfl
        · by_cases hz1 : z = A₁.absId
          · subst hz1; simp [hne.symm]
          · simp [hz0, hz1]
      have hneA_of_ne : ∀ z ∈ C₀.waitsOn, z ≠ A₀.absId → z ≠ A₁.absId → z ≠ A.absId := by
        intro z hz hz0 hz1 hA
        obtain ⟨B, hB, rfl⟩ := hwf.targets_exist C₀ hC₀ z hz
        exact hfreshAbs ⟨B, List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨hB, by simp [bne, hz0]⟩, by simp [bne, hz1]⟩, hA⟩
      rw [hmap x hx, hmap y hy] at he
      by_cases hx0 : x = A₀.absId <;> by_cases hx1 : x = A₁.absId <;>
        by_cases hy0 : y = A₀.absId <;> by_cases hy1 : y = A₁.absId
      · subst hx0; exact absurd hx1 hne
      · subst hx0; exact absurd hx1 hne
      · subst hx0; exact absurd hx1 hne
      · subst hx0; exact absurd hx1 hne
      · subst hy0; exact absurd hy1 hne
      · subst hx0 hy0; rfl
      · subst hx0 hy1; exact False.elim (hnw ⟨hx, hy⟩)
      · subst hx0
        simp only [beq_self_eq_true, true_or, ↓reduceIte, beq_false_of_ne hy0, beq_false_of_ne hy1,
          or_self, Bool.false_eq_true] at he
        exact False.elim (hneA_of_ne y hy hy0 hy1 he.symm)
      · subst hy0; exact absurd hy1 hne
      · subst hx1 hy0; exact False.elim (hnw ⟨hy, hx⟩)
      · subst hx1 hy1; rfl
      · subst hx1
        simp only [beq_false_of_ne hne.symm, beq_self_eq_true, false_or, ↓reduceIte,
          beq_false_of_ne hy0, beq_false_of_ne hy1, or_self, Bool.false_eq_true] at he
        exact False.elim (hneA_of_ne y hy hy0 hy1 he.symm)
      · subst hy0; exact absurd hy1 hne
      · subst hy0
        simp only [beq_false_of_ne hx0, beq_false_of_ne hx1, or_self, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, true_or] at he
        exact False.elim (hneA_of_ne x hx hx0 hx1 he)
      · subst hy1
        simp only [beq_false_of_ne hx0, beq_false_of_ne hx1, or_self, Bool.false_eq_true, ↓reduceIte,
          beq_false_of_ne hne.symm, beq_self_eq_true, false_or] at he
        exact False.elim (hneA_of_ne x hx hx0 hx1 he)
      · simpa [hx0, hx1, hy0, hy1] using he
    · exact hm.waitsOn_nodup
  acyclic := by
    obtain ⟨rank, hrank, hsame⟩ := waitsReachable_sameRank_of_noReach hall hwf hne hnoReach
    refine ⟨fun id => if id == A.absId then rank A₀.absId else rank id, fun C hC w hw => ?_⟩
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
    rcases hC with hC_rem | rfl
    · simp only [State.rewriteWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter,
        bne_iff_ne, ne_eq] at hC_rem
      obtain ⟨C₁, ⟨C₀, ⟨⟨hC₀, hne₀⟩, hne₁⟩, rfl⟩, rfl⟩ := hC_rem
      have hC_neA : C₀.absId ≠ A.absId := fun he =>
        hfreshAbs ⟨C₀, List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨hC₀, by simp [bne, hne₀]⟩, by simp [bne, hne₁]⟩, he⟩
      simp only [RegionAbs.rewriteWaitsOn, List.mem_map] at hw
      obtain ⟨w₁, hw₁, rfl⟩ := hw
      obtain ⟨w₀, hw₀, hw₁_eq⟩ := hw₁
      have hlt₀ := hrank C₀ hC₀ w₀ hw₀
      simp only [RegionAbs.rewriteWaitsOn_absId, beq_false_of_ne hC_neA, Bool.false_eq_true, ↓reduceIte]
      by_cases hw₀0 : w₀ = A₀.absId
      · subst hw₀0
        have hw₁_e : w₁ = A.absId := by simpa using hw₁_eq.symm
        subst hw₁_e; split <;> simp_all
      · have hw₁_e : w₁ = w₀ := by
          simp only [beq_false_of_ne hw₀0, Bool.false_eq_true, ↓reduceIte] at hw₁_eq
          exact hw₁_eq.symm
        subst hw₁_e
        by_cases hw₁1 : w₁ = A₁.absId
        · subst hw₁1; simp only [beq_self_eq_true, ↓reduceIte]; exact hsame ▸ hlt₀
        · have hw₁_neA : w₁ ≠ A.absId := fun he => by
            obtain ⟨B, hB, rfl⟩ := hwf.targets_exist C₀ hC₀ w₁ hw₀
            exact hfreshAbs ⟨B, List.mem_filter.mpr
              ⟨List.mem_filter.mpr ⟨hB, by simp [bne, hw₀0]⟩, by simp [bne, hw₁1]⟩, he⟩
          simp [hw₁1, hw₁_neA]; exact hlt₀
    · obtain ⟨hw_mem, _, _, hneA⟩ := hm.waitsOn_subset hw
      simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hneA, Bool.false_eq_true]
      rcases hw_mem with hw₀ | hw₁
      · exact hrank A₀ (List.mem_of_find?_eq_some hA₀) w hw₀
      · exact hsame ▸ hrank A₁ (List.mem_of_find?_eq_some hA₁) w hw₁

theorem StateRelITree.mergeParentChildWaits_preserves_waitsOnWF {Ω_l : State}
    {A₀ A₁ A' : RegionAbs}
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hchild : A₁.absId ∈ A₀.waitsOn)
    (hm : MergeAbs { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A')
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A'.absId)
    (hnoOtherWaiter₁ : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
      A₁.absId ∉ C.waitsOn)
    (hwf : Ω_l.WaitsOnWF) :
    (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll
      A'.absId A₁.absId).pushAbs { A' with edgeOutTys := A₀.edgeOutTys }).WaitsOnWF where
  targets_exist := by
    intro C hC w hw
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
    rcases hC with hC_rem | rfl
    · simp only [State.rewriteWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter,
        bne_iff_ne, ne_eq] at hC_rem
      obtain ⟨C₁, ⟨C₀, ⟨⟨hC₀, hne₀⟩, hne₁⟩, rfl⟩, rfl⟩ := hC_rem
      simp only [RegionAbs.rewriteWaitsOn, List.mem_map] at hw
      obtain ⟨w₁, hw₁, hw_eq⟩ := hw
      obtain ⟨w₀, hw₀, hw₁_eq⟩ := hw₁
      by_cases hw₀0 : w₀ = A₀.absId
      · subst hw₀0
        have hw_A' : w = A'.absId := by
          rw [← hw_eq, ← hw₁_eq]
          simp only [beq_self_eq_true, ↓reduceIte]
          split <;> rfl
        exact ⟨{ A' with edgeOutTys := A₀.edgeOutTys },
          List.mem_append_right _ (List.mem_singleton_self _), hw_A'.symm⟩
      · have hw₀1 : w₀ ≠ A₁.absId := fun he => hnoOtherWaiter₁ C₀ hC₀ hne₀ hne₁ (he ▸ hw₀)
        have hw_w₀ : w = w₀ := by
          rw [← hw_eq, ← hw₁_eq]
          simp [hw₀0, hw₀1]
        obtain ⟨B, hB, rfl⟩ := hwf.targets_exist C₀ hC₀ w₀ hw₀
        exact ⟨(B.rewriteWaitsOn A'.absId A₀.absId).rewriteWaitsOn A'.absId A₁.absId,
          List.mem_append_left _ (List.mem_map.mpr
            ⟨B.rewriteWaitsOn A'.absId A₀.absId, List.mem_map.mpr
              ⟨B, List.mem_filter.mpr ⟨List.mem_filter.mpr
                ⟨hB, by simp [bne, hw₀0]⟩, by simp [bne, hw₀1]⟩, rfl⟩, rfl⟩), hw_w₀.symm⟩
    · obtain ⟨hw_mem, hne₀, hne₁, _⟩ := hm.waitsOn_subset hw
      have hw_orig : w ∈ A₀.waitsOn ∨ w ∈ A₁.waitsOn :=
        hw_mem.imp (fun h => List.mem_of_mem_erase h) id
      obtain ⟨B, hB, rfl⟩ := hw_orig.elim
        (fun h => hwf.targets_exist A₀ (List.mem_of_find?_eq_some hA₀) w h)
        (fun h => hwf.targets_exist A₁ (List.mem_of_find?_eq_some hA₁) w h)
      exact ⟨(B.rewriteWaitsOn A'.absId A₀.absId).rewriteWaitsOn A'.absId A₁.absId,
        List.mem_append_left _ (List.mem_map.mpr
          ⟨B.rewriteWaitsOn A'.absId A₀.absId, List.mem_map.mpr
            ⟨B, List.mem_filter.mpr ⟨List.mem_filter.mpr
              ⟨hB, by simp [bne, hne₀]⟩, by simp [bne, hne₁]⟩, rfl⟩, rfl⟩), rfl⟩
  irrefl := by
    intro C hC hc
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
    rcases hC with hC_rem | rfl
    · simp only [State.rewriteWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter,
        bne_iff_ne, ne_eq] at hC_rem
      obtain ⟨C₁, ⟨C₀, ⟨⟨hC₀, hne₀⟩, hne₁⟩, rfl⟩, rfl⟩ := hC_rem
      simp only [RegionAbs.rewriteWaitsOn, List.mem_map] at hc
      obtain ⟨w₁, hw₁, hw_eq⟩ := hc
      obtain ⟨w₀, hw₀, hw₁_eq⟩ := hw₁
      have hC_neA : C₀.absId ≠ A'.absId := fun he =>
        hfreshAbs ⟨C₀, List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨hC₀, by simp [bne, hne₀]⟩, by simp [bne, hne₁]⟩, he⟩
      by_cases h0 : w₀ = A₀.absId
      · subst h0
        simp only [beq_self_eq_true, ↓reduceIte] at hw₁_eq
        subst hw₁_eq
        split at hw_eq <;> exact hC_neA hw_eq.symm
      · have h1 : w₀ ≠ A₁.absId := fun he => hnoOtherWaiter₁ C₀ hC₀ hne₀ hne₁ (he ▸ hw₀)
        simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hw₁_eq
        subst hw₁_eq
        simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hw_eq
        subst hw_eq; exact hwf.irrefl C₀ hC₀ hw₀
    · exact (hm.waitsOn_subset hc).2.2.2 rfl
  nodup := by
    intro C hC
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
    rcases hC with hC_rem | rfl
    · simp only [State.rewriteWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter,
        bne_iff_ne, ne_eq] at hC_rem
      obtain ⟨C₁, ⟨C₀, ⟨⟨hC₀, hne₀⟩, hne₁⟩, rfl⟩, rfl⟩ := hC_rem
      simp only [RegionAbs.rewriteWaitsOn, List.map_map]
      refine nodup_map_on (fun x hx y hy he => ?_) (hwf.nodup C₀ hC₀)
      have hx1 : x ≠ A₁.absId := fun h => hnoOtherWaiter₁ C₀ hC₀ hne₀ hne₁ (h ▸ hx)
      have hy1 : y ≠ A₁.absId := fun h => hnoOtherWaiter₁ C₀ hC₀ hne₀ hne₁ (h ▸ hy)
      have hfx : (if ((if (x == A₀.absId) = true then A'.absId else x) == A₁.absId) = true then A'.absId
          else if (x == A₀.absId) = true then A'.absId else x) =
          if x == A₀.absId then A'.absId else x := by
        by_cases hx0 : x = A₀.absId
        · simp only [hx0, beq_self_eq_true, ↓reduceIte]; split <;> rfl
        · simp [hx0, hx1]
      have hfy : (if ((if (y == A₀.absId) = true then A'.absId else y) == A₁.absId) = true then A'.absId
          else if (y == A₀.absId) = true then A'.absId else y) =
          if y == A₀.absId then A'.absId else y := by
        by_cases hy0 : y = A₀.absId
        · simp only [hy0, beq_self_eq_true, ↓reduceIte]; split <;> rfl
        · simp [hy0, hy1]
      dsimp only [Function.comp_def] at he
      rw [hfx, hfy] at he
      by_cases hx0 : x = A₀.absId <;> by_cases hy0 : y = A₀.absId
      · subst hx0 hy0; rfl
      · subst hx0
        simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hy0, Bool.false_eq_true] at he
        obtain ⟨B, hB, rfl⟩ := hwf.targets_exist C₀ hC₀ y hy
        exact False.elim (hfreshAbs ⟨B, List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨hB, by simp [bne, hy0]⟩, by simp [bne, hy1]⟩, he.symm⟩)
      · subst hy0
        simp only [beq_false_of_ne hx0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at he
        obtain ⟨B, hB, rfl⟩ := hwf.targets_exist C₀ hC₀ x hx
        exact False.elim (hfreshAbs ⟨B, List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨hB, by simp [bne, hx0]⟩, by simp [bne, hx1]⟩, he⟩)
      · simpa [hx0, hy0] using he
    · exact hm.waitsOn_nodup
  acyclic := by
    obtain ⟨rank, hrank⟩ := hwf.acyclic
    refine ⟨fun id => if id == A'.absId then rank A₀.absId else rank id, fun C hC w hw => ?_⟩
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
    rcases hC with hC_rem | rfl
    · simp only [State.rewriteWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter,
        bne_iff_ne, ne_eq] at hC_rem
      obtain ⟨C₁, ⟨C₀, ⟨⟨hC₀, hne₀⟩, hne₁⟩, rfl⟩, rfl⟩ := hC_rem
      have hC_neA : C₀.absId ≠ A'.absId := fun he =>
        hfreshAbs ⟨C₀, List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨hC₀, by simp [bne, hne₀]⟩, by simp [bne, hne₁]⟩, he⟩
      simp only [RegionAbs.rewriteWaitsOn, List.mem_map] at hw
      obtain ⟨w₁, hw₁, rfl⟩ := hw
      obtain ⟨w₀, hw₀, hw₁_eq⟩ := hw₁
      have hlt₀ := hrank C₀ hC₀ w₀ hw₀
      simp only [RegionAbs.rewriteWaitsOn_absId, beq_false_of_ne hC_neA, Bool.false_eq_true, ↓reduceIte]
      by_cases hw₀0 : w₀ = A₀.absId
      · subst hw₀0
        simp only [beq_self_eq_true, ↓reduceIte] at hw₁_eq
        subst hw₁_eq
        split <;> simpa using hlt₀
      · have hw₀1 : w₀ ≠ A₁.absId := fun he => hnoOtherWaiter₁ C₀ hC₀ hne₀ hne₁ (he ▸ hw₀)
        have hw₀_neA : w₀ ≠ A'.absId := fun he => by
          obtain ⟨B, hB, rfl⟩ := hwf.targets_exist C₀ hC₀ w₀ hw₀
          exact hfreshAbs ⟨B, List.mem_filter.mpr
            ⟨List.mem_filter.mpr ⟨hB, by simp [bne, hw₀0]⟩, by simp [bne, hw₀1]⟩, he⟩
        simp only [beq_false_of_ne hw₀0, Bool.false_eq_true, ↓reduceIte] at hw₁_eq
        subst hw₁_eq
        simp [hw₀1, hw₀_neA]; exact hlt₀
    · obtain ⟨hw_mem, _, _, hneA⟩ := hm.waitsOn_subset hw
      simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hneA, Bool.false_eq_true]
      rcases hw_mem with hw₀ | hw₁
      · exact hrank A₀ (List.mem_of_find?_eq_some hA₀) w (List.mem_of_mem_erase hw₀)
      · have hlt₁ := hrank A₁ (List.mem_of_find?_eq_some hA₁) w hw₁
        have hlt_01 := hrank A₀ (List.mem_of_find?_eq_some hA₀) A₁.absId hchild
        exact Nat.lt_trans hlt₁ hlt_01

theorem StateRelITree.joinNestedMutBor_preserves_waitsOnWF
    {Ω_l Ω_mid : State} {h : Hole} {ℓ₀ ℓ_pp : Loan} {τ_in : Ty}
    {id_outer id_pipe id_main : AbsId} {regions_outer : List RegionVar}
    {vals_main : List Val} {projs_main : List AbsProj}
    (hupd : Ω_l.update h (.borrowMut ℓ_pp (.symB σ_pp τ_in)) = some Ω_mid)
    (hfreshOuter : Ω_mid.FreshAbsId id_outer)
    (hfreshPipe : Ω_mid.FreshAbsId id_pipe)
    (hfreshMain : Ω_mid.FreshAbsId id_main)
    (hne_op : id_outer ≠ id_pipe) (hne_om : id_outer ≠ id_main) (hne_pm : id_pipe ≠ id_main)
    (hwf : Ω_l.WaitsOnWF) :
    (((Ω_mid.pushAbs
      { absId := id_outer, regions := regions_outer,
        vals := [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in],
        projs := [], waitsOn := [], edgeOutTys := [(id_pipe, [])] }).pushAbs
      { absId := id_pipe, regions := τ_in.distinctRegions, vals := [],
        projs := τ_in.distinctRegions.map (fun r => .pendingProjLoans ℓ₀ τ_in [r]) ++
                 τ_in.distinctRegions.map (fun r => .pendingProjBorrows ℓ_pp τ_in [r]),
        waitsOn := [id_outer], edgeOutTys := [(id_main, [])] }).pushAbs
      { absId := id_main, regions := τ_in.distinctRegions,
        vals := vals_main, projs := projs_main, waitsOn := [id_pipe] }).WaitsOnWF := by
  have hwf_mid := hwf.of_update hupd
  let A_outer : RegionAbs :=
    { absId := id_outer, regions := regions_outer,
      vals := [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in], projs := [], waitsOn := [],
      edgeOutTys := [(id_pipe, [])] }
  let A_pipe : RegionAbs :=
    { absId := id_pipe, regions := τ_in.distinctRegions, vals := [],
      projs := τ_in.distinctRegions.map (fun r => .pendingProjLoans ℓ₀ τ_in [r]) ++
               τ_in.distinctRegions.map (fun r => .pendingProjBorrows ℓ_pp τ_in [r]),
      waitsOn := [id_outer], edgeOutTys := [(id_main, [])] }
  let A_main : RegionAbs :=
    { absId := id_main, regions := τ_in.distinctRegions,
      vals := vals_main, projs := projs_main, waitsOn := [id_pipe] }
  refine {
    targets_exist := fun C hC w hw => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with ((hC_mid | rfl) | rfl) | rfl
      · obtain ⟨B, hB, rfl⟩ := hwf_mid.targets_exist C hC_mid w hw
        exact ⟨B, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hB)), rfl⟩
      · cases hw
      · simp only [List.mem_singleton] at hw; subst hw
        exact ⟨A_outer, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)), rfl⟩
      · simp only [List.mem_singleton] at hw; subst hw
        exact ⟨A_pipe, List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self), rfl⟩
    irrefl := fun C hC hc => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with ((hC_mid | rfl) | rfl) | rfl
      · exact hwf_mid.irrefl C hC_mid hc
      · cases hc
      · simp only [List.mem_singleton] at hc; exact hne_op hc.symm
      · simp only [List.mem_singleton] at hc; exact hne_pm hc.symm
    nodup := fun C hC => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with ((hC_mid | rfl) | rfl) | rfl
      · exact hwf_mid.nodup C hC_mid
      · exact .nil
      · simp
      · simp
    acyclic := by
      obtain ⟨rank, hrank⟩ := hwf_mid.acyclic
      refine ⟨fun id =>
        if id == id_outer then 0
        else if id == id_pipe then 1
        else if id == id_main then 2
        else rank id + 3, fun C hC w hw => ?_⟩
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with ((hC_mid | rfl) | rfl) | rfl
      · obtain ⟨B, hB, rfl⟩ := hwf_mid.targets_exist C hC_mid w hw
        have hC₀ : C.absId ≠ id_outer := fun he => hfreshOuter ⟨C, hC_mid, he⟩
        have hC₁ : C.absId ≠ id_pipe := fun he => hfreshPipe ⟨C, hC_mid, he⟩
        have hC₂ : C.absId ≠ id_main := fun he => hfreshMain ⟨C, hC_mid, he⟩
        have hB₀ : B.absId ≠ id_outer := fun he => hfreshOuter ⟨B, hB, he⟩
        have hB₁ : B.absId ≠ id_pipe := fun he => hfreshPipe ⟨B, hB, he⟩
        have hB₂ : B.absId ≠ id_main := fun he => hfreshMain ⟨B, hB, he⟩
        simp only [beq_false_of_ne hC₀, beq_false_of_ne hC₁, beq_false_of_ne hC₂,
          beq_false_of_ne hB₀, beq_false_of_ne hB₁, beq_false_of_ne hB₂,
          Bool.false_eq_true, ↓reduceIte]
        have := hrank C hC_mid B.absId hw
        omega
      · cases hw
      · simp only [List.mem_singleton] at hw; subst hw
        simp [beq_false_of_ne hne_op.symm]
      · simp only [List.mem_singleton] at hw; subst hw
        simp [beq_false_of_ne hne_op.symm, beq_false_of_ne hne_om.symm, beq_false_of_ne hne_pm.symm]
  }

private theorem RewriteBorrowShr.preserves_waitsOnWF {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) (hwf : Ω₀.WaitsOnWF) : Ω₁.WaitsOnWF := by
  induction hrew with
  | refl => exact hwf
  | step _ _ hupd _ ih => exact ih.of_update hupd

private theorem RewriteBorrowShrRes.preserves_waitsOnWF {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) (hwf : Ω₀.WaitsOnWF) : Ω₁.WaitsOnWF := by
  induction hrew with
  | refl => exact hwf
  | stepShr _ _ hupd _ ih => exact ih.of_update hupd
  | stepRes _ _ hupd _ ih => exact ih.of_update hupd

private theorem RewriteBorrowShrList.preserves_waitsOnWF {splits : List (Loan × Loan)}
    {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrList splits Ω₀ Ω₁) (hwf : Ω₀.WaitsOnWF) :
    Ω₁.WaitsOnWF := by
  induction hrew with
  | nil => exact hwf
  | cons hstep _ ih => exact ih (hstep.preserves_waitsOnWF hwf)

private theorem ToAbs.no_waits {v : Val} {As : List RegionAbs} (hto : ToAbs v As) :
    ∀ A ∈ As, A.waitsOn = [] := by
  induction hto with
  | empty => intro A hA; cases hA
  | plain | sharedBorrow | sharedLoan | mutLoan | mutBorrow | symB =>
    intro A hA; rw [List.mem_singleton.mp hA]
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    intro A hA
    rcases List.mem_append.mp hA with h₁ | h₂
    · exact ihl A h₁
    · exact ihr A h₂

/-! ## 3. `buildNestedAbsList`, `InitSym`, `InstSig`, and `FinalSym` for `WaitsOnWF` -/

private theorem nodup_reverseAux {α : Type _} {xs acc : List α}
    (hxs : xs.Nodup) (hacc : acc.Nodup) (hdisj : ∀ a ∈ xs, a ∉ acc) :
    (xs.reverseAux acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    rw [List.nodup_cons] at hxs
    refine ih hxs.2 (List.nodup_cons.mpr ⟨hdisj x List.mem_cons_self, hacc⟩) ?_
    intro a ha hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact hxs.1 ha
    · exact hdisj a (List.mem_cons_of_mem _ ha) hm

private theorem nodup_eraseDupsBy_loop {α : Type _} [BEq α] (r : α → α → Bool) [LawfulBEq α]
    (h_eq : ∀ x y, r x y = (x == y)) (xs acc : List α) (hacc : acc.Nodup) :
    (List.eraseDupsBy.loop r xs acc).Nodup := by
  induction xs generalizing acc with
  | nil =>
    dsimp only [List.eraseDupsBy.loop]
    exact nodup_reverseAux hacc .nil (fun _ _ h => List.not_mem_nil h)
  | cons x xs ih =>
    simp only [List.eraseDupsBy.loop]
    split
    · exact ih acc hacc
    · rename_i hnot
      refine ih (x :: acc) (List.nodup_cons.mpr ⟨fun hmem => ?_, hacc⟩)
      have htrue : (acc.any fun y => r x y) = true :=
        List.any_eq_true.mpr ⟨x, hmem, by rw [h_eq]; exact beq_self_eq_true x⟩
      rw [htrue] at hnot
      exact Bool.noConfusion hnot

private theorem nodup_eraseDups {α : Type _} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup :=
  nodup_eraseDupsBy_loop (· == ·) (fun _ _ => rfl) xs [] .nil

theorem outerRegionsOfInner_nodup (params : List (Var × Ty)) (retTy : Ty) (ρ : RegionVar) :
    (outerRegionsOfInner params retTy ρ).Nodup :=
  nodup_eraseDups _

private theorem lookupRegionAbsId?_some_iff {xs : List AbsId} {ys : List RegionVar}
    (hlen : xs.length = ys.length) (hnd_ys : ys.Nodup) {ρ : RegionVar} {id : AbsId} :
    lookupRegionAbsId? (xs.zip ys) ρ = some id ↔ ∃ i, ∃ (hi : i < ys.length),
      ys[i] = ρ ∧ xs[i]'(hlen ▸ hi) = id := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [lookupRegionAbsId?]
    | cons => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.nodup_cons] at hnd_ys
      have hstep : lookupRegionAbsId? ((x :: xs).zip (y :: ys)) ρ =
          if y == ρ then some x else lookupRegionAbsId? (xs.zip ys) ρ := by
        by_cases hy : y = ρ
        · subst hy; simp [lookupRegionAbsId?]
        · simp [lookupRegionAbsId?, hy]
      rw [hstep]
      by_cases hy : y = ρ
      · subst hy
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
        constructor
        · intro h; exact ⟨0, Nat.zero_lt_succ _, rfl, h⟩
        · rintro ⟨i, hi, hy_eq, hx_eq⟩
          cases i with
          | zero => exact hx_eq
          | succ j =>
            simp only [List.getElem_cons_succ] at hy_eq
            exact False.elim (hnd_ys.1 (hy_eq ▸ List.getElem_mem _))
      · simp only [beq_false_of_ne hy, Bool.false_eq_true, ↓reduceIte]
        rw [ih hlen hnd_ys.2]
        constructor
        · rintro ⟨i, hi, hy_eq, hx_eq⟩
          exact ⟨i + 1, Nat.succ_lt_succ hi, hy_eq, hx_eq⟩
        · rintro ⟨i, hi, hy_eq, hx_eq⟩
          cases i with
          | zero => simp at hy_eq; exact False.elim (hy hy_eq)
          | succ j => exact ⟨j, Nat.lt_of_succ_lt_succ hi, hy_eq, hx_eq⟩

private theorem lookupRegionAbsId?_of_mem {xs : List AbsId} {ys : List RegionVar}
    (hlen : xs.length = ys.length) (hnd_ys : ys.Nodup) {ρ : RegionVar} (hρ : ρ ∈ ys) :
    ∃ id ∈ xs, lookupRegionAbsId? (xs.zip ys) ρ = some id := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hρ
  exact ⟨xs[i]'(hlen ▸ hi), List.getElem_mem _,
    (lookupRegionAbsId?_some_iff hlen hnd_ys).mpr ⟨i, hi, rfl, rfl⟩⟩

private theorem nodup_getElem_inj {α : Type _} {xs : List α} (hnd : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (he : xs[i] = xs[j]) : i = j := by
  induction xs generalizing i j with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at he
        exact False.elim (hnd.1 (he ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)))
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at he
        exact False.elim (hnd.1 (he.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)))
      | succ j' =>
        simp only [List.getElem_cons_succ] at he
        exact congrArg Nat.succ (ih hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) he)

private theorem lookupRegionAbsId?_inj {xs : List AbsId} {ys : List RegionVar}
    (hlen : xs.length = ys.length) (hnd_xs : xs.Nodup) (hnd_ys : ys.Nodup)
    {ρ₁ ρ₂ : RegionVar} {id : AbsId}
    (h₁ : lookupRegionAbsId? (xs.zip ys) ρ₁ = some id)
    (h₂ : lookupRegionAbsId? (xs.zip ys) ρ₂ = some id) : ρ₁ = ρ₂ := by
  obtain ⟨i, hi, rfl, hxi⟩ := (lookupRegionAbsId?_some_iff hlen hnd_ys).mp h₁
  obtain ⟨j, hj, rfl, hxj⟩ := (lookupRegionAbsId?_some_iff hlen hnd_ys).mp h₂
  have hij : i = j := nodup_getElem_inj hnd_xs (hlen ▸ hi) (hlen ▸ hj) (hxi.trans hxj.symm)
  subst hij; rfl

private theorem nodup_filterMap {α β : Type _} {f : α → Option β} {xs : List α}
    (hnd : xs.Nodup) (hinj : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    (xs.filterMap f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    dsimp only [List.filterMap_cons]
    cases hfx : f x with
    | none => exact ih hnd.2
    | some b =>
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih hnd.2⟩
      obtain ⟨y, hy, hfy⟩ := List.mem_filterMap.mp hmem
      exact hnd.1 ((hinj x y b hfx hfy) ▸ hy)

theorem buildNestedAbsList_nodup_absId (regions nestedInner : List RegionVar)
    (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar)
    (pipeVals : RegionVar → List Val) (pipeProjs : RegionVar → List AbsProj)
    (mainVals : RegionVar → List Val) (mainProjs : RegionVar → List AbsProj)
    (hnd_reg : regions.Nodup) (_hsub : ∀ ρ ∈ nestedInner, ρ ∈ regions) (hnd_ni : nestedInner.Nodup)
    (hlen_main : absIds.length = regions.length) (hlen_pipe : pipeIds.length = nestedInner.length)
    (hnd_all : (absIds ++ pipeIds).Nodup)
    (pipeChildTys : RegionVar → List DataTy := fun _ => [])
    (outerEdgeTys : RegionVar → RegionVar → List DataTy := fun _ _ => [])
    (noPureShr : Bool := Bool.false) :
    (buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs
      pipeChildTys outerEdgeTys noPureShr |>.map RegionAbs.absId).Nodup ∧
    (∀ A ∈ buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs
      pipeChildTys outerEdgeTys noPureShr,
      A.absId ∈ absIds ++ pipeIds) := by
  obtain ⟨hnd_abs, hnd_pipe, hdisj⟩ := List.nodup_append.mp hnd_all
  have hmem : ∀ A ∈ buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs
      pipeChildTys outerEdgeTys noPureShr,
      A.absId ∈ absIds ++ pipeIds := by
    intro A hA
    dsimp only [buildNestedAbsList] at hA
    rw [List.mem_flatMap] at hA
    obtain ⟨ρ, hρ, hmem⟩ := hA
    obtain ⟨id_m, hid_m, heq_m⟩ := lookupRegionAbsId?_of_mem hlen_main hnd_reg hρ
    split at hmem
    · rename_i hni
      have hni' := List.contains_iff_mem.mp hni
      obtain ⟨id_p, hid_p, heq_p⟩ := lookupRegionAbsId?_of_mem hlen_pipe hnd_ni hni'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · simp [heq_p, List.mem_append_right _ hid_p]
      · simp [heq_m, List.mem_append_left _ hid_m]
    · simp only [List.mem_singleton] at hmem; subst hmem
      simp [heq_m, List.mem_append_left _ hid_m]
  refine ⟨?_, hmem⟩
  dsimp only [buildNestedAbsList]
  have hnodup_fn : ∀ rs : List RegionVar, rs.Nodup → (∀ ρ ∈ rs, ρ ∈ regions) →
      ((rs.flatMap fun ρ =>
        let id_main := (lookupRegionAbsId? (absIds.zip regions) ρ).getD 0
        if nestedInner.contains ρ then
          let id_pipe := (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0
          let pipeWaits := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip regions))
          [{ absId := id_pipe, regions := [ρ], vals := pipeVals ρ, projs := pipeProjs ρ,
             waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)], noPureShr := noPureShr },
           { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
             waitsOn := [id_pipe], edgeOutTys := [], noPureShr := noPureShr }]
        else
          let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
            (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
          [{ absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
             waitsOn := [], edgeOutTys := outEdges, noPureShr := noPureShr }]).map
        RegionAbs.absId).Nodup := by
    intro rs hrs hsub_rs
    induction rs with
    | nil => simp
    | cons ρ rest ih =>
      rw [List.nodup_cons] at hrs
      have hρ : ρ ∈ regions := hsub_rs ρ List.mem_cons_self
      obtain ⟨id_m, hid_m, heq_m⟩ := lookupRegionAbsId?_of_mem hlen_main hnd_reg hρ
      have ih' := ih hrs.2 (fun r hr => hsub_rs r (List.mem_cons_of_mem _ hr))
      simp only [List.flatMap_cons, List.map_append]
      rw [List.nodup_append]
      refine ⟨?_, ih', ?_⟩
      · split
        · rename_i hni
          obtain ⟨id_p, hid_p, heq_p⟩ := lookupRegionAbsId?_of_mem hlen_pipe hnd_ni (List.contains_iff_mem.mp hni)
          simp only [List.map_cons, List.map_nil, heq_p, heq_m, Option.getD_some,
            List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
          refine ⟨fun h : id_p = id_m => hdisj id_m hid_m id_p hid_p h.symm, by simp⟩
        · simp
      · intro a ha b hb heq
        subst heq
        simp only [List.mem_map, List.mem_flatMap] at hb
        obtain ⟨B, ⟨r, hr_rest, hBr⟩, rfl⟩ := hb
        have hr_reg := hsub_rs r (List.mem_cons_of_mem _ hr_rest)
        obtain ⟨id_mr, hid_mr, heq_mr⟩ := lookupRegionAbsId?_of_mem hlen_main hnd_reg hr_reg
        have hne_ρr : ρ ≠ r := fun h => hrs.1 (h ▸ hr_rest)
        split at ha <;> split at hBr
        · rename_i hni1 hni2
          obtain ⟨id_p1, hid_p1, heq_p1⟩ := lookupRegionAbsId?_of_mem hlen_pipe hnd_ni (List.contains_iff_mem.mp hni1)
          obtain ⟨id_p2, hid_p2, heq_p2⟩ := lookupRegionAbsId?_of_mem hlen_pipe hnd_ni (List.contains_iff_mem.mp hni2)
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
            heq_p1, heq_m, Option.getD_some] at ha
          simp only [List.mem_cons, List.not_mem_nil, or_false,
            heq_p2, heq_mr, Option.getD_some] at hBr
          rcases ha with ha_eq | ha_eq <;> rcases hBr with hB_eq | hB_eq
          · have hid : id_p1 = id_p2 := ha_eq.symm.trans (congrArg RegionAbs.absId hB_eq)
            exact hne_ρr (lookupRegionAbsId?_inj hlen_pipe hnd_pipe hnd_ni heq_p1 (hid ▸ heq_p2))
          · exact hdisj id_mr hid_mr id_p1 hid_p1 ((congrArg RegionAbs.absId hB_eq).symm.trans ha_eq)
          · exact hdisj id_m hid_m id_p2 hid_p2 (ha_eq.symm.trans (congrArg RegionAbs.absId hB_eq))
          · have hid : id_m = id_mr := ha_eq.symm.trans (congrArg RegionAbs.absId hB_eq)
            exact hne_ρr (lookupRegionAbsId?_inj hlen_main hnd_abs hnd_reg heq_m (hid ▸ heq_mr))
        · rename_i hni1 _
          obtain ⟨id_p1, hid_p1, heq_p1⟩ := lookupRegionAbsId?_of_mem hlen_pipe hnd_ni (List.contains_iff_mem.mp hni1)
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
            heq_p1, heq_m, Option.getD_some] at ha
          simp only [List.mem_singleton] at hBr
          have hB_eq : B.absId = id_mr := by rw [hBr]; simp [heq_mr]
          rcases ha with ha_eq | ha_eq
          · exact hdisj id_mr hid_mr id_p1 hid_p1 (hB_eq.symm.trans ha_eq)
          · exact hne_ρr (lookupRegionAbsId?_inj hlen_main hnd_abs hnd_reg heq_m ((ha_eq.symm.trans hB_eq) ▸ heq_mr))
        · rename_i _ hni2
          obtain ⟨id_p2, hid_p2, heq_p2⟩ := lookupRegionAbsId?_of_mem hlen_pipe hnd_ni (List.contains_iff_mem.mp hni2)
          simp only [List.map_cons, List.map_nil, List.mem_singleton, heq_m, Option.getD_some] at ha
          simp only [List.mem_cons, List.not_mem_nil, or_false, heq_p2, heq_mr, Option.getD_some] at hBr
          rcases hBr with hB_eq | hB_eq
          · exact hdisj id_m hid_m id_p2 hid_p2 (ha.symm.trans (congrArg RegionAbs.absId hB_eq))
          · exact hne_ρr (lookupRegionAbsId?_inj hlen_main hnd_abs hnd_reg heq_m
              ((ha.symm.trans (congrArg RegionAbs.absId hB_eq)) ▸ heq_mr))
        · simp only [List.map_cons, List.map_nil, List.mem_singleton, heq_m, Option.getD_some] at ha
          simp only [List.mem_singleton] at hBr
          have hB_eq : B.absId = id_mr := by rw [hBr]; simp [heq_mr]
          exact hne_ρr (lookupRegionAbsId?_inj hlen_main hnd_abs hnd_reg heq_m ((ha.symm.trans hB_eq) ▸ heq_mr))
  exact hnodup_fn regions hnd_reg (fun _ h => h)

theorem buildNestedAbsList_waitsOnWF (regions nestedInner : List RegionVar)
    (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar)
    (pipeVals : RegionVar → List Val) (pipeProjs : RegionVar → List AbsProj)
    (mainVals : RegionVar → List Val) (mainProjs : RegionVar → List AbsProj)
    (hnd_reg : regions.Nodup) (_hsub : ∀ ρ ∈ nestedInner, ρ ∈ regions) (hnd_ni : nestedInner.Nodup)
    (hlen_main : absIds.length = regions.length) (hlen_pipe : pipeIds.length = nestedInner.length)
    (hnd_all : (absIds ++ pipeIds).Nodup)
    (hnd_outer : ∀ ρ ∈ nestedInner, (outerOf ρ).Nodup)
    (hacycReg : ∃ rRank : RegionVar → Nat,
      ∀ ρ ∈ nestedInner, ∀ ρ' ∈ outerOf ρ, ρ' ∈ regions → rRank ρ' < rRank ρ)
    (pipeChildTys : RegionVar → List DataTy := fun _ => [])
    (outerEdgeTys : RegionVar → RegionVar → List DataTy := fun _ _ => [])
    (noPureShr : Bool := Bool.false) :
    { env := ∅, abs := (buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs
        pipeChildTys outerEdgeTys noPureShr) : State }.WaitsOnWF := by
  obtain ⟨hnd_abs, hnd_pipe, hdisj⟩ := List.nodup_append.mp hnd_all
  let As := buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs
    pipeChildTys outerEdgeTys noPureShr
  refine {
    targets_exist := fun C hC w hw => by
      dsimp only [As, buildNestedAbsList] at hC
      rw [List.mem_flatMap] at hC
      obtain ⟨ρ, hρ, hmem⟩ := hC
      obtain ⟨id_m, hid_m, heq_m⟩ := lookupRegionAbsId?_of_mem hlen_main hnd_reg hρ
      split at hmem
      · rename_i hni
        have hni' := List.contains_iff_mem.mp hni
        obtain ⟨id_p, hid_p, heq_p⟩ := lookupRegionAbsId?_of_mem hlen_pipe hnd_ni hni'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · simp only [List.mem_filterMap] at hw
          obtain ⟨ρ', _, heq'⟩ := hw
          obtain ⟨i, hi, rfl, hxi⟩ := (lookupRegionAbsId?_some_iff hlen_main hnd_reg).mp heq'
          have hρ' := List.getElem_mem hi
          have heq_i := (lookupRegionAbsId?_some_iff hlen_main hnd_reg).mpr ⟨i, hi, rfl, hxi⟩
          by_cases hni_i : nestedInner.contains regions[i]
          · let B : RegionAbs :=
              { absId := (lookupRegionAbsId? (absIds.zip regions) regions[i]).getD 0
                regions := [regions[i]]
                vals := mainVals regions[i]
                projs := mainProjs regions[i]
                waitsOn := [(lookupRegionAbsId? (pipeIds.zip nestedInner) regions[i]).getD 0]
                edgeOutTys := []
                noPureShr := noPureShr }
            exact ⟨B, List.mem_flatMap.mpr ⟨regions[i], hρ', by
              have hmem_i := List.contains_iff_mem.mp hni_i
              simp [hmem_i, B]⟩,
              by simp [B, heq_i]⟩
          · let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains regions[i])).filterMap fun r_in =>
              (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe => (id_pipe, outerEdgeTys regions[i] r_in)
            let B : RegionAbs :=
              { absId := (lookupRegionAbsId? (absIds.zip regions) regions[i]).getD 0
                regions := [regions[i]]
                vals := mainVals regions[i]
                projs := mainProjs regions[i]
                waitsOn := []
                edgeOutTys := outEdges
                noPureShr := noPureShr }
            exact ⟨B, List.mem_flatMap.mpr ⟨regions[i], hρ', by
              have hnot_i : regions[i] ∉ nestedInner := fun hm => hni_i (List.contains_iff_mem.mpr hm)
              simp [hnot_i, B, outEdges]⟩,
              by simp [B, heq_i]⟩
        · simp only [List.mem_singleton] at hw; subst hw
          let B : RegionAbs :=
            { absId := (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0
              regions := [ρ]
              vals := pipeVals ρ
              projs := pipeProjs ρ
              waitsOn := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip regions))
              edgeOutTys := [((lookupRegionAbsId? (absIds.zip regions) ρ).getD 0, pipeChildTys ρ)]
              noPureShr := noPureShr }
          exact ⟨B, List.mem_flatMap.mpr ⟨ρ, hρ, by simp [hni', B]⟩,
            by simp [B, heq_p]⟩
      · simp only [List.mem_singleton] at hmem; subst hmem; cases hw
    irrefl := fun C hC hc => by
      dsimp only [As, buildNestedAbsList] at hC
      rw [List.mem_flatMap] at hC
      obtain ⟨ρ, hρ, hmem⟩ := hC
      obtain ⟨id_m, hid_m, heq_m⟩ := lookupRegionAbsId?_of_mem hlen_main hnd_reg hρ
      split at hmem
      · rename_i hni
        have hni' := List.contains_iff_mem.mp hni
        obtain ⟨id_p, hid_p, heq_p⟩ := lookupRegionAbsId?_of_mem hlen_pipe hnd_ni hni'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · simp only [List.mem_filterMap] at hc
          obtain ⟨ρ', _, heq'⟩ := hc
          obtain ⟨i, hi, _, hxi⟩ := (lookupRegionAbsId?_some_iff hlen_main hnd_reg).mp heq'
          have hmem_i : id_p ∈ absIds := by
            have hid_eq : id_p = absIds[i]'(hlen_main ▸ hi) := by
              rw [hxi]; simp [heq_p]
            rw [hid_eq]
            exact List.getElem_mem (hlen_main ▸ hi)
          exact hdisj id_p hmem_i id_p hid_p rfl
        · simp only [List.mem_singleton] at hc
          exact hdisj id_m hid_m id_p hid_p (by simpa [heq_m, heq_p] using hc)
      · simp only [List.mem_singleton] at hmem; subst hmem; cases hc
    nodup := fun C hC => by
      dsimp only [As, buildNestedAbsList] at hC
      rw [List.mem_flatMap] at hC
      obtain ⟨ρ, hρ, hmem⟩ := hC
      split at hmem
      · rename_i hni
        have hni' := List.contains_iff_mem.mp hni
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · refine nodup_filterMap (hnd_outer ρ hni') (fun ρ₁ ρ₂ id h₁ h₂ => ?_)
          exact lookupRegionAbsId?_inj hlen_main hnd_abs hnd_reg h₁ h₂
        · simp
      · simp only [List.mem_singleton] at hmem; subst hmem; exact .nil
    acyclic := by
      obtain ⟨rRank, hrRank⟩ := hacycReg
      let rank : AbsId → Nat := fun id =>
        match regions.find? (fun ρ => lookupRegionAbsId? (absIds.zip regions) ρ == some id) with
        | some ρ => 2 * rRank ρ + 1
        | none =>
          match nestedInner.find? (fun ρ => lookupRegionAbsId? (pipeIds.zip nestedInner) ρ == some id) with
          | some ρ => 2 * rRank ρ
          | none => 0
      have hrank_main : ∀ ρ ∈ regions,
          rank ((lookupRegionAbsId? (absIds.zip regions) ρ).getD 0) = 2 * rRank ρ + 1 := by
        intro ρ hρ
        obtain ⟨id_m, hid_m, heq_m⟩ := lookupRegionAbsId?_of_mem hlen_main hnd_reg hρ
        dsimp only [rank]
        have hfind : ∃ ρ₀ ∈ regions,
            regions.find? (fun r => lookupRegionAbsId? (absIds.zip regions) r == some id_m) = some ρ₀ := by
          have : ∃ r ∈ regions, (lookupRegionAbsId? (absIds.zip regions) r == some id_m) = Bool.true :=
            ⟨ρ, hρ, by simp [heq_m]⟩
          cases hf : regions.find? (fun r => lookupRegionAbsId? (absIds.zip regions) r == some id_m) with
          | none =>
            exfalso
            have := List.find?_eq_none.mp hf ρ hρ
            simp [heq_m] at this
          | some ρ₀ => exact ⟨ρ₀, List.mem_of_find?_eq_some hf, rfl⟩
        obtain ⟨ρ₀, _, hf⟩ := hfind
        have hpred : lookupRegionAbsId? (absIds.zip regions) ρ₀ = some id_m := by
          have hfs := List.find?_some hf
          simp only [beq_iff_eq] at hfs
          exact hfs
        have hreq : ρ₀ = ρ := lookupRegionAbsId?_inj hlen_main hnd_abs hnd_reg hpred heq_m
        subst hreq
        simp [heq_m, hf]
      have hrank_pipe : ∀ ρ ∈ nestedInner,
          rank ((lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0) = 2 * rRank ρ := by
        intro ρ hρ
        obtain ⟨id_p, hid_p, heq_p⟩ := lookupRegionAbsId?_of_mem hlen_pipe hnd_ni hρ
        dsimp only [rank]
        have hnone : regions.find? (fun r => lookupRegionAbsId? (absIds.zip regions) r == some id_p) = none := by
          apply List.find?_eq_none.mpr
          intro r hr
          simp only [beq_iff_eq]
          intro hcon
          obtain ⟨id_mr, hid_mr, heq_mr⟩ := lookupRegionAbsId?_of_mem hlen_main hnd_reg hr
          rw [heq_mr] at hcon
          exact hdisj id_mr hid_mr id_p hid_p (Option.some.inj hcon)
        have hfind : nestedInner.find? (fun r => lookupRegionAbsId? (pipeIds.zip nestedInner) r == some id_p) = some ρ := by
          cases hf : nestedInner.find? (fun r => lookupRegionAbsId? (pipeIds.zip nestedInner) r == some id_p) with
          | none =>
            exfalso
            have := List.find?_eq_none.mp hf ρ hρ
            simp [heq_p] at this
          | some ρ₀ =>
            have hpred : lookupRegionAbsId? (pipeIds.zip nestedInner) ρ₀ = some id_p := by
              have hfs := List.find?_some hf
              simp only [beq_iff_eq] at hfs
              exact hfs
            have hreq : ρ₀ = ρ := lookupRegionAbsId?_inj hlen_pipe hnd_pipe hnd_ni hpred heq_p
            subst hreq; rfl
        simp [heq_p, hnone, hfind]
      refine ⟨rank, fun C hC w hw => ?_⟩
      dsimp only [As, buildNestedAbsList] at hC
      rw [List.mem_flatMap] at hC
      obtain ⟨ρ, hρ, hmem⟩ := hC
      split at hmem
      · rename_i hni
        have hni' := List.contains_iff_mem.mp hni
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · simp only [List.mem_filterMap] at hw
          obtain ⟨ρ', hρ', heq'⟩ := hw
          obtain ⟨i, hi, rfl, hxi⟩ := (lookupRegionAbsId?_some_iff hlen_main hnd_reg).mp heq'
          have hρ'_reg := List.getElem_mem hi
          have hlt := hrRank ρ hni' regions[i] hρ' hρ'_reg
          have hrm := hrank_main regions[i] hρ'_reg
          have hrp := hrank_pipe ρ hni'
          rw [heq'] at hrm
          dsimp only [Option.getD] at hrm hrp ⊢
          omega
        · simp only [List.mem_singleton] at hw; subst hw
          have hrm := hrank_main ρ hρ
          have hrp := hrank_pipe ρ hni'
          dsimp only at hrm hrp ⊢
          omega
      · simp only [List.mem_singleton] at hmem; subst hmem; cases hw
  }

theorem State.WaitsOnWF.pushAbsList_fresh {Ω : State} {As : List RegionAbs}
    (hwf_Ω : Ω.WaitsOnWF) (hwf_As : { env := ∅, abs := As : State }.WaitsOnWF)
    (hfresh : ∀ A ∈ As, Ω.FreshAbsId A.absId) :
    (Ω.pushAbsList As).WaitsOnWF where
  targets_exist := by
    intro C hC w hw
    simp only [State.pushAbsList, List.mem_append] at hC
    rcases hC with hC_Ω | hC_As
    · obtain ⟨B, hB, hBid⟩ := hwf_Ω.targets_exist C hC_Ω w hw
      exact ⟨B, List.mem_append_left _ hB, hBid⟩
    · obtain ⟨B, hB, hBid⟩ := hwf_As.targets_exist C hC_As w hw
      exact ⟨B, List.mem_append_right _ hB, hBid⟩
  irrefl := by
    intro C hC hc
    simp only [State.pushAbsList, List.mem_append] at hC
    rcases hC with hC_Ω | hC_As
    · exact hwf_Ω.irrefl C hC_Ω hc
    · exact hwf_As.irrefl C hC_As hc
  nodup := by
    intro C hC
    simp only [State.pushAbsList, List.mem_append] at hC
    rcases hC with hC_Ω | hC_As
    · exact hwf_Ω.nodup C hC_Ω
    · exact hwf_As.nodup C hC_As
  acyclic := by
    obtain ⟨r₁, hr₁⟩ := hwf_Ω.acyclic
    obtain ⟨r₂, hr₂⟩ := hwf_As.acyclic
    classical
    refine ⟨fun id => if ∃ A ∈ As, A.absId = id then r₂ id else r₁ id, fun C hC w hw => ?_⟩
    simp only [State.pushAbsList, List.mem_append] at hC
    rcases hC with hC_Ω | hC_As
    · obtain ⟨B, hB, rfl⟩ := hwf_Ω.targets_exist C hC_Ω w hw
      have hC_n : ¬ ∃ A ∈ As, A.absId = C.absId := fun ⟨A, hA, he⟩ => hfresh A hA ⟨C, hC_Ω, he.symm⟩
      have hB_n : ¬ ∃ A ∈ As, A.absId = B.absId := fun ⟨A, hA, he⟩ => hfresh A hA ⟨B, hB, he.symm⟩
      simp only [hC_n, hB_n, ↓reduceIte]
      exact hr₁ C hC_Ω B.absId hw
    · obtain ⟨B, hB, rfl⟩ := hwf_As.targets_exist C hC_As w hw
      have hC_y : ∃ A ∈ As, A.absId = C.absId := ⟨C, hC_As, rfl⟩
      have hB_y : ∃ A ∈ As, A.absId = B.absId := ⟨B, hB, rfl⟩
      simp only [hC_y, hB_y, ↓reduceIte]
      exact hr₂ C hC_As B.absId hw

theorem StateRelITree.preserves_waitsOnWF {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree E R}
    (hrel : StateRelITree Ω_l Ω_r k_r k_l) (hall : Ω_l.AllUniqueAbs) (hwf : Ω_l.WaitsOnWF) :
    Ω_r.WaitsOnWF := by
  induction hrel with
  | refl => exact hwf
  | trans h₀₁ _ ih₀₁ ih₁₂ =>
    exact ih₁₂ (h₀₁.toCoreI.preserves_allUniqueAbs hall) (ih₀₁ hall hwf)
  | toSymbolic _ _ _ hupd => exact hwf.of_update hupd
  | moveValue _ _ _ _ hupd => exact (hwf.of_update hupd).set _ _
  | @toAbs Ω_l u _ As _ _ _ htoAbs _ hfresh _ =>
    exact State.WaitsOnWF.pushAbsList_fresh (hwf.erase (.unnamed u))
      (State.WaitsOnWF.of_all_nil htoAbs.toToAbs.no_waits)
      (fun A hA => hfresh A hA)
  | mergeAbs hA₀ hA₁ _ hmerge _ _ hfreshAbs _ _ _ _ _ _ hnoWaiter =>
    exact StateRelITree.mergeAbs_preserves_waitsOnWF hA₀ hA₁ hmerge.toMergeAbs hfreshAbs hnoWaiter hwf
  | mergeAbsWaits hA₀ hA₁ hne hmerge _ _ hfreshAbs _ _ _ _ _ _ hnoBoth _ _ _ hnoReach =>
    exact StateRelITree.mergeAbsWaits_preserves_waitsOnWF hall hA₀ hA₁ hne hmerge hfreshAbs hnoBoth
      hnoReach hwf
  | mergeParentChildWaits hA₀ hA₁ _ hchild _ _ _ hmerge _ _ hfreshAbs _ _ _ _ _ _ hnoOtherWaiter₁ =>
    exact StateRelITree.mergeParentChildWaits_preserves_waitsOnWF hA₀ hA₁ hchild hmerge hfreshAbs
      hnoOtherWaiter₁ hwf
  | absTaintNoPureShr =>
    exact hwf.of_map_abs (fun A => by split <;> rfl) (fun A => by split <;> rfl)
  | clearAbs _ _ _ hnoWaiter => exact StateRelITree.clearAbs_preserves_waitsOnWF hnoWaiter hwf
  | freshMutLoan _ _ hupd => exact (hwf.of_update hupd).set _ _
  | freshSharedLoan _ _ hupd => exact hwf.of_update hupd
  | reborrowMutBorrow _ _ hupd => exact (hwf.of_update hupd).set _ _
  | freshSharedBorrow => exact hwf.set _ _
  | reborrowSharedLoan _ _ _ _ hupd _ hrew _ _ _ _ _ _ _ _ hrewSplits =>
    exact (RewriteBorrowShrList.preserves_waitsOnWF hrewSplits
      (RewriteBorrowShrRes.preserves_waitsOnWF hrew (hwf.of_update hupd))).pushAbs_nil rfl
  | absEndSharedLoan _ _ _ hupd => exact hwf.of_update hupd
  | absEndSharedLoanDrop => exact hwf.updateAbsVals _ _
  | absEndDupSharedBorrow => exact hwf.updateAbsVals _ _
  | reborrowSharedBorrow _ _ _ _ hupd hrew _ _ _ _ _ _ _ hrewSplits =>
    exact (RewriteBorrowShrList.preserves_waitsOnWF hrewSplits
      (RewriteBorrowShr.preserves_waitsOnWF hrew (hwf.of_update hupd))).pushAbs_nil rfl
  | absClearValue | absClearSymB | absDeconstructPair | absDeconstructSum | absPerm =>
    exact hwf.updateAbsVals _ _
  | anonValue => exact hwf.set _ _
  | absPermProjs | splitProjLoans | splitProjBorrows => exact hwf.updateAbsProjs _ _
  | substLoan => exact hwf.substLoan _ _
  | botCongr _ hupd | borrowCongr _ _ hupd => exact hwf.of_update hupd
  | toSymbolicWithBorrows _ _ _ _ _ _ _ _ _ hupd =>
    exact (hwf.of_update hupd).pushAbs_nil rfl
  | substSymB => exact hwf.substSymB _ _
  | joinNestedMutBor _ _ _ _ _ _ _ _ hupd _ _ hfreshOuter hfreshPipe hfreshMain hne_op hne_om hne_pm =>
    exact StateRelITree.joinNestedMutBor_preserves_waitsOnWF hupd hfreshOuter hfreshPipe hfreshMain
      hne_op hne_om hne_pm hwf
  | dropStaticMut _ _ _ _ _ _ _ _ _ hupd | dropStaticShr _ _ _ _ _ _ hupd => exact hwf.of_update hupd
  | dropStaticLoanMut => exact hwf.updateAbsVals _ _
  | introEmptyAbs => exact hwf.pushAbs_nil rfl
  | congr _ _ ih => exact ih hall hwf

theorem State.WaitsOnWF.append_mkStaticOutAbs {As : List RegionAbs}
    (hwf : ({ env := ∅, abs := As } : State).WaitsOnWF)
    {id : AbsId} {vals : List Val}
    (hfresh : ({ env := ∅, abs := As } : State).FreshAbsId id) :
    ({ env := ∅, abs := As ++ mkStaticOutAbs id vals } : State).WaitsOnWF :=
  hwf.pushAbsList_fresh
    (State.WaitsOnWF.of_all_nil fun C hC => by obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hC; rfl)
    (fun A hA => by obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hA; exact hfresh)

theorem InitSym.waitsOnWF {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (hacycReg : ∃ rRank : RegionVar → Nat,
      ∀ ρ ∈ fd.nestedInnerRegions, ∀ ρ' ∈ fd.outerRegionsOfInner ρ, ρ' ∈ fd.regions → rRank ρ' < rRank ρ) :
    Ω₀.WaitsOnWF := by
  cases hinit with
  | mk _ _ _ _ _ _ hA_in _ _ _ _ _ _ _ _ =>
    refine State.WaitsOnWF.of_all_nil fun C hC => ?_
    rw [FunDecl.initSymState_abs, hA_in, List.mem_append] at hC
    rcases hC with hfin | hstat
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hfin; rfl
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; rfl
  | mkNested _ _ hlenAbs hlenPipe hnodupAll _ _ _ _ hA_in _ hndReg _ _ hstaticDisj _ _ =>
    have hnd_ni : fd.nestedInnerRegions.Nodup := hndReg.filter _
    have hsub : ∀ ρ ∈ fd.nestedInnerRegions, ρ ∈ fd.regions := fun _ h => (List.mem_filter.mp h).1
    refine State.WaitsOnWF.of_abs_waitsOn_preserved (Ω := { env := ∅, abs := _ })
      ?_
      (fun C hC => by rw [FunDecl.initSymState_abs] at hC; exact ⟨C, hC, rfl, rfl⟩)
      (fun C hC => ⟨C, by rw [FunDecl.initSymState_abs]; exact hC, rfl⟩)
    subst hA_in
    refine State.WaitsOnWF.append_mkStaticOutAbs ?_ ?_
    · exact buildNestedAbsList_waitsOnWF fd.regions fd.nestedInnerRegions absIds _
        fd.outerRegionsOfInner (fun _ => []) _ _ _
        hndReg hsub hnd_ni hlenAbs hlenPipe hnodupAll
        (fun ρ _ => outerRegionsOfInner_nodup fd.params fd.retTy ρ) hacycReg
        (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)
    · rintro ⟨B, hB, hBid⟩
      have hmem := (buildNestedAbsList_nodup_absId fd.regions fd.nestedInnerRegions absIds _
        fd.outerRegionsOfInner (fun _ => []) _ _ _
        hndReg hsub hnd_ni hlenAbs hlenPipe hnodupAll
        (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)).2 B hB
      exact hstaticDisj (hBid ▸ hmem)

theorem InstSig.preserves_waitsOnWF {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out)
    (hwf : Ω.WaitsOnWF)
    (hacycReg : ∃ rRank : RegionVar → Nat,
      ∀ ρ ∈ nestedInnerRegionsOf regions paramTys retTy,
        ∀ ρ' ∈ outerRegionsOfInnerTys paramTys retTy ρ, ρ' ∈ regions → rRank ρ' < rRank ρ) :
    (Ω.pushAbsList As).WaitsOnWF := by
  cases hinst with
  | mk _ _ hfreshAbs _ _ _ _ _ _ _ _ _ _ _ _ hstaticFresh _ _ _ =>
    refine hwf.pushAbsList_fresh (State.WaitsOnWF.of_all_nil fun C hC => ?_) (fun A hA => ?_)
    · rcases List.mem_append.mp hC with hfin | hstat
      · obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hfin; rfl
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; rfl
    · rcases List.mem_append.mp hA with hfin | hstat
      · obtain ⟨⟨aid, _⟩, hp, rfl⟩ := List.mem_map.mp hfin
        exact hfreshAbs aid (List.of_mem_zip hp).1
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat
        exact hstaticFresh
  | mkNested _ _ hndReg hlen hlenPipe hndAll hfreshAbs _ _ _ _ _ _ _ _ _ _
      pipeChildTys outerEdgeTys noPureShr _ hstaticDisj hstaticFresh _ _ _ =>
    have hnd_ni : (nestedInnerRegionsOf regions paramTys retTy).Nodup := hndReg.filter _
    have hsub : ∀ ρ ∈ nestedInnerRegionsOf regions paramTys retTy, ρ ∈ regions :=
      fun _ h => (List.mem_filter.mp h).1
    refine hwf.pushAbsList_fresh (State.WaitsOnWF.append_mkStaticOutAbs ?_ ?_) (fun A hA => ?_)
    · exact buildNestedAbsList_waitsOnWF regions (nestedInnerRegionsOf regions paramTys retTy)
        _ _ (outerRegionsOfInnerTys paramTys retTy) (fun _ => []) _ _ _
        hndReg hsub hnd_ni hlen hlenPipe hndAll
        (fun ρ _ => outerRegionsOfInner_nodup (paramTys.map (fun τ => ("", τ))) retTy ρ) hacycReg
        pipeChildTys outerEdgeTys noPureShr
    · rintro ⟨B, hB, hBid⟩
      have hmem := (buildNestedAbsList_nodup_absId regions (nestedInnerRegionsOf regions paramTys retTy)
        _ _ (outerRegionsOfInnerTys paramTys retTy) (fun _ => []) _ _ _
        hndReg hsub hnd_ni hlen hlenPipe hndAll pipeChildTys outerEdgeTys noPureShr).2 B hB
      exact hstaticDisj (hBid ▸ hmem)
    · rcases List.mem_append.mp hA with hfin | hstat
      · have hmem := (buildNestedAbsList_nodup_absId regions (nestedInnerRegionsOf regions paramTys retTy)
          _ _ (outerRegionsOfInnerTys paramTys retTy) (fun _ => []) _ _ _
          hndReg hsub hnd_ni hlen hlenPipe hndAll pipeChildTys outerEdgeTys noPureShr).2 A hfin
        exact hfreshAbs A.absId hmem
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat
        exact hstaticFresh

theorem FinalSym.waitsOnWF {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω₁ : State}
    (hfin : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁)
    (hlenAbs : absIds.length = fd.regions.length)
    (hndReg : fd.regions.Nodup)
    (hacycReg : ∃ rRank : RegionVar → Nat,
      ∀ ρ ∈ fd.nestedInnerRegions, ∀ ρ' ∈ fd.outerRegionsOfInner ρ, ρ' ∈ fd.regions → rRank ρ' < rRank ρ) :
    Ω₁.WaitsOnWF := by
  cases hfin with
  | mk _ _ hA_sig _ _ _ _ _ =>
    refine State.WaitsOnWF.of_all_nil fun C hC => ?_
    simp only [FunDecl.finalSymState, State.pushAbsList, State.set, State.empty, State.abs_bindBotVars,
      List.nil_append, hA_sig, List.mem_append] at hC
    rcases hC with hfin | hstat
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hfin; rfl
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; rfl
  | @mkNested pipeIds A_ext_pipe v_out A_out_ret_main A_out_ret_pipe links _ staticId _ _ hlenPipe hndAll _ _ _ _ _ _ _ hA_sig hstaticDisj _ _ =>
    have hnd_ni : fd.nestedInnerRegions.Nodup := hndReg.filter _
    have hsub : ∀ ρ ∈ fd.nestedInnerRegions, ρ ∈ fd.regions := fun _ h => (List.mem_filter.mp h).1
    have hwf_As₀ := buildNestedAbsList_waitsOnWF fd.regions fd.nestedInnerRegions absIds pipeIds
      fd.outerRegionsOfInner
      (fun ρ => (links ρ).flatMap InternalLink.pipeVals)
      (fun ρ => A_out_ret_pipe ρ ++ A_ext_pipe ρ ++ (links ρ).flatMap (InternalLink.pipeProjs ρ))
      (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++ (links ρ).flatMap InternalLink.mainVals)
      (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++ (links ρ).flatMap (InternalLink.mainProjs ρ))
      hndReg hsub hnd_ni hlenAbs hlenPipe hndAll
      (fun ρ _ => outerRegionsOfInner_nodup fd.params fd.retTy ρ) hacycReg
      (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)
    have hmem₀ := (buildNestedAbsList_nodup_absId fd.regions fd.nestedInnerRegions absIds pipeIds
      fd.outerRegionsOfInner
      (fun ρ => (links ρ).flatMap InternalLink.pipeVals)
      (fun ρ => A_out_ret_pipe ρ ++ A_ext_pipe ρ ++ (links ρ).flatMap (InternalLink.pipeProjs ρ))
      (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++ (links ρ).flatMap InternalLink.mainVals)
      (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++ (links ρ).flatMap (InternalLink.mainProjs ρ))
      hndReg hsub hnd_ni hlenAbs hlenPipe hndAll
      (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)).2
    have hwf_As := hwf_As₀.append_mkStaticOutAbs (id := staticId)
      (vals := (A_out_ret_main staticRegion).1)
      fun ⟨B, hB, hBid⟩ => hstaticDisj (hBid ▸ hmem₀ B hB)
    refine hwf_As.of_abs_waitsOn_preserved ?_ ?_
    · intro C hC
      simp only [FunDecl.finalSymState, State.pushAbsList, State.set, State.empty,
        State.abs_bindBotVars, List.nil_append] at hC
      rw [hA_sig] at hC
      exact ⟨C, hC, rfl, rfl⟩
    · intro C hC
      refine ⟨C, ?_, rfl⟩
      simp only [FunDecl.finalSymState, State.pushAbsList, State.set, State.empty,
        State.abs_bindBotVars, List.nil_append]
      rw [hA_sig]
      exact hC

/-! ## 4. Pending Nested Projector Well-Formedness (`State.PendingProjWF`) -/

/-- Well-formedness of Stage 1b/2b pending projectors (`.pendingProjLoans` / `.pendingProjBorrows`)
    across all abstractions in `Ω`:
    1. `.pendingProjLoans ℓ τ R` has `τ.hasBorrows ∧ τ.nestedMutShapeOk` and is backed by an active
       `.borrowMut ℓ (.ignored τ)` in an abstraction `B` that the enclosing abstraction waits on;
    2. `.pendingProjBorrows ℓ τ R` has `τ.hasBorrows ∧ τ.nestedMutShapeOk` and has a live `.loanMut ℓ` in `Ω`. -/
structure State.PendingProjWF (Ω : State) : Prop where
  loan_ty : ∀ A ∈ Ω.abs, ∀ ℓ τ R,
    AbsProj.pendingProjLoans ℓ τ R ∈ A.projs →
    τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true
  loan_borrow : ∀ A ∈ Ω.abs, ∀ ℓ τ R,
    AbsProj.pendingProjLoans ℓ τ R ∈ A.projs →
    ∃ B ∈ Ω.abs, Val.borrowMut ℓ (.ignored τ) ∈ B.vals ∧ B.absId ∈ A.waitsOn
  borrow_ty : ∀ A ∈ Ω.abs, ∀ ℓ τ R,
    AbsProj.pendingProjBorrows ℓ τ R ∈ A.projs →
    τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true
  borrow_loan : ∀ A ∈ Ω.abs, ∀ ℓ τ R,
    AbsProj.pendingProjBorrows ℓ τ R ∈ A.projs →
    Ω.containsLoanMut ℓ

theorem State.PendingProjWF.of_no_pending {Ω : State}
    (hno : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false) :
    Ω.PendingProjWF where
  loan_ty := fun A hA ℓ τ R hp => by have := hno A hA _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
  loan_borrow := fun A hA ℓ τ R hp => by have := hno A hA _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
  borrow_ty := fun A hA ℓ τ R hp => by have := hno A hA _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
  borrow_loan := fun A hA ℓ τ R hp => by have := hno A hA _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this

theorem State.PendingProjWF.updateAbsNoPureShr {Ω : State} (hwf : Ω.PendingProjWF)
    (absId : AbsId) (b : Bool) : (Ω.updateAbsNoPureShr absId b).PendingProjWF where
  loan_ty := fun C hC ℓ' τ' R' hp => by
    obtain ⟨C₀, hC₀, hEq⟩ := List.mem_map.mp hC
    split at hEq <;> subst hEq <;> exact hwf.loan_ty C₀ hC₀ ℓ' τ' R' hp
  loan_borrow := fun C hC ℓ' τ' R' hp => by
    obtain ⟨C₀, hC₀, hEq⟩ := List.mem_map.mp hC
    have hres : ∃ B ∈ Ω.abs, Val.borrowMut ℓ' (.ignored τ') ∈ B.vals ∧ B.absId ∈ C.waitsOn := by
      split at hEq <;> subst hEq <;> exact hwf.loan_borrow C₀ hC₀ ℓ' τ' R' hp
    obtain ⟨B, hB, hbm, hBw⟩ := hres
    exact ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, by split <;> exact hbm, by split <;> exact hBw⟩
  borrow_ty := fun C hC ℓ' τ' R' hp => by
    obtain ⟨C₀, hC₀, hEq⟩ := List.mem_map.mp hC
    split at hEq <;> subst hEq <;> exact hwf.borrow_ty C₀ hC₀ ℓ' τ' R' hp
  borrow_loan := fun C hC ℓ' τ' R' hp => by
    obtain ⟨C₀, hC₀, hEq⟩ := List.mem_map.mp hC
    have hres : (∃ id v, Ω id = some v ∧ v.containsLoanMut ℓ' = Bool.true) ∨
        (∃ B ∈ Ω.abs, B.containsLoanMut ℓ' = Bool.true) := by
      split at hEq <;> subst hEq <;> exact hwf.borrow_loan C₀ hC₀ ℓ' τ' R' hp
    rcases hres with ⟨id, v, hid, hv⟩ | ⟨B, hB, hb⟩
    · exact .inl ⟨id, v, hid, hv⟩
    · exact .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, by split <;> exact hb⟩

private theorem InitExtern.no_pending {Ω : State} {τ : Ty}
    {A : RegionVar → List Val × List AbsProj} (h : InitExtern Ω τ A) (ρ : RegionVar) :
    ∀ p ∈ (A ρ).2, p.isPending = Bool.false := by
  induction h with
  | symbolic _ => simp
  | shared _ _ | sharedOpaque _ _ _ _ _ | «mut» _ _ => dsimp only; split <;> simp
  | sharedUnfold _ _ _ _ _ ih => exact ih
  | symProj _ _ _ _ => dsimp only; split <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows]
  | pair _ _ _ _ ih₀ ih₁ =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact ih₀ p h₀
    · exact ih₁ p h₁

private theorem InitExternList.no_pending {Ω : State} {τs : List Ty}
    {A : RegionVar → List Val × List AbsProj} (h : InitExternList Ω τs A) (ρ : RegionVar) :
    ∀ p ∈ (A ρ).2, p.isPending = Bool.false := by
  induction h with
  | nil => simp
  | cons hh _ _ _ ih =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact hh.no_pending ρ p h₀
    · exact ih p h₁

private theorem ProjOutput.no_pending {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj} (h : ProjOutput Ω τ v A) (ρ : RegionVar) :
    ∀ p ∈ (A ρ).2, p.isPending = Bool.false := by
  induction h with
  | symbolic _ _ | shared _ _ _ | «mut» _ _ _ => simp
  | sharedUnfold _ _ _ _ _ ih => exact ih
  | symProj _ _ _ _ => dsimp only; split <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows]
  | pair _ _ _ ih₀ ih₁ =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact ih₀ p h₀
    · exact ih₁ p h₁

private theorem ProjOutputList.no_pending {Ω : State} {τs : List Ty} {vs : List Val}
    {A : RegionVar → List Val × List AbsProj} (h : ProjOutputList Ω τs vs A) (ρ : RegionVar) :
    ∀ p ∈ (A ρ).2, p.isPending = Bool.false := by
  induction h with
  | nil => simp
  | cons hh _ _ ih =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact hh.no_pending ρ p h₀
    · exact ih p h₁

private theorem ProjInput.no_pending {Ω : State} {ρ : RegionVar}
    {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInput Ω ρ v τ vals projs) :
    ∀ p ∈ projs, p.isPending = Bool.false := by
  induction h with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _ => simp
  | sharedNested _ _ _ _ _ ih => exact ih
  | symProj _ _ _ _ => simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows]
  | pair _ _ ih₀ ih₁ =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact ih₀ p h₀
    · exact ih₁ p h₁
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih

private theorem ProjInputs.no_pending {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInputs Ω ρ vs τs vals projs) :
    ∀ p ∈ projs, p.isPending = Bool.false := by
  induction h with
  | nil => simp
  | cons hhd _ ih =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact hhd.no_pending p h₀
    · exact ih p h₁

private theorem ToAbs.no_pending {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    ∀ A ∈ As, ∀ p ∈ A.projs, p.isPending = Bool.false := by
  induction h with
  | empty _ | plain _ _ _ | sharedBorrow _ _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    simp
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ =>
    intro A hA p hp
    rcases List.mem_append.mp hA with h₀ | h₁
    · exact ih₀ A h₀ p hp
    · exact ih₁ A h₁ p hp
  | mutBorrow _ _ _ _ _ _ _ _ ih =>
    intro A hA p hp; rw [List.mem_singleton.mp hA] at hp
    obtain ⟨B, hB, hpB⟩ := List.mem_flatMap.mp hp
    exact ih B hB p hpB
  | symB _ _ _ _ _ _ =>
    intro A hA p hp; rw [List.mem_singleton.mp hA] at hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl

private theorem InitExternNested.main_no_pending {Ω : State} {τ : Ty}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : InitExternNested Ω τ A_main A_pipe) (ρ : RegionVar) :
    ∀ p ∈ (A_main ρ).2, p.isPending = Bool.false := by
  induction h with
  | base hb => exact hb.no_pending ρ
  | pair _ _ _ _ ih₀ ih₁ =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact ih₀ p h₀
    · exact ih₁ p h₁
  | refMutNested _ _ _ _ _ _ =>
    intro p hp; dsimp only at hp; split at hp
    · simp only [List.mem_singleton] at hp; subst hp; rfl
    · cases hp

private theorem InitExternNestedList.main_no_pending {Ω : State} {τs : List Ty}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : InitExternNestedList Ω τs A_main A_pipe) (ρ : RegionVar) :
    ∀ p ∈ (A_main ρ).2, p.isPending = Bool.false := by
  induction h with
  | nil => simp
  | cons hh _ _ _ ih =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact hh.main_no_pending ρ p h₀
    · exact ih p h₁

private theorem ProjOutputNested.main_no_pending {Ω : State} {τ : Ty} {v : Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : ProjOutputNested Ω τ v A_main A_pipe) (ρ : RegionVar) :
    ∀ p ∈ (A_main ρ).2, p.isPending = Bool.false := by
  induction h with
  | base hb => exact hb.no_pending ρ
  | pair _ _ _ ih₀ ih₁ =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact ih₀ p h₀
    · exact ih₁ p h₁
  | refMutNested _ _ _ _ _ _ =>
    intro p hp; dsimp only at hp; split at hp
    · simp only [List.mem_singleton] at hp; subst hp; rfl
    · cases hp

private theorem ProjOutputNestedList.main_no_pending {Ω : State} {τs : List Ty} {vs : List Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : ProjOutputNestedList Ω τs vs A_main A_pipe) (ρ : RegionVar) :
    ∀ p ∈ (A_main ρ).2, p.isPending = Bool.false := by
  induction h with
  | nil => simp
  | cons hh _ _ ih =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact hh.main_no_pending ρ p h₀
    · exact ih p h₁

private theorem mem_collectNestedOuterRegions_refMut {ρ ρ' : RegionVar} {τ_in : Ty}
    (hne : ρ' ≠ ρ) (hbor : τ_in.hasBorrows = Bool.true) (hflat : τ_in.flatMut = Bool.true)
    (hreg : τ_in.containsRegion ρ = Bool.true) :
    ρ' ∈ (Ty.refMut ρ' τ_in).collectNestedOuterRegions ρ := by
  simp [Ty.collectNestedOuterRegions, hne, hbor, hflat, hreg]

private theorem InitExternNested.pendingProjLoans_witness {Ω : State} {τ : Ty}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (hext : InitExternNested Ω τ A_main A_pipe) {ℓ : Loan} {ρ_pipe : RegionVar} {τ_in : Ty} {R : List RegionVar}
    (hp : AbsProj.pendingProjLoans ℓ τ_in R ∈ A_pipe ρ_pipe) :
    τ_in.hasBorrows = Bool.true ∧ τ_in.flatMut = Bool.true ∧
    ∃ ρ' ∈ τ.allRegions, ρ' ∈ τ.collectNestedOuterRegions ρ_pipe ∧
      Val.borrowMut ℓ (.ignored τ_in) ∈ (A_main ρ').1 := by
  induction hext with
  | base _ => cases hp
  | pair h₀ h₁ _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · obtain ⟨hb, hf, ρ', hρ', hcol, hm⟩ := ih₀ hp₀
      exact ⟨hb, hf, ρ', List.mem_append_left _ hρ', by
        simp [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append, hcol],
        List.mem_append_left _ hm⟩
    · obtain ⟨hb, hf, ρ', hρ', hcol, hm⟩ := ih₁ hp₁
      exact ⟨hb, hf, ρ', List.mem_append_right _ hρ', by
        simp [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append, hcol],
        List.mem_append_right _ hm⟩
  | @refMutNested ρ' τ₀ ℓ₀ _ hbor hflat hnoSelf _ _ _ =>
    dsimp only at hp; split at hp
    · rename_i hreg
      simp only [List.mem_singleton] at hp
      cases hp
      have hne : ρ' ≠ ρ_pipe := fun he => by subst he; rw [hreg] at hnoSelf; cases hnoSelf
      exact ⟨hbor, hflat, ρ', by simp [Ty.allRegions],
        mem_collectNestedOuterRegions_refMut hne hbor hflat hreg, by simp⟩
    · cases hp

private theorem InitExternNestedList.pendingProjLoans_witness {Ω : State} {ps : List (Var × Ty)}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (hext : InitExternNestedList Ω (ps.map Prod.snd) A_main A_pipe) {ℓ : Loan}
    {ρ_pipe : RegionVar} {τ_in : Ty} {R : List RegionVar}
    (hp : AbsProj.pendingProjLoans ℓ τ_in R ∈ A_pipe ρ_pipe) :
    τ_in.hasBorrows = Bool.true ∧ τ_in.flatMut = Bool.true ∧
    ∃ p ∈ ps, ∃ ρ' ∈ p.2.allRegions, ρ' ∈ p.2.collectNestedOuterRegions ρ_pipe ∧
      Val.borrowMut ℓ (.ignored τ_in) ∈ (A_main ρ').1 := by
  induction ps generalizing A_main A_pipe with
  | nil => cases hext; cases hp
  | cons p ps ih =>
    cases hext with
    | cons hhd htl _ _ =>
      rcases List.mem_append.mp hp with hp₀ | hp₁
      · obtain ⟨hb, hf, ρ', hρ', hcol, hm⟩ := hhd.pendingProjLoans_witness hp₀
        exact ⟨hb, hf, p, .head _, ρ', hρ', hcol, List.mem_append_left _ hm⟩
      · obtain ⟨hb, hf, q, hq, ρ', hρ', hcol, hm⟩ := ih htl hp₁
        exact ⟨hb, hf, q, .tail _ hq, ρ', hρ', hcol, List.mem_append_right _ hm⟩

private theorem ProjOutputNested.pendingProjBorrows_witness {Ω : State} {τ : Ty} {v : Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputNested Ω τ v A_main A_pipe) {ℓ : Loan} {ρ_pipe : RegionVar}
    {τ_in : Ty} {R : List RegionVar}
    (hp : AbsProj.pendingProjBorrows ℓ τ_in R ∈ A_pipe ρ_pipe) :
    τ_in.hasBorrows = Bool.true ∧ τ_in.flatMut = Bool.true ∧
    ∃ ρ' ∈ τ.allRegions, Val.loanMut ℓ τ_in ∈ (A_main ρ').1 := by
  induction hproj with
  | base _ => cases hp
  | pair _ _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · obtain ⟨hb, hf, ρ', hρ', hm⟩ := ih₀ hp₀
      exact ⟨hb, hf, ρ', List.mem_append_left _ hρ', List.mem_append_left _ hm⟩
    · obtain ⟨hb, hf, ρ', hρ', hm⟩ := ih₁ hp₁
      exact ⟨hb, hf, ρ', List.mem_append_right _ hρ', List.mem_append_right _ hm⟩
  | @refMutNested ρ' τ₀ ℓ₀ _ hbor hflat _ _ _ _ =>
    dsimp only at hp; split at hp
    · simp only [List.mem_singleton] at hp; cases hp
      exact ⟨hbor, hflat, ρ', by simp [Ty.allRegions], by simp⟩
    · cases hp

private theorem ProjOutputNestedList.pendingProjBorrows_witness {Ω : State} {ps : List (Var × Ty)}
    {vs : List Val} {A_main : RegionVar → List Val × List AbsProj}
    {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputNestedList Ω (ps.map Prod.snd) vs A_main A_pipe) {ℓ : Loan}
    {ρ_pipe : RegionVar} {τ_in : Ty} {R : List RegionVar}
    (hp : AbsProj.pendingProjBorrows ℓ τ_in R ∈ A_pipe ρ_pipe) :
    τ_in.hasBorrows = Bool.true ∧ τ_in.flatMut = Bool.true ∧
    ∃ p ∈ ps, ∃ ρ' ∈ p.2.allRegions, Val.loanMut ℓ τ_in ∈ (A_main ρ').1 := by
  induction ps generalizing vs A_main A_pipe with
  | nil => cases hproj; cases hp
  | cons p ps ih =>
    cases hproj with
    | cons hhd htl =>
      rcases List.mem_append.mp hp with hp₀ | hp₁
      · obtain ⟨hb, hf, ρ', hρ', hm⟩ := hhd.pendingProjBorrows_witness hp₀
        exact ⟨hb, hf, p, .head _, ρ', hρ', List.mem_append_left _ hm⟩
      · obtain ⟨hb, hf, q, hq, ρ', hρ', hm⟩ := ih htl hp₁
        exact ⟨hb, hf, q, .tail _ hq, ρ', hρ', List.mem_append_right _ hm⟩

private theorem InitSym.mkNested_pendingProjWF {fd : FunDecl} {absIds pipeIds : List AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {A_in : List RegionAbs} {staticId : AbsId} {noPureShr : Bool}
    (hlenAbs : absIds.length = fd.regions.length)
    (hext : InitExternNestedList State.empty (fd.params.map Prod.snd) A_ext P_ext)
    (hparams : ProjOutputNestedList State.empty (fd.params.map Prod.snd) paramVals A_out_params P_out_params)
    (hA_in : A_in = buildNestedAbsList fd.regions fd.nestedInnerRegions absIds pipeIds
      fd.outerRegionsOfInner
      (fun _ => []) (fun ρ => P_ext ρ ++ P_out_params ρ)
      (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1) (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (fun _ => []) (fun _ _ => []) noPureShr ++
      mkStaticOutAbs staticId (A_out_params staticRegion).1)
    (hndReg : fd.regions.Nodup)
    (hparamShape : (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true)
    (hparams_regs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions) :
    (fd.initSymState paramVals A_in).PendingProjWF := by
  have hcol_outer : ∀ (p : Var × Ty) (_ : p ∈ fd.params) {ρ₀ ρ' : RegionVar},
      ρ' ∈ p.2.collectNestedOuterRegions ρ₀ → ρ' ∈ fd.outerRegionsOfInner ρ₀ := by
    intro p hp ρ₀ ρ' hmem
    simp only [FunDecl.outerRegionsOfInner, outerRegionsOfInner, List.mem_eraseDups, List.mem_append]
    exact .inl (List.mem_flatMap.mpr ⟨p, hp, hmem⟩)
  have hp_shape : ∀ p ∈ fd.params, p.2.staticShapeOk = Bool.true := fun p hp =>
    List.all_eq_true.mp hparamShape p.2 (List.mem_map_of_mem hp)
  have hloan_aux : ∀ A ∈ A_in, ∀ ℓ τ R,
      AbsProj.pendingProjLoans ℓ τ R ∈ A.projs →
      (τ.hasBorrows = Bool.true ∧ τ.flatMut = Bool.true) ∧
      (∃ B ∈ A_in, Val.borrowMut ℓ (.ignored τ) ∈ B.vals ∧ B.absId ∈ A.waitsOn) := by
    intro A hA ℓ τ R hp
    rw [hA_in] at hA
    rcases List.mem_append.mp hA with hA | hstat
    · dsimp only [buildNestedAbsList] at hA
      rw [List.mem_flatMap] at hA
      obtain ⟨ρ, hρ, hmem⟩ := hA
      split at hmem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · rcases List.mem_append.mp hp with hp_ext | hp_out
          · obtain ⟨hb, hf, p, hp_mem, ρ', hρ', hcol, hm⟩ := hext.pendingProjLoans_witness hp_ext
            have hne_st : ρ' ≠ staticRegion := fun he =>
              Ty.staticRegion_not_mem_collectNestedOuterRegions ρ (hp_shape p hp_mem) (he ▸ hcol)
            have hρ'_reg := hparams_regs p hp_mem ρ' ((Ty.mem_nonStaticRegions_iff ρ' p.2).mpr ⟨hρ', hne_st⟩)
            obtain ⟨id_m, _, heq_m⟩ := lookupRegionAbsId?_of_mem hlenAbs hndReg hρ'_reg
            by_cases hni' : fd.nestedInnerRegions.contains ρ'
            · refine ⟨⟨hb, hf⟩,
                { absId := (lookupRegionAbsId? (absIds.zip fd.regions) ρ').getD 0,
                  regions := [ρ'],
                  vals := (A_ext ρ').fst ++ (A_out_params ρ').fst,
                  projs := (A_ext ρ').snd ++ (A_out_params ρ').snd,
                  waitsOn := [(lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) ρ').getD 0],
                  edgeOutTys := [],
                  noPureShr := noPureShr },
                ?_, List.mem_append_left _ hm, ?_⟩
              · rw [hA_in]
                exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨ρ', hρ'_reg, by simp [List.contains_iff_mem.mp hni']⟩)
              · dsimp only; rw [List.mem_filterMap]
                exact ⟨ρ', hcol_outer p hp_mem hcol, by simp [heq_m]⟩
            · refine ⟨⟨hb, hf⟩,
                { absId := (lookupRegionAbsId? (absIds.zip fd.regions) ρ').getD 0,
                  regions := [ρ'],
                  vals := (A_ext ρ').fst ++ (A_out_params ρ').fst,
                  projs := (A_ext ρ').snd ++ (A_out_params ρ').snd,
                  edgeOutTys := (fd.nestedInnerRegions.filter (fun r_in => (fd.outerRegionsOfInner r_in).contains ρ')).filterMap
                    (fun r_in => (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r_in).map fun id_pipe => (id_pipe, [])),
                  noPureShr := noPureShr },
                ?_, List.mem_append_left _ hm, ?_⟩
              · rw [hA_in]
                have hnot' : ρ' ∉ fd.nestedInnerRegions := fun h => hni' (List.contains_iff_mem.mpr h)
                exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨ρ', hρ'_reg, by simp [hnot']⟩)
              · dsimp only; rw [List.mem_filterMap]
                exact ⟨ρ', hcol_outer p hp_mem hcol, by simp [heq_m]⟩
          · have := hparams.pendingProjBorrows_only ρ _ hp_out
            simp [AbsProj.isPendingProjBorrows] at this
        · rcases List.mem_append.mp hp with hp_ext | hp_out
          · have := hext.main_no_pending ρ _ hp_ext
            simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
          · have := hparams.main_no_pending ρ _ hp_out
            simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
      · simp only [List.mem_singleton] at hmem; subst hmem
        rcases List.mem_append.mp hp with hp_ext | hp_out
        · have := hext.main_no_pending ρ _ hp_ext
          simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
        · have := hparams.main_no_pending ρ _ hp_out
          simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; cases hp
  have hbor_aux : ∀ A ∈ A_in, ∀ ℓ τ R,
      AbsProj.pendingProjBorrows ℓ τ R ∈ A.projs →
      (τ.hasBorrows = Bool.true ∧ τ.flatMut = Bool.true) ∧ ∃ B ∈ A_in, B.containsLoanMut ℓ = Bool.true := by
    intro A hA ℓ τ R hp
    rw [hA_in] at hA
    rcases List.mem_append.mp hA with hA | hstat
    · dsimp only [buildNestedAbsList] at hA
      rw [List.mem_flatMap] at hA
      obtain ⟨ρ, hρ, hmem⟩ := hA
      split at hmem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · rcases List.mem_append.mp hp with hp_ext | hp_out
          · have := hext.pendingProjLoans_only ρ _ hp_ext
            simp [AbsProj.isPendingProjLoans] at this
          · obtain ⟨hb, hf, p, hp_mem, ρ', hρ', hm⟩ := hparams.pendingProjBorrows_witness hp_out
            have hne_st : ρ' ≠ staticRegion := fun he => by
              subst he
              have hst_val := (hparams.staticRegion_spec hparamShape).2.2 _ hm
              simp [Val.isStaticAbsVal, hb] at hst_val
            have hρ'_reg := hparams_regs p hp_mem ρ' ((Ty.mem_nonStaticRegions_iff ρ' p.2).mpr ⟨hρ', hne_st⟩)
            by_cases hni' : fd.nestedInnerRegions.contains ρ'
            · refine ⟨⟨hb, hf⟩,
                { absId := (lookupRegionAbsId? (absIds.zip fd.regions) ρ').getD 0,
                  regions := [ρ'],
                  vals := (A_ext ρ').fst ++ (A_out_params ρ').fst,
                  projs := (A_ext ρ').snd ++ (A_out_params ρ').snd,
                  waitsOn := [(lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) ρ').getD 0],
                  edgeOutTys := [],
                  noPureShr := noPureShr },
                ?_, List.any_eq_true.mpr ⟨.loanMut ℓ τ, List.mem_append_right _ hm, by simp [Val.containsLoanMut]⟩⟩
              rw [hA_in]
              exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨ρ', hρ'_reg, by simp [List.contains_iff_mem.mp hni']⟩)
            · refine ⟨⟨hb, hf⟩,
                { absId := (lookupRegionAbsId? (absIds.zip fd.regions) ρ').getD 0,
                  regions := [ρ'],
                  vals := (A_ext ρ').fst ++ (A_out_params ρ').fst,
                  projs := (A_ext ρ').snd ++ (A_out_params ρ').snd,
                  edgeOutTys := (fd.nestedInnerRegions.filter (fun r_in => (fd.outerRegionsOfInner r_in).contains ρ')).filterMap
                    (fun r_in => (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r_in).map fun id_pipe => (id_pipe, [])),
                  noPureShr := noPureShr },
                ?_, List.any_eq_true.mpr ⟨.loanMut ℓ τ, List.mem_append_right _ hm, by simp [Val.containsLoanMut]⟩⟩
              rw [hA_in]
              have hnot' : ρ' ∉ fd.nestedInnerRegions := fun h => hni' (List.contains_iff_mem.mpr h)
              exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨ρ', hρ'_reg, by simp [hnot']⟩)
        · rcases List.mem_append.mp hp with hp_ext | hp_out
          · have := hext.main_no_pending ρ _ hp_ext
            simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
          · have := hparams.main_no_pending ρ _ hp_out
            simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
      · simp only [List.mem_singleton] at hmem; subst hmem
        rcases List.mem_append.mp hp with hp_ext | hp_out
        · have := hext.main_no_pending ρ _ hp_ext
          simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
        · have := hparams.main_no_pending ρ _ hp_out
          simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; cases hp
  exact {
    loan_ty := fun A hA ℓ τ R hp => by
      rw [FunDecl.initSymState_abs] at hA
      have hty := (hloan_aux A hA ℓ τ R hp).1
      exact ⟨hty.1, Ty.flatMut_imp_nestedMutShapeOk hty.2⟩
    loan_borrow := fun A hA ℓ τ R hp => by
      rw [FunDecl.initSymState_abs] at hA
      obtain ⟨B, hB, hv, hw⟩ := (hloan_aux A hA ℓ τ R hp).2
      exact ⟨B, by rw [FunDecl.initSymState_abs]; exact hB, hv, hw⟩
    borrow_ty := fun A hA ℓ τ R hp => by
      rw [FunDecl.initSymState_abs] at hA
      have hty := (hbor_aux A hA ℓ τ R hp).1
      exact ⟨hty.1, Ty.flatMut_imp_nestedMutShapeOk hty.2⟩
    borrow_loan := fun A hA ℓ τ R hp => by
      rw [FunDecl.initSymState_abs] at hA
      obtain ⟨B, hB, hc⟩ := (hbor_aux A hA ℓ τ R hp).2
      exact .inr ⟨B, by rw [FunDecl.initSymState_abs]; exact hB, hc⟩
  }

theorem InitSym.pendingProjWF {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (hparams_regs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions) :
    Ω₀.PendingProjWF := by
  cases hinit with
  | mk _ _ hext hparams _ _ hA_in _ _ _ _ _ _ _ _ =>
    refine State.PendingProjWF.of_no_pending fun A hA p hp => ?_
    rw [FunDecl.initSymState_abs, hA_in, List.mem_append] at hA
    rcases hA with hfin | hstat
    · obtain ⟨⟨_, ρ⟩, _, rfl⟩ := List.mem_map.mp hfin
      rcases List.mem_append.mp hp with h₁ | h₂
      · exact hext.no_pending ρ p h₁
      · exact hparams.no_pending ρ p h₂
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; cases hp
  | mkNested _ _ hlenAbs _ _ hext hparams _ _ hA_in _ hndReg _ _ _ _ hparamShape =>
    exact InitSym.mkNested_pendingProjWF hlenAbs hext hparams hA_in hndReg hparamShape hparams_regs

private theorem ProjInputNested.no_pending {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputNested Ω ρ allowAny v τ dirVals nestVals projs pipe) :
    ∀ p ∈ projs, p.isPending = Bool.false := by
  induction h with
  | base hb => exact hb.no_pending
  | symProjInner _ _ _ _ => simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows]
  | pair _ _ ih₀ ih₁ =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact ih₀ p h₀
    · exact ih₁ p h₁
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | mutNested _ _ _ _ ih =>
    intro p hp; split at hp
    · cases hp
    · exact ih p hp

private theorem ProjInputsNested.main_no_pending {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} {dirVals nestVals : List Val}
    {projs pipe : List AbsProj}
    (h : ProjInputsNested Ω ρ vs τs dirVals nestVals projs pipe) :
    ∀ p ∈ projs, p.isPending = Bool.false := by
  induction h with
  | nil => simp
  | cons hh _ ih =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact hh.no_pending p h₀
    · exact ih p h₁

private theorem ProjInputNested.pipe_pendingProjLoans_only {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputNested Ω ρ allowAny v τ dirVals nestVals projs pipe) :
    ∀ p ∈ pipe, p.isPendingProjLoans = Bool.true := by
  induction h with
  | base _ | symProjInner _ _ _ _ => simp
  | pair _ _ ih₀ ih₁ =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact ih₀ p h₀
    · exact ih₁ p h₁
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | mutNested _ _ _ _ ih =>
    intro p hp; split at hp
    · rcases List.mem_cons.mp hp with rfl | htl
      · rfl
      · exact ih p htl
    · cases hp

private theorem ProjInputsNested.pipe_pendingProjLoans_only {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty}
    {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputsNested Ω ρ vs τs dirVals nestVals projs pipe) :
    ∀ p ∈ pipe, p.isPendingProjLoans = Bool.true := by
  induction h with
  | nil => simp
  | cons hh _ ih =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact hh.pipe_pendingProjLoans_only p h₀
    · exact ih p h₁

private theorem ProjInput.vals_borrowMut_of_ignore_false {Ω : State} {ρ' : RegionVar}
    {ℓ : Loan} {v_in : Val} {τ_in : Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInput Ω ρ' (.borrowMut ℓ v_in) (.refMut ρ' τ_in) vals projs) :
    Val.borrowMut ℓ (.ignored τ_in) ∈ vals := by
  cases h with
  | ignore hno => simp [Ty.containsRegion] at hno
  | «mut» => exact List.mem_cons_self

private theorem ProjInputNested.pipe_empty_of_hasNoBorrows {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputNested Ω ρ allowAny v τ dirVals nestVals projs pipe)
    (hnb : v.hasNoBorrows = Bool.true) : ∀ p ∈ pipe, False := by
  induction h with
  | base _ | symProjInner _ _ _ _ => intro p hp; cases hp
  | pair _ _ ihl ihr =>
    simp only [Val.hasNoBorrows, Bool.and_eq_true] at hnb
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact ihl hnb.1 p h₀
    · exact ihr hnb.2 p h₁
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih hnb
  | mutNested => simp [Val.hasNoBorrows] at hnb

private theorem ProjInputNested.pendingProjLoans_witness {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputNested Ω ρ allowAny v τ dirVals nestVals projs pipe) {ℓ : Loan} {τ_in : Ty}
    {R : List RegionVar} (hp : AbsProj.pendingProjLoans ℓ τ_in R ∈ pipe) :
    τ_in.hasBorrows = Bool.true ∧ τ_in.flatMut = Bool.true ∧
    ∃ ρ' ∈ τ.allRegions, τ.containsRegion ρ' = Bool.true ∧ ρ' ∈ τ.collectNestedOuterRegions ρ ∧
      ∀ {allowAny' dirVals' nestVals' projs' pipe'},
        ProjInputNested Ω ρ' allowAny' v τ dirVals' nestVals' projs' pipe' →
        Val.borrowMut ℓ (.ignored τ_in) ∈ dirVals' ++ nestVals' := by
  induction h with
  | base _ | symProjInner _ _ _ _ => cases hp
  | pair h₀ h₁ ih₀ ih₁ =>
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · obtain ⟨hb, hf, ρ', hρ', hcr, hcol, hmem⟩ := ih₀ hp₀
      refine ⟨hb, hf, ρ', List.mem_append_left _ hρ', by simp [Ty.containsRegion, hcr], by
        simp [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append, hcol],
        fun hp' => ?_⟩
      cases hp' with
      | base hb' =>
        cases hb' with
        | ignore hno => simp [Ty.containsRegion, hcr] at hno
        | pair h₀' _ =>
          have hmem₀ := hmem (allowAny' := Bool.false) (.base h₀')
          simp only [List.append_nil] at hmem₀ ⊢
          exact List.mem_append_left _ hmem₀
      | pair h₀' _ =>
        rcases List.mem_append.mp (hmem h₀') with hd | hn
        · exact List.mem_append_left _ (List.mem_append_left _ hd)
        · exact List.mem_append_right _ (List.mem_append_left _ hn)
    · obtain ⟨hb, hf, ρ', hρ', hcr, hcol, hmem⟩ := ih₁ hp₁
      refine ⟨hb, hf, ρ', List.mem_append_right _ hρ', by simp [Ty.containsRegion, hcr], by
        simp [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append, hcol],
        fun hp' => ?_⟩
      cases hp' with
      | base hb' =>
        cases hb' with
        | ignore hno => simp [Ty.containsRegion, hcr] at hno
        | pair _ h₁' =>
          have hmem₁ := hmem (allowAny' := Bool.false) (.base h₁')
          simp only [List.append_nil] at hmem₁ ⊢
          exact List.mem_append_right _ hmem₁
      | pair _ h₁' =>
        rcases List.mem_append.mp (hmem h₁') with hd | hn
        · exact List.mem_append_left _ (List.mem_append_right _ hd)
        · exact List.mem_append_right _ (List.mem_append_right _ hn)
  | sumLeft _ _ _ ih =>
    obtain ⟨hb, hf, ρ', hρ', hcr, hcol, hmem⟩ := ih hp
    refine ⟨hb, hf, ρ', List.mem_append_left _ hρ', by simp [Ty.containsRegion, hcr], by
      simp [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append, hcol],
      fun hp' => ?_⟩
    cases hp' with
    | base hb' =>
      cases hb' with
      | ignore hno => simp [Ty.containsRegion, hcr] at hno
      | sumLeft hinner' => exact hmem (allowAny' := Bool.false) (.base hinner')
    | sumLeft hinner' => exact hmem hinner'
  | sumRight _ _ _ ih =>
    obtain ⟨hb, hf, ρ', hρ', hcr, hcol, hmem⟩ := ih hp
    refine ⟨hb, hf, ρ', List.mem_append_right _ hρ', by simp [Ty.containsRegion, hcr], by
      simp [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append, hcol],
      fun hp' => ?_⟩
    cases hp' with
    | base hb' =>
      cases hb' with
      | ignore hno => simp [Ty.containsRegion, hcr] at hno
      | sumRight hinner' => exact hmem (allowAny' := Bool.false) (.base hinner')
    | sumRight hinner' => exact hmem hinner'
  | @mutNested _ ℓ₀ v_in ρ'₀ τ₀ _ _ _ _ hbor hflat hnoSelf hinner ih =>
    split at hp
    · rename_i hcond
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      rcases List.mem_cons.mp hp with heq | htl
      · cases heq
        refine ⟨hbor, hflat, ρ'₀, by simp [Ty.allRegions], by simp [Ty.containsRegion],
          mem_collectNestedOuterRegions_refMut (Ne.symm hcond.1) hbor hflat hcond.2, fun hp' => ?_⟩
        cases hp' with
        | base hb' => exact List.mem_append_left _ hb'.vals_borrowMut_of_ignore_false
        | mutNested => simp
      · obtain ⟨hb, hf, r', hr', hcr, hcol, hmem⟩ := ih htl
        have hr_ne : r' ≠ ρ'₀ := fun he => by subst he; rw [hcr] at hnoSelf; cases hnoSelf
        refine ⟨hb, hf, r', List.mem_cons_of_mem _ hr', by simp [Ty.containsRegion, hcr], ?_, fun hp' => ?_⟩
        · simp only [Ty.collectNestedOuterRegions]
          split
          · exact List.mem_eraseDups.mpr (List.mem_cons_of_mem _ hcol)
          · exact hcol
        · cases hp' with
          | base hb' =>
            cases hb' with
            | ignore hno => simp [Ty.containsRegion, hcr] at hno
            | «mut» hnb => exact False.elim (hinner.pipe_empty_of_hasNoBorrows hnb _ htl)
          | mutNested _ _ _ hinner' =>
            simp only [beq_false_of_ne hr_ne, Bool.false_eq_true, ↓reduceIte, List.nil_append]
            exact hmem hinner'
    · cases hp

private theorem ProjInputsNested.pendingProjLoans_witness {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty}
    {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputsNested Ω ρ vs τs dirVals nestVals projs pipe) {ℓ : Loan} {τ_in : Ty}
    {R : List RegionVar} (hp : AbsProj.pendingProjLoans ℓ τ_in R ∈ pipe) :
    τ_in.hasBorrows = Bool.true ∧ τ_in.flatMut = Bool.true ∧
    ∃ τ ∈ τs, ∃ ρ' ∈ τ.allRegions, ρ' ∈ τ.collectNestedOuterRegions ρ ∧
      ∀ {dirVals' nestVals' projs' pipe'},
        ProjInputsNested Ω ρ' vs τs dirVals' nestVals' projs' pipe' →
        Val.borrowMut ℓ (.ignored τ_in) ∈ dirVals' ++ nestVals' := by
  induction h with
  | nil => cases hp
  | @cons v₀ vs₀ τ₀ τs₀ _ _ _ _ _ _ _ _ hhd htl ih =>
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · obtain ⟨hb, hf, ρ', hρ', _, hcol, hmem⟩ := hhd.pendingProjLoans_witness hp₀
      refine ⟨hb, hf, τ₀, .head _, ρ', hρ', hcol, fun h' => ?_⟩
      cases h' with
      | cons hhd' _ =>
        rcases List.mem_append.mp (hmem hhd') with hd | hn
        · exact List.mem_append_left _ (List.mem_append_left _ hd)
        · exact List.mem_append_right _ (List.mem_append_left _ hn)
    · obtain ⟨hb, hf, τ', hτ', ρ', hρ', hcol, hmem⟩ := ih hp₁
      refine ⟨hb, hf, τ', .tail _ hτ', ρ', hρ', hcol, fun h' => ?_⟩
      cases h' with
      | cons _ htl' =>
        rcases List.mem_append.mp (hmem htl') with hd | hn
        · exact List.mem_append_left _ (List.mem_append_right _ hd)
        · exact List.mem_append_right _ (List.mem_append_right _ hn)

theorem InstSig.preserves_pendingProjWF {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out)
    (hwf : Ω.PendingProjWF)
    (hparams_regs : ∀ τ ∈ paramTys, ∀ ρ ∈ τ.nonStaticRegions, ρ ∈ regions)
    (hret_regs : ∀ ρ ∈ retTy.nonStaticRegions, ρ ∈ regions) :
    (Ω.pushAbsList As).PendingProjWF := by
  have hkeep_lm : ∀ {ℓ}, Ω.containsLoanMut ℓ → (Ω.pushAbsList As).containsLoanMut ℓ := by
    rintro ℓ (⟨id, z, hid, hz⟩ | ⟨B, hB, hz⟩)
    · exact .inl ⟨id, z, hid, hz⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hz⟩
  have hpush_wf : ∀ (A_mem : ∀ A ∈ As, ∀ ℓ τ R,
        (AbsProj.pendingProjLoans ℓ τ R ∈ A.projs →
          (τ.hasBorrows = Bool.true ∧ τ.flatMut = Bool.true) ∧
          ∃ B ∈ As, Val.borrowMut ℓ (.ignored τ) ∈ B.vals ∧ B.absId ∈ A.waitsOn) ∧
        (AbsProj.pendingProjBorrows ℓ τ R ∈ A.projs →
          (τ.hasBorrows = Bool.true ∧ τ.flatMut = Bool.true) ∧
          ∃ B ∈ As, B.containsLoanMut ℓ = Bool.true)),
      (Ω.pushAbsList As).PendingProjWF := fun hmem => {
    loan_ty := fun A hA ℓ τ R hp => by
      rcases List.mem_append.mp hA with hΩ | hAs
      · exact hwf.loan_ty A hΩ ℓ τ R hp
      · have hty := (hmem A hAs ℓ τ R).1 hp |>.1
        exact ⟨hty.1, Ty.flatMut_imp_nestedMutShapeOk hty.2⟩
    loan_borrow := fun A hA ℓ τ R hp => by
      rcases List.mem_append.mp hA with hΩ | hAs
      · obtain ⟨B, hB, hv, hw⟩ := hwf.loan_borrow A hΩ ℓ τ R hp
        exact ⟨B, List.mem_append_left _ hB, hv, hw⟩
      · obtain ⟨B, hB, hv, hw⟩ := (hmem A hAs ℓ τ R).1 hp |>.2
        exact ⟨B, List.mem_append_right _ hB, hv, hw⟩
    borrow_ty := fun A hA ℓ τ R hp => by
      rcases List.mem_append.mp hA with hΩ | hAs
      · exact hwf.borrow_ty A hΩ ℓ τ R hp
      · have hty := (hmem A hAs ℓ τ R).2 hp |>.1
        exact ⟨hty.1, Ty.flatMut_imp_nestedMutShapeOk hty.2⟩
    borrow_loan := fun A hA ℓ τ R hp => by
      rcases List.mem_append.mp hA with hΩ | hAs
      · exact hkeep_lm (hwf.borrow_loan A hΩ ℓ τ R hp)
      · obtain ⟨B, hB, hc⟩ := (hmem A hAs ℓ τ R).2 hp |>.2
        exact .inr ⟨B, List.mem_append_right _ hB, hc⟩
  }
  cases hinst with
  | @mk A_in A_out absIds _ hlen _ _ _ hin hout _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    refine hpush_wf fun A hA ℓ τ R => ?_
    rcases List.mem_append.mp hA with hfin | hstat
    · obtain ⟨⟨_, ρ⟩, hp_mem, rfl⟩ := List.mem_map.mp hfin
      have hρ := (List.of_mem_zip hp_mem).2
      constructor
      · intro hp
        rcases List.mem_append.mp hp with h₁ | h₂
        · exfalso
          have hnp := (hin ρ hρ).no_pending _ h₁
          simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at hnp
        · have := hout.no_pending ρ _ h₂
          simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
      · intro hp
        rcases List.mem_append.mp hp with h₁ | h₂
        · exfalso
          have hnp := (hin ρ hρ).no_pending _ h₁
          simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at hnp
        · have := hout.no_pending ρ _ h₂
          simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat
      constructor <;> intro hp <;> cases hp
  | @mkNested A_in A_out A_in_dir A_in_nest P_in P_out absIds pipeIds _ _ _ hndReg hlen _ _ _ _ hin hA_in_vals hout _ _ _ _ _ _ pipeChildTys outerEdgeTys noPureShr _ _ _ _ hparamShape hretShape =>
    let As' := buildNestedAbsList regions (nestedInnerRegionsOf regions paramTys retTy) absIds pipeIds
      (outerRegionsOfInnerTys paramTys retTy) (fun _ => []) (fun ρ => P_in ρ ++ P_out ρ)
      (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
      pipeChildTys outerEdgeTys noPureShr
    have hmain_mem : ∀ ρ' ∈ regions,
        ∃ M ∈ As',
          M.absId = (lookupRegionAbsId? (absIds.zip regions) ρ').getD 0 ∧
          (A_in ρ').1 ++ (A_out ρ').1 = M.vals := by
      intro ρ' hρ'
      by_cases hni : (nestedInnerRegionsOf regions paramTys retTy).contains ρ'
      · exact ⟨_, List.mem_flatMap.mpr ⟨ρ', hρ', by
            dsimp only; simp only [hni, ↓reduceIte]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩,
          rfl, rfl⟩
      · exact ⟨_, List.mem_flatMap.mpr ⟨ρ', hρ', by
            dsimp only; simp only [hni, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_self⟩,
          rfl, rfl⟩
    have hcol_outer : ∀ (τ₀ : Ty) (_ : τ₀ ∈ paramTys) {ρ₀ ρ' : RegionVar},
        ρ' ∈ τ₀.collectNestedOuterRegions ρ₀ → ρ' ∈ outerRegionsOfInnerTys paramTys retTy ρ₀ := by
      intro τ₀ hτ₀ ρ₀ ρ' hmem
      simp only [outerRegionsOfInnerTys, outerRegionsOfInner, List.mem_eraseDups, List.mem_append]
      exact .inl (List.mem_flatMap.mpr ⟨("", τ₀), List.mem_map.mpr ⟨τ₀, hτ₀, rfl⟩, hmem⟩)
    refine hpush_wf fun A hA ℓ τ R => ?_
    rcases List.mem_append.mp hA with hA | hstat
    · dsimp only [buildNestedAbsList] at hA
      rw [List.mem_flatMap] at hA
      obtain ⟨ρ, hρ, hmem⟩ := hA
      split at hmem
      · rename_i hni
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · constructor
          · intro hp
            rcases List.mem_append.mp hp with hp_in | hp_out
            · obtain ⟨hb, hf, τ₀, hτ₀, ρ', hρ', hcol, hwit⟩ := (hin ρ hρ).pendingProjLoans_witness hp_in
              have hne_st : ρ' ≠ staticRegion := fun he =>
                Ty.staticRegion_not_mem_collectNestedOuterRegions ρ
                  (List.all_eq_true.mp hparamShape τ₀ hτ₀) (he ▸ hcol)
              have hρ'_reg := hparams_regs τ₀ hτ₀ ρ' ((Ty.mem_nonStaticRegions_iff ρ' τ₀).mpr ⟨hρ', hne_st⟩)
              obtain ⟨B, hB, hBid, hBvals⟩ := hmain_mem ρ' hρ'_reg
              obtain ⟨id_m, _, heq_m⟩ := lookupRegionAbsId?_of_mem hlen hndReg hρ'_reg
              refine ⟨⟨hb, hf⟩, B, List.mem_append_left _ hB,
                hBvals ▸ List.mem_append_left _ (hA_in_vals ρ' hρ'_reg ▸ hwit (hin ρ' hρ'_reg)), ?_⟩
              dsimp only; rw [List.mem_filterMap]
              exact ⟨ρ', hcol_outer τ₀ hτ₀ hcol, by rw [hBid, heq_m]; rfl⟩
            · have := hout.pendingProjBorrows_only ρ _ hp_out
              simp [AbsProj.isPendingProjBorrows] at this
          · intro hp
            rcases List.mem_append.mp hp with hp_in | hp_out
            · have := (hin ρ hρ).pipe_pendingProjLoans_only _ hp_in
              simp [AbsProj.isPendingProjLoans] at this
            · obtain ⟨hb, hf, ρ', hρ', hm⟩ := hout.pendingProjBorrows_witness hp_out
              have hne_st : ρ' ≠ staticRegion := fun he => by
                subst he
                have hst_val := (hout.staticRegion_spec hretShape).2.2 _ hm
                simp [Val.isStaticAbsVal, hb] at hst_val
              have hρ'_reg := hret_regs ρ' ((Ty.mem_nonStaticRegions_iff ρ' retTy).mpr ⟨hρ', hne_st⟩)
              obtain ⟨B, hB, _, hBvals⟩ := hmain_mem ρ' hρ'_reg
              exact ⟨⟨hb, hf⟩, B, List.mem_append_left _ hB, List.any_eq_true.mpr
                ⟨.loanMut ℓ τ, hBvals ▸ List.mem_append_right _ hm, by simp [Val.containsLoanMut]⟩⟩
        · constructor
          · intro hp
            rcases List.mem_append.mp hp with hp_in | hp_out
            · have := (hin ρ hρ).main_no_pending _ hp_in
              simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
            · have := hout.main_no_pending ρ _ hp_out
              simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
          · intro hp
            rcases List.mem_append.mp hp with hp_in | hp_out
            · have := (hin ρ hρ).main_no_pending _ hp_in
              simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
            · have := hout.main_no_pending ρ _ hp_out
              simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
      · simp only [List.mem_singleton] at hmem; subst hmem
        constructor
        · intro hp
          rcases List.mem_append.mp hp with hp_in | hp_out
          · have := (hin ρ hρ).main_no_pending _ hp_in
            simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
          · have := hout.main_no_pending ρ _ hp_out
            simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
        · intro hp
          rcases List.mem_append.mp hp with hp_in | hp_out
          · have := (hin ρ hρ).main_no_pending _ hp_in
            simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
          · have := hout.main_no_pending ρ _ hp_out
            simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat
      constructor <;> intro hp <;> cases hp

private theorem State.update_preserves_borrowMut_ignored {Ω Ω' : State} {h : Hole} {u w : Val}
    {ℓ' : Loan} {τ' : Ty}
    (huniq : h.UniqueAbsIn Ω) (hlook : Ω.lookup h = some u)
    (hne₁ : u ≠ .borrowMut ℓ' (.ignored τ')) (hne₂ : u ≠ .ignored τ')
    (hupd : Ω.update h w = some Ω')
    {B : RegionAbs} (hB : B ∈ Ω.abs) (hbm : Val.borrowMut ℓ' (.ignored τ') ∈ B.vals) :
    ∃ B' ∈ Ω'.abs, B'.absId = B.absId ∧ B'.waitsOn = B.waitsOn ∧
      Val.borrowMut ℓ' (.ignored τ') ∈ B'.vals := by
  induction h generalizing Ω Ω' u w with
  | id id₀ =>
    cases hupd
    exact ⟨B, hB, rfl, rfl, hbm⟩
  | abs absId idx =>
    dsimp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => rw [hfind] at hupd; cases hupd
    | some A =>
      rw [hfind] at hupd
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd
        cases hupd
        refine ⟨if B.absId == absId then { B with vals := A.vals.set idx w } else B,
          List.mem_map.mpr ⟨B, hB, rfl⟩, by split <;> rfl, by split <;> rfl, ?_⟩
        by_cases he : (B.absId == absId) = Bool.true
        · simp only [he, ↓reduceIte]
          have hBA : B = A := eq_of_find?_of_countP_le_one hfind huniq hB he
          subst hBA
          obtain ⟨j, hj, hval⟩ := List.getElem_of_mem hbm
          have hlookup_u : B.vals[idx] = u := by
            simp only [State.lookup, hfind] at hlook
            simpa [hlt] using hlook
          have hne_idx : j ≠ idx := fun hji => by subst hji; exact hne₁ (hlookup_u.symm.trans hval)
          have hj' : j < (B.vals.set idx w).length := by simpa using hj
          rw [← hval, ← List.getElem_set_ne (Ne.symm hne_idx)]
          exact List.getElem_mem hj'
        · simp [Bool.eq_false_iff.mpr he, hbm]
      · simp only [hlt, ↓reduceIte] at hupd; cases hupd
  | step h' δ ih =>
    have huniq' : h'.UniqueAbsIn Ω := by cases h' <;> exact huniq
    cases δ <;> dsimp only [State.lookup] at hlook <;> dsimp only [State.update] at hupd <;>
    (cases hl' : Ω.lookup h' with
     | none => rw [hl'] at hlook; cases hlook
     | some v =>
       rw [hl'] at hlook hupd
       cases v <;> simp only at hlook hupd <;> try cases hlook
       exact ih huniq' hl' (by
         solve
         | intro h; cases h
         | intro h; cases h; exact hne₂ rfl) (by intro h; cases h) hupd hB)

private def nestedFLoanMut (ℓ' : Loan) : Val → Nat
  | .loanMut l _ => if l == ℓ' then 1 else 0
  | _ => 0

private theorem State.update_preserves_containsLoanMut_of_ne {Ω Ω' : State} {h : Hole}
    {u w : Val} {ℓ' : Loan} (huniq : h.UniqueAbsIn Ω) (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (hle : u.treeSum (nestedFLoanMut ℓ') ≤ w.treeSum (nestedFLoanMut ℓ'))
    (hlm : Ω.containsLoanMut ℓ') : Ω'.containsLoanMut ℓ' := by
  have htree : ∀ z : Val, z.containsLoanMut ℓ' = Bool.true ↔ 1 ≤ z.treeSum (nestedFLoanMut ℓ') := fun z => by
    induction z with
    | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
      simp [Val.containsLoanMut, Val.treeSum, nestedFLoanMut]
    | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
      simpa [Val.containsLoanMut, Val.treeSum, nestedFLoanMut] using ih
    | loanMut l _ =>
      simp only [Val.containsLoanMut, Val.treeSum, nestedFLoanMut, beq_iff_eq]
      split <;> simp_all [eq_comm]
    | pair a b iha ihb =>
      have hp : (Val.pair a b).treeSum (nestedFLoanMut ℓ') =
          a.treeSum (nestedFLoanMut ℓ') + b.treeSum (nestedFLoanMut ℓ') := by
        simp [Val.treeSum]
      rw [Val.containsLoanMut, Bool.or_eq_true, iha, ihb, hp]
      omega
  have hany : Ω.AnyValTree (nestedFLoanMut ℓ') := by
    rcases hlm with ⟨id, v, hid, hv⟩ | ⟨B, hB, hc⟩
    · exact .inl ⟨id, v, hid, (htree v).mp hv⟩
    · obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
      exact .inr ⟨B, hB, z, hz, (htree z).mp hzc⟩
  rcases State.AnyValTree.to_update_le hlook hupd huniq hle hany with ⟨id, v, hid, hv⟩ | ⟨B, hB, z, hz, hzc⟩
  · exact .inl ⟨id, v, hid, (htree v).mpr hv⟩
  · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z, hz, (htree z).mpr hzc⟩⟩

private theorem Val.treeSum_fLoanMut_eq_zero_of_canEndMutBor {v : Val}
    (hv : v.canEndMutBor = Bool.true) (ℓ' : Loan) :
    v.treeSum (nestedFLoanMut ℓ') = 0 := by
  induction v <;> simp_all [Val.canEndMutBor, Val.treeSum, nestedFLoanMut]

private theorem AbsProj.containsLoan_pendingProjBorrows {ℓ ℓ' : Loan} {τ : Ty} {R : List RegionVar} :
    (AbsProj.pendingProjBorrows ℓ τ R).containsLoan ℓ' = (ℓ' == ℓ) := rfl

private theorem splitPendingByTy_projs_no_pendingLoans (R : List RegionVar)
    (v : Val) (τ : Ty) :
    ∀ p ∈ (splitPendingByTy R v τ).2.2, p.isPendingProjLoans = Bool.false := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | sym _ _ | symB _ _ =>
    cases τ <;> simp [splitPendingByTy] <;>
      first | exact False.elim ‹_› | (split <;> simp [AbsProj.isPendingProjLoans])
  | loanMut _ _ =>
    cases τ <;> simp [splitPendingByTy] <;>
      first | exact False.elim ‹_› | (split <;> simp [AbsProj.isPendingProjLoans])
  | loanShr _ _ | borrowRes _ _ | ignored _ =>
    cases τ <;> simp [splitPendingByTy]
  | left w _ ih =>
    cases τ with
    | sum τ₀ τ₁ => intro p hp; exact ih τ₀ p hp
    | _ => simp [splitPendingByTy]
  | right w _ ih =>
    cases τ with
    | sum τ₀ τ₁ => intro p hp; exact ih τ₁ p hp
    | _ => simp [splitPendingByTy]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      intro p hp
      simp only [splitPendingByTy, List.mem_append] at hp
      rcases hp with h₀ | h₁
      · exact ih₀ τ₀ p h₀
      · exact ih₁ τ₁ p h₁
    | _ => simp [splitPendingByTy]
  | borrowMut ℓ' w ih =>
    cases τ with
    | refMut ρ' τ' =>
      intro p hp
      dsimp only [splitPendingByTy] at hp
      split at hp
      · cases hp
      · exact ih τ' p hp
    | _ => simp [splitPendingByTy]

private theorem splitPendingByTy_projs_pendingBorrows_spec (R : List RegionVar) :
    ∀ {v : Val} {τ : Ty}, SplitPendingArgOK R v τ = Bool.true →
    ∀ ℓ' τ' R', AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTy R v τ).2.2 →
      τ'.hasBorrows = Bool.true ∧ τ'.flatMut = Bool.true ∧
      τ'.noRefInRef = Bool.true ∧ v.containsLoanMut ℓ' = Bool.true := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | sym _ _ | symB _ _ =>
    intro τ _ ℓ' τ' R' hp
    cases τ <;> simp [splitPendingByTy] at hp <;>
      first | cases hp | (split at hp <;> simp at hp)
  | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro τ hok
    cases τ <;> simp [SplitPendingArgOK] at hok
  | loanMut ℓ_m τ_m =>
    intro τ hok ℓ' τ' R' hp
    cases τ with
    | refMut ρ' τ_r =>
      simp only [splitPendingByTy] at hp
      split at hp
      · simp only [List.mem_singleton, AbsProj.pendingProjBorrows.injEq] at hp
        rcases hp with ⟨rfl, rfl, rfl⟩
        simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hok
        rcases hok with ⟨heq, hrest⟩
        subst heq
        simp only [Ty.hasBorrows, Bool.true_beq, Bool.false_or, Bool.and_eq_true] at hrest
        exact ⟨rfl, hrest.1.2, hrest.2, by simp [Val.containsLoanMut]⟩
      · cases hp
    | _ => simp [splitPendingByTy] at hp
  | left w _ ih =>
    intro τ hok ℓ' τ' R' hp
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hok
      exact ih hok.2 ℓ' τ' R' hp
    | _ => simp [splitPendingByTy] at hp
  | right w _ ih =>
    intro τ hok ℓ' τ' R' hp
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hok
      exact ih hok.2 ℓ' τ' R' hp
    | _ => simp [splitPendingByTy] at hp
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ hok ℓ' τ' R' hp
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hok
      simp only [splitPendingByTy, List.mem_append] at hp
      rcases hp with h₀ | h₁
      · obtain ⟨hb, hf, hnr, hc⟩ := ih₀ hok.1 ℓ' τ' R' h₀
        exact ⟨hb, hf, hnr, by simp [Val.containsLoanMut, hc]⟩
      · obtain ⟨hb, hf, hnr, hc⟩ := ih₁ hok.2 ℓ' τ' R' h₁
        exact ⟨hb, hf, hnr, by simp [Val.containsLoanMut, hc]⟩
    | _ => simp [splitPendingByTy] at hp
  | borrowMut ℓ_b w ih =>
    intro τ hok ℓ' τ' R' hp
    cases τ with
    | refMut ρ' τ_b =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hok
      dsimp only [splitPendingByTy] at hp
      split at hp
      · cases hp
      · simpa [Val.containsLoanMut] using ih hok.2 ℓ' τ' R' hp
    | _ => simp [splitPendingByTy] at hp

private theorem splitPendingByTy_fst_treeSum_nestedFLoanMut_ge (R : List RegionVar)
    (v : Val) (τ : Ty) (ℓ' : Loan) :
    v.treeSum (nestedFLoanMut ℓ') ≤ (splitPendingByTy R v τ).1.treeSum (nestedFLoanMut ℓ') := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | sym _ _ | symB _ _ =>
    simp [Val.treeSum, nestedFLoanMut]
  | loanMut _ _ =>
    cases τ <;> simp [splitPendingByTy] <;> split <;> simp [Val.treeSum, nestedFLoanMut]
  | loanShr _ _ | borrowRes _ _ | ignored _ =>
    cases τ <;> simp [splitPendingByTy]
  | left w _ ih =>
    cases τ with
    | sum τ₀ τ₁ => simpa [splitPendingByTy, Val.treeSum, nestedFLoanMut] using ih τ₀
    | _ => simp [splitPendingByTy]
  | right w _ ih =>
    cases τ with
    | sum τ₀ τ₁ => simpa [splitPendingByTy, Val.treeSum, nestedFLoanMut] using ih τ₁
    | _ => simp [splitPendingByTy]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simpa [splitPendingByTy, Val.treeSum, nestedFLoanMut] using Nat.add_le_add (ih₀ τ₀) (ih₁ τ₁)
    | _ => simp [splitPendingByTy]
  | borrowMut ℓ₀ w ih =>
    cases τ with
    | refMut ρ' τ' =>
      dsimp only [splitPendingByTy]
      split
      · simpa [Val.treeSum, nestedFLoanMut] using ih τ'
      · simpa [Val.treeSum, nestedFLoanMut] using ih τ'
    | _ => simp [splitPendingByTy]

private theorem Val.containsLoanMut_iff_treeSum_nestedFLoanMut_pos (z : Val) (ℓ' : Loan) :
    z.containsLoanMut ℓ' = Bool.true ↔ 1 ≤ z.treeSum (nestedFLoanMut ℓ') := by
  induction z with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.containsLoanMut, Val.treeSum, nestedFLoanMut]
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    simpa [Val.containsLoanMut, Val.treeSum, nestedFLoanMut] using ih
  | loanMut l _ =>
    simp only [Val.containsLoanMut, Val.treeSum, nestedFLoanMut, beq_iff_eq]
    split <;> simp_all [eq_comm]
  | pair a b iha ihb =>
    have hp : (Val.pair a b).treeSum (nestedFLoanMut ℓ') =
        a.treeSum (nestedFLoanMut ℓ') + b.treeSum (nestedFLoanMut ℓ') := by
      simp [Val.treeSum]
    rw [Val.containsLoanMut, Bool.or_eq_true, iha, ihb, hp]
    omega

private theorem ReleaseAbsValsI.preserves_containsLoanMut {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsI Ω₀ vs Ω' pairs shrPairs) {ℓ : Loan}
    (hlm : Ω₀.containsLoanMut ℓ) : Ω'.containsLoanMut ℓ := by
  induction hrel with
  | nil => exact hlm
  | plain _ _ ih => exact ih hlm
  | @sharedBorrow _ _ _ _ _ u _ _ hfresh _ ih =>
    apply ih; rcases hlm with ⟨id, v, hid, hc⟩ | hA
    · have hne : id ≠ .unnamed u := fun he => by subst he; rw [hfresh] at hid; cases hid
      exact .inl ⟨id, v, by rwa [State.set_ne _ _ hne], hc⟩
    · exact .inr hA
  | @mutBorrow _ _ _ _ _ u _ _ _ _ hfreshAnon _ _ _ _ _ _ ih =>
    apply ih; rcases hlm with ⟨id, v, hid, hc⟩ | hA
    · have hne : id ≠ .unnamed u := fun he => by subst he; rw [hfreshAnon] at hid; cases hid
      exact .inl ⟨id, v, by rwa [State.set_ne _ _ hne], hc⟩
    · exact .inr hA

private theorem ReleaseAbsValsNestedI.preserves_containsLoanMut {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs) {ℓ : Loan}
    (hlm : Ω₀.containsLoanMut ℓ) : Ω'.containsLoanMut ℓ := by
  induction hrel with
  | nil => exact hlm
  | plain _ _ ih => exact ih hlm
  | @sharedBorrow _ _ _ _ _ u _ _ _ hfresh _ ih =>
    apply ih; rcases hlm with ⟨id, v, hid, hc⟩ | hA
    · have hne : id ≠ .unnamed u := fun he => by subst he; rw [hfresh] at hid; cases hid
      exact .inl ⟨id, v, by rwa [State.set_ne _ _ hne], hc⟩
    · exact .inr hA
  | @mutBorrow _ _ _ _ _ u _ _ _ _ _ hfreshAnon _ _ _ _ _ _ ih =>
    apply ih; rcases hlm with ⟨id, v, hid, hc⟩ | hA
    · have hne : id ≠ .unnamed u := fun he => by subst he; rw [hfreshAnon] at hid; cases hid
      exact .inl ⟨id, v, by rwa [State.set_ne _ _ hne], hc⟩
    · exact .inr hA
  | @mutBorrowPending _ _ _ u _ _ _ _ _ _ _ _ hfreshAnon _ _ _ _ ih =>
    apply ih
    rcases hlm with ⟨id, v, hid, hc⟩ | ⟨B, hB, hc⟩
    · have hne : id ≠ .unnamed u := fun he => by subst he; rw [hfreshAnon] at hid; cases hid
      refine .inl ⟨id, v, ?_, hc⟩
      change (State.set _ _ _).get? id = some v
      rwa [State.set_ne _ _ hne]
    · exact .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, hc⟩

private theorem ReleaseAbsProjsI.preserves_containsLoanMut {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (hrel : ReleaseAbsProjsI Ω ps Ω' links) {ℓ : Loan}
    (hlm : Ω.containsLoanMut ℓ) : Ω'.containsLoanMut ℓ := by
  induction hrel with
  | nil _ => exact hlm
  | projBorrows _ _ _ _ _ _ _ _ _ _ ih
  | projBorrowsEmpty _ _ _ _ _ _ _ _ _ _ ih =>
    apply ih
    rcases hlm with ⟨id, v, hid, hc⟩ | ⟨B, hB, hc⟩
    · exact .inl ⟨id, v, by simpa [State.updateAbsProjs_apply] using hid, hc⟩
    · exact .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, by split <;> simpa [RegionAbs.containsLoanMut] using hc⟩

private theorem ReleaseAbsProjsI.abs_vals_inv {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (hrel : ReleaseAbsProjsI Ω ps Ω' links) {B : RegionAbs} (hB : B ∈ Ω.abs) :
    ∃ B' ∈ Ω'.abs, B'.absId = B.absId ∧ B'.vals = B.vals := by
  induction hrel generalizing B with
  | nil => exact ⟨B, hB, rfl, rfl⟩
  | projBorrows _ _ _ _ _ _ _ _ _ _ ih
  | projBorrowsEmpty _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨B', hB', hid', hvals'⟩ := ih (List.mem_map.mpr ⟨B, hB, rfl⟩)
    refine ⟨B', hB', hid'.trans (by split <;> rfl), hvals'.trans (by split <;> rfl)⟩

private theorem ReleaseAbsProjsI.pending_mem_imp {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (hrel : ReleaseAbsProjsI Ω ps Ω' links) {A' : RegionAbs} (hA' : A' ∈ Ω'.abs)
    {p : AbsProj} (_hp_pend : p.isPending = Bool.true) (hp : p ∈ A'.projs) :
    ∃ A ∈ Ω.abs, A.absId = A'.absId ∧ A.vals = A'.vals ∧ A.waitsOn = A'.waitsOn ∧ p ∈ A.projs := by
  induction hrel generalizing A' with
  | nil => exact ⟨A', hA', rfl, rfl, rfl, hp⟩
  | projBorrows hanc huniq hprojs _ _ _ _ _ _ _ ih
  | projBorrowsEmpty hanc huniq hprojs _ _ _ _ _ _ _ ih =>
    obtain ⟨B, hB, hid, hvals, hwaits, hpB⟩ := ih hA' hp
    simp only [State.updateAbsProjs, List.mem_map] at hB
    obtain ⟨A, hA, rfl⟩ := hB
    split at hid
    · rename_i he
      simp only [he, ↓reduceIte] at hvals hwaits hpB
      have hAA := eq_of_find?_of_countP_le_one hanc huniq hA he
      subst hAA
      refine ⟨A, hA, hid, hvals, hwaits, ?_⟩
      rw [hprojs]
      rcases List.mem_append.mp hpB with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ h2
    · rename_i he
      simp only [he, Bool.false_eq_true, ↓reduceIte] at hvals hwaits hpB
      exact ⟨A, hA, hid, hvals, hwaits, hpB⟩

private theorem ReleaseAbsValsNestedI.abs_vals_inv {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs) :
    ∀ {B : RegionAbs}, B ∈ Ω₀.abs → ∃ B' ∈ Ω'.abs, B'.absId = B.absId ∧ B'.vals = B.vals := by
  induction hrel with
  | nil => exact fun hB => ⟨_, hB, rfl, rfl⟩
  | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ ih => exact fun hB => ih hB
  | mutBorrowPending _ _ _ _ _ _ _ ih =>
    intro B hB
    obtain ⟨B', hB', hid', hv'⟩ := ih (List.mem_map.mpr ⟨B, hB, rfl⟩)
    exact ⟨B', hB', hid', hv'⟩

private theorem ReleaseAbsValsNestedI.pending_loans_imp {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs)
    {C_m : RegionAbs} {ℓ : Loan} {τ : Ty} {R : List RegionVar}
    (hCm : C_m ∈ Ω'.abs) (hp : AbsProj.pendingProjLoans ℓ τ R ∈ C_m.projs) :
    ∃ C_r ∈ Ω₀.abs,
      C_r.absId = C_m.absId ∧ C_r.vals = C_m.vals ∧ C_r.waitsOn = C_m.waitsOn ∧
      AbsProj.pendingProjLoans ℓ τ R ∈ C_r.projs := by
  induction hrel generalizing C_m with
  | nil => exact ⟨C_m, hCm, rfl, rfl, rfl, hp⟩
  | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ ih => exact ih hCm hp
  | mutBorrowPending _ _ _ _ _ _ _ ih =>
    obtain ⟨C₁, hC₁, hid₁, hv₁, hw₁, hp₁⟩ := ih hCm hp
    simp only [State.resolvePendingLoanProjs, List.mem_map] at hC₁
    obtain ⟨C₀, hC₀, rfl⟩ := hC₁
    obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hp₁
    cases q with
    | pendingProjLoans ℓq τq Rq =>
      dsimp only [AbsProj.resolvePendingLoan] at hqp
      split at hqp <;> cases hqp
      exact ⟨C₀, hC₀, hid₁, hv₁, hw₁, hq⟩
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ => cases hqp

private theorem ReleaseAbsValsNestedI.pending_borrows_imp {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs)
    {C_m : RegionAbs} {ℓ : Loan} {τ : Ty} {R : List RegionVar}
    (hCm : C_m ∈ Ω'.abs) (hp : AbsProj.pendingProjBorrows ℓ τ R ∈ C_m.projs) :
    ∃ C_r ∈ Ω₀.abs,
      C_r.absId = C_m.absId ∧ C_r.vals = C_m.vals ∧ C_r.waitsOn = C_m.waitsOn ∧
      AbsProj.pendingProjBorrows ℓ τ R ∈ C_r.projs := by
  induction hrel generalizing C_m with
  | nil => exact ⟨C_m, hCm, rfl, rfl, rfl, hp⟩
  | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ ih => exact ih hCm hp
  | mutBorrowPending _ _ _ _ _ _ _ ih =>
    obtain ⟨C₁, hC₁, hid₁, hv₁, hw₁, hp₁⟩ := ih hCm hp
    simp only [State.resolvePendingLoanProjs, List.mem_map] at hC₁
    obtain ⟨C₀, hC₀, rfl⟩ := hC₁
    obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hp₁
    cases q with
    | pendingProjLoans _ _ _ =>
      dsimp only [AbsProj.resolvePendingLoan] at hqp; split at hqp <;> cases hqp
    | pendingProjBorrows _ _ _ => cases hqp; exact ⟨C₀, hC₀, hid₁, hv₁, hw₁, hq⟩
    | projLoans _ _ _ | projBorrows _ _ _ => cases hqp

theorem ReleaseAbsValsNestedI.no_pendingProjLoans_of_mem_nestedPairs
    {projs : List AbsProj} {Ω₀ Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs)
    {u ℓ σ_new τ_in} (hm : (u, ℓ, σ_new, τ_in) ∈ nestedPairs) :
    ∀ B ∈ Ω'.abs, ∀ τ R, AbsProj.pendingProjLoans ℓ τ R ∉ B.projs := by
  have hpres : ∀ {Ω₁ Ω₂ : State} {vs₁ : List Val} {p₁ n₁ s₁}
      (hr : ReleaseAbsValsNestedI projs Ω₁ vs₁ Ω₂ p₁ n₁ s₁),
      (∀ B ∈ Ω₁.abs, ∀ τ R, AbsProj.pendingProjLoans ℓ τ R ∉ B.projs) →
      ∀ B ∈ Ω₂.abs, ∀ τ R, AbsProj.pendingProjLoans ℓ τ R ∉ B.projs := by
    intro Ω₁ Ω₂ vs₁ p₁ n₁ s₁ hr hnone
    induction hr with
    | nil => exact hnone
    | plain _ _ ih => exact ih hnone
    | sharedBorrow _ _ ih => exact ih hnone
    | mutBorrow _ _ _ _ _ _ _ ih => exact ih hnone
    | @mutBorrowPending Ωc _ ℓc _ σc _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      apply ih
      intro B' hB' τ R hp'
      simp only [State.resolvePendingLoanProjs, List.mem_map] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'
      obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hp'
      cases q with
      | pendingProjLoans ℓq τq Rq =>
        dsimp only [AbsProj.resolvePendingLoan] at hqp
        split at hqp <;> cases hqp
        exact hnone B hB τ R hq
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
        cases hqp
  induction hrel with
  | nil => cases hm
  | plain _ _ ih => exact ih hm
  | sharedBorrow _ _ ih => exact ih hm
  | mutBorrow _ _ _ _ _ _ _ ih => exact ih hm
  | @mutBorrowPending Ωc _ ℓc uc σc τc _ _ _ _ _ _ _ _ hrest _ _ ih =>
    rcases List.mem_cons.mp hm with heq | htl
    · cases heq
      refine hpres hrest fun B' hB' τ R hp' => ?_
      simp only [State.resolvePendingLoanProjs, List.mem_map] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'
      obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hp'
      cases q with
      | pendingProjLoans ℓq τq Rq =>
        dsimp only [AbsProj.resolvePendingLoan] at hqp
        by_cases hqq : (ℓq == ℓ) = Bool.true
        · simp [hqq] at hqp
        · simp only [hqq, Bool.false_eq_true, ↓reduceIte] at hqp
          cases hqp; simp at hqq
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
        cases hqp
    · exact ih htl

private theorem Val.hasNoLoans_containsLoanMut_false {v : Val} (h : v.hasNoLoans = Bool.true)
    (ℓ : Loan) : v.containsLoanMut ℓ = Bool.false := by
  induction v <;> simp_all [Val.hasNoLoans, Val.containsLoanMut]

theorem ReorgITreeM.endAbstraction_preserves_pendingProjWF {E : LeanDev.ITree.Effect} {R : Type}
    {Ω Ω_mid Ω' : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {links : List ProjReleaseLink}
    {k k_shr : ContITree E R}
    (hA : Ω.findAbs? A.absId = some A)
    (hnoLoans : A.hasNoActiveLoans = Bool.true)
    (hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn)
    (hrel : ReleaseAbsValsI (Ω.removeAbs A.absId) A.vals Ω_mid pairs shrPairs)
    (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs Ω' links)
    (_ : BindShrReleasesITree (Ω.removeAbs A.absId) shrPairs k k_shr)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hwf : Ω.PendingProjWF) : Ω'.PendingProjWF := by
  have hrem_lm : ∀ ℓ, Ω.containsLoanMut ℓ → (Ω.removeAbs A.absId).containsLoanMut ℓ := by
    rintro ℓ (⟨id, v, hid, hv⟩ | ⟨B, hB, hc⟩)
    · exact .inl ⟨id, v, hid, hv⟩
    · by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
        simp only [RegionAbs.hasNoActiveLoans, RegionAbs.hasNoLoans, Bool.and_eq_true, List.all_eq_true] at hnoLoans
        simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hc
        obtain ⟨z, hz, hzc⟩ := hc
        rw [Val.hasNoLoans_containsLoanMut_false (hnoLoans.1 z hz) ℓ] at hzc; cases hzc
      · exact .inr ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr he]⟩, hc⟩
  exact {
    loan_ty := fun C' hC' ℓ τ R hp => by
      obtain ⟨C, hC, _, _, _, hpC⟩ := hrelProjs.pending_mem_imp hC' rfl hp
      rw [hrel.abs_eq] at hC
      exact hwf.loan_ty C (List.mem_filter.mp hC).1 ℓ τ R hpC
    loan_borrow := fun C' hC' ℓ τ R hp => by
      obtain ⟨C, hC, _, _, hwaits, hpC⟩ := hrelProjs.pending_mem_imp hC' rfl hp
      rw [hrel.abs_eq] at hC
      have hC₀ := (List.mem_filter.mp hC).1
      obtain ⟨B, hB₀, hbm, hBwaits⟩ := hwf.loan_borrow C hC₀ ℓ τ R hpC
      have hBne : B.absId ≠ A.absId := fun he => hnoWaiter C hC₀ (he ▸ hBwaits)
      have hB_rem : B ∈ (Ω.removeAbs A.absId).abs := List.mem_filter.mpr ⟨hB₀, by simp [bne, hBne]⟩
      have hB_mid : B ∈ Ω_mid.abs := hrel.abs_eq ▸ hB_rem
      have hB_out := hrelProjs.abs_vals_inv hB_mid
      obtain ⟨B', hB', hid', hvals'⟩ := hB_out
      exact ⟨B', hB', hvals' ▸ hbm, hwaits ▸ hid' ▸ hBwaits⟩
    borrow_ty := fun C' hC' ℓ τ R hp => by
      obtain ⟨C, hC, _, _, _, hpC⟩ := hrelProjs.pending_mem_imp hC' rfl hp
      rw [hrel.abs_eq] at hC
      exact hwf.borrow_ty C (List.mem_filter.mp hC).1 ℓ τ R hpC
    borrow_loan := fun C' hC' ℓ τ R hp => by
      obtain ⟨C, hC, _, _, _, hpC⟩ := hrelProjs.pending_mem_imp hC' rfl hp
      rw [hrel.abs_eq] at hC
      exact hrelProjs.preserves_containsLoanMut (hrel.preserves_containsLoanMut
        (hrem_lm ℓ (hwf.borrow_loan C (List.mem_filter.mp hC).1 ℓ τ R hpC)))
  }

theorem ReorgITreeM.endAbstractionNested_preserves_pendingProjWF {E : LeanDev.ITree.Effect} {R : Type}
    {Ω Ω_mid Ω_p : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    {links : List ProjReleaseLink} {k k_shr : ContITree E R}
    (hA : Ω.findAbs? A.absId = some A)
    (hnoLoans : A.hasNoActiveLoans = Bool.true)
    (hrel : ReleaseAbsValsNestedI A.projs (Ω.removeAbs A.absId) A.vals Ω_mid
      pairs nestedPairs shrPairs)
    (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs Ω_p links)
    (_ : BindShrReleasesITree (Ω.removeAbs A.absId) shrPairs k k_shr)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hresolved : ∀ ℓ τ R, (∃ C ∈ (Ω.removeAbs A.absId).abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
      Val.borrowMut ℓ (.ignored τ) ∈ A.vals → ∃ u σ_new τ', (u, ℓ, σ_new, τ') ∈ nestedPairs)
    (hwf : Ω.PendingProjWF) : (Ω_p.removeWaitsOnAll A.absId).PendingProjWF := by
  have hrem_lm : ∀ ℓ, Ω.containsLoanMut ℓ → (Ω.removeAbs A.absId).containsLoanMut ℓ := by
    rintro ℓ (⟨id, v, hid, hv⟩ | ⟨B, hB, hc⟩)
    · exact .inl ⟨id, v, hid, hv⟩
    · by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
        simp only [RegionAbs.hasNoActiveLoans, RegionAbs.hasNoLoans, Bool.and_eq_true, List.all_eq_true] at hnoLoans
        simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hc
        obtain ⟨z, hz, hzc⟩ := hc
        rw [Val.hasNoLoans_containsLoanMut_false (hnoLoans.1 z hz) ℓ] at hzc; cases hzc
      · exact .inr ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr he]⟩, hc⟩
  exact {
    loan_ty := fun C' hC' ℓ τ R hp => by
      simp only [State.removeWaitsOnAll, List.mem_map] at hC'
      obtain ⟨Cp, hCp, rfl⟩ := hC'
      obtain ⟨Cm, hCm, _, _, _, hp_m⟩ := hrelProjs.pending_mem_imp hCp rfl hp
      obtain ⟨Cr, hCr, _, _, _, hp_r⟩ := hrel.pending_loans_imp hCm hp_m
      exact hwf.loan_ty Cr (List.mem_filter.mp hCr).1 ℓ τ R hp_r
    loan_borrow := fun C' hC' ℓ τ R hp => by
      simp only [State.removeWaitsOnAll, List.mem_map] at hC'
      obtain ⟨Cp, hCp, rfl⟩ := hC'
      obtain ⟨Cm, hCm, _, _, hwaits_p, hp_m⟩ := hrelProjs.pending_mem_imp hCp rfl hp
      obtain ⟨Cr, hCr, _, _, hwaits_m, hp_r⟩ := hrel.pending_loans_imp hCm hp_m
      obtain ⟨B, hB₀, hbm, hBwaits⟩ := hwf.loan_borrow Cr (List.mem_filter.mp hCr).1 ℓ τ R hp_r
      by_cases hBA_id : B.absId = A.absId
      · exfalso
        have hBA := eq_of_find?_of_countP_le_one hA huniq hB₀ (beq_iff_eq.mpr hBA_id)
        subst hBA
        obtain ⟨u, σ_new, τ', hnp⟩ := hresolved ℓ τ R ⟨Cr, hCr, hp_r⟩ hbm
        exact hrel.no_pendingProjLoans_of_mem_nestedPairs hnp Cm hCm τ R hp_m
      · have hB_rem : B ∈ (Ω.removeAbs A.absId).abs := List.mem_filter.mpr ⟨hB₀, by simp [bne, hBA_id]⟩
        obtain ⟨Bm, hBm, hidm, hvm⟩ := hrel.abs_vals_inv hB_rem
        obtain ⟨Bp, hBp, hidp, hvp⟩ := hrelProjs.abs_vals_inv hBm
        refine ⟨Bp.removeWaitsOn A.absId, List.mem_map.mpr ⟨Bp, hBp, rfl⟩,
          (hvp.trans hvm) ▸ hbm, ?_⟩
        simp only [RegionAbs.removeWaitsOn, List.mem_filter, bne_iff_ne, ne_eq]
        exact ⟨hwaits_p ▸ hwaits_m ▸ ((hidp.trans hidm) ▸ hBwaits), (hidp.trans hidm).symm ▸ hBA_id⟩
    borrow_ty := fun C' hC' ℓ τ R hp => by
      simp only [State.removeWaitsOnAll, List.mem_map] at hC'
      obtain ⟨Cp, hCp, rfl⟩ := hC'
      obtain ⟨Cm, hCm, _, _, _, hp_m⟩ := hrelProjs.pending_mem_imp hCp rfl hp
      obtain ⟨Cr, hCr, _, _, _, hp_r⟩ := hrel.pending_borrows_imp hCm hp_m
      exact hwf.borrow_ty Cr (List.mem_filter.mp hCr).1 ℓ τ R hp_r
    borrow_loan := fun C' hC' ℓ τ R hp => by
      simp only [State.removeWaitsOnAll, List.mem_map] at hC'
      obtain ⟨Cp, hCp, rfl⟩ := hC'
      obtain ⟨Cm, hCm, _, _, _, hp_m⟩ := hrelProjs.pending_mem_imp hCp rfl hp
      obtain ⟨Cr, hCr, _, _, _, hp_r⟩ := hrel.pending_borrows_imp hCm hp_m
      have hlm := hrelProjs.preserves_containsLoanMut (hrel.preserves_containsLoanMut
        (hrem_lm ℓ (hwf.borrow_loan Cr (List.mem_filter.mp hCr).1 ℓ τ R hp_r)))
      rcases hlm with ⟨id, v, hid, hc⟩ | ⟨B, hB, hc⟩
      · exact .inl ⟨id, v, hid, hc⟩
      · exact .inr ⟨B.removeWaitsOn A.absId, List.mem_map.mpr ⟨B, hB, rfl⟩, hc⟩
  }

private theorem State.update_preserves_abs_projs {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    ∀ B' ∈ Ω'.abs, ∃ B ∈ Ω.abs, B.absId = B'.absId ∧ B.waitsOn = B'.waitsOn ∧ B.projs = B'.projs := by
  induction h generalizing Ω Ω' w with
  | id => cases hupd; exact fun B hB => ⟨B, hB, rfl, rfl, rfl⟩
  | abs absId idx =>
    dsimp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => rw [hfind] at hupd; cases hupd
    | some A =>
      rw [hfind] at hupd
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd
        subst hupd
        intro B' hB'
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        exact ⟨B, hB, by split <;> rfl, by split <;> rfl, by split <;> rfl⟩
      · simp only [hlt, ↓reduceIte] at hupd; cases hupd
  | step h' δ ih =>
    cases δ <;>
    (cases hl : Ω.lookup h' with
     | none => simp [State.update, hl] at hupd
     | some v =>
       cases v <;> simp [State.update, hl] at hupd
       exact ih hupd)

theorem ReorgITreeM.splitPendingMutBorrow_preserves_pendingProjWF {E : LeanDev.ITree.Effect} {R : Type}
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole} {pipeId : AbsId} {A_pipe : RegionAbs}
    {ℓ : Loan} {τ_in : Ty} {v_gb : Val} {R_reg : List RegionVar}
    {pre_p suf_p : List AbsProj} {_k : ContITree E R}
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
    (hloanAbs : h_loan.insideAbs = Bool.true)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (_hvalid : v_gb.canSplitPendingMut = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan (splitPendingByTy R_reg v_gb τ_in).1 = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
    (hpending : A_pipe.projs = pre_p ++ [.pendingProjBorrows ℓ τ_in R_reg] ++ suf_p)
    (huniqLoan : h_loan.UniqueAbsIn Ω)
    (huniqPipe : Ω₂.UniqueAbsAt pipeId)
    (hsplitOK : SplitPendingArgOK R_reg v_gb τ_in = Bool.true)
    (hnoOtherPend : ∀ B ∈ Ω₂.abs, ∀ p ∈ (if B.absId == pipeId then pre_p ++ suf_p else B.projs),
      ¬ (p.isPendingProjBorrows = Bool.true ∧
        (p.containsLoan ℓ = Bool.true ∨
          ∃ ℓ' τ' R', AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTy R_reg v_gb τ_in).2.2 ∧
            p.containsLoan ℓ' = Bool.true)))
    (hwf : Ω.PendingProjWF) :
    ((Ω₂.updateAbs pipeId (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
      (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)).updateAbsNoPureShr
      pipeId (A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb)).PendingProjWF := by
  have hdisj : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
    · rw [Hole.insideAbs_append, hnotInAbs] at hloanAbs; cases hloanAbs
    · exact hd
  have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
  have huniq_bor : h_borrow.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
  have huniq₁ : h_loan.UniqueAbsIn Ω₁ := huniqLoan.of_update hupd₁
  have habs₁ : Ω₁.abs = Ω.abs := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd₁
  have hprojs₁₂ := State.update_preserves_abs_projs hupd₂
  have hmem_upd_or_new : ∀ {C' : RegionAbs} {p : AbsProj},
      C' ∈ (Ω₂.updateAbs pipeId (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
        (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)).abs →
      p ∈ C'.projs →
      (∃ C₂ ∈ Ω₂.abs, C₂.absId = C'.absId ∧ C₂.waitsOn = C'.waitsOn ∧ p ∈ C₂.projs ∧
        (if C₂.absId == pipeId then p ∈ pre_p ++ suf_p else True)) ∨
      (C'.absId = pipeId ∧ p ∈ (splitPendingByTy R_reg v_gb τ_in).2.2) := by
    intro C' p hC' hp
    obtain ⟨C₂, hC₂, rfl⟩ := List.mem_map.mp hC'
    by_cases he : (C₂.absId == pipeId) = Bool.true
    · simp only [he, ↓reduceIte] at hp ⊢
      have hCA := eq_of_find?_of_countP_le_one hpipe huniqPipe hC₂ he; subst hCA
      rcases List.mem_append.mp hp with hps | hnew
      · refine .inl ⟨C₂, hC₂, rfl, rfl, ?_, by simp [he, hps]⟩
        rw [hpending]
        rcases List.mem_append.mp hps with h1 | h2
        · exact List.mem_append_left _ (List.mem_append_left _ h1)
        · exact List.mem_append_right _ h2
      · exact .inr ⟨beq_iff_eq.mp he, hnew⟩
    · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hp ⊢
      exact .inl ⟨C₂, hC₂, rfl, rfl, hp, by simp [Bool.eq_false_iff.mpr he]⟩
  have hmem_loan : ∀ {C' : RegionAbs} {p : AbsProj},
      C' ∈ (Ω₂.updateAbs pipeId (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
        (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)).abs →
      p ∈ C'.projs → p.isPendingProjLoans = Bool.true →
      ∃ C₂ ∈ Ω₂.abs, C₂.absId = C'.absId ∧ C₂.waitsOn = C'.waitsOn ∧ p ∈ C₂.projs := by
    intro C' p hC' hp hpl
    rcases hmem_upd_or_new hC' hp with ⟨C₂, hC₂, hid, hw, hp₂, _⟩ | ⟨_, hnew⟩
    · exact ⟨C₂, hC₂, hid, hw, hp₂⟩
    · rw [splitPendingByTy_projs_no_pendingLoans R_reg v_gb τ_in p hnew] at hpl; cases hpl
  have hlm_res : ∀ {ℓ' : Loan}, Ω₂.containsLoanMut ℓ' →
      (Ω₂.updateAbs pipeId (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
        (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)).containsLoanMut ℓ' := by
    rintro ℓ' (⟨id, v, hid, hv⟩ | ⟨B, hB, hc⟩)
    · exact .inl ⟨id, v, hid, hv⟩
    · refine .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
      by_cases he : (B.absId == pipeId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hpipe huniqPipe hB he; subst hBA
        simp only [he, ↓reduceIte, RegionAbs.containsLoanMut] at hc ⊢
        obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
        exact List.any_eq_true.mpr ⟨z, List.mem_append_left _ hz, hzc⟩
      · simp [Bool.eq_false_iff.mpr he, hc]
  have hbase : (Ω₂.updateAbs pipeId (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
      (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)).PendingProjWF := {
    loan_ty := fun C' hC' ℓ' τ' R' hp => by
      obtain ⟨C₂, hC₂, _, _, hp₂⟩ := hmem_loan hC' hp rfl
      obtain ⟨C₀, hC₀, _, _, hp₀⟩ := hprojs₁₂ C₂ hC₂
      exact hwf.loan_ty C₀ (habs₁ ▸ hC₀) ℓ' τ' R' (hp₀ ▸ hp₂)
    loan_borrow := fun C' hC' ℓ' τ' R' hp => by
      obtain ⟨C₂, hC₂, _, hwaits₂, hp₂⟩ := hmem_loan hC' hp rfl
      obtain ⟨C₀, hC₀, _, hwaits₀, hp₀⟩ := hprojs₁₂ C₂ hC₂
      obtain ⟨B₀, hB₀, hbm₀, hBwaits⟩ := hwf.loan_borrow C₀ (habs₁ ▸ hC₀) ℓ' τ' R' (hp₀ ▸ hp₂)
      obtain ⟨B₂, hB₂, hid₂, _, hbm₂⟩ := State.update_preserves_borrowMut_ignored huniq₁ hlook₁
        (by intro h; cases h) (by intro h; cases h) hupd₂ (habs₁ ▸ hB₀) hbm₀
      refine ⟨_, List.mem_map.mpr ⟨B₂, hB₂, rfl⟩, ?_, ?_⟩
      · split
        · rename_i he
          have hBA := eq_of_find?_of_countP_le_one hpipe huniqPipe hB₂ he; subst hBA
          exact List.mem_append_left _ hbm₂
        · exact hbm₂
      · split <;> simpa [hid₂, hwaits₂, hwaits₀] using hBwaits
    borrow_ty := fun C' hC' ℓ' τ' R' hp => by
      rcases hmem_upd_or_new hC' hp with ⟨C₂, hC₂, _, _, hp₂, _⟩ | ⟨_, hnew⟩
      · obtain ⟨C₀, hC₀, _, _, hp₀⟩ := hprojs₁₂ C₂ hC₂
        exact hwf.borrow_ty C₀ (habs₁ ▸ hC₀) ℓ' τ' R' (hp₀ ▸ hp₂)
      · obtain ⟨hb, hf, _⟩ := splitPendingByTy_projs_pendingBorrows_spec R_reg hsplitOK ℓ' τ' R' hnew
        exact ⟨hb, Ty.flatMut_imp_nestedMutShapeOk hf⟩
    borrow_loan := fun C' hC' ℓ' τ' R' hp => by
      rcases hmem_upd_or_new hC' hp with ⟨C₂, hC₂, _, _, hp₂, hcond⟩ | ⟨_, hnew⟩
      · have hne : ℓ' ≠ ℓ := by
          rintro rfl
          have hnop := hnoOtherPend C₂ hC₂ (.pendingProjBorrows ℓ' τ' R')
          by_cases he : (C₂.absId == pipeId) = Bool.true
          · simp only [he, ↓reduceIte] at hcond hnop
            exact hnop hcond ⟨rfl, .inl (beq_self_eq_true ℓ')⟩
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at hnop
            exact hnop hp₂ ⟨rfl, .inl (beq_self_eq_true ℓ')⟩
        have hlm₂ : Ω₂.containsLoanMut ℓ' := by
          by_cases hzero : v_gb.treeSum (nestedFLoanMut ℓ') = 0
          · obtain ⟨C₀, hC₀, _, _, hp₀⟩ := hprojs₁₂ C₂ hC₂
            have hlm₀ := hwf.borrow_loan C₀ (habs₁ ▸ hC₀) ℓ' τ' R' (hp₀ ▸ hp₂)
            have hlm₁ := State.update_preserves_containsLoanMut_of_ne huniq_bor hbor hupd₁
              (by
                have hzero' : (Val.borrowMut ℓ v_gb).treeSum (nestedFLoanMut ℓ') = 0 := by
                  dsimp only [Val.treeSum]; rw [hzero]; rfl
                rw [hzero']; exact Nat.zero_le _) hlm₀
            exact State.update_preserves_containsLoanMut_of_ne huniq₁ hlook₁ hupd₂
              (by
                have hzero' : (Val.loanMut ℓ τ_in).treeSum (nestedFLoanMut ℓ') = 0 := by
                  simp [Val.treeSum, nestedFLoanMut, hne.symm]
                rw [hzero']; exact Nat.zero_le _) hlm₁
          · have hge := splitPendingByTy_fst_treeSum_nestedFLoanMut_ge R_reg v_gb τ_in ℓ'
            have hany := State.AnyValTree.of_lookup (State.lookup_of_update hupd₂)
              (Nat.le_trans (Nat.pos_of_ne_zero hzero) hge)
            rcases hany with ⟨id, v, hid, hv⟩ | ⟨B, hB, z, hz, hzc⟩
            · exact .inl ⟨id, v, hid, (Val.containsLoanMut_iff_treeSum_nestedFLoanMut_pos v ℓ').mpr hv⟩
            · exact .inr ⟨B, hB, List.any_eq_true.mpr
                ⟨z, hz, (Val.containsLoanMut_iff_treeSum_nestedFLoanMut_pos z ℓ').mpr hzc⟩⟩
        exact hlm_res hlm₂
      · obtain ⟨_, _, _, hc⟩ := splitPendingByTy_projs_pendingBorrows_spec R_reg hsplitOK ℓ' τ' R' hnew
        have hpos := Val.containsLoanMut_iff_treeSum_nestedFLoanMut_pos v_gb ℓ' |>.mp hc
        have hge := splitPendingByTy_fst_treeSum_nestedFLoanMut_ge R_reg v_gb τ_in ℓ'
        have hany := State.AnyValTree.of_lookup (State.lookup_of_update hupd₂) (Nat.le_trans hpos hge)
        have hlm₂ : Ω₂.containsLoanMut ℓ' := by
          rcases hany with ⟨id, v, hid, hv⟩ | ⟨B, hB, z, hz, hzc⟩
          · exact .inl ⟨id, v, hid, (Val.containsLoanMut_iff_treeSum_nestedFLoanMut_pos v ℓ').mpr hv⟩
          · exact .inr ⟨B, hB, List.any_eq_true.mpr
              ⟨z, hz, (Val.containsLoanMut_iff_treeSum_nestedFLoanMut_pos z ℓ').mpr hzc⟩⟩
        exact hlm_res hlm₂
  }
  exact hbase.updateAbsNoPureShr _ _

theorem ReorgITreeM.endMutBorrow_preserves_pendingProjWF {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ : Ty} {v : Val}
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan v = some Ω')
    (huniq : h_loan.UniqueAbsIn Ω)
    (hnoPending : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs,
      ¬ (p.isPendingProjBorrows = Bool.true ∧ p.containsLoan ℓ = Bool.true))
    (hwf : Ω.PendingProjWF) : Ω'.PendingProjWF := by
  have hdisj : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
    · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
      · rw [State.lookup_append hbor, Val.lookup_prepend] at hloan
        cases δ <;> try (simp [Val.lookup] at hloan)
        have hc := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hloan)
        simp [Val.canEndMutBor] at hc
    · exact hd
  have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
  have huniq_bor : h_borrow.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
  have huniq₁ : h_loan.UniqueAbsIn Ω₁ := huniq.of_update hupd₁
  have habs₁ : Ω₁.abs = Ω.abs := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd₁
  have hprojs₁₂ := State.update_preserves_abs_projs hupd₂
  refine {
    loan_ty := fun C' hC' ℓ' τ' R' hp => by
      obtain ⟨C₀, hC₀, _, _, hp₀⟩ := hprojs₁₂ C' hC'
      exact hwf.loan_ty C₀ (habs₁ ▸ hC₀) ℓ' τ' R' (hp₀ ▸ hp)
    loan_borrow := fun C' hC' ℓ' τ' R' hp => by
      obtain ⟨C₀, hC₀, _, hwaits₀, hp₀⟩ := hprojs₁₂ C' hC'
      obtain ⟨B₀, hB₀, hbm₀, hBwaits⟩ := hwf.loan_borrow C₀ (habs₁ ▸ hC₀) ℓ' τ' R' (hp₀ ▸ hp)
      obtain ⟨B', hB', hid', _, hbm'⟩ := State.update_preserves_borrowMut_ignored huniq₁ hlook₁
        (by intro h; cases h) (by intro h; cases h) hupd₂ (habs₁ ▸ hB₀) hbm₀
      exact ⟨B', hB', hbm', hid' ▸ hwaits₀ ▸ hBwaits⟩
    borrow_ty := fun C' hC' ℓ' τ' R' hp => by
      obtain ⟨C₀, hC₀, _, _, hp₀⟩ := hprojs₁₂ C' hC'
      exact hwf.borrow_ty C₀ (habs₁ ▸ hC₀) ℓ' τ' R' (hp₀ ▸ hp)
    borrow_loan := fun C' hC' ℓ' τ' R' hp => by
      obtain ⟨C₀, hC₀, _, _, hp₀⟩ := hprojs₁₂ C' hC'
      have hne : ℓ' ≠ ℓ := fun he => by
        subst he
        exact hnoPending C₀ (habs₁ ▸ hC₀) (.pendingProjBorrows ℓ' τ' R') (hp₀ ▸ hp)
          ⟨rfl, beq_self_eq_true ℓ'⟩
      have hlm₀ := hwf.borrow_loan C₀ (habs₁ ▸ hC₀) ℓ' τ' R' (hp₀ ▸ hp)
      have hlm₁ := State.update_preserves_containsLoanMut_of_ne huniq_bor hbor hupd₁
        (by
          have hzero : (Val.borrowMut ℓ v).treeSum (nestedFLoanMut ℓ') = 0 := by
            dsimp only [Val.treeSum]; rw [Val.treeSum_fLoanMut_eq_zero_of_canEndMutBor hvalid ℓ']; rfl
          rw [hzero]; exact Nat.zero_le _) hlm₀
      exact State.update_preserves_containsLoanMut_of_ne huniq₁ hlook₁ hupd₂
        (by
          have hzero : (Val.loanMut ℓ τ).treeSum (nestedFLoanMut ℓ') = 0 := by
            simp [Val.treeSum, nestedFLoanMut, hne.symm]
          rw [hzero]; exact Nat.zero_le _) hlm₁
  }

theorem StateRelITree.clearAbs_preserves_pendingProjWF {Ω_l : State} {A : RegionAbs}
    (hA : Ω_l.findAbs? A.absId = some A) (hempty : A.vals = [] ∧ A.projs = [])
    (hnoWaiter : ∀ C ∈ Ω_l.abs, A.absId ∉ C.waitsOn)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hwf : Ω_l.PendingProjWF) : (Ω_l.removeAbs A.absId).PendingProjWF where
  loan_ty := fun C hC => hwf.loan_ty C (List.mem_filter.mp hC).1
  loan_borrow := fun C hC ℓ τ R hp => by
    have hC₀ := (List.mem_filter.mp hC).1
    obtain ⟨B, hB, hbm, hBwaits⟩ := hwf.loan_borrow C hC₀ ℓ τ R hp
    have hne : B.absId ≠ A.absId := fun he => hnoWaiter C hC₀ (he ▸ hBwaits)
    exact ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, hne]⟩, hbm, hBwaits⟩
  borrow_ty := fun C hC => hwf.borrow_ty C (List.mem_filter.mp hC).1
  borrow_loan := fun C hC ℓ τ R hp => by
    rcases hwf.borrow_loan C (List.mem_filter.mp hC).1 ℓ τ R hp with ⟨id, v, hid, hv⟩ | ⟨B, hB, hc⟩
    · exact .inl ⟨id, v, hid, hv⟩
    · by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
        simp [RegionAbs.containsLoanMut, hempty.1] at hc
      · exact .inr ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr he]⟩, hc⟩

private theorem MergeAbs.mem_projs_imp {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A)
    {p : AbsProj} (hp : p ∈ A.projs) : p ∈ A₀.projs ∨ p ∈ A₁.projs := by
  induction hm with
  | union => exact List.mem_append.mp hp
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih => exact ih hp
  | projCancel h₀ h₁ _ _ _ ih =>
    rcases ih hp with hm₀ | hm₁
    · rw [h₀]
      rcases List.mem_append.mp hm₀ with ha | hb
      · exact .inl (List.mem_append_left _ (List.mem_append_left _ ha))
      · exact .inl (List.mem_append_right _ hb)
    · rw [h₁]
      rcases List.mem_append.mp hm₁ with ha | hb
      · exact .inr (List.mem_append_left _ (List.mem_append_left _ ha))
      · exact .inr (List.mem_append_right _ hb)

private theorem MergeAbs.mem_waitsOn_mpr {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A)
    {w : AbsId} (hw : w ∈ A₀.waitsOn ∨ w ∈ A₁.waitsOn)
    (hne₀ : w ≠ A₀.absId) (hne₁ : w ≠ A₁.absId) (hneA : w ≠ A.absId) :
    w ∈ A.waitsOn := by
  induction hm with
  | union _ _ _ _ =>
    simp only [mem_dedupAbsIdsAux, List.mem_filter, List.mem_append, Bool.and_eq_true,
      bne_iff_ne, ne_eq, List.not_mem_nil, not_false_eq_true, and_true]
    exact ⟨hw, ⟨hne₀, hne₁⟩, hneA⟩
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih | projCancel _ _ _ _ _ ih =>
    exact ih hw hne₀ hne₁ hneA

theorem StateRelITree.mergeAbs_preserves_pendingProjWF {Ω_l : State} {A₀ A₁ A : RegionAbs}
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hm : MergeAbs A₀ A₁ A)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoWaiter : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
      A₀.absId ∉ C.waitsOn ∧ A₁.absId ∉ C.waitsOn)
    (hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
      (A₀.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true) →
      A.containsLoanMut ℓ = Bool.true)
    (hwf : Ω_l.PendingProjWF) (hwf_waits : Ω_l.WaitsOnWF) :
    (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).PendingProjWF := by
  have hA₀m := List.mem_of_find?_eq_some hA₀
  have hA₁m := List.mem_of_find?_eq_some hA₁
  have hdisj := hm.waitsOn_disjoint
  exact {
    loan_ty := fun C hC ℓ τ R hp => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC_rem | rfl
      · exact hwf.loan_ty C (List.mem_filter.mp (List.mem_filter.mp hC_rem).1).1 ℓ τ R hp
      · rcases hm.mem_projs_imp hp with hp₀ | hp₁
        · exact hwf.loan_ty A₀ hA₀m ℓ τ R hp₀
        · exact hwf.loan_ty A₁ hA₁m ℓ τ R hp₁
    loan_borrow := fun C hC ℓ τ R hp => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC_rem | rfl
      · simp only [State.removeAbs, List.mem_filter, bne_iff_ne, ne_eq] at hC_rem
        rcases hC_rem with ⟨⟨hC₀, hne₀⟩, hne₁⟩
        obtain ⟨B, hB, hbm, hBwaits⟩ := hwf.loan_borrow C hC₀ ℓ τ R hp
        have hnw := hnoWaiter C hC₀ hne₀ hne₁
        have hw₀ : B.absId ≠ A₀.absId := fun he => hnw.1 (he ▸ hBwaits)
        have hw₁ : B.absId ≠ A₁.absId := fun he => hnw.2 (he ▸ hBwaits)
        exact ⟨B, List.mem_append_left _ (List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨hB, by simp [bne, hw₀]⟩, by simp [bne, hw₁]⟩), hbm, hBwaits⟩
      · have hsolve : ∀ {A_i : RegionAbs}, A_i ∈ Ω_l.abs →
            A₀.absId ∉ A_i.waitsOn → A₁.absId ∉ A_i.waitsOn →
            (A_i.waitsOn ⊆ A₀.waitsOn ∨ A_i.waitsOn ⊆ A₁.waitsOn) →
            AbsProj.pendingProjLoans ℓ τ R ∈ A_i.projs →
            ∃ B ∈ (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs C).abs,
              Val.borrowMut ℓ (.ignored τ) ∈ B.vals ∧ B.absId ∈ C.waitsOn := by
          intro A_i hA_im hn0 hn1 hsub hp_i
          obtain ⟨B, hB, hbm, hBw⟩ := hwf.loan_borrow A_i hA_im ℓ τ R hp_i
          have hw0 : B.absId ≠ A₀.absId := fun he => hn0 (he ▸ hBw)
          have hw1 : B.absId ≠ A₁.absId := fun he => hn1 (he ▸ hBw)
          have hB_rem : B ∈ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs :=
            List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hB, by simp [bne, hw0]⟩, by simp [bne, hw1]⟩
          have hwA : B.absId ≠ C.absId := fun he => hfreshAbs ⟨B, hB_rem, he⟩
          refine ⟨B, List.mem_append_left _ hB_rem, hbm, hm.mem_waitsOn_mpr ?_ hw0 hw1 hwA⟩
          rcases hsub with hs₀ | hs₁
          · exact .inl (hs₀ hBw)
          · exact .inr (hs₁ hBw)
        rcases hm.mem_projs_imp hp with hp₀ | hp₁
        · exact hsolve hA₀m (hwf_waits.irrefl A₀ hA₀m) hdisj.2 (.inl fun _ h => h) hp₀
        · exact hsolve hA₁m hdisj.1 (hwf_waits.irrefl A₁ hA₁m) (.inr fun _ h => h) hp₁
    borrow_ty := fun C hC ℓ τ R hp => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC_rem | rfl
      · exact hwf.borrow_ty C (List.mem_filter.mp (List.mem_filter.mp hC_rem).1).1 ℓ τ R hp
      · rcases hm.mem_projs_imp hp with hp₀ | hp₁
        · exact hwf.borrow_ty A₀ hA₀m ℓ τ R hp₀
        · exact hwf.borrow_ty A₁ hA₁m ℓ τ R hp₁
    borrow_loan := fun C hC ℓ τ R hp => by
      have hpend_orig : ∃ C₀ ∈ Ω_l.abs, AbsProj.pendingProjBorrows ℓ τ R ∈ C₀.projs := by
        simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
        rcases hC with hC_rem | rfl
        · exact ⟨C, (List.mem_filter.mp (List.mem_filter.mp hC_rem).1).1, hp⟩
        · rcases hm.mem_projs_imp hp with hp₀ | hp₁
          · exact ⟨A₀, hA₀m, hp₀⟩
          · exact ⟨A₁, hA₁m, hp₁⟩
      obtain ⟨C₀, hC₀, hp₀⟩ := hpend_orig
      rcases hwf.borrow_loan C₀ hC₀ ℓ τ R hp₀ with ⟨id, v, hid, hv⟩ | ⟨B, hB, hc⟩
      · exact .inl ⟨id, v, hid, hv⟩
      · by_cases h0 : (B.absId == A₀.absId) = Bool.true
        · have hBA := eq_of_find?_of_countP_le_one hA₀ huniq₀ hB h0; subst hBA
          exact .inr ⟨A, List.mem_append_right _ List.mem_cons_self,
            hnoCancelLoan ℓ τ R ⟨C₀, hC₀, hp₀⟩ (.inl hc)⟩
        · by_cases h1 : (B.absId == A₁.absId) = Bool.true
          · have hBA := eq_of_find?_of_countP_le_one hA₁ huniq₁ hB h1; subst hBA
            exact .inr ⟨A, List.mem_append_right _ List.mem_cons_self,
              hnoCancelLoan ℓ τ R ⟨C₀, hC₀, hp₀⟩ (.inr hc)⟩
          · exact .inr ⟨B, List.mem_append_left _ (List.mem_filter.mpr
              ⟨List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr h0]⟩,
                by simp [bne, Bool.eq_false_iff.mpr h1]⟩), hc⟩
  }

theorem StateRelITree.mergeAbsWaits_preserves_pendingProjWF {Ω_l : State} {A₀ A₁ A : RegionAbs}
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hm : MergeAbs A₀ A₁ A)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoCancelBorrow : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
      (Val.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ Val.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
      Val.borrowMut ℓ (.ignored τ) ∈ A.vals)
    (hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
      (A₀.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true) →
      A.containsLoanMut ℓ = Bool.true)
    (hwf : Ω_l.PendingProjWF) (hwf_waits : Ω_l.WaitsOnWF) :
    (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A.absId A₀.absId).rewriteWaitsOnAll
      A.absId A₁.absId).pushAbs A).PendingProjWF := by
  have hA₀m := List.mem_of_find?_eq_some hA₀
  have hA₁m := List.mem_of_find?_eq_some hA₁
  have hdisj := hm.waitsOn_disjoint
  exact {
    loan_ty := fun C hC ℓ τ R hp => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC_rem | rfl
      · simp only [State.rewriteWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter] at hC_rem
        obtain ⟨C₁, ⟨C₀, ⟨⟨hC₀, _⟩, _⟩, rfl⟩, rfl⟩ := hC_rem
        exact hwf.loan_ty C₀ hC₀ ℓ τ R hp
      · rcases hm.mem_projs_imp hp with hp₀ | hp₁
        · exact hwf.loan_ty A₀ hA₀m ℓ τ R hp₀
        · exact hwf.loan_ty A₁ hA₁m ℓ τ R hp₁
    loan_borrow := fun C hC ℓ τ R hp => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC_rem | rfl
      · simp only [State.rewriteWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter,
          bne_iff_ne, ne_eq] at hC_rem
        obtain ⟨C₁, ⟨C₀, ⟨⟨hC₀, _⟩, _⟩, rfl⟩, rfl⟩ := hC_rem
        obtain ⟨B, hB, hbm, hBw⟩ := hwf.loan_borrow C₀ hC₀ ℓ τ R hp
        by_cases h0 : (B.absId == A₀.absId) = Bool.true
        · have hBA_id : B.absId = A₀.absId := beq_iff_eq.mp h0
          have hBA := eq_of_find?_of_countP_le_one hA₀ huniq₀ hB h0
          refine ⟨A, List.mem_append_right _ List.mem_cons_self,
            hnoCancelBorrow ℓ τ R ⟨C₀, hC₀, hp⟩ (.inl (hBA ▸ hbm)), ?_⟩
          simp only [RegionAbs.rewriteWaitsOn, List.mem_map]
          refine ⟨_, ⟨A₀.absId, hBA_id ▸ hBw, rfl⟩, ?_⟩
          simp only [beq_self_eq_true, ↓reduceIte]; split <;> rfl
        · by_cases h1 : (B.absId == A₁.absId) = Bool.true
          · have hBA_id : B.absId = A₁.absId := beq_iff_eq.mp h1
            have hBA := eq_of_find?_of_countP_le_one hA₁ huniq₁ hB h1
            refine ⟨A, List.mem_append_right _ List.mem_cons_self,
              hnoCancelBorrow ℓ τ R ⟨C₀, hC₀, hp⟩ (.inr (hBA ▸ hbm)), ?_⟩
            by_cases h01 : A₁.absId = A₀.absId
            · simp only [RegionAbs.rewriteWaitsOn, List.mem_map]
              refine ⟨_, ⟨B.absId, hBw, rfl⟩, ?_⟩
              simp [hBA_id, h01]
            · simp only [RegionAbs.rewriteWaitsOn, List.mem_map]
              refine ⟨_, ⟨B.absId, hBw, rfl⟩, ?_⟩
              simp [hBA_id, h01]
          · refine ⟨(B.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId,
              List.mem_append_left _ (List.mem_map.mpr
                ⟨B.rewriteWaitsOn A.absId A₀.absId, List.mem_map.mpr
                  ⟨B, List.mem_filter.mpr ⟨List.mem_filter.mpr
                    ⟨hB, by simp [bne, Bool.eq_false_iff.mpr h0]⟩,
                    by simp [bne, Bool.eq_false_iff.mpr h1]⟩, rfl⟩, rfl⟩), hbm, ?_⟩
            simp only [RegionAbs.rewriteWaitsOn, List.mem_map]
            refine ⟨_, ⟨B.absId, hBw, rfl⟩, ?_⟩
            simp only [Bool.eq_false_iff.mpr h0, Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
      · have hsolve : ∀ {A_i : RegionAbs}, A_i ∈ Ω_l.abs →
            A₀.absId ∉ A_i.waitsOn → A₁.absId ∉ A_i.waitsOn →
            (A_i.waitsOn ⊆ A₀.waitsOn ∨ A_i.waitsOn ⊆ A₁.waitsOn) →
            AbsProj.pendingProjLoans ℓ τ R ∈ A_i.projs →
            ∃ B ∈ (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll
                C.absId A₀.absId).rewriteWaitsOnAll C.absId A₁.absId).pushAbs C).abs,
              Val.borrowMut ℓ (.ignored τ) ∈ B.vals ∧ B.absId ∈ C.waitsOn := by
          intro A_i hA_im hn0 hn1 hsub hp_i
          obtain ⟨B, hB, hbm, hBw⟩ := hwf.loan_borrow A_i hA_im ℓ τ R hp_i
          have hw0 : B.absId ≠ A₀.absId := fun he => hn0 (he ▸ hBw)
          have hw1 : B.absId ≠ A₁.absId := fun he => hn1 (he ▸ hBw)
          have hB_rem : B ∈ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs :=
            List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hB, by simp [bne, hw0]⟩, by simp [bne, hw1]⟩
          have hwA : B.absId ≠ C.absId := fun he => hfreshAbs ⟨B, hB_rem, he⟩
          refine ⟨(B.rewriteWaitsOn C.absId A₀.absId).rewriteWaitsOn C.absId A₁.absId,
            List.mem_append_left _ (List.mem_map.mpr
              ⟨B.rewriteWaitsOn C.absId A₀.absId, List.mem_map.mpr ⟨B, hB_rem, rfl⟩, rfl⟩),
            hbm, hm.mem_waitsOn_mpr ?_ hw0 hw1 hwA⟩
          rcases hsub with hs₀ | hs₁
          · exact .inl (hs₀ hBw)
          · exact .inr (hs₁ hBw)
        rcases hm.mem_projs_imp hp with hp₀ | hp₁
        · exact hsolve hA₀m (hwf_waits.irrefl A₀ hA₀m) hdisj.2 (.inl fun _ h => h) hp₀
        · exact hsolve hA₁m hdisj.1 (hwf_waits.irrefl A₁ hA₁m) (.inr fun _ h => h) hp₁
    borrow_ty := fun C hC ℓ τ R hp => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC_rem | rfl
      · simp only [State.rewriteWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter] at hC_rem
        obtain ⟨C₁, ⟨C₀, ⟨⟨hC₀, _⟩, _⟩, rfl⟩, rfl⟩ := hC_rem
        exact hwf.borrow_ty C₀ hC₀ ℓ τ R hp
      · rcases hm.mem_projs_imp hp with hp₀ | hp₁
        · exact hwf.borrow_ty A₀ hA₀m ℓ τ R hp₀
        · exact hwf.borrow_ty A₁ hA₁m ℓ τ R hp₁
    borrow_loan := fun C hC ℓ τ R hp => by
      have hpend_orig : ∃ C₀ ∈ Ω_l.abs, AbsProj.pendingProjBorrows ℓ τ R ∈ C₀.projs := by
        simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
        rcases hC with hC_rem | rfl
        · simp only [State.rewriteWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter] at hC_rem
          obtain ⟨C₁, ⟨C₀, ⟨⟨hC₀, _⟩, _⟩, rfl⟩, rfl⟩ := hC_rem
          exact ⟨C₀, hC₀, hp⟩
        · rcases hm.mem_projs_imp hp with hp₀ | hp₁
          · exact ⟨A₀, hA₀m, hp₀⟩
          · exact ⟨A₁, hA₁m, hp₁⟩
      obtain ⟨C₀, hC₀, hp₀⟩ := hpend_orig
      rcases hwf.borrow_loan C₀ hC₀ ℓ τ R hp₀ with ⟨id, v, hid, hv⟩ | ⟨B, hB, hc⟩
      · exact .inl ⟨id, v, hid, hv⟩
      · by_cases h0 : (B.absId == A₀.absId) = Bool.true
        · have hBA := eq_of_find?_of_countP_le_one hA₀ huniq₀ hB h0; subst hBA
          exact .inr ⟨A, List.mem_append_right _ List.mem_cons_self,
            hnoCancelLoan ℓ τ R ⟨C₀, hC₀, hp₀⟩ (.inl hc)⟩
        · by_cases h1 : (B.absId == A₁.absId) = Bool.true
          · have hBA := eq_of_find?_of_countP_le_one hA₁ huniq₁ hB h1; subst hBA
            exact .inr ⟨A, List.mem_append_right _ List.mem_cons_self,
              hnoCancelLoan ℓ τ R ⟨C₀, hC₀, hp₀⟩ (.inr hc)⟩
          · exact .inr ⟨(B.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId,
              List.mem_append_left _ (List.mem_map.mpr
                ⟨B.rewriteWaitsOn A.absId A₀.absId, List.mem_map.mpr
                  ⟨B, List.mem_filter.mpr ⟨List.mem_filter.mpr
                    ⟨hB, by simp [bne, Bool.eq_false_iff.mpr h0]⟩,
                    by simp [bne, Bool.eq_false_iff.mpr h1]⟩, rfl⟩, rfl⟩), hc⟩
  }

theorem StateRelITree.mergeParentChildWaits_preserves_pendingProjWF {Ω_l : State}
    {A₀ A₁ A' : RegionAbs}
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = Bool.false)
    (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = Bool.false)
    (hm : MergeAbs { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A')
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hnoOtherWaiter₁ : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
      A₁.absId ∉ C.waitsOn)
    (hnoCancelBorrow : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
      (Val.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ Val.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
      Val.borrowMut ℓ (.ignored τ) ∈ A'.vals)
    (hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
      (A₀.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true) →
      A'.containsLoanMut ℓ = Bool.true)
    (hwf : Ω_l.PendingProjWF) :
    (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll
      A'.absId A₁.absId).pushAbs { A' with edgeOutTys := A₀.edgeOutTys }).PendingProjWF := by
  have hA₀m := List.mem_of_find?_eq_some hA₀
  have hA₁m := List.mem_of_find?_eq_some hA₁
  have hnpA' : ∀ p ∈ A'.projs, p.isPending = Bool.false := fun p hp => by
    rcases hm.mem_projs_imp hp with hp₀ | hp₁
    · exact hnoPending₀ p hp₀
    · exact hnoPending₁ p hp₁
  exact {
    loan_ty := fun C hC ℓ τ R hp => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC_rem | rfl
      · simp only [State.rewriteWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter] at hC_rem
        obtain ⟨C₁, ⟨C₀, ⟨⟨hC₀, _⟩, _⟩, rfl⟩, rfl⟩ := hC_rem
        exact hwf.loan_ty C₀ hC₀ ℓ τ R hp
      · have := hnpA' _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
    loan_borrow := fun C hC ℓ τ R hp => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC_rem | rfl
      · simp only [State.rewriteWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter,
          bne_iff_ne, ne_eq] at hC_rem
        obtain ⟨C₁, ⟨C₀, ⟨⟨hC₀, hne₀⟩, hne₁⟩, rfl⟩, rfl⟩ := hC_rem
        obtain ⟨B, hB, hbm, hBw⟩ := hwf.loan_borrow C₀ hC₀ ℓ τ R hp
        by_cases h0 : (B.absId == A₀.absId) = Bool.true
        · have hBA_id : B.absId = A₀.absId := beq_iff_eq.mp h0
          have hBA := eq_of_find?_of_countP_le_one hA₀ huniq₀ hB h0
          refine ⟨{ A' with edgeOutTys := A₀.edgeOutTys },
            List.mem_append_right _ List.mem_cons_self,
            hnoCancelBorrow ℓ τ R ⟨C₀, hC₀, hp⟩ (.inl (hBA ▸ hbm)), ?_⟩
          simp only [RegionAbs.rewriteWaitsOn, List.mem_map]
          exact ⟨A'.absId, ⟨A₀.absId, hBA_id ▸ hBw, by simp⟩, by split <;> rfl⟩
        · have hne_B1 : B.absId ≠ A₁.absId := fun he =>
            hnoOtherWaiter₁ C₀ hC₀ hne₀ hne₁ (he ▸ hBw)
          have h1 : (B.absId == A₁.absId) = Bool.false := beq_false_of_ne hne_B1
          refine ⟨(B.rewriteWaitsOn A'.absId A₀.absId).rewriteWaitsOn A'.absId A₁.absId,
            List.mem_append_left _ (List.mem_map.mpr
              ⟨B.rewriteWaitsOn A'.absId A₀.absId, List.mem_map.mpr
                ⟨B, List.mem_filter.mpr ⟨List.mem_filter.mpr
                  ⟨hB, by simp [bne, Bool.eq_false_iff.mpr h0]⟩,
                  by simp [bne, h1]⟩, rfl⟩, rfl⟩), hbm, ?_⟩
          simp only [RegionAbs.rewriteWaitsOn, List.mem_map]
          exact ⟨B.absId, ⟨B.absId, hBw, by simp [Bool.eq_false_iff.mpr h0]⟩, by simp [h1]⟩
      · have := hnpA' _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
    borrow_ty := fun C hC ℓ τ R hp => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC_rem | rfl
      · simp only [State.rewriteWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter] at hC_rem
        obtain ⟨C₁, ⟨C₀, ⟨⟨hC₀, _⟩, _⟩, rfl⟩, rfl⟩ := hC_rem
        exact hwf.borrow_ty C₀ hC₀ ℓ τ R hp
      · have := hnpA' _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
    borrow_loan := fun C hC ℓ τ R hp => by
      have hpend_orig : ∃ C₀ ∈ Ω_l.abs, AbsProj.pendingProjBorrows ℓ τ R ∈ C₀.projs := by
        simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
        rcases hC with hC_rem | rfl
        · simp only [State.rewriteWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter] at hC_rem
          obtain ⟨C₁, ⟨C₀, ⟨⟨hC₀, _⟩, _⟩, rfl⟩, rfl⟩ := hC_rem
          exact ⟨C₀, hC₀, hp⟩
        · have := hnpA' _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
      obtain ⟨C₀, hC₀, hp₀⟩ := hpend_orig
      rcases hwf.borrow_loan C₀ hC₀ ℓ τ R hp₀ with ⟨id, v, hid, hv⟩ | ⟨B, hB, hc⟩
      · exact .inl ⟨id, v, hid, hv⟩
      · by_cases h0 : (B.absId == A₀.absId) = Bool.true
        · have hBA := eq_of_find?_of_countP_le_one hA₀ huniq₀ hB h0
          rw [hBA] at hc
          exact .inr ⟨{ A' with edgeOutTys := A₀.edgeOutTys },
            List.mem_append_right _ List.mem_cons_self,
            hnoCancelLoan ℓ τ R ⟨C₀, hC₀, hp₀⟩ (.inl hc)⟩
        · by_cases h1 : (B.absId == A₁.absId) = Bool.true
          · have hBA := eq_of_find?_of_countP_le_one hA₁ huniq₁ hB h1
            rw [hBA] at hc
            exact .inr ⟨{ A' with edgeOutTys := A₀.edgeOutTys },
              List.mem_append_right _ List.mem_cons_self,
              hnoCancelLoan ℓ τ R ⟨C₀, hC₀, hp₀⟩ (.inr hc)⟩
          · exact .inr ⟨(B.rewriteWaitsOn A'.absId A₀.absId).rewriteWaitsOn A'.absId A₁.absId,
              List.mem_append_left _ (List.mem_map.mpr
                ⟨B.rewriteWaitsOn A'.absId A₀.absId, List.mem_map.mpr
                  ⟨B, List.mem_filter.mpr ⟨List.mem_filter.mpr
                    ⟨hB, by simp [bne, Bool.eq_false_iff.mpr h0]⟩,
                    by simp [bne, Bool.eq_false_iff.mpr h1]⟩, rfl⟩, rfl⟩), hc⟩
  }

private def Val.nestedCountLoanMut (ℓ : Loan) : Val → Nat
  | .loanMut ℓ' _ => if ℓ == ℓ' then 1 else 0
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => 0
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.nestedCountLoanMut ℓ
  | .pair v₀ v₁ => v₀.nestedCountLoanMut ℓ + v₁.nestedCountLoanMut ℓ

private theorem valHoleAdditive_nestedCountLoanMut (ℓ : Loan) : ValHoleAdditive (Val.nestedCountLoanMut ℓ) where
  pair_add _ _ := rfl
  left_eq _ _ := rfl
  right_eq _ _ := rfl
  borrowMut_ge _ _ := Nat.le_refl _
  borrowMut_diff _ _ _ := by simp [Val.nestedCountLoanMut]; omega
  loanShr_ge _ _ := Nat.le_refl _
  loanShr_diff _ _ _ := by simp [Val.nestedCountLoanMut]; omega

private theorem Val.containsLoanMut_iff_nestedCountLoanMut_pos {v : Val} {ℓ : Loan} :
    v.containsLoanMut ℓ = Bool.true ↔ 1 ≤ v.nestedCountLoanMut ℓ := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.containsLoanMut, Val.nestedCountLoanMut]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.containsLoanMut, Val.nestedCountLoanMut] using ih
  | loanMut ℓ' _ =>
    simp only [Val.containsLoanMut, Val.nestedCountLoanMut, beq_iff_eq]
    split <;> simp_all [eq_comm]
  | pair a b iha ihb =>
    rw [Val.containsLoanMut, Bool.or_eq_true, iha, ihb, Val.nestedCountLoanMut]
    omega

private theorem Val.hasNoLoansOrBorrows_containsLoanMut_false {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) :
    v.containsLoanMut ℓ = Bool.false := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoanMut]

private theorem Val.isPlainVal_containsLoanMut_false {v : Val}
    (h : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.containsLoanMut ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsLoanMut]

private theorem ToAbs.containsLoanMut {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) {ℓ : Loan} (hc : v.containsLoanMut ℓ = Bool.true) :
    ∃ A ∈ As, A.containsLoanMut ℓ = Bool.true := by
  induction hto with
  | empty hno => rw [Val.hasNoLoansOrBorrows_containsLoanMut_false hno ℓ] at hc; cases hc
  | plain _ _ hpl => rw [Val.isPlainVal_containsLoanMut_false hpl ℓ] at hc; cases hc
  | sharedBorrow _ _ _ _ | symB _ _ _ _ _ _ => simp [Val.containsLoanMut] at hc
  | sharedLoan _ _ _ _ =>
    exact ⟨_, List.mem_cons_self, by simpa [RegionAbs.containsLoanMut, Val.containsLoanMut] using hc⟩
  | mutLoan _ _ _ _ =>
    exact ⟨_, List.mem_cons_self, by simpa [RegionAbs.containsLoanMut, Val.containsLoanMut] using hc⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hc
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsLoanMut, Bool.or_eq_true] at hc
    rcases hc with h₀ | h₁
    · obtain ⟨A, hA, hcA⟩ := ih₀ h₀; exact ⟨A, List.mem_append_left _ hA, hcA⟩
    · obtain ⟨A, hA, hcA⟩ := ih₁ h₁; exact ⟨A, List.mem_append_right _ hA, hcA⟩
  | mutBorrow _ _ _ _ _ _ _ _ ih =>
    simp only [Val.containsLoanMut] at hc
    obtain ⟨A, hA, hcA⟩ := ih hc
    simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hcA
    obtain ⟨z, hz, hzc⟩ := hcA
    exact ⟨_, List.mem_cons_self, List.any_eq_true.mpr
      ⟨z, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨A, hA, hz⟩), hzc⟩⟩

theorem StateRelITree.joinNestedMutBor_preserves_pendingProjWF
    {Ω_l Ω_mid : State} {h : Hole} {ℓ₀ ℓ_pp : Loan} {v₀ : Val} {σ_pp : SymId} {τ_in : Ty}
    {id_outer id_pipe id_main : AbsId} {regions_outer : List RegionVar} {As : List RegionAbs}
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v₀))
    (hbor : τ_in.hasBorrows = Bool.true) (hflat : τ_in.flatMut = Bool.true)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω_l.update h (.borrowMut ℓ_pp (.symB σ_pp τ_in)) = some Ω_mid)
    (htoAbs : ToAbs v₀ As)
    (huniq : h.UniqueAbsIn Ω_l)
    (hwf : Ω_l.PendingProjWF) :
    (((Ω_mid.pushAbs
      { absId := id_outer, regions := regions_outer,
        vals := [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in],
        projs := [], waitsOn := [], edgeOutTys := [(id_pipe, [])] }).pushAbs
      { absId := id_pipe, regions := τ_in.distinctRegions, vals := [],
        projs := τ_in.distinctRegions.map (fun r => .pendingProjLoans ℓ₀ τ_in [r]) ++
                 τ_in.distinctRegions.map (fun r => .pendingProjBorrows ℓ_pp τ_in [r]),
        waitsOn := [id_outer], edgeOutTys := [(id_main, [])] }).pushAbs
      { absId := id_main, regions := τ_in.distinctRegions,
        vals := As.flatMap RegionAbs.vals,
        projs := As.flatMap RegionAbs.projs ++ τ_in.distinctRegions.map (fun r => .projLoans σ_pp τ_in [r]),
        waitsOn := [id_pipe] }).PendingProjWF := by
  have habs_mid : Ω_mid.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd
  let Ω_res :=
    (((Ω_mid.pushAbs
      { absId := id_outer, regions := regions_outer,
        vals := [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in],
        projs := [], waitsOn := [], edgeOutTys := [(id_pipe, [])] }).pushAbs
      { absId := id_pipe, regions := τ_in.distinctRegions, vals := [],
        projs := τ_in.distinctRegions.map (fun r => .pendingProjLoans ℓ₀ τ_in [r]) ++
                 τ_in.distinctRegions.map (fun r => .pendingProjBorrows ℓ_pp τ_in [r]),
        waitsOn := [id_outer], edgeOutTys := [(id_main, [])] }).pushAbs
      { absId := id_main, regions := τ_in.distinctRegions,
        vals := As.flatMap RegionAbs.vals,
        projs := As.flatMap RegionAbs.projs ++ τ_in.distinctRegions.map (fun r => .projLoans σ_pp τ_in [r]),
        waitsOn := [id_pipe] })
  have hkeep_lm : ∀ {ℓ'}, Ω_l.containsLoanMut ℓ' → Ω_res.containsLoanMut ℓ' := fun {ℓ'} hlm => by
    have hpush_mid : Ω_mid.containsLoanMut ℓ' → Ω_res.containsLoanMut ℓ' := by
      rintro (⟨id, v, hid, hv⟩ | ⟨B, hB, hv⟩)
      · exact .inl ⟨id, v, by simpa [Ω_res, State.pushAbs_apply] using hid, hv⟩
      · exact .inr ⟨B, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hB)), hv⟩
    obtain ⟨hf, _⟩ := state_update_hole_balance (valHoleAdditive_nestedCountLoanMut ℓ') hlook hupd huniq
    obtain ⟨id₀, v₀', v_new, hid₀, hset, _, hbal⟩ := hf hnotInAbs
    rcases hlm with ⟨id', u', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · have hp := Val.containsLoanMut_iff_nestedCountLoanMut_pos.mp hc'
      by_cases he : id' = id₀
      · subst he; rw [hid₀] at hg'; cases hg'
        by_cases hvn : 1 ≤ v_new.nestedCountLoanMut ℓ'
        · exact hpush_mid (.inl ⟨id', v_new, by rw [hset, State.set_self],
            Val.containsLoanMut_iff_nestedCountLoanMut_pos.mpr hvn⟩)
        · have hvp : 1 ≤ v₀.nestedCountLoanMut ℓ' := by
            have h1 : (Val.borrowMut ℓ₀ v₀).nestedCountLoanMut ℓ' = v₀.nestedCountLoanMut ℓ' := rfl
            have h2 : (Val.borrowMut ℓ_pp (.symB σ_pp τ_in)).nestedCountLoanMut ℓ' = 0 := rfl
            omega
          obtain ⟨A, hA, hcA⟩ := htoAbs.containsLoanMut (Val.containsLoanMut_iff_nestedCountLoanMut_pos.mpr hvp)
          obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hcA
          exact .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
            List.any_eq_true.mpr ⟨z, List.mem_flatMap.mpr ⟨A, hA, hz⟩, hzc⟩⟩
      · exact hpush_mid (.inl ⟨id', u', by rw [hset, State.set_ne _ _ he, hg'], hc'⟩)
    · exact hpush_mid (.inr ⟨B, by simpa [habs_mid] using hB, hc'⟩)
  exact {
    loan_ty := fun C hC ℓ τ R hp => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with ((hC_mid | rfl) | rfl) | rfl
      · exact hwf.loan_ty C (habs_mid ▸ hC_mid) ℓ τ R hp
      · cases hp
      · rcases List.mem_append.mp hp with hp₁ | hp₂
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₁; cases heq; exact ⟨hbor, Ty.flatMut_imp_nestedMutShapeOk hflat⟩
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₂; cases heq
      · rcases List.mem_append.mp hp with hp₁ | hp₂
        · obtain ⟨A, hA, hpA⟩ := List.mem_flatMap.mp hp₁
          have hnp := htoAbs.no_pending A hA _ hpA
          simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at hnp
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₂; cases heq
    loan_borrow := fun C hC ℓ τ R hp => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with ((hC_mid | rfl) | rfl) | rfl
      · obtain ⟨B, hB, hbm, hBw⟩ := hwf.loan_borrow C (habs_mid ▸ hC_mid) ℓ τ R hp
        exact ⟨B, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (habs_mid ▸ hB))), hbm, hBw⟩
      · cases hp
      · rcases List.mem_append.mp hp with hp₁ | hp₂
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₁; cases heq
          refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)),
            List.mem_cons_self, List.mem_cons_self⟩
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₂; cases heq
      · rcases List.mem_append.mp hp with hp₁ | hp₂
        · obtain ⟨A, hA, hpA⟩ := List.mem_flatMap.mp hp₁
          have hnp := htoAbs.no_pending A hA _ hpA
          simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at hnp
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₂; cases heq
    borrow_ty := fun C hC ℓ τ R hp => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with ((hC_mid | rfl) | rfl) | rfl
      · exact hwf.borrow_ty C (habs_mid ▸ hC_mid) ℓ τ R hp
      · cases hp
      · rcases List.mem_append.mp hp with hp₁ | hp₂
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₁; cases heq
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₂; cases heq; exact ⟨hbor, Ty.flatMut_imp_nestedMutShapeOk hflat⟩
      · rcases List.mem_append.mp hp with hp₁ | hp₂
        · obtain ⟨A, hA, hpA⟩ := List.mem_flatMap.mp hp₁
          have hnp := htoAbs.no_pending A hA _ hpA
          simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at hnp
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₂; cases heq
    borrow_loan := fun C hC ℓ τ R hp => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with ((hC_mid | rfl) | rfl) | rfl
      · exact hkeep_lm (hwf.borrow_loan C (habs_mid ▸ hC_mid) ℓ τ R hp)
      · cases hp
      · rcases List.mem_append.mp hp with hp₁ | hp₂
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₁; cases heq
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₂; cases heq
          refine .inr ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)), ?_⟩
          simp [RegionAbs.containsLoanMut, Val.containsLoanMut]
      · rcases List.mem_append.mp hp with hp₁ | hp₂
        · obtain ⟨A, hA, hpA⟩ := List.mem_flatMap.mp hp₁
          have hnp := htoAbs.no_pending A hA _ hpA
          simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at hnp
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₂; cases heq
  }

/-! ## 5. Fix #21: `StateRelITree.substLoan` Preserves `State.PendingProjWF` -/

private theorem val_containsLoanMut_substLoan_of_ne (v : Val) (ℓ_new ℓ_old ℓ : Loan)
    (hne₁ : ℓ ≠ ℓ_new) (hne₂ : ℓ ≠ ℓ_old) :
    (v.substLoan ℓ_new ℓ_old).containsLoanMut ℓ = v.containsLoanMut ℓ := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.substLoan, Val.containsLoanMut]
  | loanMut l _ =>
    dsimp only [Val.substLoan, Val.containsLoanMut]
    split <;> simp_all [beq_false_of_ne hne₁, beq_false_of_ne hne₂]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.substLoan, Val.containsLoanMut] using ih
  | pair _ _ ih₀ ih₁ =>
    simp [Val.substLoan, Val.containsLoanMut, ih₀, ih₁]

private theorem absProj_substLoan_pending_eq_iff {p : AbsProj} {ℓ_new ℓ_old : Loan}
    (hne_old : p.isPending = Bool.true → p.containsLoan ℓ_old = Bool.false) :
    (∀ ℓ τ R, p.substLoan ℓ_new ℓ_old = .pendingProjLoans ℓ τ R ↔ p = .pendingProjLoans ℓ τ R) ∧
    (∀ ℓ τ R, p.substLoan ℓ_new ℓ_old = .pendingProjBorrows ℓ τ R ↔ p = .pendingProjBorrows ℓ τ R) := by
  constructor
  · intro ℓ τ R
    constructor
    · intro h
      cases p with
      | pendingProjLoans ℓ' τ' R' =>
        have ho := hne_old rfl
        have hne : ℓ' ≠ ℓ_old := fun he => by subst he; simp [AbsProj.containsLoan] at ho
        simp only [AbsProj.substLoan, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
          AbsProj.pendingProjLoans.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; rfl
      | pendingProjBorrows _ _ _ =>
        dsimp only [AbsProj.substLoan] at h; cases h
      | projLoans _ _ _ | projBorrows _ _ _ => cases h
    · rintro rfl
      have ho := hne_old rfl
      have hne : ℓ ≠ ℓ_old := fun he => by subst he; simp [AbsProj.containsLoan] at ho
      simp [AbsProj.substLoan, beq_false_of_ne hne]
  · intro ℓ τ R
    constructor
    · intro h
      cases p with
      | pendingProjBorrows ℓ' τ' R' =>
        have ho := hne_old rfl
        have hne : ℓ' ≠ ℓ_old := fun he => by subst he; simp [AbsProj.containsLoan] at ho
        simp only [AbsProj.substLoan, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
          AbsProj.pendingProjBorrows.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; rfl
      | pendingProjLoans _ _ _ =>
        dsimp only [AbsProj.substLoan] at h; cases h
      | projLoans _ _ _ | projBorrows _ _ _ => cases h
    · rintro rfl
      have ho := hne_old rfl
      have hne : ℓ ≠ ℓ_old := fun he => by subst he; simp [AbsProj.containsLoan] at ho
      simp [AbsProj.substLoan, beq_false_of_ne hne]

private theorem val_containsLoanMut_substLoan_self (v : Val) (ℓ_new ℓ_old ℓ₀ : Loan)
    (hc : v.containsLoanMut ℓ₀ = Bool.true) :
    (v.substLoan ℓ_new ℓ_old).containsLoanMut (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    cases hc
  | loanMut l _ =>
    simp only [Val.containsLoanMut, beq_iff_eq] at hc
    subst hc
    simp [Val.substLoan, Val.containsLoanMut]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.substLoan, Val.containsLoanMut] using ih hc
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.substLoan, Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
    rcases hc with h | h
    · exact .inl (ih₀ h)
    · exact .inr (ih₁ h)

theorem StateRelITree.substLoan_preserves_pendingProjWF {Ω_l : State} {ℓ_new ℓ_old : Loan}
    (hwf : Ω_l.PendingProjWF) :
    (Ω_l.substLoan ℓ_new ℓ_old).PendingProjWF := by
  refine {
    loan_ty := fun C hC ℓ' τ' R' hp => by
      obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      obtain ⟨p, hp₀, hpe⟩ := List.mem_map.mp hp
      cases p with
      | pendingProjLoans ℓ₀ τ₀ R₀ =>
        simp only [AbsProj.substLoan, AbsProj.pendingProjLoans.injEq] at hpe
        rcases hpe with ⟨_, rfl, rfl⟩
        exact hwf.loan_ty C₀ hC₀ ℓ₀ τ₀ R₀ hp₀
      | pendingProjBorrows _ _ _ => dsimp only [AbsProj.substLoan] at hpe; cases hpe
      | projLoans _ _ _ | projBorrows _ _ _ => cases hpe
    loan_borrow := fun C hC ℓ' τ' R' hp => by
      obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      obtain ⟨p, hp₀, hpe⟩ := List.mem_map.mp hp
      cases p with
      | pendingProjLoans ℓ₀ τ₀ R₀ =>
        simp only [AbsProj.substLoan, AbsProj.pendingProjLoans.injEq] at hpe
        rcases hpe with ⟨rfl, rfl, rfl⟩
        obtain ⟨B, hB, hbm, hw⟩ := hwf.loan_borrow C₀ hC₀ ℓ₀ τ₀ R₀ hp₀
        exact ⟨B.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨B, hB, rfl⟩,
          List.mem_map.mpr ⟨.borrowMut ℓ₀ (.ignored τ₀), hbm, by simp [Val.substLoan]⟩, hw⟩
      | pendingProjBorrows _ _ _ => dsimp only [AbsProj.substLoan] at hpe; cases hpe
      | projLoans _ _ _ | projBorrows _ _ _ => cases hpe
    borrow_ty := fun C hC ℓ' τ' R' hp => by
      obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      obtain ⟨p, hp₀, hpe⟩ := List.mem_map.mp hp
      cases p with
      | pendingProjBorrows ℓ₀ τ₀ R₀ =>
        simp only [AbsProj.substLoan, AbsProj.pendingProjBorrows.injEq] at hpe
        rcases hpe with ⟨_, rfl, rfl⟩
        exact hwf.borrow_ty C₀ hC₀ ℓ₀ τ₀ R₀ hp₀
      | pendingProjLoans _ _ _ => dsimp only [AbsProj.substLoan] at hpe; cases hpe
      | projLoans _ _ _ | projBorrows _ _ _ => cases hpe
    borrow_loan := fun C hC ℓ' τ' R' hp => by
      obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      obtain ⟨p, hp₀, hpe⟩ := List.mem_map.mp hp
      cases p with
      | pendingProjBorrows ℓ₀ τ₀ R₀ =>
        simp only [AbsProj.substLoan, AbsProj.pendingProjBorrows.injEq] at hpe
        rcases hpe with ⟨rfl, rfl, rfl⟩
        rcases hwf.borrow_loan C₀ hC₀ ℓ₀ τ₀ R₀ hp₀ with ⟨id, v, hg, hcm⟩ | ⟨B, hB, hcm⟩
        · exact .inl ⟨id, v.substLoan ℓ_new ℓ_old, by simp [State.substLoan_apply, hg],
            val_containsLoanMut_substLoan_self v ℓ_new ℓ_old ℓ₀ hcm⟩
        · simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hcm
          obtain ⟨v, hv, hcmv⟩ := hcm
          exact .inr ⟨B.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨B, hB, rfl⟩,
            List.any_eq_true.mpr ⟨v.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨v, hv, rfl⟩,
              val_containsLoanMut_substLoan_self v ℓ_new ℓ_old ℓ₀ hcmv⟩⟩
      | pendingProjLoans _ _ _ => dsimp only [AbsProj.substLoan] at hpe; cases hpe
      | projLoans _ _ _ | projBorrows _ _ _ => cases hpe
  }

/-! ## 6. Fix #23: `State.PendingProjSlotWF` (`pendingInSlotNodup`, `pendingOutSlotNodup`, `pendRegionsNodup`, `noRefInRef`) -/

/-- Completeness invariant on Stage 1b pending projector slots across `Ω.abs` (Fix #23):
    1. `inSlotNodup`: per-abstraction `pendingProjLoansData.Nodup`;
    2. `outSlotNodup`: per-abstraction `pendingProjBorrowsData.Nodup`;
    3. `pendRegionsNodup`: global per-loan region-list `Nodup` across all `.pendingProjLoans ℓ`;
    4. `loanNoRefInRef`: every `.pendingProjLoans ℓ τ R` has `τ.noRefInRef = Bool.true`. -/
structure State.PendingProjSlotWF (Ω : State) : Prop where
  inSlotNodup : ∀ A ∈ Ω.abs, A.pendingProjLoansData.Nodup
  outSlotNodup : ∀ A ∈ Ω.abs, A.pendingProjBorrowsData.Nodup
  pendRegionsNodup : ∀ ℓ : Loan,
    (Ω.abs.flatMap fun A =>
      (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions).Nodup
  loanNoRefInRef : ∀ A ∈ Ω.abs, ∀ ℓ τ R,
    AbsProj.pendingProjLoans ℓ τ R ∈ A.projs → τ.noRefInRef = Bool.true

theorem State.PendingProjSlotWF.of_no_pending {Ω : State}
    (hno : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false) :
    Ω.PendingProjSlotWF where
  inSlotNodup := fun A hA => by
    have heq : A.pendingProjLoansData = [] := by
      simp only [RegionAbs.pendingProjLoansData, List.filterMap_eq_nil_iff]
      intro p hp
      have h := hno A hA p hp
      cases p <;> simp only [AbsProj.isPending] at h <;>
        first | exact False.elim (Bool.false_ne_true h.symm) | simp [AbsProj.pendingProjLoansSlotData?]
    rw [heq]; exact .nil
  outSlotNodup := fun A hA => by
    have heq : A.pendingProjBorrowsData = [] := by
      simp only [RegionAbs.pendingProjBorrowsData, List.filterMap_eq_nil_iff]
      intro p hp
      have h := hno A hA p hp
      cases p <;> simp only [AbsProj.isPending] at h <;>
        first | exact False.elim (Bool.false_ne_true h.symm) | simp [AbsProj.pendingProjBorrowsSlotData?]
    rw [heq]; exact .nil
  pendRegionsNodup := fun ℓ => by
    have heq : (Ω.abs.flatMap fun A =>
        (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro A hA
      rw [List.flatMap_eq_nil_iff]
      intro p hp
      simp only [List.mem_filter, Bool.and_eq_true] at hp
      have := hno A hA p hp.1
      cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans]
    rw [heq]; exact .nil
  loanNoRefInRef := fun A hA ℓ τ R hp => by
    have := hno A hA _ hp
    simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this

theorem State.PendingProjSlotWF.of_abs_projs_eq {Ω Ω' : State}
    (hwf : Ω.PendingProjSlotWF) (heq : Ω'.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs) :
    Ω'.PendingProjSlotWF where
  inSlotNodup := fun A' hA' => by
    have hm : A'.projs ∈ Ω.abs.map RegionAbs.projs := heq ▸ List.mem_map_of_mem hA'
    obtain ⟨A, hA, hpr⟩ := List.mem_map.mp hm
    simpa [RegionAbs.pendingProjLoansData, hpr] using hwf.inSlotNodup A hA
  outSlotNodup := fun A' hA' => by
    have hm : A'.projs ∈ Ω.abs.map RegionAbs.projs := heq ▸ List.mem_map_of_mem hA'
    obtain ⟨A, hA, hpr⟩ := List.mem_map.mp hm
    simpa [RegionAbs.pendingProjBorrowsData, hpr] using hwf.outSlotNodup A hA
  pendRegionsNodup := fun ℓ => by
    let g : List AbsProj → List RegionVar := fun ps =>
      (ps.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions
    have hm : Ω'.abs.map (fun A => g A.projs) = Ω.abs.map (fun A => g A.projs) := by
      simpa [List.map_map, Function.comp_def] using congrArg (List.map g) heq
    have hfl : (Ω'.abs.flatMap fun A => g A.projs) = (Ω.abs.flatMap fun A => g A.projs) := by
      rw [List.flatMap_def, List.flatMap_def, hm]
    rw [show (Ω'.abs.flatMap fun A =>
        (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) =
        (Ω.abs.flatMap fun A =>
        (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) from hfl]
    exact hwf.pendRegionsNodup ℓ
  loanNoRefInRef := fun A' hA' ℓ τ R hp => by
    have hm : A'.projs ∈ Ω.abs.map RegionAbs.projs := heq ▸ List.mem_map_of_mem hA'
    obtain ⟨A, hA, hpr⟩ := List.mem_map.mp hm
    exact hwf.loanNoRefInRef A hA ℓ τ R (hpr ▸ hp)

theorem State.PendingProjSlotWF.set {Ω : State} (hwf : Ω.PendingProjSlotWF) (id : Ident) (v : Val) :
    (Ω.set id v).PendingProjSlotWF :=
  hwf.of_abs_projs_eq (by simp [State.set])

theorem State.PendingProjSlotWF.of_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hwf : Ω.PendingProjSlotWF) (hupd : Ω.update h w = some Ω') : Ω'.PendingProjSlotWF := by
  have heq : Ω'.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs := by
    clear hwf
    induction h generalizing Ω Ω' w with
    | id i =>
      simp only [State.update, Option.some.injEq] at hupd
      subst hupd; rfl
    | abs absId idx =>
      simp only [State.update] at hupd
      split at hupd <;> try contradiction
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd
      subst hupd
      simp only [State.updateAbsVals, List.map_map, Function.comp_def]
      congr 1; funext B; split <;> rfl
    | step h' δ ih =>
      cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
      all_goals exact ih hupd
  exact hwf.of_abs_projs_eq heq

theorem State.PendingProjSlotWF.updateAbsVals {Ω : State} (hwf : Ω.PendingProjSlotWF)
    (absId : AbsId) (vals' : List Val) : (Ω.updateAbsVals absId vals').PendingProjSlotWF :=
  hwf.of_abs_projs_eq (by
    simp only [State.updateAbsVals, List.map_map, Function.comp_def]
    congr 1; funext A; split <;> rfl)

theorem State.PendingProjSlotWF.removeWaitsOnAll {Ω : State} (hwf : Ω.PendingProjSlotWF) (aid : AbsId) :
    (Ω.removeWaitsOnAll aid).PendingProjSlotWF :=
  hwf.of_abs_projs_eq (by simp [State.removeWaitsOnAll, List.map_map, Function.comp_def])

theorem State.PendingProjSlotWF.substSymB {Ω : State} (hwf : Ω.PendingProjSlotWF) (σ_new σ_old : SymId) :
    (Ω.substSymB σ_new σ_old).PendingProjSlotWF := by
  have aux_in : ∀ ps : List AbsProj,
      (ps.map (AbsProj.substSymB σ_new σ_old)).filterMap AbsProj.pendingProjLoansSlotData? =
      ps.filterMap AbsProj.pendingProjLoansSlotData? := fun ps => by
    rw [List.filterMap_map]
    congr 1; funext p
    cases p with
    | projLoans _ _ _ | projBorrows _ _ _ =>
      dsimp only [Function.comp_def, AbsProj.substSymB]; split <;> rfl
    | _ => rfl
  have aux_out : ∀ ps : List AbsProj,
      (ps.map (AbsProj.substSymB σ_new σ_old)).filterMap AbsProj.pendingProjBorrowsSlotData? =
      ps.filterMap AbsProj.pendingProjBorrowsSlotData? := fun ps => by
    rw [List.filterMap_map]
    congr 1; funext p
    cases p with
    | projLoans _ _ _ | projBorrows _ _ _ =>
      dsimp only [Function.comp_def, AbsProj.substSymB]; split <;> rfl
    | _ => rfl
  have aux_reg : ∀ ℓ (ps : List AbsProj),
      ((ps.map (AbsProj.substSymB σ_new σ_old)).filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions =
      (ps.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions := fun ℓ ps => by
    have hfl : (ps.map (AbsProj.substSymB σ_new σ_old)).filter (fun p => p.isPendingProjLoans && p.containsLoan ℓ) =
        (ps.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).map (AbsProj.substSymB σ_new σ_old) := by
      rw [List.filter_map]; congr 1
      congr 1; funext p
      cases p with
      | projLoans _ _ _ | projBorrows _ _ _ =>
        dsimp only [Function.comp_def, AbsProj.substSymB]; split <;> rfl
      | _ => rfl
    rw [hfl, List.flatMap_map]
    congr 1; funext p
    cases p with
    | projLoans _ _ _ | projBorrows _ _ _ =>
      dsimp only [Function.comp_def, AbsProj.substSymB]; split <;> rfl
    | _ => rfl
  refine {
    inSlotNodup := fun A hA => by
      obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
      rw [RegionAbs.pendingProjLoansData, RegionAbs.substSymB, aux_in]
      exact hwf.inSlotNodup A₀ hA₀
    outSlotNodup := fun A hA => by
      obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
      rw [RegionAbs.pendingProjBorrowsData, RegionAbs.substSymB, aux_out]
      exact hwf.outSlotNodup A₀ hA₀
    pendRegionsNodup := fun ℓ => by
      have hm : (Ω.substSymB σ_new σ_old).abs.flatMap (fun A =>
          (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) =
          Ω.abs.flatMap (fun A =>
            (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) := by
        simp only [State.substSymB, List.flatMap_def, List.map_map, Function.comp_def, RegionAbs.substSymB]
        congr 1; congr 1; funext A; exact aux_reg ℓ A.projs
      rw [hm]; exact hwf.pendRegionsNodup ℓ
    loanNoRefInRef := fun A hA ℓ τ R hp => by
      obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
      obtain ⟨p, hp₀, hpe⟩ := List.mem_map.mp hp
      cases p with
      | pendingProjLoans _ _ _ => cases hpe; exact hwf.loanNoRefInRef A₀ hA₀ ℓ τ R hp₀
      | projLoans _ _ _ | projBorrows _ _ _ =>
        dsimp only [AbsProj.substSymB] at hpe
        split at hpe <;> cases hpe
      | pendingProjBorrows _ _ _ => cases hpe
  }

private theorem list_nodup_of_map {α β : Type _} (f : α → β) {xs : List α}
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map_of_mem hm), ih h.2⟩

private theorem sublist_erase_mid {α : Type _} (pre : List α) (x : α) (suf : List α) :
    (pre ++ suf).Sublist (pre ++ [x] ++ suf) := by
  simp only [List.append_assoc]
  exact (List.Sublist.refl pre).append (List.Sublist.cons x (List.Sublist.refl suf))

private theorem sublist_erase_of_not_mem' {α : Type _} [DecidableEq α] {l m : List α} {x : α}
    (hsub : l.Sublist m) (hnot : x ∉ l) : l.Sublist (m.erase x) := by
  induction hsub with
  | slnil => simp
  | cons a h ih =>
    by_cases ha : a = x
    · subst ha; simpa [List.erase_cons] using h
    · simp only [List.erase_cons, beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte]
      exact List.Sublist.cons a (ih hnot)
  | cons_cons a _ ih =>
    have hne : a ≠ x := fun he => hnot (he ▸ List.mem_cons_self)
    simp only [List.erase_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact List.Sublist.cons_cons a (ih fun hm => hnot (List.mem_cons_of_mem _ hm))

private theorem List.Sublist.flatMap_right {α β : Type _} (l : List α) {f g : α → List β}
    (h : ∀ x ∈ l, (f x).Sublist (g x)) : (l.flatMap f).Sublist (l.flatMap g) := by
  induction l with
  | nil => exact .slnil
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (h x List.mem_cons_self).append (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem List.Sublist.flatMap_left {α β : Type _} {l₁ l₂ : List α} (g : α → List β)
    (h : l₁.Sublist l₂) : (l₁.flatMap g).Sublist (l₂.flatMap g) := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih =>
    simp only [List.flatMap_cons]
    exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih =>
    simp only [List.flatMap_cons]
    exact (List.Sublist.refl _).append ih

private theorem filter_sublist_of_map {α : Type _} (f : α → α) (p : α → Bool) (xs : List α)
    (hpres : ∀ x ∈ xs, p (f x) = Bool.true → f x = x) :
    ((xs.map f).filter p).Sublist (xs.filter p) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    have ih' := ih fun y hy => hpres y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.filter_cons]
    cases hfx : p (f x)
    · cases p x
      · exact ih'
      · exact List.Sublist.cons _ ih'
    · have heq := hpres x List.mem_cons_self hfx
      have hpx : p x = Bool.true := heq ▸ hfx
      rw [heq, hpx]
      simp only [↓reduceIte]
      exact List.Sublist.cons_cons x ih'

private theorem pendingProjLoans_filterMap_sublist_of_map (f : AbsProj → AbsProj) (ps : List AbsProj)
    (hpres : ∀ p ∈ ps, (f p).isPendingProjLoans = Bool.true → f p = p) :
    ((ps.map f).filterMap AbsProj.pendingProjLoansSlotData?).Sublist
    (ps.filterMap AbsProj.pendingProjLoansSlotData?) := by
  induction ps with
  | nil => exact .slnil
  | cons p ps ih =>
    have ih' := ih fun q hq => hpres q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.filterMap_cons]
    by_cases hfp : (f p).isPendingProjLoans = Bool.true
    · have heq := hpres p List.mem_cons_self hfp
      rw [heq]
      cases p.pendingProjLoansSlotData? with
      | none => exact ih'
      | some b => exact List.Sublist.cons_cons b ih'
    · have hnot : (f p).isPendingProjLoans = Bool.false := Bool.eq_false_iff.mpr hfp
      have hnone : (f p).pendingProjLoansSlotData? = none := by
        cases h : f p <;> simp only [h, AbsProj.isPendingProjLoans, AbsProj.pendingProjLoansSlotData?] at hnot ⊢ <;>
          first | cases hnot | rfl
      rw [hnone]; dsimp only
      cases p.pendingProjLoansSlotData? with
      | none => exact ih'
      | some b => exact List.Sublist.cons b ih'

private theorem pendingProjBorrows_filterMap_sublist_of_map (f : AbsProj → AbsProj) (ps : List AbsProj)
    (hpres : ∀ p ∈ ps, (f p).isPendingProjBorrows = Bool.true → f p = p) :
    ((ps.map f).filterMap AbsProj.pendingProjBorrowsSlotData?).Sublist
    (ps.filterMap AbsProj.pendingProjBorrowsSlotData?) := by
  induction ps with
  | nil => exact .slnil
  | cons p ps ih =>
    have ih' := ih fun q hq => hpres q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.filterMap_cons]
    by_cases hfp : (f p).isPendingProjBorrows = Bool.true
    · have heq := hpres p List.mem_cons_self hfp
      rw [heq]
      cases p.pendingProjBorrowsSlotData? with
      | none => exact ih'
      | some b => exact List.Sublist.cons_cons b ih'
    · have hnot : (f p).isPendingProjBorrows = Bool.false := Bool.eq_false_iff.mpr hfp
      have hnone : (f p).pendingProjBorrowsSlotData? = none := by
        cases h : f p <;> simp only [h, AbsProj.isPendingProjBorrows, AbsProj.pendingProjBorrowsSlotData?] at hnot ⊢ <;>
          first | cases hnot | rfl
      rw [hnone]; dsimp only
      cases p.pendingProjBorrowsSlotData? with
      | none => exact ih'
      | some b => exact List.Sublist.cons b ih'

private theorem State.PendingProjSlotWF.of_map_projs {Ω : State} (hwf : Ω.PendingProjSlotWF)
    (f : RegionAbs → AbsProj → AbsProj)
    (hkeepL : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, (f A p).isPendingProjLoans = Bool.true → f A p = p)
    (hkeepB : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, (f A p).isPendingProjBorrows = Bool.true → f A p = p) :
    ({ Ω with abs := Ω.abs.map fun A => { A with projs := A.projs.map (f A) } } : State).PendingProjSlotWF where
  inSlotNodup := fun A' hA' => by
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
    exact (pendingProjLoans_filterMap_sublist_of_map (f A) A.projs (hkeepL A hA)).nodup
      (hwf.inSlotNodup A hA)
  outSlotNodup := fun A' hA' => by
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
    exact (pendingProjBorrows_filterMap_sublist_of_map (f A) A.projs (hkeepB A hA)).nodup
      (hwf.outSlotNodup A hA)
  pendRegionsNodup := fun ℓ => by
    have hsub : (({ Ω with abs := Ω.abs.map fun A => { A with projs := A.projs.map (f A) } } : State).abs.flatMap
        fun A => (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions).Sublist
        (Ω.abs.flatMap fun A => (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) := by
      dsimp only
      rw [List.flatMap_map]
      refine List.Sublist.flatMap_right Ω.abs fun A hA => ?_
      refine List.Sublist.flatMap_left AbsProj.regions ?_
      refine filter_sublist_of_map (f A) _ A.projs fun p hp hpf => ?_
      simp only [Bool.and_eq_true] at hpf
      exact hkeepL A hA p hp hpf.1
    exact hsub.nodup (hwf.pendRegionsNodup ℓ)
  loanNoRefInRef := fun A' hA' ℓ τ R hp => by
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
    obtain ⟨p, hp₀, hpe⟩ := List.mem_map.mp hp
    have heq := hkeepL A hA p hp₀ (by simp [hpe, AbsProj.isPendingProjLoans])
    rw [heq] at hpe; subst hpe
    exact hwf.loanNoRefInRef A hA ℓ τ R hp₀

theorem State.PendingProjSlotWF.updateAbsNoPureShr {Ω : State} (hwf : Ω.PendingProjSlotWF)
    (absId : AbsId) (b : Bool) : (Ω.updateAbsNoPureShr absId b).PendingProjSlotWF := by
  refine hwf.of_abs_projs_eq ?_
  simp only [State.updateAbsNoPureShr]
  generalize Ω.abs = As
  induction As with
  | nil => rfl
  | cons B Bs ih =>
    cases hB : B.absId == absId <;>
      simp only [List.map_cons, hB, Bool.false_eq_true, ↓reduceIte, ih]

private theorem State.PendingProjSlotWF.of_flatMap_projs {Ω : State} (hwf : Ω.PendingProjSlotWF)
    (g : RegionAbs → AbsProj → List AbsProj)
    (hpres : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs,
      (p.isPending = Bool.false ∧ ∀ q ∈ g A p, q.isPending = Bool.false) ∨ g A p = [p]) :
    ({ Ω with abs := Ω.abs.map fun A => { A with projs := A.projs.flatMap (g A) } } : State).PendingProjSlotWF := by
  have auxL : ∀ (f : AbsProj → List AbsProj) (ps : List AbsProj),
      (∀ p ∈ ps, (p.isPending = Bool.false ∧ ∀ q ∈ f p, q.isPending = Bool.false) ∨ f p = [p]) →
      (ps.flatMap f).filterMap AbsProj.pendingProjLoansSlotData? =
        ps.filterMap AbsProj.pendingProjLoansSlotData? := by
    intro f ps hp
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rcases hp p List.mem_cons_self with ⟨hpnp, hqnp⟩ | hfp
      · have hnil : (f p).filterMap AbsProj.pendingProjLoansSlotData? = [] := by
          rw [List.filterMap_eq_nil_iff]; intro q hq
          have h := hqnp q hq
          cases q <;> simp only [AbsProj.isPending] at h <;>
            first | exact False.elim (Bool.false_ne_true h.symm) | simp [AbsProj.pendingProjLoansSlotData?]
        have hp_none : p.pendingProjLoansSlotData? = none := by
          cases p <;> simp only [AbsProj.isPending] at hpnp <;>
            first | exact False.elim (Bool.false_ne_true hpnp.symm) | simp [AbsProj.pendingProjLoansSlotData?]
        rw [List.flatMap_cons, List.filterMap_append, hnil, List.nil_append, List.filterMap_cons, hp_none]
        exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      · rw [List.flatMap_cons, hfp, List.singleton_append, List.filterMap_cons, List.filterMap_cons]
        cases p.pendingProjLoansSlotData? <;> simp [ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))]
  have auxB : ∀ (f : AbsProj → List AbsProj) (ps : List AbsProj),
      (∀ p ∈ ps, (p.isPending = Bool.false ∧ ∀ q ∈ f p, q.isPending = Bool.false) ∨ f p = [p]) →
      (ps.flatMap f).filterMap AbsProj.pendingProjBorrowsSlotData? =
        ps.filterMap AbsProj.pendingProjBorrowsSlotData? := by
    intro f ps hp
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rcases hp p List.mem_cons_self with ⟨hpnp, hqnp⟩ | hfp
      · have hnil : (f p).filterMap AbsProj.pendingProjBorrowsSlotData? = [] := by
          rw [List.filterMap_eq_nil_iff]; intro q hq
          have h := hqnp q hq
          cases q <;> simp only [AbsProj.isPending] at h <;>
            first | exact False.elim (Bool.false_ne_true h.symm) | simp [AbsProj.pendingProjBorrowsSlotData?]
        have hp_none : p.pendingProjBorrowsSlotData? = none := by
          cases p <;> simp only [AbsProj.isPending] at hpnp <;>
            first | exact False.elim (Bool.false_ne_true hpnp.symm) | simp [AbsProj.pendingProjBorrowsSlotData?]
        rw [List.flatMap_cons, List.filterMap_append, hnil, List.nil_append, List.filterMap_cons, hp_none]
        exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      · rw [List.flatMap_cons, hfp, List.singleton_append, List.filterMap_cons, List.filterMap_cons]
        cases p.pendingProjBorrowsSlotData? <;> simp [ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))]
  have auxR : ∀ ℓ (f : AbsProj → List AbsProj) (ps : List AbsProj),
      (∀ p ∈ ps, (p.isPending = Bool.false ∧ ∀ q ∈ f p, q.isPending = Bool.false) ∨ f p = [p]) →
      ((ps.flatMap f).filter fun p => p.isPendingProjLoans && p.containsLoan ℓ) =
      (ps.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ) := by
    intro ℓ f ps hp
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rcases hp p List.mem_cons_self with ⟨hpnp, hqnp⟩ | hfp
      · have hnil : ((f p).filter fun q => q.isPendingProjLoans && q.containsLoan ℓ) = [] := by
          rw [List.filter_eq_nil_iff]; intro q hq
          have := hqnp q hq
          cases q <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans]
        have hpf : (p.isPendingProjLoans && p.containsLoan ℓ) = Bool.false := by
          cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans]
        rw [List.flatMap_cons, List.filter_append, hnil, List.nil_append, List.filter_cons, hpf]
        exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      · rw [List.flatMap_cons, hfp, List.singleton_append, List.filter_cons, List.filter_cons]
        split
        · congr 1; exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
        · exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
  refine {
    inSlotNodup := fun A' hA' => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      dsimp only [RegionAbs.pendingProjLoansData]
      rw [auxL (g A) A.projs (hpres A hA)]
      exact hwf.inSlotNodup A hA
    outSlotNodup := fun A' hA' => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      dsimp only [RegionAbs.pendingProjBorrowsData]
      rw [auxB (g A) A.projs (hpres A hA)]
      exact hwf.outSlotNodup A hA
    pendRegionsNodup := fun ℓ => by
      have hm : (({ Ω with abs := Ω.abs.map fun A => { A with projs := A.projs.flatMap (g A) } } : State).abs.flatMap
          fun A => (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) =
          (Ω.abs.flatMap fun A => (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) := by
        simp only [List.flatMap_def, List.map_map, Function.comp_def]
        congr 1
        exact List.map_congr_left fun A hA =>
          congrArg (fun ps => ps.flatMap AbsProj.regions) (auxR ℓ (g A) A.projs (hpres A hA))
      rw [hm]; exact hwf.pendRegionsNodup ℓ
    loanNoRefInRef := fun A' hA' ℓ τ R hp => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      obtain ⟨p, hp₀, hqm⟩ := List.mem_flatMap.mp hp
      rcases hpres A hA p hp₀ with ⟨_, hqnp⟩ | hgp
      · have h := hqnp _ hqm; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at h
      · rw [hgp, List.mem_singleton] at hqm; subst hqm
        exact hwf.loanNoRefInRef A hA ℓ τ R hp₀
  }

private theorem State.PendingProjSlotWF.shrinkAbsProjs {Ω : State} {absId : AbsId} {A : RegionAbs}
    {vals' : List Val} {projs' : List AbsProj}
    (hfind : Ω.findAbs? absId = some A) (huniq : Ω.UniqueAbsAt absId)
    (hsub : projs'.Sublist A.projs) (hwf : Ω.PendingProjSlotWF) :
    (Ω.updateAbs absId vals' projs').PendingProjSlotWF where
  inSlotNodup := fun B' hB' => by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases he : (B.absId == absId) = Bool.true
    · have hBA := eq_of_find?_of_countP_le_one hfind huniq hB he; subst hBA
      simp only [he, ↓reduceIte, RegionAbs.pendingProjLoansData]
      exact (List.Sublist.filterMap _ hsub).nodup (hwf.inSlotNodup B hB)
    · simp [Bool.eq_false_iff.mpr he, hwf.inSlotNodup B hB]
  outSlotNodup := fun B' hB' => by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases he : (B.absId == absId) = Bool.true
    · have hBA := eq_of_find?_of_countP_le_one hfind huniq hB he; subst hBA
      simp only [he, ↓reduceIte, RegionAbs.pendingProjBorrowsData]
      exact (List.Sublist.filterMap _ hsub).nodup (hwf.outSlotNodup B hB)
    · simp [Bool.eq_false_iff.mpr he, hwf.outSlotNodup B hB]
  pendRegionsNodup := fun ℓ => by
    have hsubG : ((Ω.updateAbs absId vals' projs').abs.flatMap fun B =>
        (B.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions).Sublist
        (Ω.abs.flatMap fun B =>
          (B.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) := by
      dsimp only [State.updateAbs]
      rw [List.flatMap_map]
      refine List.Sublist.flatMap_right Ω.abs fun B hB => ?_
      by_cases he : (B.absId == absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hfind huniq hB he; subst hBA
        simp only [he, ↓reduceIte]
        exact List.Sublist.flatMap_left _ (hsub.filter _)
      · simp [Bool.eq_false_iff.mpr he]
    exact hsubG.nodup (hwf.pendRegionsNodup ℓ)
  loanNoRefInRef := fun B' hB' ℓ τ R hp => by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases he : (B.absId == absId) = Bool.true
    · simp only [he, ↓reduceIte] at hp
      have hBA := eq_of_find?_of_countP_le_one hfind huniq hB he; subst hBA
      exact hwf.loanNoRefInRef B hB ℓ τ R (hsub.subset hp)
    · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hp
      exact hwf.loanNoRefInRef B hB ℓ τ R hp

private theorem State.PendingProjSlotWF.shrinkAbsProjsOnly {Ω : State} {absId : AbsId} {A : RegionAbs}
    {projs' : List AbsProj}
    (hfind : Ω.findAbs? absId = some A) (huniq : Ω.UniqueAbsAt absId)
    (hsub : projs'.Sublist A.projs) (hwf : Ω.PendingProjSlotWF) :
    (Ω.updateAbsProjs absId projs').PendingProjSlotWF :=
  (hwf.shrinkAbsProjs (vals' := A.vals) hfind huniq hsub).of_abs_projs_eq (by
    simp only [State.updateAbsProjs, State.updateAbs, List.map_map, Function.comp_def]
    congr 1; funext B; split <;> rfl)

theorem State.PendingProjSlotWF.resolvePendingLoanProjs {Ω : State} (hwf : Ω.PendingProjSlotWF)
    (ℓ₀ : Loan) (σ_new : SymId) : (Ω.resolvePendingLoanProjs ℓ₀ σ_new).PendingProjSlotWF :=
  hwf.of_map_projs (fun _ => AbsProj.resolvePendingLoan ℓ₀ σ_new)
    (fun _ _ p _ h => by
      cases p with
      | pendingProjLoans ℓ _ _ =>
        dsimp only [AbsProj.resolvePendingLoan] at h ⊢
        by_cases hc : (ℓ == ℓ₀) = true
        · simp [hc, AbsProj.isPendingProjLoans] at h
        · simp [hc]
      | _ => simp [AbsProj.resolvePendingLoan, AbsProj.isPendingProjLoans] at h)
    (fun _ _ p _ h => by
      cases p with
      | pendingProjLoans ℓ _ _ =>
        dsimp only [AbsProj.resolvePendingLoan] at h
        by_cases hc : (ℓ == ℓ₀) = true <;> simp [hc, AbsProj.isPendingProjBorrows] at h
      | pendingProjBorrows _ _ _ => rfl
      | _ => simp [AbsProj.resolvePendingLoan, AbsProj.isPendingProjBorrows] at h)

theorem State.PendingProjSlotWF.expandSymPairProjs {Ω : State} (hwf : Ω.PendingProjSlotWF)
    (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) :
    (Ω.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁).PendingProjSlotWF :=
  (hwf.of_flatMap_projs
    (fun _ p => AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁ p)
    (fun _ _ p _ => by
      cases p with
      | projLoans σ' τ' R =>
        cases τ' with
        | pair τ₀' τ₁' =>
          dsimp only [AbsProj.expandSymPair]
          split
          · refine .inl ⟨rfl, fun q hq => ?_⟩
            rcases List.mem_append.mp hq with hq₀ | hq₁
            · split at hq₀
              · rw [List.mem_singleton] at hq₀; subst hq₀; rfl
              · cases hq₀
            · split at hq₁
              · rw [List.mem_singleton] at hq₁; subst hq₁; rfl
              · cases hq₁
          · exact .inr rfl
        | _ => exact .inr rfl
      | _ => exact .inr rfl)).of_abs_projs_eq (by
    simp only [State.expandSymPairProjs, RegionAbs.expandSymPair, List.map_map, Function.comp_def])

theorem State.PendingProjSlotWF.expandSymRefProjs {Ω : State} (hwf : Ω.PendingProjSlotWF)
    (ownerId : AbsId) (ℓ : Loan) (σ σ₀ : SymId) (r : RegionVar) (τ₀ : Ty) :
    (Ω.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).PendingProjSlotWF :=
  (hwf.of_flatMap_projs
    (fun _ p => AbsProj.expandSymRef σ σ₀ r τ₀ p)
    (fun _ _ p _ => by
      cases p with
      | projLoans σ' τ' R =>
        cases τ' with
        | ref ρ' τ₀' =>
          dsimp only [AbsProj.expandSymRef]
          split
          · refine .inl ⟨rfl, fun q hq => ?_⟩
            split at hq
            · rw [List.mem_singleton] at hq; subst hq; rfl
            · cases hq
          · exact .inr rfl
        | _ => exact .inr rfl
      | _ => exact .inr rfl)).of_abs_projs_eq (by
    simp only [State.expandSymRefProjs, RegionAbs.expandSymRef, List.map_map, Function.comp_def]
    congr 1; funext A; split <;> rfl)

theorem State.PendingProjSlotWF.expandSymRefMutNestedProjs {Ω : State} (hwf : Ω.PendingProjSlotWF)
    (ownerId : AbsId) (ℓ : Loan) (σ σ₀ : SymId) (r : RegionVar) (τ₀ : Ty) :
    (Ω.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀).PendingProjSlotWF :=
  (hwf.of_flatMap_projs
    (fun _ p => AbsProj.expandSymRefMutNested σ σ₀ r p)
    (fun _ _ p _ => by
      cases p with
      | projLoans σ' τ' R =>
        cases τ' with
        | refMut r' τ₀' =>
          dsimp only [AbsProj.expandSymRefMutNested]
          split
          · refine .inl ⟨rfl, fun q hq => ?_⟩
            split at hq
            · cases hq
            · split at hq
              · rw [List.mem_singleton] at hq; subst hq; rfl
              · cases hq
          · exact .inr rfl
        | _ => exact .inr rfl
      | _ => exact .inr rfl)).of_abs_projs_eq (by
    simp only [State.expandSymRefMutNestedProjs, List.map_map, Function.comp_def]
    congr 1; funext A; split <;> rfl)

private theorem State.PendingProjSlotWF.removeAbs {Ω : State} (hwf : Ω.PendingProjSlotWF) (aid : AbsId) :
    (Ω.removeAbs aid).PendingProjSlotWF where
  inSlotNodup := fun A hA => hwf.inSlotNodup A (List.mem_filter.mp hA).1
  outSlotNodup := fun A hA => hwf.outSlotNodup A (List.mem_filter.mp hA).1
  pendRegionsNodup := fun ℓ =>
    (List.Sublist.flatMap_left _ List.filter_sublist).nodup (hwf.pendRegionsNodup ℓ)
  loanNoRefInRef := fun A hA => hwf.loanNoRefInRef A (List.mem_filter.mp hA).1

private theorem ReleaseAbsValsNestedI.preserves_pendingProjSlotWF {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs)
    (hwf : Ω₀.PendingProjSlotWF) : Ω'.PendingProjSlotWF := by
  induction hrel with
  | nil => exact hwf
  | plain _ _ ih => exact ih hwf
  | sharedBorrow _ _ ih => exact ih (hwf.set _ _)
  | mutBorrow _ _ _ _ _ _ _ ih => exact ih (hwf.set _ _)
  | @mutBorrowPending _ _ ℓ _ σ_new _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact ih ((hwf.set _ _).resolvePendingLoanProjs ℓ σ_new)

private theorem ReleaseAbsProjsI.preserves_pendingProjSlotWF {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (hrel : ReleaseAbsProjsI Ω ps Ω' links) (hwf : Ω.PendingProjSlotWF) :
    Ω'.PendingProjSlotWF := by
  induction hrel with
  | nil => exact hwf
  | @projBorrows _ _ _ _ _ _ _ _ _ _ pre_p suf_p _ _ hanc huniq hprojs _ _ _ _ _ _ _ ih =>
    exact ih (hwf.shrinkAbsProjsOnly hanc huniq (hprojs ▸ sublist_erase_mid pre_p _ suf_p))
  | @projBorrowsEmpty _ _ _ _ _ _ _ _ _ _ pre_p suf_p _ hanc huniq hprojs _ _ _ _ _ _ _ ih =>
    exact ih (hwf.shrinkAbsProjsOnly hanc huniq (hprojs ▸ sublist_erase_mid pre_p _ suf_p))

theorem ReorgITreeM.endAbstractionNested_preserves_pendingProjSlotWF
    {Ω Ω_mid Ω_p : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    {links : List ProjReleaseLink}
    (hrel : ReleaseAbsValsNestedI A.projs (Ω.removeAbs A.absId) A.vals Ω_mid
      pairs nestedPairs shrPairs)
    (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs Ω_p links)
    (hwf : Ω.PendingProjSlotWF) : (Ω_p.removeWaitsOnAll A.absId).PendingProjSlotWF :=
  ((hrelProjs.preserves_pendingProjSlotWF
    (hrel.preserves_pendingProjSlotWF (hwf.removeAbs A.absId))).removeWaitsOnAll A.absId)

private theorem splitPendingByTy_projs_pendingBorrowsData_nodup (R : List RegionVar) :
    ∀ {v : Val} {τ : Ty}, (∀ ℓ', v.countLoanMut ℓ' ≤ 1) →
    ((splitPendingByTy R v τ).2.2.filterMap AbsProj.pendingProjBorrowsSlotData?).Nodup ∧
    ∀ k dty, (k, dty) ∈ ((splitPendingByTy R v τ).2.2.filterMap AbsProj.pendingProjBorrowsSlotData?) →
      ∃ ℓ' τ' R', k = SlotKey.pending ℓ' R' ∧
        AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTy R v τ).2.2 ∧
        v.containsLoanMut ℓ' = Bool.true := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ =>
    intro τ _
    cases τ <;> simp [splitPendingByTy]
  | borrowShr _ _ =>
    intro τ _
    cases τ <;> dsimp only [splitPendingByTy] <;> (try split) <;> simp
  | symB _ _ =>
    intro τ _
    cases τ <;> dsimp only [splitPendingByTy] <;>
      split <;> simp [List.filterMap, AbsProj.pendingProjBorrowsSlotData?]
  | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro τ _
    cases τ <;> simp [splitPendingByTy]
  | loanMut ℓ_m τ_m =>
    intro τ _
    cases τ with
    | refMut ρ' τ_r =>
      dsimp only [splitPendingByTy]
      split
      · simp only [List.filterMap_cons, List.filterMap_nil, AbsProj.pendingProjBorrowsSlotData?]
        cases hgb : giveBackDataTy? R τ_m with
        | none => simp
        | some dty =>
          simp only [Option.map_some, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
            List.nodup_nil, and_self, List.mem_singleton, Prod.mk.injEq, true_and]
          rintro k dty' ⟨h1, h2⟩; subst h1; subst h2
          exact ⟨ℓ_m, τ_m, R, rfl, rfl, by simp [Val.containsLoanMut]⟩
      · simp
    | _ => simp [splitPendingByTy]
  | left w _ ih =>
    intro τ hcnt
    cases τ with
    | sum τ₀ τ₁ => exact ih (fun ℓ' => by simpa [Val.countLoanMut] using hcnt ℓ')
    | _ => simp [splitPendingByTy]
  | right w _ ih =>
    intro τ hcnt
    cases τ with
    | sum τ₀ τ₁ => exact ih (fun ℓ' => by simpa [Val.countLoanMut] using hcnt ℓ')
    | _ => simp [splitPendingByTy]
  | borrowMut ℓ_b w ih =>
    intro τ hcnt
    cases τ with
    | refMut ρ' τ' =>
      dsimp only [splitPendingByTy]
      split
      · simp
      · obtain ⟨hnd, hmem⟩ := ih (fun ℓ' => by simpa [Val.countLoanMut] using hcnt ℓ') (τ := τ')
        refine ⟨hnd, fun k dty hk => ?_⟩
        obtain ⟨ℓ', τ₀, R₀, rfl, hp, hc⟩ := hmem k dty hk
        exact ⟨ℓ', τ₀, R₀, rfl, hp, by simpa [Val.containsLoanMut] using hc⟩
    | _ => simp [splitPendingByTy]
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ hcnt
    cases τ with
    | pair τ₀ τ₁ =>
      have hcnt₀ : ∀ ℓ', v₀.countLoanMut ℓ' ≤ 1 := fun ℓ' => by
        have h := hcnt ℓ'; simp [Val.countLoanMut] at h; omega
      have hcnt₁ : ∀ ℓ', v₁.countLoanMut ℓ' ≤ 1 := fun ℓ' => by
        have h := hcnt ℓ'; simp [Val.countLoanMut] at h; omega
      obtain ⟨hnd₀, hm₀⟩ := ih₀ hcnt₀ (τ := τ₀)
      obtain ⟨hnd₁, hm₁⟩ := ih₁ hcnt₁ (τ := τ₁)
      simp only [splitPendingByTy, List.filterMap_append]
      refine ⟨List.nodup_append.mpr ⟨hnd₀, hnd₁, fun a ha b hb hab => ?_⟩, fun k dty hk => ?_⟩
      · subst hab
        rcases a with ⟨k₀, dty⟩
        obtain ⟨ℓ', τ', R', hk₀, _, hc₀⟩ := hm₀ k₀ dty ha
        obtain ⟨ℓ'', τ'', R'', hk₁, _, hc₁⟩ := hm₁ k₀ dty hb
        rw [hk₀] at hk₁
        injection hk₁ with hℓ _
        subst hℓ
        have h1 := Val.containsLoanMut_iff_countLoanMut_pos.mp hc₀
        have h2 := Val.containsLoanMut_iff_countLoanMut_pos.mp hc₁
        have h := hcnt ℓ'; simp [Val.countLoanMut] at h; omega
      · rcases List.mem_append.mp hk with h₀ | h₁
        · obtain ⟨ℓ', τ', R', rfl, hp, hc⟩ := hm₀ k dty h₀
          exact ⟨ℓ', τ', R', rfl, List.mem_append_left _ hp, by simp [Val.containsLoanMut, hc]⟩
        · obtain ⟨ℓ', τ', R', rfl, hp, hc⟩ := hm₁ k dty h₁
          exact ⟨ℓ', τ', R', rfl, List.mem_append_right _ hp, by simp [Val.containsLoanMut, hc]⟩
    | _ => simp [splitPendingByTy]

theorem ReorgITreeM.splitPendingMutBorrow_preserves_pendingProjSlotWF
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole} {pipeId : AbsId} {A_pipe : RegionAbs}
    {ℓ : Loan} {τ_in : Ty} {v_gb : Val} {R_reg : List RegionVar}
    {pre_p suf_p : List AbsProj}
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan (splitPendingByTy R_reg v_gb τ_in).1 = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
    (hpending : A_pipe.projs = pre_p ++ [.pendingProjBorrows ℓ τ_in R_reg] ++ suf_p)
    (huniqPipe : Ω₂.UniqueAbsAt pipeId)
    (hnoOtherPend : ∀ B ∈ Ω₂.abs, ∀ p ∈ (if B.absId == pipeId then pre_p ++ suf_p else B.projs),
      ¬ (p.isPendingProjBorrows = Bool.true ∧
        (p.containsLoan ℓ = Bool.true ∨
          ∃ ℓ' τ' R', AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTy R_reg v_gb τ_in).2.2 ∧
            p.containsLoan ℓ' = Bool.true)))
    (hulm : Ω.UniqueLoanMut)
    (hwf : Ω.PendingProjSlotWF) :
    (Ω₂.updateAbs pipeId (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
      (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)).PendingProjSlotWF := by
  have hwf₂ : Ω₂.PendingProjSlotWF := (hwf.of_update hupd₁).of_update hupd₂
  have hsub_pipe : (pre_p ++ suf_p).Sublist A_pipe.projs :=
    hpending ▸ sublist_erase_mid pre_p _ suf_p
  have hcnt_gb : ∀ ℓ', v_gb.countLoanMut ℓ' ≤ 1 := fun ℓ' => by
    obtain ⟨id, v₀, v_new, hid₀, _, _, hbal⟩ :=
      (state_update_hole_balance (valStepAdditive_countLoanMut ℓ').toHoleAdditive hbor hupd₁
        (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)).1 hnotInAbs
    have hle_v₀ := (atMostOneLoanMut_iff.mp (hulm ℓ')).1 id v₀ hid₀
    have hbot : (Val.bot (.refMut 0 v_gb.ty)).countLoanMut ℓ' = 0 := rfl
    have hbor_c : (Val.borrowMut ℓ v_gb).countLoanMut ℓ' = v_gb.countLoanMut ℓ' := rfl
    omega
  obtain ⟨hnd_new, hmem_new⟩ := splitPendingByTy_projs_pendingBorrowsData_nodup R_reg hcnt_gb (τ := τ_in)
  refine {
    inSlotNodup := fun B' hB' => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases he : (B.absId == pipeId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hpipe huniqPipe hB he; subst hBA
        simp only [he, ↓reduceIte, RegionAbs.pendingProjLoansData]
        rw [List.filterMap_append]
        have heq_new : (splitPendingByTy R_reg v_gb τ_in).2.2.filterMap
            AbsProj.pendingProjLoansSlotData? = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro p hp
          have hnp := splitPendingByTy_projs_no_pendingLoans R_reg v_gb τ_in p hp
          cases p <;> simp only [AbsProj.isPendingProjLoans] at hnp <;>
            first | exact False.elim (Bool.false_ne_true hnp.symm) | simp [AbsProj.pendingProjLoansSlotData?]
        rw [heq_new, List.append_nil]
        exact (List.Sublist.filterMap _ hsub_pipe).nodup (hwf₂.inSlotNodup B hB)
      · simp [Bool.eq_false_iff.mpr he, hwf₂.inSlotNodup B hB]
    outSlotNodup := fun B' hB' => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases he : (B.absId == pipeId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hpipe huniqPipe hB he; subst hBA
        simp only [he, ↓reduceIte, RegionAbs.pendingProjBorrowsData]
        rw [List.filterMap_append]
        refine List.nodup_append.mpr ⟨(List.Sublist.filterMap _ hsub_pipe).nodup (hwf₂.outSlotNodup B hB),
          hnd_new, fun a ha b hb hab => ?_⟩
        subst hab
        rcases a with ⟨k, dty⟩
        obtain ⟨ℓ', τ', R', rfl, hp_new, _⟩ := hmem_new k dty hb
        obtain ⟨p, hp_old, hpm⟩ := List.mem_filterMap.mp ha
        cases p with
        | pendingProjBorrows ℓ₀ τ₀ R₀ =>
          simp only [AbsProj.pendingProjBorrowsSlotData?, Option.map_eq_some_iff, Prod.mk.injEq,
            SlotKey.pending.injEq] at hpm
          obtain ⟨dty', _, ⟨hℓeq, hReq⟩, _⟩ := hpm
          subst hℓeq; subst hReq
          exact hnoOtherPend B hB (.pendingProjBorrows ℓ₀ τ₀ R₀) (by simp [he, hp_old])
            ⟨rfl, .inr ⟨ℓ₀, τ', R₀, hp_new, by simp [AbsProj.containsLoan]⟩⟩
        | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ =>
          simp [AbsProj.pendingProjBorrowsSlotData?] at hpm
      · simp [Bool.eq_false_iff.mpr he, hwf₂.outSlotNodup B hB]
    pendRegionsNodup := fun ℓ' => by
      have hsub : ((Ω₂.updateAbs pipeId (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
          (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)).abs.flatMap fun B =>
          (B.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ').flatMap AbsProj.regions).Sublist
          (Ω₂.abs.flatMap fun B =>
            (B.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ').flatMap AbsProj.regions) := by
        dsimp only [State.updateAbs]
        rw [List.flatMap_map]
        refine List.Sublist.flatMap_right Ω₂.abs fun B hB => ?_
        by_cases he : (B.absId == pipeId) = Bool.true
        · have hBA := eq_of_find?_of_countP_le_one hpipe huniqPipe hB he; subst hBA
          simp only [he, ↓reduceIte]
          rw [List.filter_append]
          have heq_new : ((splitPendingByTy R_reg v_gb τ_in).2.2.filter fun p =>
              p.isPendingProjLoans && p.containsLoan ℓ') = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp
            simp [splitPendingByTy_projs_no_pendingLoans R_reg v_gb τ_in p hp]
          rw [heq_new, List.append_nil]
          exact List.Sublist.flatMap_left _ (List.Sublist.filter _ hsub_pipe)
        · simp [Bool.eq_false_iff.mpr he]
      exact hsub.nodup (hwf₂.pendRegionsNodup ℓ')
    loanNoRefInRef := fun B' hB' ℓ' τ' R' hp => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases he : (B.absId == pipeId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hpipe huniqPipe hB he; subst hBA
        simp only [he, ↓reduceIte] at hp
        rcases List.mem_append.mp hp with hp_old | hp_new
        · exact hwf₂.loanNoRefInRef B hB ℓ' τ' R' (hsub_pipe.subset hp_old)
        · have hnp := splitPendingByTy_projs_no_pendingLoans R_reg v_gb τ_in _ hp_new
          simp [AbsProj.isPendingProjLoans] at hnp
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hp
        exact hwf₂.loanNoRefInRef B hB ℓ' τ' R' hp
  }

private theorem splitPendingByTyDag_projs_no_pendingLoans (R : List RegionVar) (v : Val) (τ : Ty) :
    ∀ p ∈ (splitPendingByTyDag R v τ).2.2, p.isPendingProjLoans = Bool.false := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro p hp; cases τ <;> simp [splitPendingByTyDag] at hp
  | borrowShr _ _ =>
    intro p hp; cases τ <;> dsimp only [splitPendingByTyDag] at hp <;>
      first | cases hp | (split at hp <;> cases hp)
  | symB _ _ =>
    intro p hp; cases τ <;> dsimp only [splitPendingByTyDag] at hp <;>
      split at hp <;> simp at hp <;> subst hp <;> rfl
  | loanMut _ _ =>
    intro p hp
    cases τ with
    | refMut _ _ =>
      dsimp only [splitPendingByTyDag] at hp; split at hp
      · simp only [List.mem_singleton] at hp; subst hp; rfl
      · cases hp
    | _ => simp [splitPendingByTyDag] at hp
  | left _ _ ih =>
    intro p hp; cases τ with
    | sum τ₀ _ => exact ih τ₀ p hp
    | _ => simp [splitPendingByTyDag] at hp
  | right _ _ ih =>
    intro p hp; cases τ with
    | sum _ τ₁ => exact ih τ₁ p hp
    | _ => simp [splitPendingByTyDag] at hp
  | borrowMut _ w ih =>
    intro p hp; cases τ with
    | refMut _ τ' =>
      dsimp only [splitPendingByTyDag] at hp
      split at hp <;> exact ih τ' p hp
    | _ => simp [splitPendingByTyDag] at hp
  | pair _ _ ih₀ ih₁ =>
    intro p hp; cases τ with
    | pair τ₀ τ₁ =>
      simp only [splitPendingByTyDag, List.mem_append] at hp
      rcases hp with h₀ | h₁
      · exact ih₀ τ₀ p h₀
      · exact ih₁ τ₁ p h₁
    | _ => simp [splitPendingByTyDag] at hp

private theorem splitPendingByTyDag_projs_pendingBorrowsData_nodup (R : List RegionVar) :
    ∀ {v : Val} {τ : Ty},
      (∀ ℓ', v.countLoanMut ℓ' ≤ 1) →
      ((splitPendingByTyDag R v τ).2.2.filterMap AbsProj.pendingProjBorrowsSlotData?).Nodup ∧
      ∀ k dty, (k, dty) ∈ (splitPendingByTyDag R v τ).2.2.filterMap AbsProj.pendingProjBorrowsSlotData? →
        ∃ ℓ' τ' R', k = SlotKey.pending ℓ' R' ∧
          AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTyDag R v τ).2.2 ∧
          v.containsLoanMut ℓ' = Bool.true ∧ ¬ R'.Disjoint R' := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ =>
    intro τ _
    cases τ <;> simp [splitPendingByTyDag]
  | borrowShr _ _ =>
    intro τ _
    cases τ <;> dsimp only [splitPendingByTyDag] <;> (try split) <;> simp
  | symB _ _ =>
    intro τ _
    cases τ <;> dsimp only [splitPendingByTyDag] <;>
      split <;> simp [List.filterMap, AbsProj.pendingProjBorrowsSlotData?]
  | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro τ _
    cases τ <;> simp [splitPendingByTyDag]
  | loanMut ℓ_m τ_m =>
    intro τ _
    cases τ with
    | refMut ρ' τ_r =>
      dsimp only [splitPendingByTyDag]
      split
      · rename_i hany
        have hdisj_self : ¬ R.Disjoint R := by
          cases R with
          | nil => simp [Ty.containsAnyRegion] at hany
          | cons r rs => exact fun hd => hd List.mem_cons_self List.mem_cons_self
        simp only [List.filterMap_cons, List.filterMap_nil, AbsProj.pendingProjBorrowsSlotData?]
        cases hgb : giveBackDataTy? R τ_m with
        | none => simp
        | some dty =>
          simp only [Option.map_some, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
            List.nodup_nil, and_self, List.mem_singleton, Prod.mk.injEq, true_and]
          rintro k dty' ⟨h1, h2⟩; subst h1; subst h2
          exact ⟨ℓ_m, τ_m, R, rfl, rfl, by simp [Val.containsLoanMut], hdisj_self⟩
      · simp
    | _ => simp [splitPendingByTyDag]
  | left w _ ih =>
    intro τ hcnt
    cases τ with
    | sum τ₀ τ₁ => exact ih (fun ℓ' => by simpa [Val.countLoanMut] using hcnt ℓ')
    | _ => simp [splitPendingByTyDag]
  | right w _ ih =>
    intro τ hcnt
    cases τ with
    | sum τ₀ τ₁ => exact ih (fun ℓ' => by simpa [Val.countLoanMut] using hcnt ℓ')
    | _ => simp [splitPendingByTyDag]
  | borrowMut ℓ_b w ih =>
    intro τ hcnt
    cases τ with
    | refMut ρ' τ' =>
      dsimp only [splitPendingByTyDag]
      split
      · obtain ⟨hnd, hmem⟩ := ih (fun ℓ' => by simpa [Val.countLoanMut] using hcnt ℓ') (τ := τ')
        refine ⟨hnd, fun k dty hk => ?_⟩
        obtain ⟨ℓ', τ₀, R₀, rfl, hp, hc, hdj⟩ := hmem k dty hk
        exact ⟨ℓ', τ₀, R₀, rfl, hp, by simpa [Val.containsLoanMut] using hc, hdj⟩
      · obtain ⟨hnd, hmem⟩ := ih (fun ℓ' => by simpa [Val.countLoanMut] using hcnt ℓ') (τ := τ')
        refine ⟨hnd, fun k dty hk => ?_⟩
        obtain ⟨ℓ', τ₀, R₀, rfl, hp, hc, hdj⟩ := hmem k dty hk
        exact ⟨ℓ', τ₀, R₀, rfl, hp, by simpa [Val.containsLoanMut] using hc, hdj⟩
    | _ => simp [splitPendingByTyDag]
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ hcnt
    cases τ with
    | pair τ₀ τ₁ =>
      have hcnt₀ : ∀ ℓ', v₀.countLoanMut ℓ' ≤ 1 := fun ℓ' => by
        have h := hcnt ℓ'; simp [Val.countLoanMut] at h; omega
      have hcnt₁ : ∀ ℓ', v₁.countLoanMut ℓ' ≤ 1 := fun ℓ' => by
        have h := hcnt ℓ'; simp [Val.countLoanMut] at h; omega
      obtain ⟨hnd₀, hm₀⟩ := ih₀ hcnt₀ (τ := τ₀)
      obtain ⟨hnd₁, hm₁⟩ := ih₁ hcnt₁ (τ := τ₁)
      simp only [splitPendingByTyDag, List.filterMap_append]
      refine ⟨List.nodup_append.mpr ⟨hnd₀, hnd₁, fun a ha b hb hab => ?_⟩, fun k dty hk => ?_⟩
      · subst hab
        rcases a with ⟨k₀, dty⟩
        obtain ⟨ℓ', τ', R', hk₀, _, hc₀, _⟩ := hm₀ k₀ dty ha
        obtain ⟨ℓ'', τ'', R'', hk₁, _, hc₁, _⟩ := hm₁ k₀ dty hb
        rw [hk₀] at hk₁
        injection hk₁ with hℓ _
        subst hℓ
        have h1 := Val.containsLoanMut_iff_countLoanMut_pos.mp hc₀
        have h2 := Val.containsLoanMut_iff_countLoanMut_pos.mp hc₁
        have h := hcnt ℓ'; simp [Val.countLoanMut] at h; omega
      · rcases List.mem_append.mp hk with h₀ | h₁
        · obtain ⟨ℓ', τ', R', rfl, hp, hc, hdj⟩ := hm₀ k dty h₀
          exact ⟨ℓ', τ', R', rfl, List.mem_append_left _ hp, by simp [Val.containsLoanMut, hc], hdj⟩
        · obtain ⟨ℓ', τ', R', rfl, hp, hc, hdj⟩ := hm₁ k dty h₁
          exact ⟨ℓ', τ', R', rfl, List.mem_append_right _ hp, by simp [Val.containsLoanMut, hc], hdj⟩
    | _ => simp [splitPendingByTyDag]

theorem ReorgITreeM.splitPendingMutBorrowMulti_preserves_pendingProjSlotWF
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ_in : Ty} {v_gb : Val} {targets : List SplitPendingTarget}
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in).1 = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe,
      Ω₂.findAbs? t.pipeId = some A_pipe ∧
      Ω₂.UniqueAbsAt t.pipeId ∧
      A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p ∧
      (match h_loan.root with | .abs absId _ => A_pipe.waitsOn.contains absId | _ => Bool.true) = Bool.true)
    (hnoOtherPend : ∀ B ∈ Ω₂.abs,
      ∀ p ∈ (match targets.find? (fun t => t.pipeId == B.absId) with
        | some t => t.pre_p ++ t.suf_p
        | Option.none => B.projs),
        ¬ (p.isPendingProjBorrows = Bool.true ∧
          (p.containsLoan ℓ = Bool.true ∨
            ∃ t ∈ targets, ∃ ℓ' τ' R',
              AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTyDag t.R_reg v_gb τ_in).2.2 ∧
              p.containsLoan ℓ' = Bool.true)))
    (hulm : Ω.UniqueLoanMut)
    (hwf : Ω.PendingProjSlotWF) :
    (updateAbsListMulti Ω₂ targets v_gb τ_in).PendingProjSlotWF := by
  have hwf₂ : Ω₂.PendingProjSlotWF := (hwf.of_update hupd₁).of_update hupd₂
  have hcnt_gb : ∀ ℓ', v_gb.countLoanMut ℓ' ≤ 1 := fun ℓ' => by
    obtain ⟨id, v₀, v_new, hid₀, _, _, hbal⟩ :=
      (state_update_hole_balance (valStepAdditive_countLoanMut ℓ').toHoleAdditive hbor hupd₁
        (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)).1 hnotInAbs
    have hle_v₀ := (atMostOneLoanMut_iff.mp (hulm ℓ')).1 id v₀ hid₀
    have hbot : (Val.bot (.refMut 0 v_gb.ty)).countLoanMut ℓ' = 0 := rfl
    have hbor_c : (Val.borrowMut ℓ v_gb).countLoanMut ℓ' = v_gb.countLoanMut ℓ' := rfl
    omega
  have htarget_sub : ∀ {B : RegionAbs} {t : SplitPendingTarget},
      B ∈ Ω₂.abs → targets.find? (fun t' => t'.pipeId == B.absId) = some t →
      t ∈ targets ∧ (t.pre_p ++ t.suf_p).Sublist B.projs := by
    intro B t hB hf
    have ht_mem := List.mem_of_find?_eq_some hf
    have heq_id : (t.pipeId == B.absId) = Bool.true :=
      @List.find?_some _ (fun t' => t'.pipeId == B.absId) t targets hf
    obtain ⟨A_pipe, hfind, huniq, hprojs, _⟩ := hpipes t ht_mem
    have hBA := eq_of_find?_of_countP_le_one hfind huniq hB (beq_iff_eq.mpr (beq_iff_eq.mp heq_id).symm)
    subst hBA
    exact ⟨ht_mem, hprojs ▸ sublist_erase_mid t.pre_p _ t.suf_p⟩
  refine {
    inSlotNodup := fun B' hB' => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      cases hf : targets.find? (fun t => t.pipeId == B.absId) with
      | none => exact hwf₂.inSlotNodup B hB
      | some t =>
        have hsub_pipe := (htarget_sub hB hf).2
        have hsub_loans : ((t.pre_p ++ t.suf_p).filterMap AbsProj.pendingProjLoansSlotData?).Nodup :=
          (List.Sublist.filterMap _ hsub_pipe).nodup (hwf₂.inSlotNodup B hB)
        rw [RegionAbs.pendingProjLoansData, List.filterMap_append]
        have heq_new : (splitPendingByTyDag t.R_reg v_gb τ_in).2.2.filterMap
            AbsProj.pendingProjLoansSlotData? = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro p hp
          have hnp := splitPendingByTyDag_projs_no_pendingLoans t.R_reg v_gb τ_in p hp
          cases p <;> simp only [AbsProj.isPendingProjLoans] at hnp <;>
            first | exact False.elim (Bool.false_ne_true hnp.symm) | simp [AbsProj.pendingProjLoansSlotData?]
        rw [heq_new, List.append_nil]
        exact hsub_loans
    outSlotNodup := fun B' hB' => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      cases hf : targets.find? (fun t => t.pipeId == B.absId) with
      | none => exact hwf₂.outSlotNodup B hB
      | some t =>
        obtain ⟨ht_mem, hsub_pipe⟩ := htarget_sub hB hf
        obtain ⟨hnd_new, hmem_new⟩ := splitPendingByTyDag_projs_pendingBorrowsData_nodup t.R_reg hcnt_gb (τ := τ_in)
        have hsub_bor : ((t.pre_p ++ t.suf_p).filterMap AbsProj.pendingProjBorrowsSlotData?).Nodup :=
          (List.Sublist.filterMap _ hsub_pipe).nodup (hwf₂.outSlotNodup B hB)
        rw [RegionAbs.pendingProjBorrowsData, List.filterMap_append]
        refine List.nodup_append.mpr ⟨hsub_bor, hnd_new, fun a ha b hb hab => ?_⟩
        subst hab
        rcases a with ⟨k, dty⟩
        obtain ⟨ℓ', τ', R', rfl, hp_new, _, _⟩ := hmem_new k dty hb
        obtain ⟨p, hp_old, hpm⟩ := List.mem_filterMap.mp ha
        cases p with
        | pendingProjBorrows ℓ₀ τ₀ R₀ =>
          simp only [AbsProj.pendingProjBorrowsSlotData?, Option.map_eq_some_iff, Prod.mk.injEq,
            SlotKey.pending.injEq] at hpm
          obtain ⟨dty', _, ⟨hℓeq, hReq⟩, _⟩ := hpm
          subst hℓeq; subst hReq
          exact hnoOtherPend B hB (.pendingProjBorrows ℓ₀ τ₀ R₀) (by simp [hf, hp_old])
            ⟨rfl, .inr ⟨t, ht_mem, ℓ₀, τ', R₀, hp_new, by simp [AbsProj.containsLoan]⟩⟩
        | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ =>
          simp [AbsProj.pendingProjBorrowsSlotData?] at hpm
    pendRegionsNodup := fun ℓ' => by
      have hsub : ((updateAbsListMulti Ω₂ targets v_gb τ_in).abs.flatMap fun B =>
          (B.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ').flatMap AbsProj.regions).Sublist
          (Ω₂.abs.flatMap fun B =>
            (B.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ').flatMap AbsProj.regions) := by
        dsimp only [updateAbsListMulti]
        rw [List.flatMap_map]
        refine List.Sublist.flatMap_right Ω₂.abs fun B hB => ?_
        cases hf : targets.find? (fun t => t.pipeId == B.absId) with
        | none => exact List.Sublist.refl _
        | some t =>
          have hsub_pipe := (htarget_sub hB hf).2
          rw [List.filter_append]
          have heq_new : ((splitPendingByTyDag t.R_reg v_gb τ_in).2.2.filter fun p =>
              p.isPendingProjLoans && p.containsLoan ℓ') = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp
            simp [splitPendingByTyDag_projs_no_pendingLoans t.R_reg v_gb τ_in p hp]
          rw [heq_new, List.append_nil]
          exact List.Sublist.flatMap_left _ (List.Sublist.filter _ hsub_pipe)
      exact hsub.nodup (hwf₂.pendRegionsNodup ℓ')
    loanNoRefInRef := fun B' hB' ℓ' τ' R' hp => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      cases hf : targets.find? (fun t => t.pipeId == B.absId) with
      | none =>
        simp only [hf] at hp
        exact hwf₂.loanNoRefInRef B hB ℓ' τ' R' hp
      | some t =>
        have hsub_pipe := (htarget_sub hB hf).2
        simp only [hf] at hp
        rcases List.mem_append.mp hp with hp_old | hp_new
        · exact hwf₂.loanNoRefInRef B hB ℓ' τ' R' (hsub_pipe.subset hp_old)
        · have hnp := splitPendingByTyDag_projs_no_pendingLoans t.R_reg v_gb τ_in _ hp_new
          simp [AbsProj.isPendingProjLoans] at hnp
  }

theorem StateRelITree.clearAbs_preserves_pendingProjSlotWF {Ω_l : State} {A : RegionAbs}
    (hwf : Ω_l.PendingProjSlotWF) : (Ω_l.removeAbs A.absId).PendingProjSlotWF :=
  hwf.removeAbs A.absId

theorem StateRelITree.mergeAbs_preserves_pendingProjSlotWF {Ω_l : State} {A₀ A₁ A : RegionAbs}
    (hm : MergeAbs A₀ A₁ A)
    (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = Bool.false)
    (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = Bool.false)
    (hwf : Ω_l.PendingProjSlotWF) :
    (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).PendingProjSlotWF := by
  have hwf_rem := (hwf.removeAbs A₀.absId).removeAbs A₁.absId
  have hA_np : ∀ p ∈ A.projs, p.isPending = Bool.false := fun p hp => by
    rcases hm.mem_projs_imp hp with h₀ | h₁
    · exact hnoPending₀ p h₀
    · exact hnoPending₁ p h₁
  have hA_emptyL : A.pendingProjLoansData = [] := by
    simp only [RegionAbs.pendingProjLoansData, List.filterMap_eq_nil_iff]
    intro p hp; have h := hA_np p hp
    cases p <;> simp only [AbsProj.isPending] at h <;>
      first | exact False.elim (Bool.false_ne_true h.symm) | simp [AbsProj.pendingProjLoansSlotData?]
  have hA_emptyB : A.pendingProjBorrowsData = [] := by
    simp only [RegionAbs.pendingProjBorrowsData, List.filterMap_eq_nil_iff]
    intro p hp; have h := hA_np p hp
    cases p <;> simp only [AbsProj.isPending] at h <;>
      first | exact False.elim (Bool.false_ne_true h.symm) | simp [AbsProj.pendingProjBorrowsSlotData?]
  refine {
    inSlotNodup := fun C hC => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC | rfl
      · exact hwf_rem.inSlotNodup C hC
      · rw [hA_emptyL]; exact .nil
    outSlotNodup := fun C hC => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC | rfl
      · exact hwf_rem.outSlotNodup C hC
      · rw [hA_emptyB]; exact .nil
    pendRegionsNodup := fun ℓ => by
      have heq : (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ) = [] := by
        rw [List.filter_eq_nil_iff]; intro p hp; have := hA_np p hp
        cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans]
      simp only [State.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, heq, List.flatMap_nil]
      exact hwf_rem.pendRegionsNodup ℓ
    loanNoRefInRef := fun C hC ℓ τ R hp => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC | rfl
      · exact hwf_rem.loanNoRefInRef C hC ℓ τ R hp
      · have := hA_np _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
  }

private theorem sublist_exists_perm_append {α : Type _} {xs ys : List α} (h : xs.Sublist ys) :
    ∃ ex, ys.Perm (xs ++ ex) := by
  induction h with
  | slnil => exact ⟨[], .refl _⟩
  | cons a hsub ih =>
    obtain ⟨ex, he⟩ := ih
    exact ⟨a :: ex, (he.cons a).trans List.perm_middle.symm⟩
  | cons_cons a hsub ih =>
    obtain ⟨ex, he⟩ := ih
    exact ⟨ex, he.cons a⟩

private theorem MergeAbs.projs_sublist_perm {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A) :
    ∃ l, l.Perm (A₀.projs ++ A₁.projs) ∧ A.projs.Sublist l := by
  induction hm with
  | union => exact ⟨_, .refl _, .refl _⟩
  | mutCancel _ _ _ ih => exact ih
  | sharedCancel _ _ _ ih => exact ih
  | @projCancel B₀ B₁ _ _ _ _ _ _ pre₀ suf₀ pre₁ suf₁ h₀ h₁ _ _ _ ih =>
    obtain ⟨l, hperm, hsub⟩ := ih
    have hsub_all : (pre₀ ++ suf₀ ++ (pre₁ ++ suf₁)).Sublist (B₀.projs ++ B₁.projs) := by
      rw [h₀, h₁]
      exact (sublist_erase_mid pre₀ _ suf₀).append (sublist_erase_mid pre₁ _ suf₁)
    obtain ⟨ex, hex⟩ := sublist_exists_perm_append hsub_all
    exact ⟨l ++ ex, (List.Perm.append hperm (.refl ex)).trans hex.symm,
      hsub.trans (List.sublist_append_left _ _)⟩

theorem StateRelITree.mergeAbsWaits_preserves_pendingProjSlotWF {Ω_l : State} {A₀ A₁ A : RegionAbs}
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hm : MergeAbs A₀ A₁ A)
    (hdisjPendingLoans : ∀ p ∈ A₀.pendingProjLoansData, ∀ q ∈ A₁.pendingProjLoansData, p.1 ≠ q.1)
    (hdisjPendingBorrows : ∀ p ∈ A₀.pendingProjBorrowsData, ∀ q ∈ A₁.pendingProjBorrowsData, p.1 ≠ q.1)
    (hwf : Ω_l.PendingProjSlotWF) :
    (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A.absId A₀.absId).rewriteWaitsOnAll
      A.absId A₁.absId).pushAbs A).PendingProjSlotWF := by
  have hA₀m := List.mem_of_find?_eq_some hA₀
  have hA₁m := List.mem_of_find?_eq_some hA₁
  obtain ⟨l_p, hperm_p, hsub_p⟩ := hm.projs_sublist_perm
  have hnd_L : ((A₀.projs ++ A₁.projs).filterMap AbsProj.pendingProjLoansSlotData?).Nodup := by
    rw [List.filterMap_append]
    exact List.nodup_append.mpr ⟨hwf.inSlotNodup A₀ hA₀m, hwf.inSlotNodup A₁ hA₁m,
      fun p hp q hq he => hdisjPendingLoans p hp q hq (congrArg Prod.fst he)⟩
  have hnd_B : ((A₀.projs ++ A₁.projs).filterMap AbsProj.pendingProjBorrowsSlotData?).Nodup := by
    rw [List.filterMap_append]
    exact List.nodup_append.mpr ⟨hwf.outSlotNodup A₀ hA₀m, hwf.outSlotNodup A₁ hA₁m,
      fun p hp q hq he => hdisjPendingBorrows p hp q hq (congrArg Prod.fst he)⟩
  let Ω_rem := (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId
  let Ω_rw := (Ω_rem.rewriteWaitsOnAll A.absId A₀.absId).rewriteWaitsOnAll A.absId A₁.absId
  have hrem_wf : Ω_rem.PendingProjSlotWF := (hwf.removeAbs A₀.absId).removeAbs A₁.absId
  have hrw_projs : Ω_rw.abs.map RegionAbs.projs = Ω_rem.abs.map RegionAbs.projs := by
    simp [Ω_rw, State.rewriteWaitsOnAll, List.map_map, Function.comp_def]
  have hrw_wf : Ω_rw.PendingProjSlotWF := hrem_wf.of_abs_projs_eq hrw_projs
  refine {
    inSlotNodup := fun C hC => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC | rfl
      · exact hrw_wf.inSlotNodup C hC
      · exact (List.Sublist.filterMap _ hsub_p).nodup ((hperm_p.symm.filterMap _).nodup hnd_L)
    outSlotNodup := fun C hC => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC | rfl
      · exact hrw_wf.outSlotNodup C hC
      · exact (List.Sublist.filterMap _ hsub_p).nodup ((hperm_p.symm.filterMap _).nodup hnd_B)
    pendRegionsNodup := fun ℓ => by
      let f : RegionAbs → List RegionVar := fun C =>
        (C.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions
      have hne_list : A₀ ≠ A₁ := fun he => hne (congrArg RegionAbs.absId he)
      have hnot₀ : A₀ ∉ Ω_rem.abs := fun hm => by
        simp [Ω_rem, State.removeAbs, List.mem_filter] at hm
      have hnot₁ : A₁ ∉ Ω_rem.abs := fun hm => by
        simp [Ω_rem, State.removeAbs, List.mem_filter] at hm
      have hsub_rem : Ω_rem.abs.Sublist ((Ω_l.abs.erase A₀).erase A₁) :=
        sublist_erase_of_not_mem' (sublist_erase_of_not_mem' (List.filter_sublist.trans List.filter_sublist) hnot₀) hnot₁
      have hperm_abs : ((Ω_l.abs.erase A₀).erase A₁ ++ [A₀, A₁]).Perm Ω_l.abs := by
        have hp₀ := List.perm_cons_erase hA₀m
        have hA₁_er : A₁ ∈ Ω_l.abs.erase A₀ := (List.mem_erase_of_ne hne_list.symm).mpr hA₁m
        have hp₁ := List.perm_cons_erase hA₁_er
        have hp2 : Ω_l.abs.Perm (A₀ :: A₁ :: (Ω_l.abs.erase A₀).erase A₁) :=
          hp₀.trans (hp₁.cons A₀)
        exact (List.perm_append_comm.trans (by simp)).trans hp2.symm
      have hnd_er : (((Ω_l.abs.erase A₀).erase A₁ ++ [A₀, A₁]).flatMap f).Nodup := by
        have h1 : (Ω_l.abs.flatMap f).Nodup := hwf.pendRegionsNodup ℓ
        rw [List.flatMap_def] at h1 ⊢
        exact ((hperm_abs.symm.map f).flatten).nodup h1
      have hsub_all : ((Ω_rem.abs ++ [A₀, A₁]).flatMap f).Sublist (((Ω_l.abs.erase A₀).erase A₁ ++ [A₀, A₁]).flatMap f) :=
        List.Sublist.flatMap_left f (hsub_rem.append (.refl _))
      have hnd_rem_pair : (Ω_rem.abs.flatMap f ++ (f A₀ ++ f A₁)).Nodup := by
        simpa [List.flatMap_append, f] using hsub_all.nodup hnd_er
      have hrw_flat : Ω_rw.abs.flatMap f = Ω_rem.abs.flatMap f := by
        have hm := congrArg (List.map fun ps => (ps.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) hrw_projs
        simp only [List.map_map, Function.comp_def] at hm
        rw [List.flatMap_def, List.flatMap_def]
        exact congrArg List.flatten hm
      have hsub_A : (f A).Sublist ((l_p.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) :=
        List.Sublist.flatMap_left _ (hsub_p.filter _)
      have hperm_A : (f A₀ ++ f A₁).Perm
          ((l_p.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) := by
        have hf_app : f A₀ ++ f A₁ = ((A₀.projs ++ A₁.projs).filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions := by
          simp [f, List.filter_append, List.flatMap_append]
        rw [hf_app, List.flatMap_def, List.flatMap_def]
        exact ((hperm_p.symm.filter _).map _).flatten
      have hnd_rw_lp : (Ω_rw.abs.flatMap f ++
          ((l_p.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions)).Nodup := by
        rw [hrw_flat]
        exact (List.Perm.append (.refl _) hperm_A).nodup hnd_rem_pair
      have hsub_fin : ((Ω_rw.pushAbs A).abs.flatMap f).Sublist
          (Ω_rw.abs.flatMap f ++ ((l_p.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions)) := by
        simp only [State.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact (List.Sublist.refl _).append hsub_A
      exact hsub_fin.nodup hnd_rw_lp
    loanNoRefInRef := fun C hC ℓ τ R hp => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC | rfl
      · exact hrw_wf.loanNoRefInRef C hC ℓ τ R hp
      · rcases hm.mem_projs_imp hp with h₀ | h₁
        · exact hwf.loanNoRefInRef A₀ hA₀m ℓ τ R h₀
        · exact hwf.loanNoRefInRef A₁ hA₁m ℓ τ R h₁
  }

theorem StateRelITree.substLoan_preserves_pendingProjSlotWF {Ω_l : State} {ℓ_new ℓ_old : Loan}
    (hfresh : Ω_l.FreshLoan ℓ_new) (hwf_pp : Ω_l.PendingProjWF)
    (hwf : Ω_l.PendingProjSlotWF) :
    (Ω_l.substLoan ℓ_new ℓ_old).PendingProjSlotWF := by
  have hno_pl_new : ∀ C ∈ Ω_l.abs, ∀ τ R, AbsProj.pendingProjLoans ℓ_new τ R ∉ C.projs := by
    intro C hC τ R hp
    obtain ⟨B, hB, hbm, _⟩ := hwf_pp.loan_borrow C hC ℓ_new τ R hp
    exact hfresh (State.containsLoan_of_containsBorrowMut
      (.inr ⟨B, hB, List.any_eq_true.mpr ⟨_, hbm, by simp [Val.containsBorrowMut]⟩⟩))
  have hno_pb_new : ∀ C ∈ Ω_l.abs, ∀ τ R, AbsProj.pendingProjBorrows ℓ_new τ R ∉ C.projs := by
    intro C hC τ R hp
    exact hfresh (State.containsLoan_of_containsLoanMut (hwf_pp.borrow_loan C hC ℓ_new τ R hp))
  let fSlot : SlotKey × DataTy → SlotKey × DataTy := fun (k, dty) =>
    (match k with | .pending ℓ R => .pending (if ℓ == ℓ_old then ℓ_new else ℓ) R | _ => k, dty)
  have hmap_pl : ∀ ps : List AbsProj,
      (ps.map (AbsProj.substLoan ℓ_new ℓ_old)).filterMap AbsProj.pendingProjLoansSlotData? =
        (ps.filterMap AbsProj.pendingProjLoansSlotData?).map fSlot := by
    intro ps; induction ps with
    | nil => rfl
    | cons p ps ih =>
      cases p with
      | pendingProjLoans ℓ τ R =>
        simp only [List.map_cons, AbsProj.substLoan, List.filterMap_cons,
          AbsProj.pendingProjLoansSlotData?]
        cases giveBackDataTy? R τ <;> simp [fSlot, ih]
      | pendingProjBorrows _ _ _ | projLoans _ _ _ | projBorrows _ _ _ =>
        dsimp only [List.map_cons, AbsProj.substLoan, List.filterMap_cons,
          AbsProj.pendingProjLoansSlotData?]
        exact ih
  have hmap_pb : ∀ ps : List AbsProj,
      (ps.map (AbsProj.substLoan ℓ_new ℓ_old)).filterMap AbsProj.pendingProjBorrowsSlotData? =
        (ps.filterMap AbsProj.pendingProjBorrowsSlotData?).map fSlot := by
    intro ps; induction ps with
    | nil => rfl
    | cons p ps ih =>
      cases p with
      | pendingProjBorrows ℓ τ R =>
        simp only [List.map_cons, AbsProj.substLoan, List.filterMap_cons,
          AbsProj.pendingProjBorrowsSlotData?]
        cases giveBackDataTy? R τ <;> simp [fSlot, ih]
      | pendingProjLoans _ _ _ | projLoans _ _ _ | projBorrows _ _ _ =>
        dsimp only [List.map_cons, AbsProj.substLoan, List.filterMap_cons,
          AbsProj.pendingProjBorrowsSlotData?]
        exact ih
  have nodup_map_on : ∀ {α β : Type _} (f : α → β) (l : List α),
      l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup := by
    intro α β f l hnd hinj; induction l with
    | nil => exact .nil
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnd.2 (fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb))⟩
      obtain ⟨y, hy, hyf⟩ := List.mem_map.mp hm
      exact hnd.1 ((hinj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hyf) ▸ hy)
  have pl_inv : ∀ {p : AbsProj} {k : SlotKey} {dty : DataTy},
      p.pendingProjLoansSlotData? = some (k, dty) → ∃ ℓ τ R, p = .pendingProjLoans ℓ τ R ∧ k = .pending ℓ R := by
    intro p k dty hp; cases p with
    | pendingProjLoans ℓ τ R =>
      simp only [AbsProj.pendingProjLoansSlotData?, Option.map_eq_some_iff, Prod.mk.injEq] at hp
      obtain ⟨_, _, rfl, rfl⟩ := hp; exact ⟨ℓ, τ, R, rfl, rfl⟩
    | _ => simp [AbsProj.pendingProjLoansSlotData?] at hp
  have pb_inv : ∀ {p : AbsProj} {k : SlotKey} {dty : DataTy},
      p.pendingProjBorrowsSlotData? = some (k, dty) → ∃ ℓ τ R, p = .pendingProjBorrows ℓ τ R ∧ k = .pending ℓ R := by
    intro p k dty hp; cases p with
    | pendingProjBorrows ℓ τ R =>
      simp only [AbsProj.pendingProjBorrowsSlotData?, Option.map_eq_some_iff, Prod.mk.injEq] at hp
      obtain ⟨_, _, rfl, rfl⟩ := hp; exact ⟨ℓ, τ, R, rfl, rfl⟩
    | _ => simp [AbsProj.pendingProjBorrowsSlotData?] at hp
  refine {
    inSlotNodup := fun C hC => by
      obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      dsimp only [RegionAbs.pendingProjLoansData, RegionAbs.substLoan]
      rw [hmap_pl]
      refine nodup_map_on fSlot _ (hwf.inSlotNodup C₀ hC₀) ?_
      intro a ha b hb heq
      obtain ⟨pa, hpa, hpa_eq⟩ := List.mem_filterMap.mp ha
      obtain ⟨pb, hpb, hpb_eq⟩ := List.mem_filterMap.mp hb
      obtain ⟨ℓa, τa, Ra, rfl, hka⟩ := pl_inv hpa_eq
      obtain ⟨ℓb, τb, Rb, rfl, hkb⟩ := pl_inv hpb_eq
      rcases a with ⟨ka, dtya⟩; rcases b with ⟨kb, dtyb⟩
      simp only at hka hkb; subst hka; subst hkb
      simp only [fSlot, Prod.mk.injEq, SlotKey.pending.injEq] at heq
      rcases heq with ⟨⟨hℓ, hReq⟩, hdty⟩
      have ha_ne : ℓa ≠ ℓ_new := fun he => hno_pl_new C₀ hC₀ τa Ra (he ▸ hpa)
      have hb_ne : ℓb ≠ ℓ_new := fun he => hno_pl_new C₀ hC₀ τb Rb (he ▸ hpb)
      by_cases h1 : ℓa = ℓ_old <;> by_cases h2 : ℓb = ℓ_old
      · rw [h1, h2, hReq, hdty]
      · simp only [h1, beq_self_eq_true, ↓reduceIte, beq_false_of_ne h2, Bool.false_eq_true] at hℓ
        exact absurd hℓ.symm hb_ne
      · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, h2, beq_self_eq_true] at hℓ
        exact absurd hℓ ha_ne
      · simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at hℓ
        rw [hℓ, hReq, hdty]
    outSlotNodup := fun C hC => by
      obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      dsimp only [RegionAbs.pendingProjBorrowsData, RegionAbs.substLoan]
      rw [hmap_pb]
      refine nodup_map_on fSlot _ (hwf.outSlotNodup C₀ hC₀) ?_
      intro a ha b hb heq
      obtain ⟨pa, hpa, hpa_eq⟩ := List.mem_filterMap.mp ha
      obtain ⟨pb, hpb, hpb_eq⟩ := List.mem_filterMap.mp hb
      obtain ⟨ℓa, τa, Ra, rfl, hka⟩ := pb_inv hpa_eq
      obtain ⟨ℓb, τb, Rb, rfl, hkb⟩ := pb_inv hpb_eq
      rcases a with ⟨ka, dtya⟩; rcases b with ⟨kb, dtyb⟩
      simp only at hka hkb; subst hka; subst hkb
      simp only [fSlot, Prod.mk.injEq, SlotKey.pending.injEq] at heq
      rcases heq with ⟨⟨hℓ, hReq⟩, hdty⟩
      have ha_ne : ℓa ≠ ℓ_new := fun he => hno_pb_new C₀ hC₀ τa Ra (he ▸ hpa)
      have hb_ne : ℓb ≠ ℓ_new := fun he => hno_pb_new C₀ hC₀ τb Rb (he ▸ hpb)
      by_cases h1 : ℓa = ℓ_old <;> by_cases h2 : ℓb = ℓ_old
      · rw [h1, h2, hReq, hdty]
      · simp only [h1, beq_self_eq_true, ↓reduceIte, beq_false_of_ne h2, Bool.false_eq_true] at hℓ
        exact absurd hℓ.symm hb_ne
      · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, h2, beq_self_eq_true] at hℓ
        exact absurd hℓ ha_ne
      · simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at hℓ
        rw [hℓ, hReq, hdty]
    pendRegionsNodup := fun ℓ => by
      by_cases hnew : ℓ = ℓ_new
      · subst ℓ
        have hgo : ∀ ps : List AbsProj, (∀ τ R, AbsProj.pendingProjLoans ℓ_new τ R ∉ ps) →
            ((ps.map (AbsProj.substLoan ℓ_new ℓ_old)).filter
              (fun p => p.isPendingProjLoans && p.containsLoan ℓ_new)).flatMap AbsProj.regions =
            (ps.filter (fun p => p.isPendingProjLoans && p.containsLoan ℓ_old)).flatMap AbsProj.regions := by
          intro ps hno; induction ps with
          | nil => rfl
          | cons p ps ih =>
            have ih' := ih (fun τ R hm => hno τ R (.tail _ hm))
            cases p with
            | pendingProjLoans ℓ₀ τ₀ R₀ =>
              have hne_n : ℓ₀ ≠ ℓ_new := fun he => hno τ₀ R₀ (he ▸ .head _)
              simp only [List.map_cons, AbsProj.substLoan, List.filter_cons,
                AbsProj.isPendingProjLoans, AbsProj.containsLoan, Bool.true_and]
              by_cases ho : ℓ₀ = ℓ_old
              · subst ho; simp only [beq_self_eq_true, ↓reduceIte, List.flatMap_cons]
                exact congrArg (_ ++ ·) ih'
              · simp only [beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte,
                  beq_false_of_ne (Ne.symm hne_n), beq_false_of_ne (Ne.symm ho)]
                exact ih'
            | pendingProjBorrows _ _ _ | projLoans _ _ _ | projBorrows _ _ _ =>
              dsimp only [List.map_cons, AbsProj.substLoan, List.filter_cons,
                AbsProj.isPendingProjLoans, Bool.false_and]
              exact ih'
        have hnod_old := hwf.pendRegionsNodup ℓ_old
        have hsub : ((Ω_l.substLoan ℓ_new ℓ_old).abs.flatMap fun C =>
            (C.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ_new).flatMap AbsProj.regions).Sublist
            (Ω_l.abs.flatMap fun C =>
              (C.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ_old).flatMap AbsProj.regions) := by
          simp only [State.substLoan, List.flatMap_map]
          refine List.Sublist.flatMap_right Ω_l.abs fun C hC => ?_
          dsimp only [RegionAbs.substLoan]
          rw [hgo C.projs (hno_pl_new C hC)]
          exact List.Sublist.refl _
        exact hsub.nodup hnod_old
      · have hgo : ∀ ps : List AbsProj,
            (((ps.map (AbsProj.substLoan ℓ_new ℓ_old)).filter
              (fun p => p.isPendingProjLoans && p.containsLoan ℓ)).flatMap AbsProj.regions).Sublist
            ((ps.filter (fun p => p.isPendingProjLoans && p.containsLoan ℓ)).flatMap AbsProj.regions) := by
          intro ps; induction ps with
          | nil => exact List.Sublist.refl _
          | cons p ps ih =>
            cases p with
            | pendingProjLoans ℓ₀ τ₀ R₀ =>
              simp only [List.map_cons, AbsProj.substLoan, List.filter_cons,
                AbsProj.isPendingProjLoans, AbsProj.containsLoan, Bool.true_and]
              by_cases ho : ℓ₀ = ℓ_old
              · simp only [ho, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hnew,
                  Bool.false_eq_true]
                by_cases hℓ : (ℓ == ℓ_old) = Bool.true
                · simp only [hℓ, ↓reduceIte, List.flatMap_cons]
                  exact ih.trans (List.sublist_append_right _ _)
                · simp only [hℓ, Bool.false_eq_true, ↓reduceIte]; exact ih
              · simp only [beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte]
                by_cases hℓ : (ℓ == ℓ₀) = Bool.true
                · simp only [hℓ, ↓reduceIte, List.flatMap_cons]
                  exact List.Sublist.append_left ih _
                · simp only [hℓ, Bool.false_eq_true, ↓reduceIte]; exact ih
            | pendingProjBorrows _ _ _ | projLoans _ _ _ | projBorrows _ _ _ =>
              dsimp only [List.map_cons, AbsProj.substLoan, List.filter_cons,
                AbsProj.isPendingProjLoans, Bool.false_and]
              exact ih
        have hsub : ((Ω_l.substLoan ℓ_new ℓ_old).abs.flatMap fun C =>
            (C.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions).Sublist
            (Ω_l.abs.flatMap fun C =>
              (C.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) := by
          simp only [State.substLoan, List.flatMap_map]
          exact List.Sublist.flatMap_right Ω_l.abs fun C _ => hgo C.projs
        exact hsub.nodup (hwf.pendRegionsNodup ℓ)
    loanNoRefInRef := fun C hC ℓ' τ' R' hp => by
      obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      obtain ⟨p, hp₀, hpe⟩ := List.mem_map.mp hp
      cases p with
      | pendingProjLoans ℓ₀ τ₀ R₀ =>
        simp only [AbsProj.substLoan, AbsProj.pendingProjLoans.injEq] at hpe
        rcases hpe with ⟨_, rfl, rfl⟩
        exact hwf.loanNoRefInRef C₀ hC₀ ℓ₀ τ₀ R₀ hp₀
      | pendingProjBorrows _ _ _ => dsimp only [AbsProj.substLoan] at hpe; cases hpe
      | projLoans _ _ _ | projBorrows _ _ _ => cases hpe
  }

private theorem dedupRegionsAux_spec
    (f : List RegionVar → List RegionVar → List RegionVar)
    (hf0 : ∀ seen, f seen [] = [])
    (hf1 : ∀ seen ρ rs, f seen (ρ :: rs) = if seen.contains ρ then f seen rs else ρ :: f (ρ :: seen) rs) :
    ∀ (rs seen : List RegionVar), (∀ r ∈ f seen rs, r ∉ seen) ∧ (f seen rs).Nodup := by
  intro rs
  induction rs with
  | nil => intro seen; simp [hf0]
  | cons ρ rs ih =>
    intro seen
    rw [hf1]
    by_cases hc : seen.contains ρ = true
    · simp only [hc, ↓reduceIte]; exact ih seen
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hmem, hnd⟩ := ih (ρ :: seen)
      refine ⟨fun r hr => ?_, List.nodup_cons.mpr ⟨fun hr => hmem ρ hr (.head _), hnd⟩⟩
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact fun hs => hc (List.contains_iff_mem.mpr hs)
      · exact fun hs => hmem r hr' (.tail _ hs)

private theorem ty_distinctRegions_nodup (τ : Ty) : τ.distinctRegions.Nodup := by
  unfold Ty.distinctRegions
  exact (dedupRegionsAux_spec _ (fun _ => rfl) (fun _ _ _ => rfl) τ.allRegions []).2

theorem StateRelITree.joinNestedMutBor_preserves_pendingProjSlotWF
    {Ω_l Ω_mid : State} {h : Hole} {ℓ₀ ℓ_pp : Loan} {v₀ : Val} {σ_pp : SymId} {τ_in : Ty}
    {id_outer id_pipe id_main : AbsId} {regions_outer : List RegionVar} {As : List RegionAbs}
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v₀))
    (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω_l.update h (.borrowMut ℓ_pp (.symB σ_pp τ_in)) = some Ω_mid)
    (htoAbs : ToAbs v₀ As)
    (hnoRefInRef : τ_in.noRefInRef = Bool.true)
    (hwf_pp : Ω_l.PendingProjWF) (hubm : Ω_l.UniqueBorrowMut)
    (hwf : Ω_l.PendingProjSlotWF) :
    (((Ω_mid.pushAbs
      { absId := id_outer, regions := regions_outer,
        vals := [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in],
        projs := [], waitsOn := [], edgeOutTys := [(id_pipe, [])] }).pushAbs
      { absId := id_pipe, regions := τ_in.distinctRegions, vals := [],
        projs := τ_in.distinctRegions.map (fun r => .pendingProjLoans ℓ₀ τ_in [r]) ++
                 τ_in.distinctRegions.map (fun r => .pendingProjBorrows ℓ_pp τ_in [r]),
        waitsOn := [id_outer], edgeOutTys := [(id_main, [])] }).pushAbs
      { absId := id_main, regions := τ_in.distinctRegions,
        vals := As.flatMap RegionAbs.vals,
        projs := As.flatMap RegionAbs.projs ++ τ_in.distinctRegions.map (fun r => .projLoans σ_pp τ_in [r]),
        waitsOn := [id_pipe] }).PendingProjSlotWF := by
  have hwf_mid : Ω_mid.PendingProjSlotWF := hwf.of_update hupd
  have hnd_dr : τ_in.distinctRegions.Nodup := ty_distinctRegions_nodup τ_in
  have hno_ℓ₀ : ∀ B ∈ Ω_l.abs, ∀ τ R, AbsProj.pendingProjLoans ℓ₀ τ R ∉ B.projs := by
    intro B hB τ R hp
    obtain ⟨C, hC, hbm, _⟩ := hwf_pp.loan_borrow B hB ℓ₀ τ R hp
    obtain ⟨Ω_tmp, hupd_tmp, _⟩ := State.update_lookup_self hlook (.lit .unit)
    obtain ⟨id₀, v_r, v_new, hid₀, _, _, hbal⟩ :=
      (state_update_hole_balance (valStepAdditive_countBorrowMut ℓ₀).toHoleAdditive hlook hupd_tmp
        (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)).1 hnotInAbs
    have h1 : 1 ≤ v_r.countBorrowMut ℓ₀ := by
      have hbot : (Val.lit .unit).countBorrowMut ℓ₀ = 0 := rfl
      have hbor_c : (Val.borrowMut ℓ₀ v₀).countBorrowMut ℓ₀ = 1 + v₀.countBorrowMut ℓ₀ := by
        simp [Val.countBorrowMut]
      omega
    have hpos : 1 ≤ listSumCnt (Val.countBorrowMut ℓ₀) C.vals := by
      have h1_m : (Val.borrowMut ℓ₀ (.ignored τ)).countBorrowMut ℓ₀ = 1 := by
        simp [Val.countBorrowMut]
      clear hbal h1 hp hwf_pp hwf hwf_mid hC
      revert hbm; generalize C.vals = vs; intro hbm
      induction vs with
      | nil => cases hbm
      | cons v vs ih =>
        simp only [listSumCnt, List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hbm with rfl | hbm'
        · rw [h1_m]; omega
        · have := ih hbm'; simp only [listSumCnt] at this; omega
    have hle : listSumCnt (Val.countBorrowMut ℓ₀) C.vals ≤ absSumCnt (Val.countBorrowMut ℓ₀) Ω_l.abs := by
      clear hbal h1 hbm hp hwf_pp hwf hwf_mid
      revert hC; generalize Ω_l.abs = xs; intro hC
      induction xs with
      | nil => cases hC
      | cons X xs ih =>
        simp only [absSumCnt, List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hC with rfl | hC'
        · omega
        · have := ih hC'; unfold absSumCnt at this; omega
    exact (atMostOneBorrowMut_iff.mp (hubm ℓ₀)).2.2.2 ⟨⟨id₀, v_r, hid₀, h1⟩, by omega⟩
  have hno_ℓ₀_mid : ∀ B ∈ Ω_mid.abs, ∀ τ R, AbsProj.pendingProjLoans ℓ₀ τ R ∉ B.projs := by
    have habs : Ω_mid.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd
    intro B hB; exact hno_ℓ₀ B (habs ▸ hB)
  have hnd_pipeL : (τ_in.distinctRegions.map (fun r => AbsProj.pendingProjLoans ℓ₀ τ_in [r]) ++
      τ_in.distinctRegions.map (fun r => AbsProj.pendingProjBorrows ℓ_pp τ_in [r])).filterMap
      AbsProj.pendingProjLoansSlotData? |>.Nodup := by
    rw [List.filterMap_append]
    have h2 : (τ_in.distinctRegions.map (fun r => AbsProj.pendingProjBorrows ℓ_pp τ_in [r])).filterMap
        AbsProj.pendingProjLoansSlotData? = [] := by
      rw [List.filterMap_eq_nil_iff]; intro p hp
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
    rw [h2, List.append_nil]
    have hsub : ((τ_in.distinctRegions.map (fun r => AbsProj.pendingProjLoans ℓ₀ τ_in [r])).filterMap
        AbsProj.pendingProjLoansSlotData?).map (fun x => match x.1 with | .pending _ [r] => r | _ => 0) =
        τ_in.distinctRegions.filter (fun r => (giveBackDataTy? [r] τ_in).isSome) := by
      simp only [List.filterMap_map, Function.comp_def, AbsProj.pendingProjLoansSlotData?]
      generalize τ_in.distinctRegions = rs
      induction rs with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        cases giveBackDataTy? [r] τ_in <;> simp [ih]
    refine list_nodup_of_map (fun x : SlotKey × DataTy => match x.1 with | .pending _ [r] => r | _ => 0) ?_
    rw [hsub]
    exact hnd_dr.filter _
  have hnd_pipeB : (τ_in.distinctRegions.map (fun r => AbsProj.pendingProjLoans ℓ₀ τ_in [r]) ++
      τ_in.distinctRegions.map (fun r => AbsProj.pendingProjBorrows ℓ_pp τ_in [r])).filterMap
      AbsProj.pendingProjBorrowsSlotData? |>.Nodup := by
    rw [List.filterMap_append]
    have h1 : (τ_in.distinctRegions.map (fun r => AbsProj.pendingProjLoans ℓ₀ τ_in [r])).filterMap
        AbsProj.pendingProjBorrowsSlotData? = [] := by
      rw [List.filterMap_eq_nil_iff]; intro p hp
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
    rw [h1, List.nil_append]
    have hsub : ((τ_in.distinctRegions.map (fun r => AbsProj.pendingProjBorrows ℓ_pp τ_in [r])).filterMap
        AbsProj.pendingProjBorrowsSlotData?).map (fun x => match x.1 with | .pending _ [r] => r | _ => 0) =
        τ_in.distinctRegions.filter (fun r => (giveBackDataTy? [r] τ_in).isSome) := by
      simp only [List.filterMap_map, Function.comp_def, AbsProj.pendingProjBorrowsSlotData?]
      generalize τ_in.distinctRegions = rs
      induction rs with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        cases giveBackDataTy? [r] τ_in <;> simp [ih]
    refine list_nodup_of_map (fun x : SlotKey × DataTy => match x.1 with | .pending _ [r] => r | _ => 0) ?_
    rw [hsub]
    exact hnd_dr.filter _
  have hmain_np : ∀ p ∈ As.flatMap RegionAbs.projs ++ τ_in.distinctRegions.map (fun r => AbsProj.projLoans σ_pp τ_in [r]),
      p.isPending = Bool.false := fun p hp => by
    rcases List.mem_append.mp hp with h₁ | h₂
    · obtain ⟨A, hA, hpA⟩ := List.mem_flatMap.mp h₁
      exact htoAbs.no_pending A hA p hpA
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₂; rfl
  refine {
    inSlotNodup := fun C hC => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with ((hC | rfl) | rfl) | rfl
      · exact hwf_mid.inSlotNodup C hC
      · simp [RegionAbs.pendingProjLoansData]
      · exact hnd_pipeL
      · have heq : (As.flatMap RegionAbs.projs ++ τ_in.distinctRegions.map (fun r => AbsProj.projLoans σ_pp τ_in [r])).filterMap
            AbsProj.pendingProjLoansSlotData? = [] := by
          rw [List.filterMap_eq_nil_iff]; intro p hp
          have h := hmain_np p hp
          cases p <;> simp only [AbsProj.isPending] at h <;>
            first | exact False.elim (Bool.false_ne_true h.symm) | simp [AbsProj.pendingProjLoansSlotData?]
        rw [RegionAbs.pendingProjLoansData, heq]; exact .nil
    outSlotNodup := fun C hC => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with ((hC | rfl) | rfl) | rfl
      · exact hwf_mid.outSlotNodup C hC
      · simp [RegionAbs.pendingProjBorrowsData]
      · exact hnd_pipeB
      · have heq : (As.flatMap RegionAbs.projs ++ τ_in.distinctRegions.map (fun r => AbsProj.projLoans σ_pp τ_in [r])).filterMap
            AbsProj.pendingProjBorrowsSlotData? = [] := by
          rw [List.filterMap_eq_nil_iff]; intro p hp
          have h := hmain_np p hp
          cases p <;> simp only [AbsProj.isPending] at h <;>
            first | exact False.elim (Bool.false_ne_true h.symm) | simp [AbsProj.pendingProjBorrowsSlotData?]
        rw [RegionAbs.pendingProjBorrowsData, heq]; exact .nil
    pendRegionsNodup := fun ℓ => by
      simp only [State.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.filter_nil]
      have hmain_nil : ((As.flatMap RegionAbs.projs ++ τ_in.distinctRegions.map (fun r => AbsProj.projLoans σ_pp τ_in [r])).filter
          fun p => p.isPendingProjLoans && p.containsLoan ℓ) = [] := by
        rw [List.filter_eq_nil_iff]; intro p hp
        have := hmain_np p hp
        cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans]
      rw [hmain_nil, List.flatMap_nil, List.append_nil]
      by_cases hℓ : ℓ = ℓ₀
      · subst hℓ
        have hmid_nil : (Ω_mid.abs.flatMap fun A =>
            (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) = [] := by
          rw [List.flatMap_eq_nil_iff]; intro B hB; rw [List.flatMap_eq_nil_iff]; intro p hp
          simp only [List.mem_filter, Bool.and_eq_true] at hp
          cases p with
          | pendingProjLoans ℓ' τ' R' =>
            obtain ⟨hp1, _, hp2⟩ := hp
            simp only [AbsProj.containsLoan, beq_iff_eq] at hp2
            exact False.elim (hno_ℓ₀_mid B hB τ' R' (hp2 ▸ hp1))
          | _ => simp [AbsProj.isPendingProjLoans] at hp
        rw [hmid_nil, List.nil_append, List.filter_append]
        have h2 : ((τ_in.distinctRegions.map (fun r => AbsProj.pendingProjBorrows ℓ_pp τ_in [r])).filter
            fun p => p.isPendingProjLoans && p.containsLoan ℓ) = [] := by
          rw [List.filter_eq_nil_iff]; intro p hp
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
          simp [AbsProj.isPendingProjLoans]
        rw [h2, List.append_nil]
        have hreg : ((τ_in.distinctRegions.map (fun r => AbsProj.pendingProjLoans ℓ τ_in [r])).filter
            fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions = τ_in.distinctRegions := by
          generalize τ_in.distinctRegions = rs
          induction rs with
          | nil => rfl
          | cons r rs ih =>
            simp only [List.map_cons, List.filter_cons, AbsProj.isPendingProjLoans,
              AbsProj.containsLoan, beq_self_eq_true, Bool.and_self, ↓reduceIte,
              List.flatMap_cons, AbsProj.regions, List.singleton_append]
            exact congrArg (r :: ·) ih
        rw [hreg]; exact hnd_dr
      · have hpipe_nil : ((τ_in.distinctRegions.map (fun r => AbsProj.pendingProjLoans ℓ₀ τ_in [r]) ++
            τ_in.distinctRegions.map (fun r => AbsProj.pendingProjBorrows ℓ_pp τ_in [r])).filter
            fun p => p.isPendingProjLoans && p.containsLoan ℓ) = [] := by
          rw [List.filter_eq_nil_iff]; intro p hp
          rcases List.mem_append.mp hp with h₁ | h₂
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁
            simp [AbsProj.isPendingProjLoans, AbsProj.containsLoan]
            exact hℓ
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₂
            simp [AbsProj.isPendingProjLoans]
        rw [hpipe_nil, List.flatMap_nil, List.append_nil]
        exact hwf_mid.pendRegionsNodup ℓ
    loanNoRefInRef := fun C hC ℓ τ R hp => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with ((hC | rfl) | rfl) | rfl
      · exact hwf_mid.loanNoRefInRef C hC ℓ τ R hp
      · cases hp
      · rcases List.mem_append.mp hp with h₁ | h₂
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp h₁; cases heq; exact hnoRefInRef
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp h₂; cases heq
      · have := hmain_np _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
  }

private theorem Val.countLoanMut_eq_zero_of_canEndMutBor {v : Val}
    (hv : v.canEndMutBor = Bool.true) (ℓ : Loan) : v.countLoanMut ℓ = 0 := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | sym _ _ | symB _ _ => rfl
  | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ => simp [Val.canEndMutBor] at hv
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih hv
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.canEndMutBor, Bool.and_eq_true] at hv
    simp [Val.countLoanMut, ih₀ hv.1, ih₁ hv.2]

private theorem splitPendingByTy_fst_countLoanMut_le (R : List RegionVar) :
    ∀ (v : Val) (τ : Ty) (ℓ' : Loan),
    (splitPendingByTy R v τ).1.countLoanMut ℓ' ≤ v.countLoanMut ℓ' := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | sym _ _ | symB _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro τ ℓ'
    cases τ <;> simp [splitPendingByTy] <;> try (split <;> simp [Val.countLoanMut])
  | loanMut ℓ_m τ_m =>
    intro τ ℓ'
    cases τ with
    | refMut _ _ =>
      dsimp only [splitPendingByTy]
      split <;> simp [Val.countLoanMut]
    | _ => simp [splitPendingByTy, Val.countLoanMut]
  | left w _ ih | right w _ ih =>
    intro τ ℓ'
    cases τ with
    | sum τ₀ τ₁ => exact ih _ ℓ'
    | _ => simp [splitPendingByTy, Val.countLoanMut]
  | borrowMut _ w ih =>
    intro τ ℓ'
    cases τ with
    | refMut _ τ' =>
      dsimp only [splitPendingByTy]
      split <;> simp only [Val.countLoanMut] <;> exact ih τ' ℓ'
    | _ => simp [splitPendingByTy, Val.countLoanMut]
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ ℓ'
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [splitPendingByTy, Val.countLoanMut]
      have := ih₀ τ₀ ℓ'
      have := ih₁ τ₁ ℓ'
      omega
    | _ => simp [splitPendingByTy, Val.countLoanMut]

private theorem splitPendingByTy_vals_countLoanMut_zero (R : List RegionVar) :
    ∀ (v : Val) (τ : Ty) (ℓ' : Loan),
    listSumCnt (Val.countLoanMut ℓ') (splitPendingByTy R v τ).2.1 = 0 := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro τ ℓ'
    cases τ <;> simp only [splitPendingByTy] <;> (try split) <;> simp [listSumCnt]
  | borrowShr _ _ =>
    intro τ ℓ'
    cases τ <;> simp only [splitPendingByTy] <;> (try split) <;> simp [listSumCnt, Val.countLoanMut]
  | loanMut _ _ =>
    intro τ ℓ'
    cases τ <;> simp only [splitPendingByTy] <;> (try split) <;> simp [listSumCnt]
  | left w _ ih | right w _ ih =>
    intro τ ℓ'
    cases τ with
    | sum τ₀ τ₁ => exact ih _ ℓ'
    | _ => simp [splitPendingByTy, listSumCnt]
  | borrowMut _ w ih =>
    intro τ ℓ'
    cases τ with
    | refMut _ τ' =>
      dsimp only [splitPendingByTy]
      split
      · simp [listSumCnt, Val.countLoanMut]
      · exact ih τ' ℓ'
    | _ => simp [splitPendingByTy, listSumCnt]
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ ℓ'
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [splitPendingByTy, listSumCnt_append]
      rw [ih₀ τ₀ ℓ', ih₁ τ₁ ℓ']
    | _ => simp [splitPendingByTy, listSumCnt]

private theorem AtMostOneOf.of_mapAbsProjs {cnt : Val → Nat} {Ω : State}
    (hamo : AtMostOneOf cnt Ω) (f : RegionAbs → List AbsProj) :
    AtMostOneOf cnt { Ω with abs := Ω.abs.map fun A => { A with projs := f A } } := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  refine ⟨hcnt, hpair, by simpa [absSumCnt, List.map_map, Function.comp_def] using habs, ?_⟩
  rintro ⟨⟨id, v, hg, hpos⟩, habs_pos⟩
  exact hcross ⟨⟨id, v, hg, hpos⟩, by simpa [absSumCnt, List.map_map, Function.comp_def] using habs_pos⟩

private theorem val_canEndMutBor_of_lookup :
    ∀ {vh : ValHole} {v u : Val}, v.canEndMutBor = Bool.true → v.lookup vh = some u →
      u.canEndMutBor = Bool.true
  | .here, _, _, hc, hlook => by cases hlook; exact hc
  | .step vh δ, v, u, hc, hlook => by
    cases hprev : v.lookup vh with
    | none => cases δ <;> simp [Val.lookup, hprev] at hlook
    | some w =>
      have hw := val_canEndMutBor_of_lookup hc hprev
      cases δ <;> simp only [Val.lookup, hprev] at hlook <;>
        cases w <;> simp only [Val.canEndMutBor, Bool.and_eq_true] at hw <;>
        first | exact False.elim (Bool.false_ne_true hw) |
          (cases hlook; first | exact hw | exact hw.1 | exact hw.2) |
          cases hlook

private theorem ReleaseAbsValsNestedI.preserves_uniqueLoanMut {projs : List AbsProj} {Ω Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsNestedI projs Ω vs Ω' pairs nestedPairs shrPairs)
    (h : Ω.UniqueLoanMut) : Ω'.UniqueLoanMut := fun ℓ => by
  rw [atMostOneLoanMut_iff]
  have hamo := atMostOneLoanMut_iff.mp (h ℓ)
  clear h
  induction hrel with
  | nil => exact hamo
  | plain _ _ ih => exact ih hamo
  | sharedBorrow _ _ ih =>
    exact ih (AtMostOneOf.of_set_zero_general hamo (.unnamed _) (by simp [Val.countLoanMut]))
  | mutBorrow _ _ _ _ _ _ _ ih =>
    exact ih (AtMostOneOf.of_set_zero_general hamo (.unnamed _) (by simp [Val.countLoanMut]))
  | @mutBorrowPending Ω₀ _ ℓ₀ u σ_new τ_in _ _ _ _ _ _ _ _ _ _ _ ih =>
    have hset : AtMostOneOf (Val.countLoanMut ℓ) (Ω₀.set (.unnamed u) (.borrowMut ℓ₀ (.symB σ_new τ_in))) :=
      AtMostOneOf.of_set_zero_general hamo (.unnamed u) (by simp [Val.countLoanMut])
    have heq : (Ω₀.set (.unnamed u) (.borrowMut ℓ₀ (.symB σ_new τ_in))).resolvePendingLoanProjs ℓ₀ σ_new =
        { Ω₀.set (.unnamed u) (.borrowMut ℓ₀ (.symB σ_new τ_in)) with
          abs := (Ω₀.set (.unnamed u) (.borrowMut ℓ₀ (.symB σ_new τ_in))).abs.map fun A =>
            { A with projs := A.projs.map (AbsProj.resolvePendingLoan ℓ₀ σ_new) } } := rfl
    exact ih (heq ▸ hset.of_mapAbsProjs _)

private theorem splitPendingByTyDag_fst_countLoanMut_le (R : List RegionVar)
    (v : Val) (τ : Ty) (ℓ' : Loan) :
    (splitPendingByTyDag R v τ).1.countLoanMut ℓ' ≤ v.countLoanMut ℓ' := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ =>
    cases τ <;> simp [splitPendingByTyDag, Val.countLoanMut]
  | borrowShr _ _ =>
    cases τ <;> simp only [splitPendingByTyDag, Val.countLoanMut] <;>
      first | exact Nat.le_refl _ | (split <;> simp [Val.countLoanMut])
  | symB _ _ =>
    cases τ <;> simp only [splitPendingByTyDag, Val.countLoanMut] <;>
      first | exact Nat.le_refl _ | (split <;> simp [Val.countLoanMut])
  | loanMut _ _ =>
    cases τ <;> simp only [splitPendingByTyDag, Val.countLoanMut] <;>
      first | exact Nat.le_refl _ | (split <;> simp [Val.countLoanMut])
  | loanShr _ _ | borrowRes _ _ | ignored _ =>
    cases τ <;> simp [splitPendingByTyDag, Val.countLoanMut]
  | left w _ ih =>
    cases τ with
    | sum τ₀ _ => simpa [splitPendingByTyDag, Val.countLoanMut] using ih τ₀
    | _ => simp [splitPendingByTyDag, Val.countLoanMut]
  | right w _ ih =>
    cases τ with
    | sum _ τ₁ => simpa [splitPendingByTyDag, Val.countLoanMut] using ih τ₁
    | _ => simp [splitPendingByTyDag, Val.countLoanMut]
  | borrowMut _ w ih =>
    cases τ with
    | refMut _ τ' =>
      dsimp only [splitPendingByTyDag]
      split
      · simpa [Val.countLoanMut] using ih τ'
      · simpa [Val.countLoanMut] using ih τ'
    | _ => simp [splitPendingByTyDag, Val.countLoanMut]
  | pair _ _ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [splitPendingByTyDag, Val.countLoanMut]
      exact Nat.add_le_add (ih₀ τ₀) (ih₁ τ₁)
    | _ => simp [splitPendingByTyDag, Val.countLoanMut]

private theorem splitPendingByTyDag_vals_countLoanMut_zero (R : List RegionVar)
    (v : Val) (τ : Ty) (ℓ' : Loan) :
    ∀ z ∈ (splitPendingByTyDag R v τ).2.1, z.countLoanMut ℓ' = 0 := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ =>
    intro z hz; cases τ <;> simp only [splitPendingByTyDag] at hz <;>
      first | cases hz | (split at hz <;> simp at hz)
  | borrowShr _ _ =>
    intro z hz; cases τ <;> simp only [splitPendingByTyDag] at hz <;>
      first | cases hz | (split at hz <;> simp at hz; subst hz; rfl)
  | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro z hz; cases τ <;> simp [splitPendingByTyDag] at hz
  | loanMut _ _ =>
    intro z hz; cases τ <;> simp only [splitPendingByTyDag] at hz <;>
      first | cases hz | (split at hz <;> simp at hz)
  | left _ _ ih =>
    intro z hz; cases τ with
    | sum τ₀ _ => exact ih τ₀ z hz
    | _ => simp [splitPendingByTyDag] at hz
  | right _ _ ih =>
    intro z hz; cases τ with
    | sum _ τ₁ => exact ih τ₁ z hz
    | _ => simp [splitPendingByTyDag] at hz
  | borrowMut _ w ih =>
    intro z hz; cases τ with
    | refMut _ τ' =>
      dsimp only [splitPendingByTyDag] at hz
      split at hz
      · rcases List.mem_cons.mp hz with rfl | htl
        · rfl
        · exact ih τ' z htl
      · exact ih τ' z hz
    | _ => simp [splitPendingByTyDag] at hz
  | pair _ _ ih₀ ih₁ =>
    intro z hz; cases τ with
    | pair τ₀ τ₁ =>
      simp only [splitPendingByTyDag, List.mem_append] at hz
      rcases hz with h₀ | h₁
      · exact ih₀ τ₀ z h₀
      · exact ih₁ τ₁ z h₁
    | _ => simp [splitPendingByTyDag] at hz

private theorem absSumCnt_updateAbsNoPureShr (cnt : Val → Nat) (Ω : State) (absId : AbsId) (b : Bool) :
    absSumCnt cnt (Ω.updateAbsNoPureShr absId b).abs = absSumCnt cnt Ω.abs := by
  simp only [State.updateAbsNoPureShr, absSumCnt]
  congr 1
  rw [List.map_map]
  refine List.map_congr_left fun A _ => ?_
  dsimp only [Function.comp_def]
  split <;> rfl

private theorem atMostOneOf_updateAbsNoPureShr {cnt : Val → Nat} {Ω : State}
    (hamo : AtMostOneOf cnt Ω) (absId : AbsId) (b : Bool) :
    AtMostOneOf cnt (Ω.updateAbsNoPureShr absId b) :=
  ⟨hamo.1, hamo.2.1, by simpa [absSumCnt_updateAbsNoPureShr] using hamo.2.2.1,
    fun h => hamo.2.2.2 ⟨h.1, by simpa [absSumCnt_updateAbsNoPureShr] using h.2⟩⟩

theorem ReorgITreeM.preserves_uniqueLoanMut {E : LeanDev.ITree.Effect} {R : Type}
    {m : SymMode} {Ω Ω' : State} {k e : ContITree E R}
    (hreorg : ReorgITreeM m Ω Ω' k e) (hulm : Ω.UniqueLoanMut) :
    Ω'.UniqueLoanMut := by
  induction hreorg with
  | none => exact hulm
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hulm)
  | congr _ _ ih => exact ih hulm
  | @endMutBorrow _ Ω₁ _ h_loan h_borrow ℓ τ v _ hloan hbor _ hnotInAbs hvalid hupd₁ hupd₂ _ _ huniq _ _ _ =>
    have hdisj : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, heq⟩ | hd
      · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hloan] at hbor; cases hbor
        · have hln := hloan; rw [heq, State.lookup_append hbor, Val.lookup_prepend] at hln
          cases δ <;> simp [Val.lookup] at hln
          have hc := val_canEndMutBor_of_lookup hvalid hln
          simp [Val.canEndMutBor] at hc
      · exact hd
    have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    have h₁ := (atMostOneLoanMut_iff.mp (hulm ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
      hbor hupd₁ (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) (by simp [Val.countLoanMut])
    exact h₁.of_update_le (valStepAdditive_countLoanMut ℓ')
      hlook₁ hupd₂ (huniq.of_update hupd₁)
      (by rw [Val.countLoanMut_eq_zero_of_canEndMutBor hvalid]; exact Nat.zero_le _)
  | @endSharedReservedBorrow _ _ _ _ _ _ _ _ hlook _ _ hnotInAbs _ hupd =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact (atMostOneLoanMut_iff.mp (hulm ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
      hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) (by simp [Val.countLoanMut])
  | @endSharedLoan _ _ _ _ _ _ hlook _ hupd _ huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact (atMostOneLoanMut_iff.mp (hulm ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
      hlook hupd huniq (by simp [Val.countLoanMut])
  | @activateReserved Ω₀ Ω₁ Ω₂ Ω₃ _ h_loan h_borrow ℓ _ _ v _ hloan hbor hloanNotAbs hborNotAbs
      hvalid _ hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ _ _ =>
    have hdisj : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hbor (Val.isAtomic_borrowRes ℓ) hloan with ⟨vh, heq⟩ | hd
      · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hbor] at hloan; cases hloan
        · have hln := hbor; rw [heq, State.lookup_append hloan, Val.lookup_prepend] at hln
          cases δ <;> simp [Val.lookup] at hln
          have hc := val_canEndMutBor_of_lookup hvalid hln
          simp [Val.canEndMutBor] at hc
      · exact hd.symm
    have hlook₁ : Ω₁.lookup h_loan = some (.loanShr ℓ v) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hclear₁, hloan]
    have hlook₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    have hvac : ∀ ℓ'', v.countLoanMut ℓ'' = 0 := Val.countLoanMut_eq_zero_of_canEndMutBor hvalid
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    by_cases hℓ : ℓ' = ℓ
    · subst hℓ
      have hz₂ : IsZeroOf (Val.countLoanMut ℓ') Ω₂ := isZeroOf_countLoanMut_of_freshLoan hnoLoan
      have hz₁ : IsZeroOf (Val.countLoanMut ℓ') Ω₁ :=
        (IsZeroOf.iff_of_update_eq (valStepAdditive_countLoanMut ℓ').toHoleAdditive hlook₁ hclear₂
          (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs) (by simp [Val.countLoanMut, hvac])).mp hz₂
      have hz₀ : IsZeroOf (Val.countLoanMut ℓ') Ω₀ :=
        (IsZeroOf.iff_of_update_eq (valStepAdditive_countLoanMut ℓ').toHoleAdditive hbor hclear₁
          (Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs) rfl).mp hz₁
      have hz₃ : IsZeroOf (Val.countLoanMut ℓ') Ω₃ :=
        hz₀.of_update_zero (valStepAdditive_countLoanMut ℓ') hbor hupd₁
          (Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs) (by simp [Val.countLoanMut, hvac])
      exact AtMostOneOf.of_zero_update (valStepAdditive_countLoanMut ℓ') hz₃ hlook₃ hupd₂
        (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs) (by simp [Val.countLoanMut])
    · have h₁ := (atMostOneLoanMut_iff.mp (hulm ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
        hbor hupd₁ (Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs) (by simp [Val.countLoanMut, hvac])
      exact h₁.of_update_le (valStepAdditive_countLoanMut ℓ') hlook₃ hupd₂
        (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)
        (by simp [Val.countLoanMut, hℓ])
  | @expandPair _ _ _ _ _ _ _ _ _ _ hlook _ _ _ hupd huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact (atMostOneLoanMut_iff.mp (hulm ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
      hlook hupd huniq (by simp [Val.countLoanMut])
  | @expandSymPair _ Ω₁ _ _ _ _ _ _ _ _ hlook _ _ _ hupd huniq _ =>
    have h₁ : Ω₁.UniqueLoanMut := fun ℓ' => atMostOneLoanMut_iff.mpr
      ((atMostOneLoanMut_iff.mp (hulm ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
        hlook hupd huniq (by simp [Val.countLoanMut, Val.mkSym_countLoanMut]))
    exact State.expandSymPairProjs_preserves_uniqueLoanMut _ _ _ _ _ _ h₁
  | @expandSymRefMut _ Ω₁ _ ownerId A_owner ℓ _ _ _ τ₀ _ pre suf _ _ hlook _ hfreshLoan _ hupd _
      howner huniqOwner _ _ _ hnotAbs =>
    have hAid : A_owner.absId = ownerId := by
      unfold State.findAbs? at howner
      exact beq_iff_eq.mp (@List.find?_some _ (fun A : RegionAbs => A.absId == ownerId) A_owner Ω₁.abs howner)
    have howner' : Ω₁.findAbs? A_owner.absId = some A_owner := hAid ▸ howner
    have huniq' : Ω₁.UniqueAbsAt A_owner.absId := hAid ▸ huniqOwner
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    by_cases hℓ : ℓ' = ℓ
    · subst hℓ
      have hz₀ := isZeroOf_countLoanMut_of_freshLoan hfreshLoan
      have hz₁ : IsZeroOf (Val.countLoanMut ℓ') Ω₁ :=
        hz₀.of_update_zero (valStepAdditive_countLoanMut ℓ') hlook hupd
          (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) (by simp [Val.countLoanMut])
      obtain ⟨hle_abs, heq_abs⟩ :=
        absSumCnt_updateAbs_eq (Val.countLoanMut ℓ') (A_owner.vals ++ [.loanMut ℓ' τ₀]) (pre ++ suf) howner' huniq'
      have hA_zero : listSumCnt (Val.countLoanMut ℓ') A_owner.vals = 0 := by
        have hzs := hz₁.2
        have hm := List.mem_of_find?_eq_some howner
        clear heq_abs hz₀ hupd howner' huniq'
        revert hzs; revert hm; generalize Ω₁.abs = xs; intro hm hzs
        induction xs with
        | nil => cases hm
        | cons X xs ih =>
          simp only [absSumCnt, List.map_cons, List.sum_cons] at hzs
          rcases List.mem_cons.mp hm with rfl | h'
          · omega
          · exact ih h' (by unfold absSumCnt; omega)
      have hsum_eq : listSumCnt (Val.countLoanMut ℓ') (A_owner.vals ++ [.loanMut ℓ' τ₀]) = 1 := by
        rw [listSumCnt_append, hA_zero]; simp [listSumCnt, Val.countLoanMut]
      have hz_abs := hz₁.2
      refine ⟨fun id v hg => ?_, fun id₁ id₂ v₁ v₂ hne h₁ h₂ hp => ?_, ?_, fun ⟨⟨id, v, hg, hp⟩, _⟩ => ?_⟩
      · simp only [State.updateAbs_apply] at hg; rw [hz₁.1 id v hg]; omega
      · simp only [State.updateAbs_apply] at h₁; have := hz₁.1 id₁ v₁ h₁; omega
      · simp only [State.updateAbs]; rw [← hAid]; omega
      · simp only [State.updateAbs_apply] at hg; have := hz₁.1 id v hg; omega
    · have h₁ : AtMostOneOf (Val.countLoanMut ℓ') Ω₁ :=
        (atMostOneLoanMut_iff.mp (hulm ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
          hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) (by simp [Val.countLoanMut])
      rw [← hAid]
      exact h₁.of_updateAbs_le howner' huniq'
        (by rw [listSumCnt_append]; simp [listSumCnt, Val.countLoanMut, hℓ])
  | @expandSymRef _ Ω₁ _ _ _ _ _ _ _ _ _ _ hlook _ _ _ _ hupd huniq _ _ _ _ =>
    have h₁ : Ω₁.UniqueLoanMut := fun ℓ' => atMostOneLoanMut_iff.mpr
      ((atMostOneLoanMut_iff.mp (hulm ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
        hlook hupd huniq (by simp [Val.countLoanMut]))
    exact State.expandSymRefProjs_preserves_uniqueLoanMut _ _ _ _ _ _ h₁
  | @endAbstraction _ _ _ A _ _ _ _ _ _ _ _ _ _ hrel hrelProjs _ _ =>
    intro ℓ'
    have h₁ : _root_.LeanDev.LLBCSharp.State.UniqueLoanMut _ := fun ℓ'' =>
      atMostOneLoanMut_iff.mpr (AtMostOneOf.of_removeAbs (atMostOneLoanMut_iff.mp (hulm ℓ'')) A.absId)
    have h₁' : _root_.LeanDev.LLBCSharp.State.UniqueLoanMut _ := fun ℓ'' =>
      atMostOneLoanMut_iff.mpr (hrel.preserves_atMostOneLoanMut ℓ'' (atMostOneLoanMut_iff.mp (h₁ ℓ'')))
    exact hrelProjs.preserves_uniqueLoanMut h₁' ℓ'
  | @endAbstractionNested _ _ _ A _ _ _ _ _ _ _ _ _ _ hrel hrelProjs _ _ =>
    have h₁ := hrel.preserves_uniqueLoanMut (fun ℓ'' =>
      atMostOneLoanMut_iff.mpr (AtMostOneOf.of_removeAbs (atMostOneLoanMut_iff.mp (hulm ℓ'')) A.absId))
    have h₂ := hrelProjs.preserves_uniqueLoanMut h₁
    intro ℓ'
    exact atMostOneLoanMut_iff.mpr ((atMostOneLoanMut_iff.mp (h₂ ℓ')).of_removeWaitsOnAll A.absId)
  | @splitPendingMutBorrow _ Ω₁ Ω₂ h_loan h_borrow pipeId A_pipe ℓ τ_in v_gb R_reg _ _ _
      hloan hloanAbs hbor _ hnotInAbs _ _ hupd₁ hupd₂ hpipe _ huniqLoan huniqPipe _ _ _ =>
    have hdisj : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, heq⟩ | hd
      · exfalso
        have hi : h_loan.insideAbs = Bool.false := by rw [heq, Hole.insideAbs_append, hnotInAbs]
        rw [hi] at hloanAbs; cases hloanAbs
      · exact hd
    have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    have hAid : A_pipe.absId = pipeId := by
      unfold State.findAbs? at hpipe
      exact beq_iff_eq.mp (@List.find?_some _ (fun A : RegionAbs => A.absId == pipeId) A_pipe Ω₂.abs hpipe)
    have hpipe' : Ω₂.findAbs? A_pipe.absId = some A_pipe := hAid ▸ hpipe
    have huniqPipe' : Ω₂.UniqueAbsAt A_pipe.absId := hAid ▸ huniqPipe
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    have hle_fst := splitPendingByTy_fst_countLoanMut_le R_reg v_gb τ_in ℓ'
    have hamo := atMostOneLoanMut_iff.mp (hulm ℓ')
    have h₂ : AtMostOneOf (Val.countLoanMut ℓ') Ω₂ := by
      cases hcv : v_gb.countLoanMut ℓ' with
      | zero =>
        have h₁ := hamo.of_update_le (valStepAdditive_countLoanMut ℓ') hbor hupd₁
          (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) (by simp [Val.countLoanMut, hcv])
        exact h₁.of_update_le (valStepAdditive_countLoanMut ℓ') hlook₁ hupd₂
          (huniqLoan.of_update hupd₁) (by omega)
      | succ n =>
        have hpos : 1 ≤ (Val.borrowMut ℓ v_gb).countLoanMut ℓ' := by
          simp only [Val.countLoanMut]; omega
        obtain ⟨hgb_one, hz₁⟩ := hamo.zero_of_update_pos (valStepAdditive_countLoanMut ℓ')
          hbor hupd₁ (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) hpos rfl
        have hgb_eq : v_gb.countLoanMut ℓ' = 1 := by simp only [Val.countLoanMut] at hgb_one; exact hgb_one
        exact AtMostOneOf.of_zero_update (valStepAdditive_countLoanMut ℓ') hz₁ hlook₁ hupd₂
          (huniqLoan.of_update hupd₁) (by omega)
    rw [← hAid]
    exact atMostOneOf_updateAbsNoPureShr (h₂.of_updateAbs_le hpipe' huniqPipe'
      (by rw [listSumCnt_append, splitPendingByTy_vals_countLoanMut_zero]; omega)) _ _
  | @expandSymRefMutNested _ Ω₁ _ ownerId A_owner ℓ σ σ₀ r τ₀ _ _ _ _ _ hlook _ _ _ _ _ hfreshLoan _ hupd _
      howner huniqOwner _ _ _ _ hnotAbs =>
    have hAid : A_owner.absId = ownerId := by
      unfold State.findAbs? at howner
      exact beq_iff_eq.mp (@List.find?_some _ (fun A : RegionAbs => A.absId == ownerId) A_owner Ω₁.abs howner)
    have howner' : Ω₁.findAbs? A_owner.absId = some A_owner := hAid ▸ howner
    have huniq' : Ω₁.UniqueAbsAt A_owner.absId := hAid ▸ huniqOwner
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    have hsum_eq_upd : absSumCnt (Val.countLoanMut ℓ') (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀).abs =
        absSumCnt (Val.countLoanMut ℓ') (Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) []).abs := by
      simp only [absSumCnt, State.expandSymRefMutNestedProjs, State.updateAbs, List.map_map, Function.comp_def]
      congr 1; refine List.map_congr_left fun B hB => ?_
      by_cases he : (B.absId == ownerId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one howner huniqOwner hB he; subst hBA
        simp [he]
      · simp [Bool.eq_false_iff.mpr he]
    have hres_upd : AtMostOneOf (Val.countLoanMut ℓ') (Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) []) := by
      by_cases hℓ : ℓ' = ℓ
      · subst hℓ
        have hz₀ := isZeroOf_countLoanMut_of_freshLoan hfreshLoan
        have hz₁ : IsZeroOf (Val.countLoanMut ℓ') Ω₁ :=
          hz₀.of_update_zero (valStepAdditive_countLoanMut ℓ') hlook hupd
            (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) (by simp [Val.countLoanMut])
        obtain ⟨hle_abs, heq_abs⟩ :=
          absSumCnt_updateAbs_eq (Val.countLoanMut ℓ') (A_owner.vals ++ [.loanMut ℓ' τ₀]) [] howner' huniq'
        have hA_zero : listSumCnt (Val.countLoanMut ℓ') A_owner.vals = 0 := by
          have hzs := hz₁.2
          have hm := List.mem_of_find?_eq_some howner
          clear heq_abs hz₀ hupd howner' huniq' hsum_eq_upd
          revert hzs; revert hm; generalize Ω₁.abs = xs; intro hm hzs
          induction xs with
          | nil => cases hm
          | cons X xs ih =>
            simp only [absSumCnt, List.map_cons, List.sum_cons] at hzs
            rcases List.mem_cons.mp hm with rfl | h'
            · omega
            · exact ih h' (by unfold absSumCnt; omega)
        have hsum_eq : listSumCnt (Val.countLoanMut ℓ') (A_owner.vals ++ [.loanMut ℓ' τ₀]) = 1 := by
          rw [listSumCnt_append, hA_zero]; simp [listSumCnt, Val.countLoanMut]
        have hz_abs := hz₁.2
        refine ⟨fun id v hg => ?_, fun id₁ id₂ v₁ v₂ hne h₁ h₂ hp => ?_, ?_, fun ⟨⟨id, v, hg, hp⟩, _⟩ => ?_⟩
        · simp only [State.updateAbs_apply] at hg; rw [hz₁.1 id v hg]; omega
        · simp only [State.updateAbs_apply] at h₁; have := hz₁.1 id₁ v₁ h₁; omega
        · simp only [State.updateAbs]; rw [← hAid]; omega
        · simp only [State.updateAbs_apply] at hg; have := hz₁.1 id v hg; omega
      · have h₁ : AtMostOneOf (Val.countLoanMut ℓ') Ω₁ :=
          (atMostOneLoanMut_iff.mp (hulm ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
            hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) (by simp [Val.countLoanMut])
        rw [← hAid]
        exact h₁.of_updateAbs_le howner' huniq'
          (by rw [listSumCnt_append]; simp [listSumCnt, Val.countLoanMut, hℓ])
    exact ⟨hres_upd.1, hres_upd.2.1, hsum_eq_upd ▸ hres_upd.2.2.1, hsum_eq_upd ▸ hres_upd.2.2.2⟩
  | @splitPendingMutBorrowMulti _ Ω₁ Ω₂ h_loan h_borrow ℓ τ_in v_gb targets _ _ _ _
      hloan hloanAbs hbor _ hnotInAbs _ _ hupd₁ hupd₂ _ huniqLoan _ _ _ _ =>
    have hdisj : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, heq⟩ | hd
      · exfalso
        have hi : h_loan.insideAbs = Bool.false := by rw [heq, Hole.insideAbs_append, hnotInAbs]
        rw [hi] at hloanAbs; cases hloanAbs
      · exact hd
    have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    have hle_fst := splitPendingByTyDag_fst_countLoanMut_le (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in ℓ'
    have hamo := atMostOneLoanMut_iff.mp (hulm ℓ')
    have h₂ : AtMostOneOf (Val.countLoanMut ℓ') Ω₂ := by
      cases hcv : v_gb.countLoanMut ℓ' with
      | zero =>
        have h₁ := hamo.of_update_le (valStepAdditive_countLoanMut ℓ') hbor hupd₁
          (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) (by simp [Val.countLoanMut, hcv])
        exact h₁.of_update_le (valStepAdditive_countLoanMut ℓ') hlook₁ hupd₂
          (huniqLoan.of_update hupd₁) (by omega)
      | succ n =>
        have hpos : 1 ≤ (Val.borrowMut ℓ v_gb).countLoanMut ℓ' := by
          simp only [Val.countLoanMut]; omega
        obtain ⟨hgb_one, hz₁⟩ := hamo.zero_of_update_pos (valStepAdditive_countLoanMut ℓ')
          hbor hupd₁ (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) hpos rfl
        have hgb_eq : v_gb.countLoanMut ℓ' = 1 := by simp only [Val.countLoanMut] at hgb_one; exact hgb_one
        exact AtMostOneOf.of_zero_update (valStepAdditive_countLoanMut ℓ') hz₁ hlook₁ hupd₂
          (huniqLoan.of_update hupd₁) (by omega)
    have hsum_eq : absSumCnt (Val.countLoanMut ℓ') (updateAbsListMulti Ω₂ targets v_gb τ_in).abs =
        absSumCnt (Val.countLoanMut ℓ') Ω₂.abs := by
      simp only [updateAbsListMulti, absSumCnt, List.map_map, Function.comp_def]
      congr 1; refine List.map_congr_left fun A _ => ?_
      cases targets.find? (fun t => t.pipeId == A.absId) with
      | none => rfl
      | some t =>
        dsimp only
        rw [listSumCnt_append]
        have h0 : listSumCnt (Val.countLoanMut ℓ') (splitPendingByTyDag t.R_reg v_gb τ_in).2.1 = 0 := by
          have hall := splitPendingByTyDag_vals_countLoanMut_zero t.R_reg v_gb τ_in ℓ'
          generalize (splitPendingByTyDag t.R_reg v_gb τ_in).2.1 = ps at hall ⊢
          induction ps with
          | nil => rfl
          | cons z zs ihz =>
            simp only [listSumCnt, List.map_cons, List.sum_cons]
            rw [hall z List.mem_cons_self]
            have htl := ihz (fun w hw => hall w (List.mem_cons_of_mem _ hw))
            dsimp only [listSumCnt] at htl
            rw [htl]
        rw [h0, Nat.add_zero]
    exact ⟨h₂.1, h₂.2.1, hsum_eq ▸ h₂.2.2.1, hsum_eq ▸ h₂.2.2.2⟩
  | dropStaticMut hlook hnb hna _ _ _ _ _ _ hupd =>
    exact (dropStaticBor_preserves_baseWF hlook hnb hna hupd).2.2.2.1 hulm
  | dropStaticLoanMut hA _ hvals _ _ huniq =>
    exact (dropStaticLoanMut_preserves_baseWF hA hvals huniq).2.2.2.1 hulm
  | freezeStatic hlook hnb hna hpt hupd _ hA _ hvals _ _ huniq _ _ =>
    exact (freezeStatic_preserves_baseWF hlook hnb hna hpt hupd hA hvals huniq).2.2.2.1 hulm
  | @clearStaticAbs Ω₀ A _ _ _ _ _ _ _ =>
    exact (clearStaticAbs_preserves_baseWF (Ω := Ω₀) A.absId).2.2.2.1 hulm

theorem ReorgITreeM.preserves_pendingProjSlotWF {E : LeanDev.ITree.Effect} {R : Type}
    {m : SymMode} {Ω Ω' : State} {k e : ContITree E R}
    (hreorg : ReorgITreeM m Ω Ω' k e) (hulm : Ω.UniqueLoanMut) (hwf : Ω.PendingProjSlotWF) :
    Ω'.PendingProjSlotWF := by
  induction hreorg with
  | none => exact hwf
  | seq h₁ _ ih₁ ih₂ =>
    exact ih₂ (h₁.preserves_uniqueLoanMut hulm) (ih₁ hulm hwf)
  | congr _ _ ih => exact ih hulm hwf
  | @endMutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ hupd₁ hupd₂ _ _ _ _ _ _ =>
    exact (hwf.of_update hupd₁).of_update hupd₂
  | @endSharedReservedBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ hupd => exact hwf.of_update hupd
  | @endSharedLoan _ _ _ _ _ _ _ _ hupd _ _ => exact hwf.of_update hupd
  | @activateReserved _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hupd₁ hupd₂ _ _ =>
    exact (hwf.of_update hupd₁).of_update hupd₂
  | @expandPair _ _ _ _ _ _ _ _ _ _ _ _ _ _ hupd _ => exact hwf.of_update hupd
  | @expandSymPair _ _ _ _ _ _ _ _ _ _ _ _ _ _ hupd _ _ =>
    exact (hwf.of_update hupd).expandSymPairProjs _ _ _ _ _
  | @expandSymRefMut _ _ _ _ _ _ _ _ _ _ _ pre suf _ _ _ _ _ _ hupd _ howner huniqOwner hprojs _ _ _ =>
    exact (hwf.of_update hupd).shrinkAbsProjs howner huniqOwner (hprojs ▸ sublist_erase_mid pre _ suf)
  | @expandSymRefMutNested _ _ _ ownerId _ ℓ σ σ₀ r τ₀ _ _ _ _ _ _ _ _ _ _ _ _ _ hupd _ _ _ _ _ _ _ _ =>
    exact (hwf.of_update hupd).expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀
  | @expandSymRef _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hupd _ _ _ _ _ =>
    exact (hwf.of_update hupd).expandSymRefProjs _ _ _ _ _ _
  | @endAbstraction Ω₀ _ _ A _ _ _ _ _ _ _ _ _ _ hrel hrelProjs _ _ =>
    have hwf₁ : (Ω₀.removeAbs A.absId).PendingProjSlotWF := hwf.removeAbs A.absId
    have hwf_mid := hwf₁.of_abs_projs_eq (by rw [hrel.abs_eq])
    exact hrelProjs.preserves_pendingProjSlotWF hwf_mid
  | @endAbstractionNested _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrel hrelProjs _ _ =>
    exact ReorgITreeM.endAbstractionNested_preserves_pendingProjSlotWF hrel hrelProjs hwf
  | @splitPendingMutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbor _ hnotInAbs _ _ hupd₁ hupd₂
      hpipe hpending _ huniqPipe _ hnoOtherPend _ =>
    exact (ReorgITreeM.splitPendingMutBorrow_preserves_pendingProjSlotWF hbor hnotInAbs hupd₁ hupd₂
      hpipe hpending huniqPipe hnoOtherPend hulm hwf).updateAbsNoPureShr _ _
  | @splitPendingMutBorrowMulti _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbor _ hnotInAbs _ _ hupd₁ hupd₂
      hpipes _ _ hnoOtherPend _ _ =>
    exact ReorgITreeM.splitPendingMutBorrowMulti_preserves_pendingProjSlotWF hbor hnotInAbs hupd₁ hupd₂
      hpipes hnoOtherPend hulm hwf
  | dropStaticMut _ _ _ _ _ _ _ _ _ hupd => exact hwf.of_update hupd
  | dropStaticLoanMut => exact hwf.updateAbsVals _ _
  | freezeStatic _ _ _ _ hupd => exact (hwf.of_update hupd).updateAbsVals _ _
  | clearStaticAbs => exact hwf.removeAbs _

private theorem State.update_abs_mem_projs_waits {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    ∀ A' ∈ Ω'.abs, ∃ A ∈ Ω.abs, A'.absId = A.absId ∧ A'.projs = A.projs ∧ A'.waitsOn = A.waitsOn := by
  induction h generalizing Ω Ω' w with
  | id _ => cases hupd; intro A' hA'; exact ⟨A', hA', rfl, rfl, rfl⟩
  | abs absId idx =>
    dsimp only [State.update] at hupd
    cases hf : Ω.findAbs? absId with
    | none => rw [hf] at hupd; cases hupd
    | some A_f =>
      rw [hf] at hupd
      by_cases hlt : idx < A_f.vals.length
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd
        cases hupd
        intro A' hA'
        obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
        refine ⟨A, hA, ?_, ?_, ?_⟩ <;> split <;> rfl
      · simp only [hlt, ↓reduceIte] at hupd; cases hupd
  | step h' δ ih =>
    cases δ <;> dsimp only [State.update] at hupd <;>
    (cases hl' : Ω.lookup h' with
     | none => rw [hl'] at hupd; cases hupd
     | some v =>
       rw [hl'] at hupd
       cases v <;> simp only at hupd <;> try cases hupd
       exact ih hupd)

private theorem State.PendingProjWF.set_unnamed {Ω : State} {u : Unnamed} {w : Val}
    (hfresh : Ω (.unnamed u) = none) (hwf : Ω.PendingProjWF) :
    (Ω.set (.unnamed u) w).PendingProjWF where
  loan_ty := hwf.loan_ty
  loan_borrow := hwf.loan_borrow
  borrow_ty := hwf.borrow_ty
  borrow_loan := fun A hA ℓ τ R hp => by
    rcases hwf.borrow_loan A hA ℓ τ R hp with ⟨id, v, hid, hv⟩ | ⟨B, hB, hb⟩
    · have hne : id ≠ .unnamed u := fun he => by subst he; rw [hfresh] at hid; cases hid
      exact .inl ⟨id, v, by rw [State.set_ne _ _ hne, hid], hv⟩
    · exact .inr ⟨B, hB, hb⟩

private theorem State.PendingProjWF.of_update_simple {Ω Ω' : State} {h : Hole} {u w : Val}
    (huniq : h.UniqueAbsIn Ω) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hne₁ : ∀ ℓ' τ', u ≠ .borrowMut ℓ' (.ignored τ'))
    (hne₂ : ∀ τ', u ≠ .ignored τ')
    (hle : ∀ ℓ', u.treeSum (nestedFLoanMut ℓ') ≤ w.treeSum (nestedFLoanMut ℓ'))
    (hwf : Ω.PendingProjWF) : Ω'.PendingProjWF where
  loan_ty := fun A' hA' ℓ τ R hp => by
    obtain ⟨A, hA, _, hpr, _⟩ := State.update_abs_mem_projs_waits hupd A' hA'
    exact hwf.loan_ty A hA ℓ τ R (hpr ▸ hp)
  loan_borrow := fun A' hA' ℓ τ R hp => by
    obtain ⟨A, hA, _, hpr, hwa⟩ := State.update_abs_mem_projs_waits hupd A' hA'
    obtain ⟨B, hB, hbm, hBw⟩ := hwf.loan_borrow A hA ℓ τ R (hpr ▸ hp)
    obtain ⟨B', hB', hBid, _, hbm'⟩ :=
      State.update_preserves_borrowMut_ignored huniq hlook (hne₁ ℓ τ) (hne₂ τ) hupd hB hbm
    exact ⟨B', hB', hbm', by rw [hwa, hBid]; exact hBw⟩
  borrow_ty := fun A' hA' ℓ τ R hp => by
    obtain ⟨A, hA, _, hpr, _⟩ := State.update_abs_mem_projs_waits hupd A' hA'
    exact hwf.borrow_ty A hA ℓ τ R (hpr ▸ hp)
  borrow_loan := fun A' hA' ℓ τ R hp => by
    obtain ⟨A, hA, _, hpr, _⟩ := State.update_abs_mem_projs_waits hupd A' hA'
    exact State.update_preserves_containsLoanMut_of_ne huniq hlook hupd (hle ℓ)
      (hwf.borrow_loan A hA ℓ τ R (hpr ▸ hp))

private theorem State.PendingProjWF.of_update_outsideAbs {Ω Ω' : State} {h : Hole} {u w : Val}
    (hnotInAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hle : ∀ ℓ', u.treeSum (nestedFLoanMut ℓ') ≤ w.treeSum (nestedFLoanMut ℓ'))
    (hwf : Ω.PendingProjWF) : Ω'.PendingProjWF := by
  have habs : Ω'.abs = Ω.abs := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd
  have huniq : h.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
  exact {
    loan_ty := fun A hA => hwf.loan_ty A (habs ▸ hA)
    loan_borrow := fun A hA ℓ τ R hp => by
      obtain ⟨B, hB, hbm, hBw⟩ := hwf.loan_borrow A (habs ▸ hA) ℓ τ R hp
      exact ⟨B, habs ▸ hB, hbm, hBw⟩
    borrow_ty := fun A hA => hwf.borrow_ty A (habs ▸ hA)
    borrow_loan := fun A hA ℓ τ R hp =>
      State.update_preserves_containsLoanMut_of_ne huniq hlook hupd (hle ℓ)
        (hwf.borrow_loan A (habs ▸ hA) ℓ τ R hp)
  }

private theorem State.PendingProjWF.of_updateAbsVals {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω.findAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    (hbm : ∀ ℓ τ, Val.borrowMut ℓ (.ignored τ) ∈ A.vals → Val.borrowMut ℓ (.ignored τ) ∈ vals')
    (hlm : ∀ ℓ, A.containsLoanMut ℓ = Bool.true → vals'.any (fun v => v.containsLoanMut ℓ) = Bool.true)
    (hwf : Ω.PendingProjWF) : (Ω.updateAbsVals A.absId vals').PendingProjWF where
  loan_ty := fun C hC => by
    obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
    by_cases he : (C₀.absId == A.absId) = Bool.true
    · simp only [he, ↓reduceIte]; exact hwf.loan_ty C₀ hC₀
    · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte]; exact hwf.loan_ty C₀ hC₀
  loan_borrow := fun C hC ℓ τ R hp => by
    obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
    have hp₀ : AbsProj.pendingProjLoans ℓ τ R ∈ C₀.projs := by split at hp <;> exact hp
    obtain ⟨B, hB, hbm₀, hBw⟩ := hwf.loan_borrow C₀ hC₀ ℓ τ R hp₀
    have hCw : B.absId ∈ (if (C₀.absId == A.absId) = true then { C₀ with vals := vals' } else C₀).waitsOn := by
      split <;> exact hBw
    refine ⟨if B.absId == A.absId then { B with vals := vals' } else B, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_, ?_⟩
    · by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
        simp only [he, ↓reduceIte]; exact hbm ℓ τ hbm₀
      · simp [Bool.eq_false_iff.mpr he, hbm₀]
    · by_cases he : (B.absId == A.absId) = Bool.true
      · simpa [he] using hCw
      · simpa [Bool.eq_false_iff.mpr he] using hCw
  borrow_ty := fun C hC => by
    obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
    by_cases he : (C₀.absId == A.absId) = Bool.true
    · simp only [he, ↓reduceIte]; exact hwf.borrow_ty C₀ hC₀
    · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte]; exact hwf.borrow_ty C₀ hC₀
  borrow_loan := fun C hC ℓ τ R hp => by
    obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
    have hp₀ : AbsProj.pendingProjBorrows ℓ τ R ∈ C₀.projs := by split at hp <;> exact hp
    rcases hwf.borrow_loan C₀ hC₀ ℓ τ R hp₀ with ⟨id, v, hid, hv⟩ | ⟨B, hB, hc⟩
    · exact .inl ⟨id, v, hid, hv⟩
    · refine .inr ⟨if B.absId == A.absId then { B with vals := vals' } else B,
        List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
      by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
        simp only [he, ↓reduceIte, RegionAbs.containsLoanMut]; exact hlm ℓ hc
      · simp [Bool.eq_false_iff.mpr he, hc]

private theorem Val.isPlainVal_treeSum_fLoanMut_zero {v : Val} (h : v.isPlainVal = Bool.true)
    (ℓ : Loan) : v.treeSum (nestedFLoanMut ℓ) = 0 := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.treeSum, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | loanShr _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _
  | symB _ _ | ignored _ => cases h

private theorem SharedReborrowVal.treeSum_fLoanMut_zero {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) (ℓ : Loan) :
    v.treeSum (nestedFLoanMut ℓ) = 0 ∧ v_k.treeSum (nestedFLoanMut ℓ) = 0 ∧
      v_f.treeSum (nestedFLoanMut ℓ) = 0 := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => simp [Val.treeSum, nestedFLoanMut]
  | sym hplain _ _ _ => exact ⟨Val.isPlainVal_treeSum_fLoanMut_zero hplain ℓ, Val.isPlainVal_treeSum_fLoanMut_zero hplain ℓ, rfl⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.treeSum, nestedFLoanMut] using ih
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.treeSum] at ih₀ ih₁ ⊢; omega

private theorem RewriteBorrowShrRes.preserves_pendingProjWF {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) (hwf : Ω₀.PendingProjWF) : Ω₁.PendingProjWF := by
  revert hwf
  induction hrew with
  | refl => intro hwf; exact hwf
  | stepShr _ hlook hupd huniq ih =>
    intro hwf
    exact (ih hwf).of_update_simple huniq hlook hupd (by intro _ _ h; cases h) (by intro _ h; cases h)
      (fun _ => by simp [Val.treeSum, nestedFLoanMut])
  | stepRes _ hlook hupd huniq ih =>
    intro hwf
    exact (ih hwf).of_update_simple huniq hlook hupd (by intro _ _ h; cases h) (by intro _ h; cases h)
      (fun _ => by simp [Val.treeSum, nestedFLoanMut])

private theorem RewriteBorrowShr.preserves_pendingProjWF {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) (hwf : Ω₀.PendingProjWF) : Ω₁.PendingProjWF := by
  revert hwf
  induction hrew with
  | refl => intro hwf; exact hwf
  | step _ hlook hupd huniq ih =>
    intro hwf
    exact (ih hwf).of_update_simple huniq hlook hupd (by intro _ _ h; cases h) (by intro _ h; cases h)
      (fun _ => by simp [Val.treeSum, nestedFLoanMut])

private theorem RewriteBorrowShrList.preserves_pendingProjWF {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrList splits Ω₀ Ω₁) (hwf : Ω₀.PendingProjWF) : Ω₁.PendingProjWF := by
  revert hwf
  induction hrew with
  | nil _ => intro hwf; exact hwf
  | cons hstep _ ih => intro hwf; exact ih (hstep.preserves_pendingProjWF hwf)

private theorem State.update_abs_projs_eq {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') : Ω'.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs := by
  induction h generalizing Ω Ω' w with
  | id _ => cases hupd; rfl
  | abs absId idx =>
    dsimp only [State.update] at hupd
    cases hf : Ω.findAbs? absId with
    | none => rw [hf] at hupd; cases hupd
    | some A =>
      rw [hf] at hupd
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd; cases hupd
        simp only [State.updateAbsVals, List.map_map, Function.comp_def]
        refine List.map_congr_left fun B _ => by split <;> rfl
      · simp only [hlt, ↓reduceIte] at hupd; cases hupd
  | step h' δ ih =>
    cases δ <;> dsimp only [State.update] at hupd <;>
    (cases hl' : Ω.lookup h' with
     | none => rw [hl'] at hupd; cases hupd
     | some v =>
       rw [hl'] at hupd; cases v <;> simp only at hupd <;> try cases hupd
       exact ih hupd)

private theorem RewriteBorrowShrRes.abs_projs_eq {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) : Ω₁.abs.map RegionAbs.projs = Ω₀.abs.map RegionAbs.projs := by
  induction hrew with
  | refl => rfl
  | stepShr _ _ hupd _ ih | stepRes _ _ hupd _ ih => rw [State.update_abs_projs_eq hupd, ih]

private theorem RewriteBorrowShr.abs_projs_eq {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) : Ω₁.abs.map RegionAbs.projs = Ω₀.abs.map RegionAbs.projs := by
  induction hrew with
  | refl => rfl
  | step _ _ hupd _ ih => rw [State.update_abs_projs_eq hupd, ih]

private theorem RewriteBorrowShrList.abs_projs_eq {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrList splits Ω₀ Ω₁) : Ω₁.abs.map RegionAbs.projs = Ω₀.abs.map RegionAbs.projs := by
  induction hrew with
  | nil _ => rfl
  | cons hstep _ ih => rw [ih, hstep.abs_projs_eq]

private theorem Val.substSymB_containsLoanMut (v : Val) (σ_new σ_old : SymId) (ℓ : Loan) :
    (v.substSymB σ_new σ_old).containsLoanMut ℓ = v.containsLoanMut ℓ := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl
  | symB _ _ => dsimp only [Val.substSymB]; split <;> rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.substSymB, Val.containsLoanMut] using ih
  | pair _ _ ih₀ ih₁ => simp [Val.substSymB, Val.containsLoanMut, ih₀, ih₁]

private theorem val_containsLoanMut_iff_treeSum_pos (v : Val) (ℓ : Loan) :
    v.containsLoanMut ℓ = Bool.true ↔ 1 ≤ v.treeSum (nestedFLoanMut ℓ) := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.containsLoanMut, Val.treeSum, nestedFLoanMut]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.containsLoanMut, Val.treeSum, nestedFLoanMut] using ih
  | loanMut l _ =>
    simp only [Val.containsLoanMut, Val.treeSum, nestedFLoanMut, beq_iff_eq]
    split <;> simp_all [eq_comm]
  | pair a b iha ihb =>
    have hp : (Val.pair a b).treeSum (nestedFLoanMut ℓ) =
        a.treeSum (nestedFLoanMut ℓ) + b.treeSum (nestedFLoanMut ℓ) := by
      simp [Val.treeSum]
    rw [Val.containsLoanMut, Bool.or_eq_true, iha, ihb, hp]
    omega

private theorem State.PendingProjWF.of_updateAbsProjs_pending_sub {Ω : State} {A : RegionAbs} {projs' : List AbsProj}
    (hA : Ω.findAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    (hsub : ∀ p, p.isPending = Bool.true → p ∈ projs' → p ∈ A.projs) (hwf : Ω.PendingProjWF) :
    (Ω.updateAbsProjs A.absId projs').PendingProjWF := by
  have hp_mem : ∀ C ∈ (Ω.updateAbsProjs A.absId projs').abs,
      ∃ C₀ ∈ Ω.abs, C₀.absId = C.absId ∧ C₀.vals = C.vals ∧ C₀.waitsOn = C.waitsOn ∧
        (∀ p, p.isPending = Bool.true → p ∈ C.projs → p ∈ C₀.projs) := fun C hC => by
    obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
    by_cases he : (C₀.absId == A.absId) = Bool.true
    · have hBA := eq_of_find?_of_countP_le_one hA huniq hC₀ he; subst hBA
      exact ⟨C₀, hC₀, by simp, by simp, by simp, fun p hpend hp => by
        simp only [he, ↓reduceIte] at hp; exact hsub p hpend hp⟩
    · have hf : (C₀.absId == A.absId) = Bool.false := Bool.eq_false_iff.mpr he
      exact ⟨C₀, hC₀, by simp [hf], by simp [hf], by simp [hf], fun p _ hp => by
        simpa [hf] using hp⟩
  have hkeep_bm : ∀ {B : RegionAbs} {ℓ τ}, B ∈ Ω.abs → Val.borrowMut ℓ (.ignored τ) ∈ B.vals →
      ∃ B' ∈ (Ω.updateAbsProjs A.absId projs').abs,
        B'.absId = B.absId ∧ Val.borrowMut ℓ (.ignored τ) ∈ B'.vals := fun {B ℓ τ} hB hbm =>
    ⟨if B.absId == A.absId then { B with projs := projs' } else B, List.mem_map.mpr ⟨B, hB, rfl⟩,
      by split <;> rfl, by split <;> exact hbm⟩
  have hkeep_lm : ∀ {ℓ}, Ω.containsLoanMut ℓ → (Ω.updateAbsProjs A.absId projs').containsLoanMut ℓ := by
    rintro ℓ (⟨id, v, hid, hv⟩ | ⟨B, hB, hc⟩)
    · exact .inl ⟨id, v, hid, hv⟩
    · refine .inr ⟨if B.absId == A.absId then { B with projs := projs' } else B,
        List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
      split <;> exact hc
  exact {
    loan_ty := fun C hC ℓ τ R hp => by
      obtain ⟨C₀, hC₀, _, _, _, hp_sub⟩ := hp_mem C hC
      exact hwf.loan_ty C₀ hC₀ ℓ τ R (hp_sub _ rfl hp)
    loan_borrow := fun C hC ℓ τ R hp => by
      obtain ⟨C₀, hC₀, _, _, hwa, hp_sub⟩ := hp_mem C hC
      obtain ⟨B, hB, hbm, hBw⟩ := hwf.loan_borrow C₀ hC₀ ℓ τ R (hp_sub _ rfl hp)
      obtain ⟨B', hB', hBid, hbm'⟩ := hkeep_bm hB hbm
      exact ⟨B', hB', hbm', by rw [← hwa, hBid]; exact hBw⟩
    borrow_ty := fun C hC ℓ τ R hp => by
      obtain ⟨C₀, hC₀, _, _, _, hp_sub⟩ := hp_mem C hC
      exact hwf.borrow_ty C₀ hC₀ ℓ τ R (hp_sub _ rfl hp)
    borrow_loan := fun C hC ℓ τ R hp => by
      obtain ⟨C₀, hC₀, _, _, _, hp_sub⟩ := hp_mem C hC
      exact hkeep_lm (hwf.borrow_loan C₀ hC₀ ℓ τ R (hp_sub _ rfl hp))
  }

private theorem State.PendingProjWF.of_updateAbsProjs_perm {Ω : State} {A : RegionAbs} {projs' : List AbsProj}
    (hA : Ω.findAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    (hperm : A.projs.Perm projs') (hwf : Ω.PendingProjWF) :
    (Ω.updateAbsProjs A.absId projs').PendingProjWF :=
  hwf.of_updateAbsProjs_pending_sub hA huniq (fun _ _ hp => hperm.mem_iff.mpr hp)

private theorem State.PendingProjWF.substSymB {Ω : State} (σ_new σ_old : SymId)
    (hwf : Ω.PendingProjWF) : (Ω.substSymB σ_new σ_old).PendingProjWF := by
  have auxL : ∀ {ps : List AbsProj} {ℓ τ R},
      AbsProj.pendingProjLoans ℓ τ R ∈ ps.map (AbsProj.substSymB σ_new σ_old) →
      AbsProj.pendingProjLoans ℓ τ R ∈ ps := fun hp => by
    obtain ⟨p, hp₀, hpe⟩ := List.mem_map.mp hp
    cases p with
    | pendingProjLoans _ _ _ => cases hpe; exact hp₀
    | _ => cases hpe
  have auxB : ∀ {ps : List AbsProj} {ℓ τ R},
      AbsProj.pendingProjBorrows ℓ τ R ∈ ps.map (AbsProj.substSymB σ_new σ_old) →
      AbsProj.pendingProjBorrows ℓ τ R ∈ ps := fun hp => by
    obtain ⟨p, hp₀, hpe⟩ := List.mem_map.mp hp
    cases p with
    | pendingProjBorrows _ _ _ => cases hpe; exact hp₀
    | _ => cases hpe
  exact {
    loan_ty := fun A hA ℓ τ R hp => by
      obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
      exact hwf.loan_ty A₀ hA₀ ℓ τ R (auxL hp)
    loan_borrow := fun A hA ℓ τ R hp => by
      obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
      obtain ⟨B, hB, hbm, hBw⟩ := hwf.loan_borrow A₀ hA₀ ℓ τ R (auxL hp)
      exact ⟨B.substSymB σ_new σ_old, List.mem_map.mpr ⟨B, hB, rfl⟩,
        List.mem_map.mpr ⟨_, hbm, by simp [Val.substSymB]⟩, hBw⟩
    borrow_ty := fun A hA ℓ τ R hp => by
      obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
      exact hwf.borrow_ty A₀ hA₀ ℓ τ R (auxB hp)
    borrow_loan := fun A hA ℓ τ R hp => by
      obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
      rcases hwf.borrow_loan A₀ hA₀ ℓ τ R (auxB hp) with ⟨id, v, hid, hv⟩ | ⟨B, hB, hc⟩
      · exact .inl ⟨id, v.substSymB σ_new σ_old, by simp [State.substSymB_apply, hid], by
          rw [Val.substSymB_containsLoanMut]; exact hv⟩
      · obtain ⟨z, hz, hcz⟩ := List.any_eq_true.mp hc
        exact .inr ⟨B.substSymB σ_new σ_old, List.mem_map.mpr ⟨B, hB, rfl⟩,
          List.any_eq_true.mpr ⟨z.substSymB σ_new σ_old, List.mem_map.mpr ⟨z, hz, rfl⟩, by
            rw [Val.substSymB_containsLoanMut]; exact hcz⟩⟩
  }

private theorem State.PendingProjWF.pushAbs_no_pending {Ω : State} {A : RegionAbs}
    (hnp : ∀ p ∈ A.projs, p.isPending = Bool.false) (hwf : Ω.PendingProjWF) :
    (Ω.pushAbs A).PendingProjWF where
  loan_ty := fun C hC ℓ τ R hp => by
    rcases List.mem_append.mp hC with hΩ | hA
    · exact hwf.loan_ty C hΩ ℓ τ R hp
    · rw [List.mem_singleton.mp hA] at hp
      have := hnp _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
  loan_borrow := fun C hC ℓ τ R hp => by
    rcases List.mem_append.mp hC with hΩ | hA
    · obtain ⟨B, hB, hbm, hBw⟩ := hwf.loan_borrow C hΩ ℓ τ R hp
      exact ⟨B, List.mem_append_left _ hB, hbm, hBw⟩
    · rw [List.mem_singleton.mp hA] at hp
      have := hnp _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
  borrow_ty := fun C hC ℓ τ R hp => by
    rcases List.mem_append.mp hC with hΩ | hA
    · exact hwf.borrow_ty C hΩ ℓ τ R hp
    · rw [List.mem_singleton.mp hA] at hp
      have := hnp _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
  borrow_loan := fun C hC ℓ τ R hp => by
    rcases List.mem_append.mp hC with hΩ | hA
    · rcases hwf.borrow_loan C hΩ ℓ τ R hp with h | ⟨B, hB, hc⟩
      · exact .inl h
      · exact .inr ⟨B, List.mem_append_left _ hB, hc⟩
    · rw [List.mem_singleton.mp hA] at hp
      have := hnp _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this

private theorem val_isShrDropVal_containsLoanMut_false :
    ∀ {v : Val} (ℓ : Loan), v.isShrDropVal = Bool.true → v.containsLoanMut ℓ = Bool.false
  | .lit _, _, _ | .rawPtr _ _ _, _, _ | .sym _ _, _, _ | .ignored _, _, _ | .bot _, _, _
  | .borrowShr _ _, _, _ => rfl
  | .pair v₀ v₁, ℓ, h => by
      simp only [Val.isShrDropVal, Bool.and_eq_true] at h
      simp [Val.containsLoanMut, val_isShrDropVal_containsLoanMut_false ℓ h.1,
        val_isShrDropVal_containsLoanMut_false ℓ h.2]
  | .left v₀ _, ℓ, h | .right v₀ _, ℓ, h =>
      by simpa only [Val.containsLoanMut] using
        val_isShrDropVal_containsLoanMut_false (v := v₀) ℓ h
  | .loanShr _ _, _, h | .loanMut _ _, _, h | .borrowMut _ _, _, h
  | .borrowRes _ _, _, h | .symB _ _, _, h => by simp [Val.isShrDropVal] at h

theorem dropStaticLoanMut_preserves_pendingProjWF {Ω : State} {A : RegionAbs}
    {ℓ : Loan} {τ : Ty} {pre suf : List Val}
    (hA : Ω.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.loanMut ℓ τ] ++ suf)
    (hfreshLoan : (Ω.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hwf : Ω.PendingProjWF) :
    (Ω.updateAbsVals A.absId (pre ++ suf)).PendingProjWF where
  loan_ty := fun B' hB' ℓ' τ' R' hp => by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    exact hwf.loan_ty B hB ℓ' τ' R' (by split at hp <;> exact hp)
  loan_borrow := fun B' hB' ℓ' τ' R' hp => by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    obtain ⟨C, hC, hbm, hCw⟩ := hwf.loan_borrow B hB ℓ' τ' R' (by split at hp <;> exact hp)
    refine ⟨_, List.mem_map.mpr ⟨C, hC, rfl⟩, ?_, by split <;> split <;> exact hCw⟩
    by_cases he : (C.absId == A.absId) = Bool.true
    · simp only [he, ↓reduceIte]
      have hCA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hC he; subst hCA
      rw [hvals] at hbm
      rcases List.mem_append.mp hbm with hpre | hsuf
      · rcases List.mem_append.mp hpre with hp₀ | hmid
        · exact List.mem_append_left _ hp₀
        · simp only [List.mem_singleton] at hmid; cases hmid
      · exact List.mem_append_right _ hsuf
    · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte]; exact hbm
  borrow_ty := fun B' hB' ℓ' τ' R' hp => by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    exact hwf.borrow_ty B hB ℓ' τ' R' (by split at hp <;> exact hp)
  borrow_loan := fun B' hB' ℓ' τ' R' hp => by
    have hne : ℓ' ≠ ℓ := fun he => by
      subst he
      apply hfreshLoan
      refine .inr ⟨B', hB', ?_⟩
      simp only [RegionAbs.containsLoan, RegionAbs.containsProjsLoan, Bool.or_eq_true]
      exact .inr (List.any_eq_true.mpr ⟨.pendingProjBorrows ℓ' τ' R', hp,
        by simp [AbsProj.containsLoan]⟩)
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    rcases hwf.borrow_loan B hB ℓ' τ' R' (by split at hp <;> exact hp) with ⟨id, z, hid, hz⟩ | ⟨C, hC, hc⟩
    · exact .inl ⟨id, z, hid, hz⟩
    · refine .inr ⟨_, List.mem_map.mpr ⟨C, hC, rfl⟩, ?_⟩
      by_cases he : (C.absId == A.absId) = Bool.true
      · simp only [he, ↓reduceIte]
        have hCA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hC he; subst hCA
        simp only [RegionAbs.containsLoanMut, hvals, List.any_append, List.any_cons, List.any_nil,
          Bool.or_eq_true, Val.containsLoanMut, beq_false_of_ne hne, Bool.or_false] at hc ⊢
        exact hc
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte]; exact hc

theorem StateRelITree.preserves_pendingProjWF {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree E R}
    (hrel : StateRelITree Ω_l Ω_r k_r k_l)
    (hall : Ω_l.AllUniqueAbs) (hwaits : Ω_l.WaitsOnWF) (hwf : Ω_l.PendingProjWF) :
    Ω_r.PendingProjWF := by
  induction hrel with
  | refl => exact hwf
  | trans h₀₁ _ ih₁ ih₂ =>
    exact ih₂ (h₀₁.preserves_allUniqueAbs hall) (h₀₁.preserves_waitsOnWF hall hwaits) (ih₁ hall hwaits hwf)
  | congr _ _ ih => exact ih hall hwaits hwf
  | toSymbolic hlook hplain _ hupd _ _ _ huniq =>
    refine hwf.of_update_simple huniq hlook hupd ?_ ?_ (fun ℓ' => ?_)
    · intro ℓ' τ' he; subst he; simp [Val.isPlainVal] at hplain
    · intro τ' he; subst he; simp [Val.isPlainVal] at hplain
    · rw [Val.isPlainVal_treeSum_fLoanMut_zero hplain]; exact Nat.zero_le _
  | @moveValue Ω_l Ω₁ h v u τ _ _ hlook _ _ hnotInAbs hupd hfresh _ _ _ _ =>
    have habs : Ω₁.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd
    have huniq : h.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
    refine {
      loan_ty := fun A hA => hwf.loan_ty A (habs ▸ hA)
      loan_borrow := fun A hA ℓ' τ' R' hp => by
        obtain ⟨B, hB, hbm, hBw⟩ := hwf.loan_borrow A (habs ▸ hA) ℓ' τ' R' hp
        exact ⟨B, habs ▸ hB, hbm, hBw⟩
      borrow_ty := fun A hA => hwf.borrow_ty A (habs ▸ hA)
      borrow_loan := fun A hA ℓ' τ' R' hp => by
        by_cases hv : v.containsLoanMut ℓ' = Bool.true
        · exact .inl ⟨.unnamed u, v, by simp, hv⟩
        · have hv0 : v.treeSum (nestedFLoanMut ℓ') = 0 := by
            match hts : v.treeSum (nestedFLoanMut ℓ') with
            | 0 => rfl
            | _ + 1 =>
              have h1 := (val_containsLoanMut_iff_treeSum_pos v ℓ').mpr (by omega)
              exact False.elim (hv h1)
          have h1 := State.update_preserves_containsLoanMut_of_ne huniq hlook hupd
            (by rw [hv0]; exact Nat.zero_le _) (hwf.borrow_loan A (habs ▸ hA) ℓ' τ' R' hp)
          rcases h1 with ⟨id, z, hid, hz⟩ | ⟨B, hB, hb⟩
          · have hne : id ≠ .unnamed u := fun he => by subst he; rw [hfresh] at hid; cases hid
            exact .inl ⟨id, z, by rw [State.set_ne _ _ hne, hid], hz⟩
          · exact .inr ⟨B, hB, hb⟩
    }
  | @toAbs Ω_l u v As _ _ hlook htoAbs _ _ _ =>
    have hto := htoAbs.toToAbs
    have hnp := hto.no_pending
    refine {
      loan_ty := fun A hA ℓ' τ' R' hp => by
        rcases List.mem_append.mp hA with hΩ | hAs
        · exact hwf.loan_ty A hΩ ℓ' τ' R' hp
        · have := hnp A hAs _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
      loan_borrow := fun A hA ℓ' τ' R' hp => by
        rcases List.mem_append.mp hA with hΩ | hAs
        · obtain ⟨B, hB, hbm, hBw⟩ := hwf.loan_borrow A hΩ ℓ' τ' R' hp
          exact ⟨B, List.mem_append_left _ hB, hbm, hBw⟩
        · have := hnp A hAs _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
      borrow_ty := fun A hA ℓ' τ' R' hp => by
        rcases List.mem_append.mp hA with hΩ | hAs
        · exact hwf.borrow_ty A hΩ ℓ' τ' R' hp
        · have := hnp A hAs _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
      borrow_loan := fun A hA ℓ' τ' R' hp => by
        rcases List.mem_append.mp hA with hΩ | hAs
        · rcases hwf.borrow_loan A hΩ ℓ' τ' R' hp with ⟨id, z, hid, hz⟩ | ⟨B, hB, hb⟩
          · by_cases hid_u : id = .unnamed u
            · subst hid_u; rw [hlook] at hid; cases hid
              obtain ⟨B, hB, hcB⟩ := hto.containsLoanMut hz
              exact .inr ⟨B, List.mem_append_right _ hB, hcB⟩
            · exact .inl ⟨id, z, by simp [State.erase_apply, beq_false_of_ne hid_u, hid], hz⟩
          · exact .inr ⟨B, List.mem_append_left _ hB, hb⟩
        · have := hnp A hAs _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
    }
  | mergeAbs hA₀ hA₁ _ hmerge huniq₀ huniq₁ hfreshAbs _ _ _ _ _ _ hnoWaiter _ hnoCancelLoan =>
    exact StateRelITree.mergeAbs_preserves_pendingProjWF hA₀ hA₁ hmerge.toMergeAbs huniq₀ huniq₁
      hfreshAbs hnoWaiter hnoCancelLoan hwf hwaits
  | mergeAbsWaits hA₀ hA₁ _ hmerge huniq₀ huniq₁ hfreshAbs _ _ _ _ _ _ _ _ _ _ _ hnoCancelBorrow hnoCancelLoan =>
    exact StateRelITree.mergeAbsWaits_preserves_pendingProjWF hA₀ hA₁ hmerge huniq₀ huniq₁
      hfreshAbs hnoCancelBorrow hnoCancelLoan hwf hwaits
  | mergeParentChildWaits hA₀ hA₁ _ _ _ hnoPending₀ hnoPending₁ hmerge huniq₀ huniq₁ _ _ _ _ _ _ _ hnoOtherWaiter₁ _ _ hnoCancelBorrow hnoCancelLoan =>
    exact StateRelITree.mergeParentChildWaits_preserves_pendingProjWF hA₀ hA₁ hnoPending₀ hnoPending₁
      hmerge huniq₀ huniq₁ hnoOtherWaiter₁ hnoCancelBorrow hnoCancelLoan hwf
  | @absTaintNoPureShr Ω_l A _ _ _ _ _ =>
    exact hwf.updateAbsNoPureShr _ _
  | clearAbs hA hempty _ hnoWaiter huniq =>
    exact StateRelITree.clearAbs_preserves_pendingProjWF hA hempty hnoWaiter huniq hwf
  | @freshMutLoan Ω_l Ω₁ h v ℓ τ u _ _ hlook _ hupd hfreshAnon _ _ _ hnotInAbs _ _ =>
    have habs : Ω₁.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd
    have huniq : h.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
    refine {
      loan_ty := fun A hA => hwf.loan_ty A (habs ▸ hA)
      loan_borrow := fun A hA ℓ' τ' R' hp => by
        obtain ⟨B, hB, hbm, hBw⟩ := hwf.loan_borrow A (habs ▸ hA) ℓ' τ' R' hp
        exact ⟨B, habs ▸ hB, hbm, hBw⟩
      borrow_ty := fun A hA => hwf.borrow_ty A (habs ▸ hA)
      borrow_loan := fun A hA ℓ' τ' R' hp => by
        by_cases hv : v.containsLoanMut ℓ' = Bool.true
        · exact .inl ⟨.unnamed u, .borrowMut ℓ v, by simp,
            by simpa [Val.containsLoanMut] using hv⟩
        · have hv0 : v.treeSum (nestedFLoanMut ℓ') = 0 := by
            match hts : v.treeSum (nestedFLoanMut ℓ') with
            | 0 => rfl
            | _ + 1 =>
              have h1 := (val_containsLoanMut_iff_treeSum_pos v ℓ').mpr (by omega)
              exact False.elim (hv h1)
          have h1 := State.update_preserves_containsLoanMut_of_ne huniq hlook hupd
            (by rw [hv0]; exact Nat.zero_le _) (hwf.borrow_loan A (habs ▸ hA) ℓ' τ' R' hp)
          rcases h1 with ⟨id, z, hid, hz⟩ | ⟨B, hB, hb⟩
          · have hne : id ≠ .unnamed u := fun he => by subst he; rw [hfreshAnon] at hid; cases hid
            exact .inl ⟨id, z, by rw [State.set_ne _ _ hne, hid], hz⟩
          · exact .inr ⟨B, hB, hb⟩
    }
  | freshSharedLoan hlook _ hupd _ _ _ _ _ hnotInAbs _ =>
    exact hwf.of_update_outsideAbs hnotInAbs hlook hupd (fun _ => by simp [Val.treeSum, nestedFLoanMut])
  | @reborrowMutBorrow Ω_l Ω₁ h ℓ₀ ℓ₁ v τ u _ _ hlook _ hupd hfreshAnon _ _ _ _ _ hnotInAbs =>
    exact (hwf.of_update_outsideAbs hnotInAbs hlook hupd
      (fun _ => by simp [Val.treeSum, nestedFLoanMut])).set_unnamed hfreshAnon
  | freshSharedBorrow _ hfreshAnon _ => exact hwf.set_unnamed hfreshAnon
  | @reborrowSharedLoan _ _ _ _ _ ℓ₀ _ v _ v_fresh _ _ _ _ _ hlook hpart _ _ hupd _ hrew _ _ _ _ huniq _ _ _ hrewSplits =>
    have hwf₁ : _ := hwf.of_update_simple huniq hlook hupd (by intro _ _ h; cases h) (by intro _ h; cases h)
      (fun ℓ' => by
        have ht := (hpart.treeSum_fLoanMut_zero ℓ').1
        have htf := (hpart.treeSum_fLoanMut_zero ℓ').2.2
        simp [Val.treeSum, nestedFLoanMut, ht, htf])
    exact ((hrewSplits.preserves_pendingProjWF (hrew.preserves_pendingProjWF hwf₁)).pushAbs_no_pending (by simp))
  | absEndSharedLoan _ hlook _ hupd _ huniq _ =>
    exact hwf.of_update_simple huniq hlook hupd (by intro _ _ h; cases h) (by intro _ h; cases h)
      (fun _ => by simp [Val.treeSum, nestedFLoanMut])
  | @absEndSharedLoanDrop _ A ℓ v pre suf _ hA hvals _ hdrop _ huniq _ =>
    refine hwf.of_updateAbsVals hA huniq ?_ ?_
    · intro ℓ' τ' hbm; rw [hvals] at hbm
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hbm ⊢
      rcases hbm with (hp | h) | hs
      · exact .inl hp
      · cases h
      · exact .inr hs
    · intro ℓ' hc; dsimp only [RegionAbs.containsLoanMut] at hc; rw [hvals] at hc
      simp only [List.any_append, List.any_cons, List.any_nil,
        Bool.or_false, Val.containsLoanMut, val_isShrDropVal_containsLoanMut_false ℓ' hdrop] at hc ⊢
      simpa using hc
  | @absEndDupSharedBorrow _ A ℓ τ₁ τ₂ pre suf _ hA hvals _ huniq =>
    refine hwf.of_updateAbsVals hA huniq ?_ ?_
    · intro ℓ' τ' hbm; rw [hvals] at hbm
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hbm ⊢
      rcases hbm with (hp | h | h) | hs
      · exact .inl (.inl hp)
      · cases h
      · cases h
      · exact .inr hs
    · intro ℓ' hc; dsimp only [RegionAbs.containsLoanMut] at hc; rw [hvals] at hc
      simp only [List.any_append, List.any_cons, List.any_nil,
        Bool.or_false, Val.containsLoanMut] at hc ⊢
      simpa using hc
  | @reborrowSharedBorrow _ _ _ _ _ ℓ₀ _ v v_keep _ _ _ _ _ _ hlook hpart _ _ hupd hrew _ _ _ huniq _ _ _ hrewSplits =>
    have hwf₁ : _ := hwf.of_update_simple huniq hlook hupd (by intro _ _ h; cases h) (by intro _ h; cases h)
      (fun ℓ' => by
        have ht := (hpart.treeSum_fLoanMut_zero ℓ').1
        have htk := (hpart.treeSum_fLoanMut_zero ℓ').2.1
        simp [Val.treeSum, nestedFLoanMut, ht, htk])
    exact ((hrewSplits.preserves_pendingProjWF (hrew.preserves_pendingProjWF hwf₁)).pushAbs_no_pending (by simp))
  | @absClearValue _ A v pre suf _ hA hplain hvals huniq =>
    refine hwf.of_updateAbsVals hA huniq ?_ ?_
    · intro ℓ' τ' hbm; rw [hvals] at hbm
      simp only [List.mem_append, List.mem_singleton] at hbm ⊢
      rcases hbm with (hp | rfl) | hs
      · exact .inl hp
      · simp [Val.hasNoLoansOrBorrows] at hplain
      · exact .inr hs
    · intro ℓ' hc; dsimp only [RegionAbs.containsLoanMut] at hc; rw [hvals] at hc
      simp only [List.any_append, List.any_cons, List.any_nil,
        Bool.or_false, Val.hasNoLoansOrBorrows_containsLoanMut_false hplain] at hc ⊢
      exact hc
  | @absClearSymB _ A σ τ pre suf _ hA hvals huniq =>
    refine hwf.of_updateAbsVals hA huniq ?_ ?_
    · intro ℓ' τ' hbm; rw [hvals] at hbm
      simp only [List.mem_append, List.mem_singleton] at hbm ⊢
      rcases hbm with (hp | h) | hs
      · exact .inl hp
      · cases h
      · exact .inr hs
    · intro ℓ' hc; dsimp only [RegionAbs.containsLoanMut] at hc; rw [hvals] at hc
      simp only [List.any_append, List.any_cons, List.any_nil,
        Bool.or_false, Val.containsLoanMut] at hc ⊢
      exact hc
  | @absDeconstructPair _ A v₀ v₁ pre suf _ hA hvals _ _ huniq =>
    refine hwf.of_updateAbsVals hA huniq ?_ ?_
    · intro ℓ' τ' hbm; rw [hvals] at hbm
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hbm ⊢
      rcases hbm with (hp | h) | hs
      · exact .inl (.inl hp)
      · cases h
      · exact .inr hs
    · intro ℓ' hc; dsimp only [RegionAbs.containsLoanMut] at hc; rw [hvals] at hc
      simp only [List.any_append, List.any_cons, List.any_nil,
        Bool.or_false, Val.containsLoanMut, Bool.or_assoc] at hc ⊢
      exact hc
  | @absDeconstructSum _ A w v τ pre suf _ hA hw hvals _ huniq =>
    refine hwf.of_updateAbsVals hA huniq ?_ ?_
    · intro ℓ' τ' hbm; rw [hvals] at hbm
      simp only [List.mem_append, List.mem_singleton] at hbm ⊢
      rcases hbm with (hp | h) | hs
      · exact .inl (.inl hp)
      · rcases hw with rfl | rfl <;> cases h
      · exact .inr hs
    · intro ℓ' hc; dsimp only [RegionAbs.containsLoanMut] at hc; rw [hvals] at hc
      have hwc : w.containsLoanMut ℓ' = v.containsLoanMut ℓ' := by
        rcases hw with rfl | rfl <;> rfl
      simp only [List.any_append, List.any_cons, List.any_nil,
        Bool.or_false, hwc] at hc ⊢
      exact hc
  | @anonValue _ u v _ _ hfreshAnon _ _ => exact hwf.set_unnamed hfreshAnon
  | @absPerm _ A vals' _ hA hperm huniq =>
    refine hwf.of_updateAbsVals hA huniq (fun _ _ h => hperm.mem_iff.mp h) (fun ℓ' hc => ?_)
    obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
    exact List.any_eq_true.mpr ⟨z, hperm.mem_iff.mp hz, hzc⟩
  | @absPermProjs _ A projs' _ hA hperm _ huniq =>
    exact hwf.of_updateAbsProjs_perm hA huniq hperm
  | @splitProjLoans _ A _ _ _ _ _ _ _ _ _ _ hA huniq hprojs _ _ _ _ _ _ _ _ =>
    refine hwf.of_updateAbsProjs_pending_sub hA huniq (fun p hpend hp => ?_)
    rw [hprojs]; simp only [List.mem_append] at hp ⊢
    rcases hp with (hpre | hmid) | hsuf
    · exact Or.inl (Or.inl hpre)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmid
      rcases hmid with rfl | rfl <;> cases hpend
    · exact Or.inr hsuf
  | @splitProjBorrows _ A _ _ _ _ _ _ _ _ _ _ hA huniq hprojs _ _ _ _ _ _ _ =>
    refine hwf.of_updateAbsProjs_pending_sub hA huniq (fun p hpend hp => ?_)
    rw [hprojs]; simp only [List.mem_append] at hp ⊢
    rcases hp with (hpre | hmid) | hsuf
    · exact Or.inl (Or.inl hpre)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmid
      rcases hmid with rfl | rfl <;> cases hpend
    · exact Or.inr hsuf
  | substLoan _ _ =>
    exact StateRelITree.substLoan_preserves_pendingProjWF hwf
  | botCongr hlook hupd _ huniq =>
    exact hwf.of_update_simple huniq hlook hupd (by intro _ _ h; cases h) (by intro _ h; cases h)
      (fun _ => by simp [Val.treeSum, nestedFLoanMut])
  | borrowCongr hv hlook hupd _ huniq =>
    refine hwf.of_update_simple huniq hlook hupd ?_ ?_ ?_
    · intro _ _ he; rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases he
    · intro _ he; rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases he
    · intro _; rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Val.treeSum, nestedFLoanMut]
  | @toSymbolicWithBorrows Ω_l Ω_mid h v σ τ absId regions As _ _ hlook _ _ _ _ _ hnotInAbs _ _ hupd
      htoAbs _ _ _ _ _ _ _ _ =>
    have habs : Ω_mid.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd
    have huniq : h.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
    have hnp : ∀ p ∈ As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => AbsProj.projLoans σ τ [r]),
        p.isPending = Bool.false := fun p hp => by
      rcases List.mem_append.mp hp with h₁ | h₂
      · obtain ⟨A, hA, hpA⟩ := List.mem_flatMap.mp h₁
        exact htoAbs.no_pending A hA p hpA
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₂; rfl
    refine {
      loan_ty := fun C hC ℓ' τ' R' hp => by
        rcases List.mem_append.mp hC with hΩ | hnew
        · exact hwf.loan_ty C (habs ▸ hΩ) ℓ' τ' R' hp
        · rw [List.mem_singleton.mp hnew] at hp
          have := hnp _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
      loan_borrow := fun C hC ℓ' τ' R' hp => by
        rcases List.mem_append.mp hC with hΩ | hnew
        · obtain ⟨B, hB, hbm, hBw⟩ := hwf.loan_borrow C (habs ▸ hΩ) ℓ' τ' R' hp
          exact ⟨B, List.mem_append_left _ (habs ▸ hB), hbm, hBw⟩
        · rw [List.mem_singleton.mp hnew] at hp
          have := hnp _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
      borrow_ty := fun C hC ℓ' τ' R' hp => by
        rcases List.mem_append.mp hC with hΩ | hnew
        · exact hwf.borrow_ty C (habs ▸ hΩ) ℓ' τ' R' hp
        · rw [List.mem_singleton.mp hnew] at hp
          have := hnp _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
      borrow_loan := fun C hC ℓ' τ' R' hp => by
        rcases List.mem_append.mp hC with hΩ | hnew
        · by_cases hv : v.containsLoanMut ℓ' = Bool.true
          · obtain ⟨A, hA, hcA⟩ := htoAbs.containsLoanMut hv
            obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hcA
            exact .inr ⟨_, List.mem_append_right _ List.mem_cons_self,
              List.any_eq_true.mpr ⟨z, List.mem_flatMap.mpr ⟨A, hA, hz⟩, hzc⟩⟩
          · have hv0 : v.treeSum (nestedFLoanMut ℓ') = 0 := by
              match hts : v.treeSum (nestedFLoanMut ℓ') with
              | 0 => rfl
              | _ + 1 =>
                have h1 := (val_containsLoanMut_iff_treeSum_pos v ℓ').mpr (by omega)
                exact False.elim (hv h1)
            rcases State.update_preserves_containsLoanMut_of_ne huniq hlook hupd
                (by rw [hv0]; exact Nat.zero_le _) (hwf.borrow_loan C (habs ▸ hΩ) ℓ' τ' R' hp) with
              h | ⟨B, hB, hb⟩
            · exact .inl h
            · exact .inr ⟨B, List.mem_append_left _ hB, hb⟩
        · rw [List.mem_singleton.mp hnew] at hp
          have := hnp _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
    }
  | @substSymB _ σ_new σ_old _ _ _ _ => exact hwf.substSymB σ_new σ_old
  | @joinNestedMutBor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlook hbor hflat _ hnotInAbs _ _ _ hupd htoAbs
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact StateRelITree.joinNestedMutBor_preserves_pendingProjWF hlook hbor hflat hnotInAbs hupd htoAbs
      (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) hwf
  | dropStaticMut hlook _ hnotInAbs hplain _ _ _ _ _ hupd =>
    refine hwf.of_update_simple (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) hlook hupd ?_ ?_ (fun ℓ' => ?_)
    · intro ℓ' τ' he; cases he; simp [Val.isPlainVal] at hplain
    · intro τ' he; cases he
    · simp [Val.treeSum, nestedFLoanMut, Val.isPlainVal_treeSum_fLoanMut_zero hplain]
  | dropStaticLoanMut hA _ hvals _ hfreshLoan huniq =>
    exact dropStaticLoanMut_preserves_pendingProjWF hA hvals hfreshLoan huniq hwf
  | dropStaticShr hlook _ hnotInAbs _ _ _ hupd =>
    exact hwf.of_update_simple (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) hlook hupd
      (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ => Nat.le_refl 0)
  | introEmptyAbs _ _ =>
    exact hwf.pushAbs_no_pending (by simp)

private theorem List.Perm.flatMap_left {α β : Type _} (f : α → List β) {l₁ l₂ : List α}
    (h : l₁.Perm l₂) : (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .append (.refl (f x)) ih
  | swap x y l =>
    simp only [List.flatMap_cons]
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append List.perm_append_comm (.refl _)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem State.PendingProjSlotWF.absPermProjs {Ω : State} {A : RegionAbs} {projs' : List AbsProj}
    (hA : Ω.findAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    (hperm : A.projs.Perm projs') (hwf : Ω.PendingProjSlotWF) :
    (Ω.updateAbsProjs A.absId projs').PendingProjSlotWF where
  inSlotNodup := fun B' hB' => by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases he : (B.absId == A.absId) = Bool.true
    · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
      simp only [he, ↓reduceIte, RegionAbs.pendingProjLoansData]
      exact (hperm.filterMap _).nodup (hwf.inSlotNodup B hB)
    · simp [Bool.eq_false_iff.mpr he, hwf.inSlotNodup B hB]
  outSlotNodup := fun B' hB' => by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases he : (B.absId == A.absId) = Bool.true
    · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
      simp only [he, ↓reduceIte, RegionAbs.pendingProjBorrowsData]
      exact (hperm.filterMap _).nodup (hwf.outSlotNodup B hB)
    · simp [Bool.eq_false_iff.mpr he, hwf.outSlotNodup B hB]
  pendRegionsNodup := fun ℓ => by
    let g : RegionAbs → List RegionVar := fun B =>
      (B.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions
    have hperm_all : ((Ω.updateAbsProjs A.absId projs').abs.flatMap g).Perm (Ω.abs.flatMap g) := by
      dsimp only [State.updateAbsProjs, State.updateAbs]
      rw [List.flatMap_map]
      clear hwf
      have hnodup_map : ∀ (xs : List RegionAbs),
          (∀ B ∈ xs, (B.absId == A.absId) = Bool.true → B = A) →
          ((xs.map fun B => g (if B.absId == A.absId then { B with projs := projs' } else B)).flatten).Perm
            (xs.flatMap g) := fun xs hxs => by
        induction xs with
        | nil => exact .nil
        | cons B xs ih =>
          simp only [List.map_cons, List.flatten_cons, List.flatMap_cons]
          have htl := ih fun C hC => hxs C (List.mem_cons_of_mem _ hC)
          by_cases he : (B.absId == A.absId) = Bool.true
          · have hBA := hxs B List.mem_cons_self he; subst hBA
            have hp_B : (g { B with projs := projs' }).Perm (g B) :=
              List.Perm.flatMap_left _ ((hperm.symm).filter _)
            simp only [he, ↓reduceIte]
            exact hp_B.append htl
          · have hf : (B.absId == A.absId) = Bool.false := Bool.eq_false_iff.mpr he
            simp only [hf, Bool.false_eq_true, ↓reduceIte]
            exact List.Perm.append (.refl (g B)) htl
      rw [List.flatMap_def]
      exact hnodup_map Ω.abs (fun B hB he => eq_of_find?_of_countP_le_one hA huniq hB he)
    exact hperm_all.symm.nodup (hwf.pendRegionsNodup ℓ)
  loanNoRefInRef := fun B' hB' ℓ τ R hp => by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases he : (B.absId == A.absId) = Bool.true
    · simp only [he, ↓reduceIte] at hp
      have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
      exact hwf.loanNoRefInRef B hB ℓ τ R (hperm.mem_iff.mpr hp)
    · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hp
      exact hwf.loanNoRefInRef B hB ℓ τ R hp

private theorem State.PendingProjSlotWF.of_updateAbsProjs_pending_eq {Ω : State} {A : RegionAbs} {projs' : List AbsProj}
    (hA : Ω.findAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    (hpl : ({ A with projs := projs' }).pendingProjLoansData = A.pendingProjLoansData)
    (hpb : ({ A with projs := projs' }).pendingProjBorrowsData = A.pendingProjBorrowsData)
    (hreg : ∀ ℓ, ((projs'.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) =
      ((A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions))
    (hmemL : ∀ ℓ τ R, AbsProj.pendingProjLoans ℓ τ R ∈ projs' → AbsProj.pendingProjLoans ℓ τ R ∈ A.projs)
    (hwf : Ω.PendingProjSlotWF) :
    (Ω.updateAbsProjs A.absId projs').PendingProjSlotWF where
  inSlotNodup := fun B' hB' => by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases he : (B.absId == A.absId) = Bool.true
    · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
      simp only [he, ↓reduceIte]; rw [hpl]; exact hwf.inSlotNodup B hB
    · simp [Bool.eq_false_iff.mpr he, hwf.inSlotNodup B hB]
  outSlotNodup := fun B' hB' => by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases he : (B.absId == A.absId) = Bool.true
    · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
      simp only [he, ↓reduceIte]; rw [hpb]; exact hwf.outSlotNodup B hB
    · simp [Bool.eq_false_iff.mpr he, hwf.outSlotNodup B hB]
  pendRegionsNodup := fun ℓ => by
    let g : RegionAbs → List RegionVar := fun B =>
      (B.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions
    have heq_all : (Ω.updateAbsProjs A.absId projs').abs.flatMap g = Ω.abs.flatMap g := by
      dsimp only [State.updateAbsProjs, State.updateAbs]
      rw [List.flatMap_map]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro B hB
      by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
        simp only [he, ↓reduceIte, g]; exact hreg ℓ
      · simp [Bool.eq_false_iff.mpr he]
    rw [show ((Ω.updateAbsProjs A.absId projs').abs.flatMap g) = Ω.abs.flatMap g from heq_all]
    exact hwf.pendRegionsNodup ℓ
  loanNoRefInRef := fun B' hB' ℓ τ R hp => by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases he : (B.absId == A.absId) = Bool.true
    · simp only [he, ↓reduceIte] at hp
      have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
      exact hwf.loanNoRefInRef B hB ℓ τ R (hmemL ℓ τ R hp)
    · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hp
      exact hwf.loanNoRefInRef B hB ℓ τ R hp

private theorem State.PendingProjSlotWF.pushAbsList_no_pending {Ω : State} {As : List RegionAbs}
    (hnp : ∀ A ∈ As, ∀ p ∈ A.projs, p.isPending = Bool.false) (hwf : Ω.PendingProjSlotWF) :
    (Ω.pushAbsList As).PendingProjSlotWF where
  inSlotNodup := fun A hA => by
    rcases List.mem_append.mp hA with hΩ | hAs
    · exact hwf.inSlotNodup A hΩ
    · have heq : A.pendingProjLoansData = [] := by
        simp only [RegionAbs.pendingProjLoansData, List.filterMap_eq_nil_iff]; intro p hp
        have h := hnp A hAs p hp
        cases p <;> simp only [AbsProj.isPending] at h <;>
          first | exact False.elim (Bool.false_ne_true h.symm) | simp [AbsProj.pendingProjLoansSlotData?]
      rw [heq]; exact .nil
  outSlotNodup := fun A hA => by
    rcases List.mem_append.mp hA with hΩ | hAs
    · exact hwf.outSlotNodup A hΩ
    · have heq : A.pendingProjBorrowsData = [] := by
        simp only [RegionAbs.pendingProjBorrowsData, List.filterMap_eq_nil_iff]; intro p hp
        have h := hnp A hAs p hp
        cases p <;> simp only [AbsProj.isPending] at h <;>
          first | exact False.elim (Bool.false_ne_true h.symm) | simp [AbsProj.pendingProjBorrowsSlotData?]
      rw [heq]; exact .nil
  pendRegionsNodup := fun ℓ => by
    simp only [State.pushAbsList, List.flatMap_append]
    have hnil : (As.flatMap fun A => (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro A hA; rw [List.flatMap_eq_nil_iff]; intro p hp
      simp only [List.mem_filter, Bool.and_eq_true] at hp
      have := hnp A hA p hp.1; cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans]
    rw [hnil, List.append_nil]; exact hwf.pendRegionsNodup ℓ
  loanNoRefInRef := fun A hA ℓ τ R hp => by
    rcases List.mem_append.mp hA with hΩ | hAs
    · exact hwf.loanNoRefInRef A hΩ ℓ τ R hp
    · have := hnp A hAs _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this

private theorem State.PendingProjSlotWF.pushAbs_no_pending {Ω : State} {A : RegionAbs}
    (hnp : ∀ p ∈ A.projs, p.isPending = Bool.false) (hwf : Ω.PendingProjSlotWF) :
    (Ω.pushAbs A).PendingProjSlotWF :=
  hwf.pushAbsList_no_pending (fun B hB => by rw [List.mem_singleton.mp hB]; exact hnp)

theorem StateRelITree.mergeParentChildWaits_preserves_pendingProjSlotWF {Ω_l : State}
    {A₀ A₁ A' : RegionAbs}
    (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = Bool.false)
    (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = Bool.false)
    (hm : MergeAbs { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A')
    (hwf : Ω_l.PendingProjSlotWF) :
    (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll
      A'.absId A₁.absId).pushAbs { A' with edgeOutTys := A₀.edgeOutTys }).PendingProjSlotWF := by
  let Ω_rem := (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId
  let Ω_rw := (Ω_rem.rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll A'.absId A₁.absId
  have hrem_wf : Ω_rem.PendingProjSlotWF := (hwf.removeAbs A₀.absId).removeAbs A₁.absId
  have hrw_projs : Ω_rw.abs.map RegionAbs.projs = Ω_rem.abs.map RegionAbs.projs := by
    simp [Ω_rw, State.rewriteWaitsOnAll, List.map_map, Function.comp_def]
  refine (hrem_wf.of_abs_projs_eq hrw_projs).pushAbs_no_pending fun p hp => ?_
  rcases hm.mem_projs_imp hp with hp₀ | hp₁
  · exact hnoPending₀ p hp₀
  · exact hnoPending₁ p hp₁

theorem StateRelITree.preserves_pendingProjSlotWF {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree E R}
    (hrel : StateRelITree Ω_l Ω_r k_r k_l)
    (hall : Ω_l.AllUniqueAbs) (hwaits : Ω_l.WaitsOnWF)
    (hwf_pp : Ω_l.PendingProjWF) (hubm : Ω_l.UniqueBorrowMut) (hwf : Ω_l.PendingProjSlotWF) :
    Ω_r.PendingProjSlotWF := by
  induction hrel with
  | refl => exact hwf
  | trans h₀₁ _ ih₁ ih₂ =>
    exact ih₂ (h₀₁.preserves_allUniqueAbs hall) (h₀₁.preserves_waitsOnWF hall hwaits)
      (h₀₁.preserves_pendingProjWF hall hwaits hwf_pp) (h₀₁.preserves_uniqueBorrowMut hubm)
      (ih₁ hall hwaits hwf_pp hubm hwf)
  | congr _ _ ih => exact ih hall hwaits hwf_pp hubm hwf
  | toSymbolic _ _ _ hupd => exact hwf.of_update hupd
  | moveValue _ _ _ _ hupd => exact (hwf.of_update hupd).set _ _
  | @toAbs Ω_l u _ As _ _ _ htoAbs _ _ _ =>
    exact (hwf.of_abs_projs_eq (by simp [State.erase])).pushAbsList_no_pending htoAbs.toToAbs.no_pending
  | mergeAbs _ _ _ hmerge _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnp₀ hnp₁ =>
    exact StateRelITree.mergeAbs_preserves_pendingProjSlotWF hmerge.toMergeAbs hnp₀ hnp₁ hwf
  | mergeAbsWaits hA₀ hA₁ hne hmerge _ _ _ _ _ _ _ _ _ _ _ hdisjPendingLoans hdisjPendingBorrows =>
    exact StateRelITree.mergeAbsWaits_preserves_pendingProjSlotWF hA₀ hA₁ hne hmerge
      hdisjPendingLoans hdisjPendingBorrows hwf
  | mergeParentChildWaits _ _ _ _ _ hnoPending₀ hnoPending₁ hmerge =>
    exact StateRelITree.mergeParentChildWaits_preserves_pendingProjSlotWF
      hnoPending₀ hnoPending₁ hmerge hwf
  | @absTaintNoPureShr Ω₀ A _ _ _ _ _ =>
    exact hwf.updateAbsNoPureShr _ _
  | clearAbs => exact hwf.removeAbs _
  | freshMutLoan _ _ hupd => exact (hwf.of_update hupd).set _ _
  | freshSharedLoan _ _ hupd => exact hwf.of_update hupd
  | reborrowMutBorrow _ _ hupd => exact (hwf.of_update hupd).set _ _
  | freshSharedBorrow => exact hwf.set _ _
  | reborrowSharedLoan _ _ _ _ hupd _ hrew _ _ _ _ _ _ _ _ hrewSplits =>
    exact ((hwf.of_update hupd).of_abs_projs_eq (by
      rw [RewriteBorrowShrList.abs_projs_eq hrewSplits, RewriteBorrowShrRes.abs_projs_eq hrew])).pushAbs_no_pending
      (by simp)
  | absEndSharedLoan _ _ _ hupd => exact hwf.of_update hupd
  | absEndSharedLoanDrop => exact hwf.updateAbsVals _ _
  | absEndDupSharedBorrow => exact hwf.updateAbsVals _ _
  | reborrowSharedBorrow _ _ _ _ hupd hrew _ _ _ _ _ _ _ hrewSplits =>
    exact ((hwf.of_update hupd).of_abs_projs_eq (by
      rw [RewriteBorrowShrList.abs_projs_eq hrewSplits, RewriteBorrowShr.abs_projs_eq hrew])).pushAbs_no_pending
      (by simp)
  | absClearValue | absClearSymB | absDeconstructPair | absDeconstructSum | absPerm =>
    exact hwf.updateAbsVals _ _
  | anonValue => exact hwf.set _ _
  | @absPermProjs _ A projs' _ hA hperm _ huniq => exact hwf.absPermProjs hA huniq hperm
  | @splitProjLoans _ A _ _ _ _ _ _ _ _ _ _ hA huniq hprojs _ _ _ _ _ _ _ _ =>
    refine hwf.of_updateAbsProjs_pending_eq hA huniq ?_ ?_ ?_ (fun ℓ' τ' R' hp => ?_)
    · dsimp only [RegionAbs.pendingProjLoansData]; rw [hprojs]; simp only [List.append_assoc, List.filterMap_append]; rfl
    · dsimp only [RegionAbs.pendingProjBorrowsData]; rw [hprojs]; simp only [List.append_assoc, List.filterMap_append]; rfl
    · intro ℓ'; rw [hprojs]; simp [List.filter_append, AbsProj.isPendingProjLoans]
    · rw [hprojs]; simp only [List.mem_append] at hp ⊢
      rcases hp with (hpre | hmid) | hsuf
      · exact Or.inl (Or.inl hpre)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmid
        rcases hmid with h | h <;> cases h
      · exact Or.inr hsuf
  | @splitProjBorrows _ A _ _ _ _ _ _ _ _ _ _ hA huniq hprojs _ _ _ _ _ _ _ =>
    refine hwf.of_updateAbsProjs_pending_eq hA huniq ?_ ?_ ?_ (fun ℓ' τ' R' hp => ?_)
    · dsimp only [RegionAbs.pendingProjLoansData]; rw [hprojs]; simp only [List.append_assoc, List.filterMap_append]; rfl
    · dsimp only [RegionAbs.pendingProjBorrowsData]; rw [hprojs]; simp only [List.append_assoc, List.filterMap_append]; rfl
    · intro ℓ'; rw [hprojs]; simp [List.filter_append, AbsProj.isPendingProjLoans]
    · rw [hprojs]; simp only [List.mem_append] at hp ⊢
      rcases hp with (hpre | hmid) | hsuf
      · exact Or.inl (Or.inl hpre)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmid
        rcases hmid with h | h <;> cases h
      · exact Or.inr hsuf
  | substLoan hfresh _ =>
    exact StateRelITree.substLoan_preserves_pendingProjSlotWF hfresh hwf_pp hwf
  | botCongr _ hupd | borrowCongr _ _ hupd => exact hwf.of_update hupd
  | toSymbolicWithBorrows _ _ _ _ _ _ _ _ _ hupd htoAbs =>
    refine (hwf.of_update hupd).pushAbs_no_pending fun p hp => ?_
    rcases List.mem_append.mp hp with h₁ | h₂
    · obtain ⟨A, hA, hpA⟩ := List.mem_flatMap.mp h₁
      exact htoAbs.no_pending A hA p hpA
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₂; rfl
  | substSymB => exact hwf.substSymB _ _
  | @joinNestedMutBor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlook _ _ _ hnotInAbs _ _ _ hupd htoAbs
      _ _ _ _ _ _ _ _ _ _ hnoRefInRef _ _ _ _ =>
    exact StateRelITree.joinNestedMutBor_preserves_pendingProjSlotWF hlook hnotInAbs hupd htoAbs
      hnoRefInRef hwf_pp hubm hwf
  | dropStaticMut _ _ _ _ _ _ _ _ _ hupd | dropStaticShr _ _ _ _ _ _ hupd => exact hwf.of_update hupd
  | dropStaticLoanMut => exact hwf.updateAbsVals _ _
  | introEmptyAbs => exact hwf.pushAbs_no_pending (by simp)

private def AbsProj.pipeLoanDisj (p q : AbsProj) : Prop :=
  ∀ ℓ : Loan, p.containsLoan ℓ = Bool.true → q.containsLoan ℓ = Bool.false

private theorem filterMap_nodup_of_pairwise_pipeLoanDisj {α : Type _}
    (f : AbsProj → Option α)
    (hf : ∀ {p q a b}, f p = some a → f q = some b → a = b →
      ∃ ℓ, p.containsLoan ℓ = Bool.true ∧ q.containsLoan ℓ = Bool.true)
    {ps : List AbsProj} (hpw : ps.Pairwise AbsProj.pipeLoanDisj) :
    (ps.filterMap f).Nodup := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.filterMap_cons]
    cases hfp : f p with
    | none => exact ih hpw.2
    | some a =>
      refine List.nodup_cons.mpr ⟨fun ha => ?_, ih hpw.2⟩
      obtain ⟨q, hq, hfq⟩ := List.mem_filterMap.mp ha
      obtain ⟨ℓ, hpl, hql⟩ := hf hfp hfq rfl
      have hfalse := hpw.1 q hq ℓ hpl
      rw [hql] at hfalse; cases hfalse

private theorem pendingProjLoans_regions_sublist_of_pairwise {ρ : RegionVar} {ps : List AbsProj}
    (hpw : ps.Pairwise AbsProj.pipeLoanDisj)
    (hreg : ∀ p ∈ ps, ∀ ℓ τ R, p = AbsProj.pendingProjLoans ℓ τ R → R = [ρ]) (ℓ : Loan) :
    ((ps.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions).Sublist [ρ] := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.filter_cons]
    cases hcond : (p.isPendingProjLoans && p.containsLoan ℓ)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hpw.2 (fun q hq => hreg q (List.mem_cons_of_mem _ hq))
    · simp only [↓reduceIte, Bool.and_eq_true] at hcond ⊢
      have hnil : ps.filter (fun q => q.isPendingProjLoans && q.containsLoan ℓ) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        simp [hpw.1 q hq ℓ hcond.2]
      rw [List.flatMap_cons, hnil, List.flatMap_nil, List.append_nil]
      cases hp : p with
      | pendingProjLoans ℓ₀ τ₀ R₀ =>
        have hR : R₀ = [ρ] := hreg p List.mem_cons_self ℓ₀ τ₀ R₀ hp
        subst hR; simp [AbsProj.regions]
      | _ => simp [hp, AbsProj.isPendingProjLoans] at hcond

private theorem pendingProjLoansSlotData?_nodup_of_pairwise {ps : List AbsProj}
    (hpw : ps.Pairwise AbsProj.pipeLoanDisj) :
    (ps.filterMap AbsProj.pendingProjLoansSlotData?).Nodup :=
  filterMap_nodup_of_pairwise_pipeLoanDisj AbsProj.pendingProjLoansSlotData? (fun {p q a b} hp hq hab => by
    cases p <;> simp only [AbsProj.pendingProjLoansSlotData?] at hp <;> try cases hp
    cases q <;> simp only [AbsProj.pendingProjLoansSlotData?] at hq <;> try cases hq
    rename_i ℓ₁ τ₁ R₁ ℓ₂ τ₂ R₂
    cases h₁ : giveBackDataTy? R₁ τ₁ <;> simp [h₁] at hp
    cases h₂ : giveBackDataTy? R₂ τ₂ <;> simp [h₂] at hq
    cases hp; cases hq; cases hab
    exact ⟨ℓ₁, by simp [AbsProj.containsLoan], by simp [AbsProj.containsLoan]⟩) hpw

private theorem pendingProjBorrowsSlotData?_nodup_of_pairwise {ps : List AbsProj}
    (hpw : ps.Pairwise AbsProj.pipeLoanDisj) :
    (ps.filterMap AbsProj.pendingProjBorrowsSlotData?).Nodup :=
  filterMap_nodup_of_pairwise_pipeLoanDisj AbsProj.pendingProjBorrowsSlotData? (fun {p q a b} hp hq hab => by
    cases p <;> simp only [AbsProj.pendingProjBorrowsSlotData?] at hp <;> try cases hp
    cases q <;> simp only [AbsProj.pendingProjBorrowsSlotData?] at hq <;> try cases hq
    rename_i ℓ₁ τ₁ R₁ ℓ₂ τ₂ R₂
    cases h₁ : giveBackDataTy? R₁ τ₁ <;> simp [h₁] at hp
    cases h₂ : giveBackDataTy? R₂ τ₂ <;> simp [h₂] at hq
    cases hp; cases hq; cases hab
    exact ⟨ℓ₁, by simp [AbsProj.containsLoan], by simp [AbsProj.containsLoan]⟩) hpw

private theorem InitExternNested.pipe_slot_spec {Ω : State} {τ : Ty}
    {A_main : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : InitExternNested Ω τ A_main P) (ρ : RegionVar) :
    (∀ p ∈ P ρ, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [ρ] ∧ τ_in.noRefInRef = Bool.true) ∧
    (P ρ).Pairwise AbsProj.pipeLoanDisj := by
  induction h with
  | base _ => simp
  | pair _ _ hdisjLoan _ ih₀ ih₁ =>
    refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨ih₀.2, ih₁.2, fun p hp q hq ℓ hpl => ?_⟩⟩
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact ih₀.1 p hp₀
      · exact ih₁.1 p hp₁
    · exact Bool.eq_false_iff.mpr fun hql =>
        (hdisjLoan ℓ (.inr ⟨ρ, p, hp, hpl⟩)).2 ⟨ρ, q, hq, hql⟩
  | @refMutNested ρ' τ_in ℓ_ext _ _ _ _ _ _ hnoRef =>
    dsimp only; split
    · refine ⟨fun p hp => ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton.mp hp]
      exact ⟨ℓ_ext, τ_in, rfl, hnoRef⟩
    · simp

private theorem InitExternNestedList.pipe_slot_spec {Ω : State} {τs : List Ty}
    {A_main : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : InitExternNestedList Ω τs A_main P) (ρ : RegionVar) :
    (∀ p ∈ P ρ, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [ρ] ∧ τ_in.noRefInRef = Bool.true) ∧
    (P ρ).Pairwise AbsProj.pipeLoanDisj := by
  induction h with
  | nil => simp
  | cons hh _ hdisjLoan _ ih =>
    have h0 := hh.pipe_slot_spec ρ
    refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨h0.2, ih.2, fun p hp q hq ℓ hpl => ?_⟩⟩
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact h0.1 p hp₀
      · exact ih.1 p hp₁
    · exact Bool.eq_false_iff.mpr fun hql =>
        (hdisjLoan ℓ (.inr ⟨ρ, p, hp, hpl⟩)).2 ⟨ρ, q, hq, hql⟩

private theorem ProjOutputNested.pipe_slot_spec {Ω : State} {τ : Ty} {v : Val}
    {A_main : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : ProjOutputNested Ω τ v A_main P) (ρ : RegionVar) :
    (∀ p ∈ P ρ, p.isPendingProjBorrows = Bool.true) ∧
    (P ρ).Pairwise AbsProj.pipeLoanDisj := by
  induction h with
  | base _ => simp
  | pair _ _ hdisj ih₀ ih₁ =>
    refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨ih₀.2, ih₁.2, fun p hp q hq ℓ hpl => ?_⟩⟩
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact ih₀.1 p hp₀
      · exact ih₁.1 p hp₁
    · exact Bool.eq_false_iff.mpr fun hql =>
        (hdisj.2 ℓ (.inr (.inr ⟨ρ, p, hp, hpl⟩))).2.2 ⟨ρ, q, hq, hql⟩
  | refMutNested _ _ _ _ _ _ =>
    dsimp only; split
    · refine ⟨fun p hp => ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton.mp hp]; rfl
    · simp

private theorem ProjOutputNestedList.pipe_slot_spec {Ω : State} {τs : List Ty} {vs : List Val}
    {A_main : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : ProjOutputNestedList Ω τs vs A_main P) (ρ : RegionVar) :
    (∀ p ∈ P ρ, p.isPendingProjBorrows = Bool.true) ∧
    (P ρ).Pairwise AbsProj.pipeLoanDisj := by
  induction h with
  | nil => simp
  | cons hh _ hdisj ih =>
    have h0 := hh.pipe_slot_spec ρ
    refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨h0.2, ih.2, fun p hp q hq ℓ hpl => ?_⟩⟩
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact h0.1 p hp₀
      · exact ih.1 p hp₁
    · exact Bool.eq_false_iff.mpr fun hql =>
        (hdisj.2 ℓ (.inr (.inr ⟨ρ, p, hp, hpl⟩))).2.2 ⟨ρ, q, hq, hql⟩

private theorem ProjInputNested.pipe_slot_spec {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputNested Ω ρ allowAny v τ dirVals nestVals projs pipe)
    (huniq : ∀ ℓ, v.countBorrowMut ℓ ≤ 1) (hnoRef : τ.noRefInRef = Bool.true) :
    (∀ p ∈ pipe, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [ρ] ∧
      τ_in.noRefInRef = Bool.true ∧ v.containsBorrowMut ℓ = Bool.true) ∧
    pipe.Pairwise AbsProj.pipeLoanDisj := by
  induction h with
  | base _ | symProjInner _ _ _ _ => simp
  | @pair _ v₀ v₁ τ₀ τ₁ _ _ _ _ _ _ _ _ _ _ ih₀ ih₁ =>
    simp only [Ty.noRefInRef, Bool.and_eq_true] at hnoRef
    have hu₀ : ∀ ℓ, v₀.countBorrowMut ℓ ≤ 1 := fun ℓ => by
      have := huniq ℓ; simp only [Val.countBorrowMut] at this; omega
    have hu₁ : ∀ ℓ, v₁.countBorrowMut ℓ ≤ 1 := fun ℓ => by
      have := huniq ℓ; simp only [Val.countBorrowMut] at this; omega
    have h0 := ih₀ hu₀ hnoRef.1
    have h1 := ih₁ hu₁ hnoRef.2
    refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨h0.2, h1.2, fun p hp q hq ℓ hpl => ?_⟩⟩
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · obtain ⟨ℓ, τ_in, rfl, hnr, hbm⟩ := h0.1 p hp₀
        exact ⟨ℓ, τ_in, rfl, hnr, by simp [Val.containsBorrowMut, hbm]⟩
      · obtain ⟨ℓ, τ_in, rfl, hnr, hbm⟩ := h1.1 p hp₁
        exact ⟨ℓ, τ_in, rfl, hnr, by simp [Val.containsBorrowMut, hbm]⟩
    · obtain ⟨ℓp, τp, hp_eq, _, hbm0⟩ := h0.1 p hp
      obtain ⟨ℓq, τq, hq_eq, _, hbm1⟩ := h1.1 q hq
      rw [hp_eq] at hpl; rw [hq_eq]
      simp only [AbsProj.containsLoan, beq_iff_eq] at hpl ⊢
      exact beq_false_of_ne fun heq => by
        have hpeq : ℓq = ℓp := heq.symm.trans hpl
        rw [hpeq] at hbm1
        have hc0 := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hbm0
        have hc1 := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hbm1
        have htot := huniq ℓp
        simp only [Val.countBorrowMut] at htot; omega
  | sumLeft _ _ _ ih =>
    simp only [Ty.noRefInRef, Bool.and_eq_true] at hnoRef
    simpa [Val.countBorrowMut, Val.containsBorrowMut] using ih huniq hnoRef.1
  | sumRight _ _ _ ih =>
    simp only [Ty.noRefInRef, Bool.and_eq_true] at hnoRef
    simpa [Val.countBorrowMut, Val.containsBorrowMut] using ih huniq hnoRef.2
  | @mutNested _ ℓ v_in ρ' τ_in _ _ _ _ _ _ _ _ ih =>
    simp only [Ty.noRefInRef] at hnoRef
    have hu_in : ∀ ℓ', v_in.countBorrowMut ℓ' ≤ 1 := fun ℓ' => by
      have := huniq ℓ'; simp only [Val.countBorrowMut] at this; omega
    have hin := ih hu_in hnoRef
    split
    · refine ⟨fun p hp => ?_, List.pairwise_cons.mpr ⟨fun q hq ℓ' hpl => ?_, hin.2⟩⟩
      · rcases List.mem_cons.mp hp with rfl | htl
        · exact ⟨ℓ, τ_in, rfl, hnoRef, by simp [Val.containsBorrowMut]⟩
        · obtain ⟨ℓ', τ', rfl, hnr, hbm⟩ := hin.1 p htl
          exact ⟨ℓ', τ', rfl, hnr, by simp [Val.containsBorrowMut, hbm]⟩
      · obtain ⟨ℓq, τq, hq_eq, _, hbmq⟩ := hin.1 q hq
        rw [hq_eq]
        simp only [AbsProj.containsLoan, beq_iff_eq] at hpl ⊢
        exact beq_false_of_ne fun heq => by
          have hqeq : ℓq = ℓ := heq.symm.trans hpl
          rw [hqeq] at hbmq
          have htot := huniq ℓ
          simp only [Val.countBorrowMut, beq_self_eq_true, ↓reduceIte] at htot
          have := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hbmq; omega
    · simp

private theorem listSumCnt_elem_le_aux (f : Val → Nat) (w : Val) (vs : List Val)
    (hw : w ∈ vs) : f w ≤ listSumCnt f vs := by
  induction vs with
  | nil => cases hw
  | cons x xs ih =>
    simp only [listSumCnt, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hw with rfl | hxs
    · omega
    · have := ih hxs; simp only [listSumCnt] at this; omega

private theorem ProjInputsNested.pipe_slot_spec {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty}
    {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputsNested Ω ρ vs τs dirVals nestVals projs pipe)
    (huniq : ∀ ℓ, listSumCnt (Val.countBorrowMut ℓ) vs ≤ 1)
    (hnoRef : ∀ τ ∈ τs, τ.noRefInRef = Bool.true) :
    (∀ p ∈ pipe, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [ρ] ∧
      τ_in.noRefInRef = Bool.true ∧ ∃ v ∈ vs, v.containsBorrowMut ℓ = Bool.true) ∧
    pipe.Pairwise AbsProj.pipeLoanDisj := by
  induction h with
  | nil => simp
  | @cons v vs τ τs _ _ _ _ _ _ _ _ hhd htl ih =>
    have hu_hd : ∀ ℓ, v.countBorrowMut ℓ ≤ 1 := fun ℓ => by
      have := huniq ℓ; simp only [listSumCnt, List.map_cons, List.sum_cons] at this; omega
    have hu_tl : ∀ ℓ, listSumCnt (Val.countBorrowMut ℓ) vs ≤ 1 := fun ℓ => by
      have := huniq ℓ; simp only [listSumCnt, List.map_cons, List.sum_cons] at this ⊢; omega
    have h0 := hhd.pipe_slot_spec hu_hd (hnoRef τ List.mem_cons_self)
    have h1 := ih hu_tl (fun τ' hτ' => hnoRef τ' (List.mem_cons_of_mem _ hτ'))
    refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨h0.2, h1.2, fun p hp q hq ℓ hpl => ?_⟩⟩
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · obtain ⟨ℓ, τ_in, rfl, hnr, hbm⟩ := h0.1 p hp₀
        exact ⟨ℓ, τ_in, rfl, hnr, v, List.mem_cons_self, hbm⟩
      · obtain ⟨ℓ, τ_in, rfl, hnr, w, hw, hbm⟩ := h1.1 p hp₁
        exact ⟨ℓ, τ_in, rfl, hnr, w, List.mem_cons_of_mem _ hw, hbm⟩
    · obtain ⟨ℓp, τp, hp_eq, _, hbm0⟩ := h0.1 p hp
      obtain ⟨ℓq, τq, hq_eq, _, w, hw, hbm1⟩ := h1.1 q hq
      rw [hp_eq] at hpl; rw [hq_eq]
      simp only [AbsProj.containsLoan, beq_iff_eq] at hpl ⊢
      exact beq_false_of_ne fun heq => by
        have hpeq : ℓq = ℓp := heq.symm.trans hpl
        rw [hpeq] at hbm1
        have hc0 := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hbm0
        have hc1 := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hbm1
        have hws := listSumCnt_elem_le_aux (Val.countBorrowMut ℓp) w vs hw
        simp only [listSumCnt] at hws
        have htot := huniq ℓp
        simp only [listSumCnt, List.map_cons, List.sum_cons] at htot; omega

private theorem buildNestedAbsList_pendingProjSlot_props
    (regions nestedInner : List RegionVar) (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar)
    (pipeVals : RegionVar → List Val)
    (P_L P_R : RegionVar → List AbsProj)
    (mainVals : RegionVar → List Val)
    (mainProjs : RegionVar → List AbsProj)
    (pipeChildTys : RegionVar → List DataTy)
    (outerEdgeTys : RegionVar → RegionVar → List DataTy)
    (noPureShr : Bool := Bool.false)
    (hmain_np : ∀ ρ ∈ regions, ∀ p ∈ mainProjs ρ, p.isPending = Bool.false)
    (hPL_spec : ∀ ρ ∈ regions,
      (∀ p ∈ P_L ρ, ∃ ℓ τ, p = AbsProj.pendingProjLoans ℓ τ [ρ] ∧ τ.noRefInRef = Bool.true) ∧
      (P_L ρ).Pairwise AbsProj.pipeLoanDisj)
    (hPR_spec : ∀ ρ ∈ regions,
      (∀ p ∈ P_R ρ, p.isPendingProjBorrows = Bool.true) ∧
      (P_R ρ).Pairwise AbsProj.pipeLoanDisj) :
    let As := buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals
      (fun ρ => P_L ρ ++ P_R ρ) mainVals mainProjs pipeChildTys outerEdgeTys noPureShr
    (∀ A ∈ As, A.pendingProjLoansData.Nodup) ∧
    (∀ A ∈ As, A.pendingProjBorrowsData.Nodup) ∧
    (∀ ℓ, (As.flatMap fun A =>
      (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions).Sublist regions) ∧
    (∀ ℓ, (∀ ρ ∈ regions, ∀ p ∈ P_L ρ, p.containsLoan ℓ = Bool.false) →
      (As.flatMap fun A =>
        (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) = []) ∧
    (∀ A ∈ As, ∀ ℓ τ R, AbsProj.pendingProjLoans ℓ τ R ∈ A.projs → τ.noRefInRef = Bool.true) := by
  intro As
  have aux_np_loans : ∀ ps : List AbsProj, (∀ p ∈ ps, p.isPending = Bool.false) →
      ps.filterMap AbsProj.pendingProjLoansSlotData? = [] := fun ps hnp => by
    rw [List.filterMap_eq_nil_iff]
    intro p hp; have h := hnp p hp
    cases p <;> simp only [AbsProj.isPending] at h <;>
      first | exact False.elim (Bool.false_ne_true h.symm) | simp [AbsProj.pendingProjLoansSlotData?]
  have aux_np_borrows : ∀ ps : List AbsProj, (∀ p ∈ ps, p.isPending = Bool.false) →
      ps.filterMap AbsProj.pendingProjBorrowsSlotData? = [] := fun ps hnp => by
    rw [List.filterMap_eq_nil_iff]
    intro p hp; have h := hnp p hp
    cases p <;> simp only [AbsProj.isPending] at h <;>
      first | exact False.elim (Bool.false_ne_true h.symm) | simp [AbsProj.pendingProjBorrowsSlotData?]
  have aux_bor_loans : ∀ ps : List AbsProj, (∀ p ∈ ps, p.isPendingProjBorrows = Bool.true) →
      ps.filterMap AbsProj.pendingProjLoansSlotData? = [] := fun ps hpb => by
    rw [List.filterMap_eq_nil_iff]
    intro p hp; have h := hpb p hp
    cases p <;> simp_all [AbsProj.isPendingProjBorrows, AbsProj.pendingProjLoansSlotData?]
  have aux_loan_borrows : ∀ {ρ} {ps : List AbsProj},
      (∀ p ∈ ps, ∃ ℓ τ, p = AbsProj.pendingProjLoans ℓ τ [ρ] ∧ τ.noRefInRef = Bool.true) →
      ps.filterMap AbsProj.pendingProjBorrowsSlotData? = [] := fun hpl => by
    rw [List.filterMap_eq_nil_iff]
    intro p hp; obtain ⟨ℓ, τ, rfl, _⟩ := hpl p hp; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    dsimp only [As, buildNestedAbsList] at hA
    obtain ⟨ρ, hρ, hmem⟩ := List.mem_flatMap.mp hA
    split at hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · simp only [RegionAbs.pendingProjLoansData, List.filterMap_append,
          aux_bor_loans _ (hPR_spec ρ hρ).1, List.append_nil]
        exact pendingProjLoansSlotData?_nodup_of_pairwise (hPL_spec ρ hρ).2
      · simp only [RegionAbs.pendingProjLoansData, aux_np_loans _ (hmain_np ρ hρ)]
        exact .nil
    · simp only [List.mem_singleton] at hmem; subst hmem
      simp only [RegionAbs.pendingProjLoansData, aux_np_loans _ (hmain_np ρ hρ)]
      exact .nil
  · intro A hA
    dsimp only [As, buildNestedAbsList] at hA
    obtain ⟨ρ, hρ, hmem⟩ := List.mem_flatMap.mp hA
    split at hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · simp only [RegionAbs.pendingProjBorrowsData, List.filterMap_append,
          aux_loan_borrows (hPL_spec ρ hρ).1, List.nil_append]
        exact pendingProjBorrowsSlotData?_nodup_of_pairwise (hPR_spec ρ hρ).2
      · simp only [RegionAbs.pendingProjBorrowsData, aux_np_borrows _ (hmain_np ρ hρ)]
        exact .nil
    · simp only [List.mem_singleton] at hmem; subst hmem
      simp only [RegionAbs.pendingProjBorrowsData, aux_np_borrows _ (hmain_np ρ hρ)]
      exact .nil
  · intro ℓ
    have hsub : (As.flatMap fun A =>
        (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions).Sublist
        (regions.flatMap fun ρ => [ρ]) := by
      dsimp only [As, buildNestedAbsList]
      rw [List.flatMap_assoc]
      refine List.Sublist.flatMap_right regions fun ρ hρ => ?_
      have hnil_main : ((mainProjs ρ).filter fun p => p.isPendingProjLoans && p.containsLoan ℓ) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp; have h := hmain_np ρ hρ p hp
        cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans]
      split
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hnil_main]
        have hnil_pr : ((P_R ρ).filter fun p => p.isPendingProjLoans && p.containsLoan ℓ) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp; have h := (hPR_spec ρ hρ).1 p hp
          cases p <;> simp_all [AbsProj.isPendingProjBorrows, AbsProj.isPendingProjLoans]
        rw [List.filter_append, hnil_pr, List.append_nil]
        exact pendingProjLoans_regions_sublist_of_pairwise (hPL_spec ρ hρ).2
          (fun p hp ℓ₀ τ₀ R₀ hpe => by
            obtain ⟨_, _, rfl, _⟩ := (hPL_spec ρ hρ).1 p hp; cases hpe; rfl) ℓ
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hnil_main]
        exact List.nil_sublist _
    simpa [List.flatMap_singleton'] using hsub
  · intro ℓ hno
    rw [List.flatMap_eq_nil_iff]
    intro A hA
    dsimp only [As, buildNestedAbsList] at hA
    obtain ⟨ρ, hρ, hmem⟩ := List.mem_flatMap.mp hA
    rw [List.flatMap_eq_nil_iff]
    intro p hp
    simp only [List.mem_filter, Bool.and_eq_true] at hp
    split at hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rcases List.mem_append.mp hp.1 with hpL | hpR
        · have hfalse := hno ρ hρ p hpL; rw [hp.2.2] at hfalse; cases hfalse
        · have hb := (hPR_spec ρ hρ).1 p hpR
          cases p <;> simp_all [AbsProj.isPendingProjBorrows, AbsProj.isPendingProjLoans]
      · have hnp := hmain_np ρ hρ p hp.1
        cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans]
    · simp only [List.mem_singleton] at hmem; subst hmem
      have hnp := hmain_np ρ hρ p hp.1
      cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans]
  · intro A hA ℓ τ R hp
    dsimp only [As, buildNestedAbsList] at hA
    obtain ⟨ρ, hρ, hmem⟩ := List.mem_flatMap.mp hA
    split at hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rcases List.mem_append.mp hp with hpL | hpR
        · obtain ⟨ℓ', τ', heq, hnr⟩ := (hPL_spec ρ hρ).1 _ hpL
          cases heq; exact hnr
        · have hb := (hPR_spec ρ hρ).1 _ hpR
          simp [AbsProj.isPendingProjBorrows] at hb
      · have := hmain_np ρ hρ _ hp
        simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
    · simp only [List.mem_singleton] at hmem; subst hmem
      have := hmain_np ρ hρ _ hp
      simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this

private theorem InitSym.mkNested_pendingProjSlotWF {fd : FunDecl} {absIds pipeIds : List AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {A_in : List RegionAbs} {staticId : AbsId} {noPureShr : Bool}
    (hext : InitExternNestedList State.empty (fd.params.map Prod.snd) A_ext P_ext)
    (hparams : ProjOutputNestedList State.empty (fd.params.map Prod.snd) paramVals A_out_params P_out_params)
    (hA_in : A_in = buildNestedAbsList fd.regions fd.nestedInnerRegions absIds pipeIds
      fd.outerRegionsOfInner
      (fun _ => []) (fun ρ => P_ext ρ ++ P_out_params ρ)
      (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1) (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (fun _ => []) (fun _ _ => []) noPureShr ++
      mkStaticOutAbs staticId (A_out_params staticRegion).1)
    (hndReg : fd.regions.Nodup) :
    (fd.initSymState paramVals A_in).PendingProjSlotWF := by
  have hprops := buildNestedAbsList_pendingProjSlot_props fd.regions fd.nestedInnerRegions
    absIds pipeIds fd.outerRegionsOfInner (fun _ => []) P_ext P_out_params
    (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1) (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
    (fun _ => []) (fun _ _ => []) noPureShr
    (fun ρ _ p hp => by
      rcases List.mem_append.mp hp with h₁ | h₂
      · exact hext.main_no_pending ρ p h₁
      · exact hparams.main_no_pending ρ p h₂)
    (fun ρ _ => hext.pipe_slot_spec ρ)
    (fun ρ _ => hparams.pipe_slot_spec ρ)
  exact {
    inSlotNodup := fun A hA => by
      rw [FunDecl.initSymState_abs, hA_in] at hA
      rcases List.mem_append.mp hA with hfin | hstat
      · exact hprops.1 A hfin
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; simp
    outSlotNodup := fun A hA => by
      rw [FunDecl.initSymState_abs, hA_in] at hA
      rcases List.mem_append.mp hA with hfin | hstat
      · exact hprops.2.1 A hfin
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; simp
    pendRegionsNodup := fun ℓ => by
      rw [FunDecl.initSymState_abs, hA_in, List.flatMap_append]
      have hst_nil : ((mkStaticOutAbs staticId (A_out_params staticRegion).1).flatMap fun A =>
          (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro A hA; obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hA; rfl
      rw [hst_nil, List.append_nil]
      exact (hprops.2.2.1 ℓ).nodup hndReg
    loanNoRefInRef := fun A hA ℓ τ R hp => by
      rw [FunDecl.initSymState_abs, hA_in] at hA
      rcases List.mem_append.mp hA with hfin | hstat
      · exact hprops.2.2.2.2 A hfin ℓ τ R hp
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; cases hp
  }

theorem InitSym.pendingProjSlotWF {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    Ω₀.PendingProjSlotWF := by
  cases hinit with
  | mk _ _ hext hparams _ _ hA_in _ _ _ _ _ _ _ _ =>
    refine State.PendingProjSlotWF.of_no_pending fun A hA p hp => ?_
    rw [FunDecl.initSymState_abs, hA_in, List.mem_append] at hA
    rcases hA with hfin | hstat
    · obtain ⟨⟨_, ρ⟩, _, rfl⟩ := List.mem_map.mp hfin
      rcases List.mem_append.mp hp with h₁ | h₂
      · exact hext.no_pending ρ p h₁
      · exact hparams.no_pending ρ p h₂
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; cases hp
  | mkNested _ _ _ _ _ hext hparams _ _ hA_in _ hndReg _ _ _ _ _ =>
    exact InitSym.mkNested_pendingProjSlotWF hext hparams hA_in hndReg

private theorem InstSig.mkNested_pendingProjSlotWF {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {v_out : Val}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in P_out : RegionVar → List AbsProj}
    {absIds pipeIds : List AbsId}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hndReg : regions.Nodup)
    (hin : ∀ ρ ∈ regions, ProjInputsNested Ω ρ argVals paramTys
      (A_in_dir ρ) (A_in_nest ρ) (A_in ρ).2 (P_in ρ))
    (hout : ProjOutputNested Ω retTy v_out A_out P_out)
    (hwf_pp : Ω.PendingProjWF) (hwf : Ω.PendingProjSlotWF)
    (hparams_noRef : ∀ τ ∈ paramTys, τ.noRefInRef = Bool.true)
    (harg_uniqBor : ∀ ℓ, listSumCnt (Val.countBorrowMut ℓ) argVals ≤ 1)
    (harg_notInAbs : ∀ ℓ, (∃ v ∈ argVals, v.containsBorrowMut ℓ = Bool.true) →
      ∀ B ∈ Ω.abs, B.containsBorrowMut ℓ = Bool.false) :
    (Ω.pushAbsList (buildNestedAbsList regions (nestedInnerRegionsOf regions paramTys retTy)
      absIds pipeIds (outerRegionsOfInnerTys paramTys retTy)
      (fun _ => []) (fun ρ => P_in ρ ++ P_out ρ)
      (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
      pipeChildTys outerEdgeTys noPureShr)).PendingProjSlotWF := by
  have hprops := buildNestedAbsList_pendingProjSlot_props regions
    (nestedInnerRegionsOf regions paramTys retTy) absIds pipeIds (outerRegionsOfInnerTys paramTys retTy)
    (fun _ => []) P_in P_out
    (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
    pipeChildTys outerEdgeTys noPureShr
    (fun ρ hρ p hp => by
      rcases List.mem_append.mp hp with h₁ | h₂
      · exact (hin ρ hρ).main_no_pending p h₁
      · exact hout.main_no_pending ρ p h₂)
    (fun ρ hρ =>
      let h := (hin ρ hρ).pipe_slot_spec harg_uniqBor hparams_noRef
      ⟨fun p hp => let ⟨ℓ, τ_in, heq, hnr, _⟩ := h.1 p hp; ⟨ℓ, τ_in, heq, hnr⟩, h.2⟩)
    (fun ρ _ => hout.pipe_slot_spec ρ)
  refine {
    inSlotNodup := fun A hA => by
      rcases List.mem_append.mp hA with hΩ | hAs
      · exact hwf.inSlotNodup A hΩ
      · exact hprops.1 A hAs
    outSlotNodup := fun A hA => by
      rcases List.mem_append.mp hA with hΩ | hAs
      · exact hwf.outSlotNodup A hΩ
      · exact hprops.2.1 A hAs
    pendRegionsNodup := fun ℓ => by
      simp only [State.pushAbsList, List.flatMap_append]
      by_cases harg : ∃ v ∈ argVals, v.containsBorrowMut ℓ = Bool.true
      · have hnoΩ : (Ω.abs.flatMap fun A =>
            (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro A hA
          rw [List.flatMap_eq_nil_iff]
          intro p hp
          simp only [List.mem_filter, Bool.and_eq_true] at hp
          cases hp0 : p with
          | pendingProjLoans ℓ₀ τ₀ R₀ =>
            simp only [hp0, AbsProj.containsLoan, beq_iff_eq] at hp
            subst hp0; cases hp.2.2
            obtain ⟨B, hB, hbm, _⟩ := hwf_pp.loan_borrow A hA ℓ τ₀ R₀ hp.1
            have hnot := harg_notInAbs ℓ harg B hB
            have htrue : B.containsBorrowMut ℓ = Bool.true :=
              List.any_eq_true.mpr ⟨_, hbm, by simp [Val.containsBorrowMut]⟩
            rw [htrue] at hnot; cases hnot
          | _ => simp [hp0, AbsProj.isPendingProjLoans] at hp
        rw [hnoΩ, List.nil_append]
        exact (hprops.2.2.1 ℓ).nodup hndReg
      · have hnoAs : ∀ ρ ∈ regions, ∀ p ∈ P_in ρ, p.containsLoan ℓ = Bool.false := fun ρ hρ p hp => by
          obtain ⟨ℓ', _, rfl, _, w, hw, hbm⟩ := ((hin ρ hρ).pipe_slot_spec harg_uniqBor hparams_noRef).1 p hp
          simp only [AbsProj.containsLoan]
          exact beq_false_of_ne fun he => harg ⟨w, hw, he ▸ hbm⟩
        rw [hprops.2.2.2.1 ℓ hnoAs, List.append_nil]
        exact hwf.pendRegionsNodup ℓ
    loanNoRefInRef := fun A hA ℓ τ R hp => by
      rcases List.mem_append.mp hA with hΩ | hAs
      · exact hwf.loanNoRefInRef A hΩ ℓ τ R hp
      · exact hprops.2.2.2.2 A hAs ℓ τ R hp
  }

theorem InstSig.preserves_pendingProjSlotWF {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out)
    (hwf_pp : Ω.PendingProjWF) (hwf : Ω.PendingProjSlotWF)
    (hparams_noRef : ∀ τ ∈ paramTys, τ.noRefInRef = Bool.true)
    (harg_uniqBor : ∀ ℓ, listSumCnt (Val.countBorrowMut ℓ) argVals ≤ 1)
    (harg_notInAbs : ∀ ℓ, (∃ v ∈ argVals, v.containsBorrowMut ℓ = Bool.true) →
      ∀ B ∈ Ω.abs, B.containsBorrowMut ℓ = Bool.false) :
    (Ω.pushAbsList As).PendingProjSlotWF := by
  cases hinst with
  | mk _ _ _ _ hin hout _ _ _ _ _ _ _ _ _ _ _ _ =>
    refine hwf.pushAbsList_no_pending fun A hA p hp => ?_
    rcases List.mem_append.mp hA with hfin | hstat
    · obtain ⟨⟨_, ρ⟩, hmem, rfl⟩ := List.mem_map.mp hfin
      have hρ : ρ ∈ regions := (List.of_mem_zip hmem).2
      rcases List.mem_append.mp hp with h₁ | h₂
      · exact (hin ρ hρ).no_pending p h₁
      · exact hout.no_pending ρ p h₂
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; cases hp
  | @mkNested A_in A_out A_in_dir A_in_nest P_in P_out absIds pipeIds _ _ _ hndReg _ _ _ _ _ hin _ hout _ _ _ _ _ _ pipeChildTys outerEdgeTys noPureShr staticId _ _ _ _ _ =>
    have hwf₀ := InstSig.mkNested_pendingProjSlotWF (absIds := absIds) (pipeIds := pipeIds)
      (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys) (noPureShr := noPureShr)
      hndReg hin hout hwf_pp hwf hparams_noRef harg_uniqBor harg_notInAbs
    have hwf₁ := hwf₀.pushAbsList_no_pending (As := mkStaticOutAbs staticId (A_out staticRegion).1)
      fun A hA _ hp => by obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hA; cases hp
    exact hwf₁.of_abs_projs_eq (by simp [State.pushAbsList, List.append_assoc])

end LeanDev.LLBCSharp