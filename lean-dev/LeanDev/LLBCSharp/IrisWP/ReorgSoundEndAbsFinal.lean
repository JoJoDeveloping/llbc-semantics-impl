import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedMain

/-!
# Stage 1b Final `endAbstractionNested` Assembly (`ReorgSoundEndAbsFinal`)

Companion module to `ReorgSoundNestedMain` implementing `applyChildOutsNested_loop`
and assembling `reorg_endAbstractionNested_sound` over `OwnStateNestedFrameAt`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

section EndAbsFinal

private def mergeLoanList (ls₁ ls₂ : List Loan) : List Loan :=
  ls₂.foldr (fun ℓ acc => if ℓ ∈ acc then acc else ℓ :: acc) ls₁

private theorem mergeLoanList_nodup {ls₁ ls₂ : List Loan} (hn₁ : ls₁.Nodup) :
    (mergeLoanList ls₁ ls₂).Nodup := by
  induction ls₂ with
  | nil => exact hn₁
  | cons ℓ tl ih =>
    dsimp only [mergeLoanList, List.foldr_cons]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨‹_›, ih⟩

private theorem mem_mergeLoanList {ls₁ ls₂ : List Loan} {ℓ : Loan} :
    ℓ ∈ mergeLoanList ls₁ ls₂ ↔ ℓ ∈ ls₁ ∨ ℓ ∈ ls₂ := by
  induction ls₂ with
  | nil => simp [mergeLoanList]
  | cons hd tl ih =>
    dsimp only [mergeLoanList, List.foldr_cons]
    split
    · rename_i hmem
      rw [List.mem_cons]
      constructor
      · intro h; rcases ih.mp h with h₁ | h₂; exact Or.inl h₁; exact Or.inr (Or.inr h₂)
      · intro h; apply ih.mpr
        rcases h with h₁ | (rfl | h₂)
        · exact Or.inl h₁
        · exact ih.mp hmem
        · exact Or.inr h₂
    · rw [List.mem_cons]
      dsimp only [mergeLoanList] at ih
      rw [ih, List.mem_cons]
      constructor
      · intro h
        rcases h with rfl | h₁ | h₂
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h₁
        · exact Or.inr (Or.inr h₂)
      · intro h
        rcases h with h₁ | (rfl | h₂)
        · exact Or.inr (Or.inl h₁)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h₂)

private theorem shrTokBag_merge {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {f₁ f₂ : FracMap} {ls₁ ls₂ : List Loan}
    (hn₁ : ls₁.Nodup) (hn₂ : ls₂.Nodup)
    (hcov₁ : ∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ ls₁)
    (hcov₂ : ∀ ℓ, (f₂ ℓ).isSome = Bool.true → ℓ ∈ ls₂) :
    shrTokBag (GF := GF) γt L S f₁ ls₁ ∗ shrTokBag γt L S f₂ ls₂ ⊢
      shrTokBag γt L S (FracMap.add f₁ f₂) (mergeLoanList ls₁ ls₂) := by
  have hnd : (mergeLoanList ls₁ ls₂).Nodup := mergeLoanList_nodup hn₁
  have hm₁ : ∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ mergeLoanList ls₁ ls₂ :=
    fun ℓ hs => mem_mergeLoanList.mpr (.inl (hcov₁ ℓ hs))
  have hm₂ : ∀ ℓ, (f₂ ℓ).isSome = Bool.true → ℓ ∈ mergeLoanList ls₁ ls₂ :=
    fun ℓ hs => mem_mergeLoanList.mpr (.inr (hcov₂ ℓ hs))
  iintro ⟨H₁, H₂⟩
  iapply (shrTokBag_add γt L S f₁ f₂ (mergeLoanList ls₁ ls₂)).mpr
  isplitl [H₁]
  · iapply (shrTokBag_relist hn₁ hnd hcov₁ hm₁).1 $$ H₁
  · iapply (shrTokBag_relist hn₂ hnd hcov₂ hm₂).1 $$ H₂

private theorem absProjShrInputs_emp_of_noProjLoans {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj}, (∀ p ∈ ps, p.isProjLoans = Bool.false) →
      iprop(emp) ⊢ absProjShrInputs (GF := GF) γt S_sym ps
  | [], _ => .rfl
  | .projLoans _ _ _ :: _, h => by have := h _ (.head _); simp [AbsProj.isProjLoans] at this
  | .projBorrows _ _ _ :: ps, h | .pendingProjLoans _ _ _ :: ps, h
  | .pendingProjBorrows _ _ _ :: ps, h | .keyPres _ _ _ :: ps, h =>
    absProjShrInputs_emp_of_noProjLoans (ps := ps) fun p hp => h p (List.mem_cons_of_mem _ hp)

private theorem le_sum_of_mem_nat {α : Type _} (f : α → Nat) :
    ∀ {x : α} {xs : List α}, x ∈ xs → f x ≤ (xs.map f).sum
  | _, [], h => nomatch h
  | x, _ :: xs, .head _ => by simp [Nat.le_add_right]
  | x, _ :: xs, .tail _ h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.le_trans (le_sum_of_mem_nat f h) (Nat.le_add_left _ _)

private theorem inSlotData_nodup_rename_local (A : RegionAbs) (σ_old σ_new : SymId)
    (hnd : A.inSlotData.Nodup)
    (hno : ∀ p ∈ A.projs, p.isProjLoans = Bool.true → p.symId ≠ σ_new) :
    ({ A with projs := A.projs.map (fun (p : AbsProj) => match p with
      | .projLoans σ' τ' R' => if σ' == σ_old then .projLoans σ_new τ' R' else .projLoans σ' τ' R'
      | p => p) }).inSlotData.Nodup := by
  let renameF : AbsProj → AbsProj := fun
    | .projLoans σ' τ' R' => if σ' == σ_old then .projLoans σ_new τ' R' else .projLoans σ' τ' R'
    | p => p
  dsimp only [RegionAbs.inSlotData, RegionAbs.projLoansData, RegionAbs.loansMutData] at hnd ⊢
  rw [List.nodup_append] at hnd ⊢
  refine ⟨hnd.1, ?_, fun x hx y hy hxy => ?_⟩
  · suffices h : ∀ ps : List AbsProj, (ps.filterMap AbsProj.projLoansSlotData?).Nodup →
        (∀ p ∈ ps, p.isProjLoans = Bool.true → p.symId ≠ σ_new) →
        ((ps.map renameF).filterMap AbsProj.projLoansSlotData?).Nodup from
      h A.projs hnd.2.1 hno
    intro ps hnd_ps hno_ps
    induction ps with
    | nil => exact .nil
    | cons p ps ih =>
      have ih' := ih (by
          dsimp only [List.filterMap_cons] at hnd_ps
          cases hsp : AbsProj.projLoansSlotData? p
          · rw [hsp] at hnd_ps; exact hnd_ps
          · rw [hsp] at hnd_ps; exact (List.nodup_cons.mp hnd_ps).2)
        (fun q hq hql => hno_ps q (.tail _ hq) hql)
      cases p with
      | projLoans σ' τ' R' =>
        rw [List.map_cons]; dsimp only [renameF]
        by_cases heq : σ' = σ_old
        · rw [heq]
          simp only [beq_self_eq_true, ↓reduceIte, List.filterMap_cons, AbsProj.projLoansSlotData?]
          cases hgb : giveBackDataTy? R' τ' with
          | none => exact ih'
          | some dty =>
            refine List.nodup_cons.mpr ⟨fun hm => ?_, ih'⟩
            rw [List.mem_filterMap] at hm; obtain ⟨q, hq, hqm⟩ := hm
            obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
            cases q₀ with
            | projLoans σ₀ τ₀ R₀ =>
              dsimp only [renameF] at hqm
              by_cases heq₀ : σ₀ = σ_old
              · rw [heq₀] at hqm
                simp only [beq_self_eq_true, ↓reduceIte, AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqm
                obtain ⟨dty₀, hgb₀, hpair⟩ := hqm
                have hR : R₀ = R' := (SlotKey.symProj.inj (Prod.mk.inj hpair).1).2
                have hdt : dty₀ = dty := (Prod.mk.inj hpair).2
                subst hR; subst hdt
                dsimp only [List.filterMap_cons, AbsProj.projLoansSlotData?] at hnd_ps
                rw [heq, hgb] at hnd_ps
                exact (List.nodup_cons.mp hnd_ps).1 (List.mem_filterMap.mpr ⟨.projLoans σ₀ τ₀ R₀, hq₀,
                  by simp [AbsProj.projLoansSlotData?, heq₀, hgb₀]⟩)
              · simp only [beq_false_of_ne heq₀, Bool.false_eq_true, ↓reduceIte,
                  AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqm
                obtain ⟨_, _, hpair⟩ := hqm
                exact hno_ps (.projLoans σ₀ τ₀ R₀) (.tail _ hq₀) rfl (SlotKey.symProj.inj (Prod.mk.inj hpair).1).1
            | _ => dsimp only [renameF] at hqm; simp [AbsProj.projLoansSlotData?] at hqm
        · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons,
            AbsProj.projLoansSlotData?]
          cases hgb : giveBackDataTy? R' τ' with
          | none => exact ih'
          | some dty =>
            refine List.nodup_cons.mpr ⟨fun hm => ?_, ih'⟩
            rw [List.mem_filterMap] at hm; obtain ⟨q, hq, hqm⟩ := hm
            obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
            cases q₀ with
            | projLoans σ₀ τ₀ R₀ =>
              dsimp only [renameF] at hqm
              by_cases heq₀ : σ₀ = σ_old
              · rw [heq₀] at hqm
                simp only [beq_self_eq_true, ↓reduceIte, AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqm
                obtain ⟨_, _, hpair⟩ := hqm
                exact hno_ps (.projLoans σ' τ' R') (.head _) rfl (SlotKey.symProj.inj (Prod.mk.inj hpair).1).1.symm
              · simp only [beq_false_of_ne heq₀, Bool.false_eq_true, ↓reduceIte,
                  AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqm
                obtain ⟨dty₀, hgb₀, hpair⟩ := hqm
                dsimp only [List.filterMap_cons, AbsProj.projLoansSlotData?] at hnd_ps
                rw [hgb] at hnd_ps
                exact (List.nodup_cons.mp hnd_ps).1 (List.mem_filterMap.mpr ⟨.projLoans σ₀ τ₀ R₀, hq₀,
                  by simp [AbsProj.projLoansSlotData?, hgb₀, hpair]⟩)
            | _ => dsimp only [renameF] at hqm; simp [AbsProj.projLoansSlotData?] at hqm
      | _ => rw [List.map_cons]; dsimp only [renameF, List.filterMap_cons, AbsProj.projLoansSlotData?]; exact ih'
  · subst hxy
    rw [List.mem_map] at hx; obtain ⟨⟨ℓ, _⟩, _, hEq⟩ := hx
    rw [List.mem_filterMap] at hy; obtain ⟨q, _, hqm⟩ := hy
    cases q with
    | projLoans _ _ _ =>
      dsimp only [AbsProj.projLoansSlotData?] at hqm
      obtain ⟨_, _, hEq2⟩ := Option.map_eq_some_iff.mp hqm
      exact absurd (hEq.trans hEq2.symm) (by intro h; cases h)
    | _ => simp [AbsProj.projLoansSlotData?] at hqm

private theorem pendingProjLoansData_nodup_rename_local (A : RegionAbs) (σ_old σ_new : SymId)
    (hnd : A.pendingProjLoansData.Nodup) :
    ({ A with projs := A.projs.map (fun (p : AbsProj) => match p with
      | .projLoans σ' τ' R' => if σ' == σ_old then .projLoans σ_new τ' R' else .projLoans σ' τ' R'
      | p => p) }).pendingProjLoansData.Nodup := by
  have heq : ({ A with projs := A.projs.map (fun (p : AbsProj) => match p with
      | .projLoans σ' τ' R' => if σ' == σ_old then .projLoans σ_new τ' R' else .projLoans σ' τ' R'
      | p => p) }).pendingProjLoansData = A.pendingProjLoansData := by
    dsimp only [RegionAbs.pendingProjLoansData]
    induction A.projs with
    | nil => rfl
    | cons p ps ih =>
      cases p with
      | projLoans σ' τ' R' =>
        rw [List.map_cons]; dsimp only
        by_cases hσ : σ' = σ_old
        · subst hσ; simp only [beq_self_eq_true, ↓reduceIte, List.filterMap_cons, AbsProj.pendingProjLoansSlotData?]; exact ih
        · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, AbsProj.pendingProjLoansSlotData?]; exact ih
      | pendingProjLoans _ _ _ =>
        rw [List.map_cons]; dsimp only
        rw [List.filterMap_cons, List.filterMap_cons, ih]
      | _ => rw [List.map_cons, List.filterMap_cons]; dsimp only [AbsProj.pendingProjLoansSlotData?]; exact ih
  rw [heq]; exact hnd

private theorem State.containsLoan_resolvePendingLoanProjs_of_ne {Ω : State} {ℓ₀ ℓ : Loan} {σ_new : SymId}
    (hne : ℓ ≠ ℓ₀) :
    (Ω.resolvePendingLoanProjs ℓ₀ σ_new).containsLoan ℓ ↔ Ω.containsLoan ℓ := by
  simp only [State.containsLoan, State.resolvePendingLoanProjs, State.get?, RegionAbs.containsLoan,
    RegionAbs.containsValsLoan, RegionAbs.containsKeyPresLoan]
  constructor
  · rintro (h | ⟨B', hB', h⟩)
    · exact .inl h
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      refine .inr ⟨B, hB, ?_⟩
      simp only [Bool.or_eq_true, List.any_eq_true] at h ⊢
      rcases h with h1 | ⟨p, hp, hpl⟩
      · exact .inl h1
      · obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hp
        cases q with
        | pendingProjLoans ℓ₁ τ₁ R₁ =>
          dsimp [AbsProj.resolvePendingLoan] at hqp
          split at hqp <;> (rw [← hqp] at hpl; simp [AbsProj.containsLoan] at hpl)
          exact .inr ⟨_, hq, by simp [AbsProj.containsLoan, hpl]⟩
        | keyPres _ _ _ | pendingProjBorrows _ _ _ => exact .inr ⟨_, hq, by rw [← hqp] at hpl; exact hpl⟩
        | projLoans _ _ _ | projBorrows _ _ _ =>
          rw [← hqp] at hpl; simp [AbsProj.resolvePendingLoan, AbsProj.containsLoan] at hpl
  · rintro (h | ⟨B, hB, h⟩)
    · exact .inl h
    · refine .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
      simp only [Bool.or_eq_true, List.any_eq_true] at h ⊢
      rcases h with h1 | ⟨q, hq, hql⟩
      · exact .inl h1
      · cases q with
        | pendingProjLoans ℓ₁ τ₁ R₁ =>
          simp only [AbsProj.containsLoan, beq_iff_eq] at hql; subst hql
          exact .inr ⟨_, List.mem_map.mpr ⟨_, hq, rfl⟩,
            by simp [AbsProj.resolvePendingLoan, beq_false_of_ne hne, AbsProj.containsLoan]⟩
        | keyPres _ _ _ | pendingProjBorrows _ _ _ =>
          exact .inr ⟨_, List.mem_map.mpr ⟨_, hq, rfl⟩, hql⟩
        | projLoans _ _ _ | projBorrows _ _ _ => simp [AbsProj.containsLoan] at hql

private theorem containsLoan_removeWaitsOnAll_iff {Ω : State} {aid : AbsId} {ℓ : Loan} :
    (Ω.removeWaitsOnAll aid).containsLoan ℓ ↔ Ω.containsLoan ℓ := by
  simp only [State.containsLoan, State.removeWaitsOnAll, State.get?, List.mem_map]
  constructor
  · rintro (h | ⟨_, ⟨B, hB, rfl⟩, hc⟩)
    · exact .inl h
    · exact .inr ⟨B, hB, by simpa [RegionAbs.removeWaitsOn_containsLoan] using hc⟩
  · rintro (h | ⟨B, hB, hc⟩)
    · exact .inl h
    · exact .inr ⟨_, ⟨B, hB, rfl⟩, by simpa [RegionAbs.removeWaitsOn_containsLoan] using hc⟩

private theorem containsLoanMut_removeWaitsOnAll_iff {Ω : State} {aid : AbsId} {ℓ : Loan} :
    (Ω.removeWaitsOnAll aid).containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ := by
  simp only [State.containsLoanMut, State.removeWaitsOnAll, State.get?, RegionAbs.containsLoanMut,
    List.any_eq_true, List.mem_map]
  constructor
  · rintro (h | ⟨_, ⟨B, hB, rfl⟩, hc⟩)
    · exact .inl h
    · exact .inr ⟨B, hB, hc⟩
  · rintro (h | ⟨B, hB, hc⟩)
    · exact .inl h
    · exact .inr ⟨_, ⟨B, hB, rfl⟩, hc⟩

private theorem Val.hasNoLoansOrBorrows_not_containsLoan {v : Val} {ℓ : Loan}
    (h : v.hasNoLoansOrBorrows = Bool.true) : v.containsLoan ℓ = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ => rfl
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ => simp [Val.hasNoLoansOrBorrows] at h
  | loanShr _ _ | borrowMut _ _ => simp [Val.hasNoLoansOrBorrows] at h
  | left _ _ ih | right _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at h
    simp [Val.containsLoan, ih₀ h.1, ih₁ h.2]

private theorem ReleaseAbsValsNestedI.abs_props {projs : List AbsProj} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω vs Ω' pairs nestedPairs shrPairs kpPairs) :
    vs.flatMap activeLoanMutTys = [] ∧
    (vs.flatMap activeBorrowMutTys).length = pairs.length ∧
    (∀ q ∈ shrPairs, ∃ z ∈ vs, z.containsBorrowShrRes q.2.1 = Bool.true) := by
  have hl : ∀ v : Val, v.hasNoLoansOrBorrows = Bool.true → activeLoanMutTys v = [] := by
    intro v hv; induction v <;> simp_all [Val.hasNoLoansOrBorrows, activeLoanMutTys]
  have hb : ∀ v : Val, v.hasNoLoansOrBorrows = Bool.true → activeBorrowMutTys v = [] := by
    intro v hv; induction v <;> simp_all [Val.hasNoLoansOrBorrows, activeBorrowMutTys]
  induction hrel with
  | nil => exact ⟨rfl, rfl, fun _ h => nomatch h⟩
  | plain hpl _ ih =>
    refine ⟨?_, ?_, fun q hq => by obtain ⟨z, hz, hc⟩ := ih.2.2 q hq; exact ⟨z, .tail _ hz, hc⟩⟩
    · simpa [hl _ hpl] using ih.1
    · simpa [hb _ hpl] using ih.2.1
  | @sharedBorrow _ _ ℓ τ _ _ _ _ _ _ _ _ ih =>
    refine ⟨ih.1, ih.2.1, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨.borrowShr ℓ τ, .head _, by simp [Val.containsBorrowShrRes]⟩
    · obtain ⟨z, hz, hc⟩ := ih.2.2 q hq'; exact ⟨z, .tail _ hz, hc⟩
  | @mutBorrow _ _ ℓ v' _ _ _ _ _ _ _ _ _ _ _ _ _ hv' _ _ ih =>
    have hnl : v'.hasNoLoansOrBorrows = Bool.true := Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv'
    refine ⟨by simp [activeLoanMutTys, hl v' hnl, ih.1],
      by simp [activeBorrowMutTys, ih.2.1],
      fun q hq => by obtain ⟨z, hz, hc⟩ := ih.2.2 q hq; exact ⟨z, .tail _ hz, hc⟩⟩
  | @mutBorrowKeyPres _ _ ℓ u _ _ τ _ _ _ _ _ _ _ _ _ _ _ ih =>
    refine ⟨ih.1, by simp [activeBorrowMutTys, ih.2.1],
      fun q hq => by obtain ⟨z, hz, hc⟩ := ih.2.2 q hq; exact ⟨z, .tail _ hz, hc⟩⟩
  | @mutBorrowPending _ _ ℓ u _ τ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    refine ⟨ih.1, by simp [activeBorrowMutTys, ih.2.1],
      fun q hq => by obtain ⟨z, hz, hc⟩ := ih.2.2 q hq; exact ⟨z, .tail _ hz, hc⟩⟩

private theorem ReleaseAbsValsNestedI.containsLoan_mono {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    {ℓ : Loan} (hc : Ω₀.containsLoan ℓ) : Ω'.containsLoan ℓ := by
  have hset : ∀ {Ω : State} {u : Unnamed} {w : Val}, Ω (.unnamed u) = none →
      Ω.containsLoan ℓ → (Ω.set (.unnamed u) w).containsLoan ℓ := by
    intro Ω u w hnone h
    rcases h with ⟨id, v, hg, hcv⟩ | ⟨B, hB, hBv⟩
    · have hne : id ≠ .unnamed u := fun he => by rw [he, hnone] at hg; cases hg
      exact .inl ⟨id, v, by simpa [State.set_ne _ _ hne] using hg, hcv⟩
    · exact .inr ⟨B, hB, hBv⟩
  induction hrel with
  | nil => exact hc
  | plain _ _ ih => exact ih hc
  | sharedBorrow hfresh _ ih | mutBorrow hfresh _ _ _ _ _ _ _ ih
  | mutBorrowKeyPres _ hfresh _ _ _ _ ih => exact ih (hset hfresh hc)
  | @mutBorrowPending Ω₀ _ ℓ₀ u₀ σ_new τ_in _ _ _ _ _ _ _ hfresh _ hrest _ _ ih =>
    by_cases hne : ℓ = ℓ₀
    · subst hne
      exact ih (.inl ⟨.unnamed u₀, .borrowMut ℓ (.symB σ_new τ_in),
        by change (Ω₀.set (.unnamed u₀) (.borrowMut ℓ (.symB σ_new τ_in))).get? (.unnamed u₀) = _; simp [State.set_apply],
        by simp [Val.containsLoan]⟩)
    · exact ih ((State.containsLoan_resolvePendingLoanProjs_of_ne hne).mpr (hset hfresh hc))

private theorem ReleaseAbsValsNestedI.containsLoanShr_imp {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    {ℓ : Loan} (hc : Ω'.containsLoanShr ℓ) : Ω₀.containsLoanShr ℓ := by
  have hback : ∀ {Ω : State} {u : Unnamed} {w : Val}, w.containsLoanShr ℓ = Bool.false →
      (Ω.set (.unnamed u) w).containsLoanShr ℓ → Ω.containsLoanShr ℓ := by
    intro Ω u w hw hc'
    rcases hc' with ⟨id, v, hg, hcv⟩ | ⟨B, hB, hBv⟩
    · by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hg; cases hg; simp [hw] at hcv
      · exact .inl ⟨id, v, by simpa [State.set_ne _ _ he] using hg, hcv⟩
    · exact .inr ⟨B, hB, hBv⟩
  induction hrel with
  | nil => exact hc
  | plain _ _ ih => exact ih hc
  | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih
  | mutBorrowKeyPres _ _ _ _ _ _ ih => exact hback rfl (ih hc)
  | @mutBorrowPending _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    have h0 := ih hc
    rw [State.resolvePendingLoanProjs_containsLoanShr] at h0
    exact hback rfl h0

private theorem resolvePendingLoanProjs_containsLoanMut_iff_local (Ω : State) (ℓ₀ σ_new ℓ : Loan) :
    (Ω.resolvePendingLoanProjs ℓ₀ σ_new).containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ := by
  simp only [State.containsLoanMut, State.resolvePendingLoanProjs, State.get?, RegionAbs.containsLoanMut,
    List.mem_map]
  constructor
  · rintro (h | ⟨_, ⟨B, hB, rfl⟩, hc⟩); exact .inl h; exact .inr ⟨B, hB, hc⟩
  · rintro (h | ⟨B, hB, hc⟩); exact .inl h; exact .inr ⟨_, ⟨B, hB, rfl⟩, hc⟩

private theorem ReleaseAbsValsNestedI.containsLoanMut_imp {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    {ℓ : Loan} (hc : Ω'.containsLoanMut ℓ) : Ω₀.containsLoanMut ℓ := by
  have hback : ∀ {Ω : State} {u : Unnamed} {w : Val}, w.containsLoanMut ℓ = Bool.false →
      (Ω.set (.unnamed u) w).containsLoanMut ℓ → Ω.containsLoanMut ℓ := by
    intro Ω u w hw hc'
    rcases hc' with ⟨id, v, hg, hcv⟩ | ⟨B, hB, hBv⟩
    · by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hg; cases hg; simp [hw] at hcv
      · exact .inl ⟨id, v, by simpa [State.set_ne _ _ he] using hg, hcv⟩
    · exact .inr ⟨B, hB, hBv⟩
  induction hrel with
  | nil => exact hc
  | plain _ _ ih => exact ih hc
  | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih
  | mutBorrowKeyPres _ _ _ _ _ _ ih => exact hback rfl (ih hc)
  | @mutBorrowPending _ _ ℓ₀ _ σ_new _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    have h0 := ih hc
    rw [resolvePendingLoanProjs_containsLoanMut_iff_local] at h0
    exact hback rfl h0

private theorem ReleaseAbsValsNestedI.vals_containsLoan_imp {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    {ℓ : Loan} :
    ∀ {z : Val}, z ∈ vs → z.containsLoan ℓ = Bool.true →
      (∃ u τ, (u, ℓ, τ) ∈ shrPairs) ∨ Ω'.containsLoan ℓ := by
  induction hrel with
  | nil => intro z hz _; cases hz
  | plain hpl _ ih =>
    intro z hz hcz
    rcases List.mem_cons.mp hz with rfl | htl
    · rw [Val.hasNoLoansOrBorrows_not_containsLoan hpl] at hcz; cases hcz
    · exact ih htl hcz
  | @sharedBorrow _ _ ℓ₀ τ₀ _ u₀ _ _ _ _ _ _ ih =>
    intro z hz hcz
    rcases List.mem_cons.mp hz with rfl | htl
    · simp only [Val.containsLoan, beq_iff_eq] at hcz; subst hcz; exact .inl ⟨u₀, τ₀, .head _⟩
    · rcases ih htl hcz with ⟨u, τ, hm⟩ | hc
      · exact .inl ⟨u, τ, .tail _ hm⟩
      · exact .inr hc
  | @mutBorrow _ _ ℓ₀ v' _ u₀ σ₀ τ₀ _ _ _ _ _ _ hrest _ _ hv' _ _ ih =>
    intro z hz hcz
    rcases List.mem_cons.mp hz with rfl | htl
    · simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hcz
      rcases hcz with rfl | hcv
      · exact .inr (ReleaseAbsValsNestedI.containsLoan_mono hrest
          (.inl ⟨.unnamed u₀, .borrowMut ℓ (.sym σ₀ τ₀), by simp [State.set_apply], by simp [Val.containsLoan]⟩))
      · rw [Val.hasNoLoansOrBorrows_not_containsLoan (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv')] at hcv
        cases hcv
    · exact ih htl hcz
  | @mutBorrowKeyPres _ _ ℓ₀ u₀ _ σ_new τ₀ _ _ _ _ _ _ _ _ hrest _ _ ih =>
    intro z hz hcz
    rcases List.mem_cons.mp hz with rfl | htl
    · simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hcz
      rcases hcz with rfl | hc
      · exact .inr (ReleaseAbsValsNestedI.containsLoan_mono hrest
          (.inl ⟨.unnamed u₀, .borrowMut ℓ (.symB σ_new τ₀), by simp [State.set_apply], by simp [Val.containsLoan]⟩))
      · cases hc
    · exact ih htl hcz
  | @mutBorrowPending Ω₀ _ ℓ₀ u₀ σ_new τ_in _ _ _ _ _ _ _ _ _ hrest _ _ ih =>
    intro z hz hcz
    rcases List.mem_cons.mp hz with rfl | htl
    · simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hcz
      rcases hcz with rfl | hc
      · exact .inr (ReleaseAbsValsNestedI.containsLoan_mono hrest
          (.inl ⟨.unnamed u₀, .borrowMut ℓ (.symB σ_new τ_in),
            by change (Ω₀.set (.unnamed u₀) (.borrowMut ℓ (.symB σ_new τ_in))).get? (.unnamed u₀) = _; simp [State.set_apply],
            by simp [Val.containsLoan]⟩))
      · cases hc
    · exact ih htl hcz

private theorem ReleaseAbsValsNestedI.vals_containsBorrowShrRes_imp {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    {ℓ : Loan} :
    ∀ {z : Val}, z ∈ vs → z.containsBorrowShrRes ℓ = Bool.true → ∃ u τ, (u, ℓ, τ) ∈ shrPairs := by
  induction hrel with
  | nil => intro z hz _; cases hz
  | plain hpl _ ih =>
    intro z hz hcz
    rcases List.mem_cons.mp hz with rfl | htl
    · have h0 : ∀ v : Val, v.hasNoLoansOrBorrows = Bool.true → v.containsBorrowShrRes ℓ = Bool.false := by
        intro v hv; induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsBorrowShrRes]
      rw [h0 _ hpl] at hcz; cases hcz
    · exact ih htl hcz
  | @sharedBorrow _ _ ℓ₀ τ₀ _ u₀ _ _ _ _ _ _ ih =>
    intro z hz hcz
    rcases List.mem_cons.mp hz with rfl | htl
    · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hcz; subst hcz; exact ⟨u₀, τ₀, .head _⟩
    · obtain ⟨u, τ, hm⟩ := ih htl hcz; exact ⟨u, τ, .tail _ hm⟩
  | @mutBorrow _ _ ℓ₀ v' _ _ _ _ _ _ _ _ _ _ _ _ _ hv' _ _ ih =>
    intro z hz hcz
    rcases List.mem_cons.mp hz with rfl | htl
    · have h0 : ∀ v : Val, v.hasNoLoansOrBorrows = Bool.true → v.containsBorrowShrRes ℓ = Bool.false := by
        intro v hv; induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsBorrowShrRes]
      simp only [Val.containsBorrowShrRes] at hcz
      rw [h0 _ (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv')] at hcz; cases hcz
    · exact ih htl hcz
  | mutBorrowKeyPres _ _ _ _ _ _ ih | mutBorrowPending _ _ _ _ _ _ _ ih =>
    intro z hz hcz
    rcases List.mem_cons.mp hz with rfl | htl
    · cases hcz
    · exact ih htl hcz

private theorem applyPendingLoanWrapsITree_eq_getBack {E : LeanDev.ITree.Effect}
    (childTys : AbsId → List DataTy) (absList : List RegionAbs)
    (nestedPairs : List (Unnamed × Loan × SymId × Ty)) {ρ₁ ρ₂ : SemEnv E}
    (hback : ∀ a, ρ₁.getBack a = ρ₂.getBack a) (a : AbsId) :
    (applyPendingLoanWrapsITree childTys absList nestedPairs ρ₁).getBack a =
      (applyPendingLoanWrapsITree childTys absList nestedPairs ρ₂).getBack a := by
  induction nestedPairs generalizing absList ρ₁ ρ₂ with
  | nil => exact hback a
  | cons hd rest ih =>
    rcases hd with ⟨u, ℓ, σ_new, τ_in⟩
    dsimp only [applyPendingLoanWrapsITree]
    refine ih _ fun b => ?_
    clear ih rest
    induction absList generalizing ρ₁ ρ₂ b with
    | nil => exact hback b
    | cons B Bs ihB =>
      dsimp only [List.foldl_cons]
      refine ihB (fun c => ?_) b
      split
      · rw [hback B.absId]
        cases ρ₂.getBack B.absId with
        | none => exact hback c
        | some backB =>
          by_cases hcb : c = B.absId
          · subst hcb; simp [SemEnv.getBack_setBack]
          · simp [SemEnv.getBack_setBack, hcb, hback c]
      · exact hback c

private theorem applyProjLinksNestedITree_exists_of_backs {E : LeanDev.ITree.Effect}
    (childTys : AbsId → List DataTy) (absList : List RegionAbs)
    (outTable : List ((SlotKey × DataTy) × DataVal)) (links : List ProjReleaseLink) :
    ∀ ρ : SemEnv E, (∀ link ∈ links, (ρ.getBack link.ancId).isSome = Bool.true) →
      ∃ ρ', applyProjLinksNestedITree childTys absList outTable links ρ = some ρ'
  | ρ, hback => by
    cases links with
    | nil => exact ⟨ρ, rfl⟩
    | cons link rest =>
      dsimp only [applyProjLinksNestedITree]
      cases hb : ρ.getBack link.ancId with
      | none => have hs := hback link (.head _); rw [hb] at hs; cases hs
      | some backAnc =>
        refine applyProjLinksNestedITree_exists_of_backs childTys absList outTable rest _ fun l hl => ?_
        by_cases heq : l.ancId = link.ancId
        · simp [SemEnv.getBack_setBack, heq]
        · simp [SemEnv.getBack_setBack, heq, hback l (.tail _ hl)]

private theorem applyProjLinksNestedITree_eq_getBack {E : LeanDev.ITree.Effect}
    (childTys : AbsId → List DataTy) (absList : List RegionAbs)
    (outTable : List ((SlotKey × DataTy) × DataVal)) (links : List ProjReleaseLink) :
    ∀ {ρ₁ ρ₂ ρ₁' : SemEnv E}, (∀ a, ρ₁.getBack a = ρ₂.getBack a) →
      applyProjLinksNestedITree childTys absList outTable links ρ₁ = some ρ₁' →
      ∃ ρ₂', applyProjLinksNestedITree childTys absList outTable links ρ₂ = some ρ₂' ∧
        (∀ a, ρ₁'.getBack a = ρ₂'.getBack a)
  | ρ₁, ρ₂, ρ₁', hback, h => by
    cases links with
    | nil => simp only [applyProjLinksNestedITree, Option.some.injEq] at h; subst h; exact ⟨ρ₂, rfl, hback⟩
    | cons link rest =>
      dsimp only [applyProjLinksNestedITree] at h ⊢
      rw [← hback link.ancId]
      cases hb : ρ₁.getBack link.ancId with
      | none => simp [hb] at h
      | some backAnc =>
        simp only [hb] at h
        refine applyProjLinksNestedITree_eq_getBack childTys absList outTable rest (fun c => ?_) h
        by_cases hca : c = link.ancId
        · subst hca; simp [SemEnv.getBack_setBack]
        · simp [SemEnv.getBack_setBack, hca, hback c]

private theorem applyChildOutsITree_eq_getBack {E : LeanDev.ITree.Effect}
    (childId : AbsId) (childOuts : List DataVal) (childTys : AbsId → List DataTy)
    (absList : List RegionAbs) {ρ₁ ρ₂ : SemEnv E}
    (hback : ∀ a, ρ₁.getBack a = ρ₂.getBack a) (a : AbsId) :
    (applyChildOutsITree childId childOuts childTys absList ρ₁).getBack a =
      (applyChildOutsITree childId childOuts childTys absList ρ₂).getBack a := by
  induction absList generalizing ρ₁ ρ₂ with
  | nil => exact hback a
  | cons C rest ih =>
    dsimp only [applyChildOutsITree]
    refine ih fun c => ?_
    split
    · rw [hback C.absId]
      cases ρ₂.getBack C.absId with
      | none => exact hback c
      | some backC =>
        by_cases hcc : c = C.absId
        · subst hcc; simp [SemEnv.getBack_setBack]
        · simp [SemEnv.getBack_setBack, hcc, hback c]
    · exact hback c

private theorem applyChildOutsITree_getBack_not_mem {E : LeanDev.ITree.Effect}
    (childId : AbsId) (childOuts : List DataVal) (childTys : AbsId → List DataTy)
    (absList : List RegionAbs) (ρ : SemEnv E) {a : AbsId}
    (hnot : ∀ B ∈ absList, B.absId ≠ a) :
    (applyChildOutsITree childId childOuts childTys absList ρ).getBack a = ρ.getBack a := by
  induction absList generalizing ρ with
  | nil => rfl
  | cons C rest ih =>
    dsimp only [applyChildOutsITree]
    rw [ih _ (fun B hB => hnot B (.tail _ hB))]
    split
    · cases ρ.getBack C.absId with
      | none => rfl
      | some _ => simp [SemEnv.getBack_setBack, (hnot C (.head _)).symm]
    · rfl

private theorem RegionAbs.childOutSlotData_congr_childTys
    (childTys₁ childTys₂ : AbsId → List DataTy) (C : RegionAbs)
    (hct : ∀ cid ∈ C.waitsOn, childTys₁ cid = childTys₂ cid) :
    C.childOutSlotData childTys₁ = C.childOutSlotData childTys₂ := by
  dsimp only [RegionAbs.childOutSlotData]
  have hgo : ∀ (cids : List AbsId), (∀ cid ∈ cids, childTys₁ cid = childTys₂ cid) →
      cids.flatMap (fun cid => (childTys₁ cid).mapIdx fun i dty => (SlotKey.childOut cid i, dty)) =
      cids.flatMap (fun cid => (childTys₂ cid).mapIdx fun i dty => (SlotKey.childOut cid i, dty)) := by
    intro cids hcids
    induction cids with
    | nil => rfl
    | cons cid rest ih =>
      simp only [List.flatMap_cons, hcids cid (.head _), ih fun x hx => hcids x (.tail _ hx)]
  exact hgo C.waitsOn hct

private theorem applyPendingLoanWrapsITree_congr_childTys {E : LeanDev.ITree.Effect}
    (childTys₁ childTys₂ : AbsId → List DataTy) (absList : List RegionAbs)
    (nestedPairs : List (Unnamed × Loan × SymId × Ty)) (ρ : SemEnv E)
    (hct : ∀ C ∈ absList, ∀ cid ∈ C.waitsOn, childTys₁ cid = childTys₂ cid) :
    applyPendingLoanWrapsITree childTys₁ absList nestedPairs ρ =
      applyPendingLoanWrapsITree childTys₂ absList nestedPairs ρ := by
  induction nestedPairs generalizing absList ρ with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨u, ℓ, σ_new, τ_in⟩
    dsimp only [applyPendingLoanWrapsITree]
    have hfold : ∀ (l : List RegionAbs) (ρ₀ : SemEnv E),
        (∀ C ∈ l, ∀ cid ∈ C.waitsOn, childTys₁ cid = childTys₂ cid) →
        l.foldl (fun acc C =>
          if C.projs.any (fun p => p.isPendingProjLoans && p.containsLoan ℓ) then
            match acc.getBack C.absId with
            | some backC => acc.setBack C.absId (wrapBackResolvePendingLoan ℓ σ_new C childTys₁ backC)
            | none => acc
          else acc) ρ₀ =
        l.foldl (fun acc C =>
          if C.projs.any (fun p => p.isPendingProjLoans && p.containsLoan ℓ) then
            match acc.getBack C.absId with
            | some backC => acc.setBack C.absId (wrapBackResolvePendingLoan ℓ σ_new C childTys₂ backC)
            | none => acc
          else acc) ρ₀ := by
      intro l ρ₀ hl
      induction l generalizing ρ₀ with
      | nil => rfl
      | cons C Cs ihC =>
        dsimp only [List.foldl_cons]
        have hC : ∀ cid ∈ C.waitsOn, childTys₁ cid = childTys₂ cid := hl C (.head _)
        split
        · cases hb : ρ₀.getBack C.absId with
          | none => exact ihC _ fun D hD => hl D (.tail _ hD)
          | some backC =>
            have hwrap : wrapBackResolvePendingLoan ℓ σ_new C childTys₁ backC =
                wrapBackResolvePendingLoan ℓ σ_new C childTys₂ backC := by
              dsimp only [wrapBackResolvePendingLoan, RegionAbs.allInSlotData]
              rw [RegionAbs.childOutSlotData_congr_childTys childTys₁ childTys₂ C hC,
                RegionAbs.childOutSlotData_congr_childTys childTys₁ childTys₂
                  { C with projs := C.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) } hC]
            dsimp only
            rw [hwrap]
            exact ihC _ fun D hD => hl D (.tail _ hD)
        · exact ihC _ fun D hD => hl D (.tail _ hD)
    have h1 := hfold absList ρ hct
    exact Eq.trans (congrArg _ h1) (ih _ _ fun C hC cid hcid => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hC
      exact hct B hB cid hcid)

private theorem applyProjLinksNestedITree_congr_childTys {E : LeanDev.ITree.Effect}
    (childTys₁ childTys₂ : AbsId → List DataTy) (absList : List RegionAbs)
    (outTable : List ((SlotKey × DataTy) × DataVal)) (links : List ProjReleaseLink) (ρ : SemEnv E)
    (hct : ∀ C ∈ absList, ∀ cid ∈ C.waitsOn, childTys₁ cid = childTys₂ cid) :
    applyProjLinksNestedITree childTys₁ absList outTable links ρ =
      applyProjLinksNestedITree childTys₂ absList outTable links ρ := by
  induction links generalizing ρ with
  | nil => rfl
  | cons link rest ih =>
    dsimp only [applyProjLinksNestedITree]
    cases hb : ρ.getBack link.ancId with
    | none => rfl
    | some backAnc =>
      cases hf : absList.find? (fun B => B.absId == link.ancId) with
      | none => exact ih _
      | some B =>
        have hB : B ∈ absList := List.mem_of_find?_eq_some hf
        simp only [RegionAbs.childOutSlotData_congr_childTys childTys₁ childTys₂ B (hct B hB)]
        exact ih _

private theorem applyChildOutsITree_congr_childTys {E : LeanDev.ITree.Effect}
    (childId : AbsId) (childOuts : List DataVal) (childTys₁ childTys₂ : AbsId → List DataTy)
    (absList : List RegionAbs) (ρ : SemEnv E)
    (hct : ∀ C ∈ absList, ∀ cid ∈ C.waitsOn, childTys₁ cid = childTys₂ cid) :
    applyChildOutsITree childId childOuts childTys₁ absList ρ =
      applyChildOutsITree childId childOuts childTys₂ absList ρ := by
  induction absList generalizing ρ with
  | nil => rfl
  | cons C rest ih =>
    dsimp only [applyChildOutsITree]
    have hC := hct C (.head _)
    have h1 : RegionAbs.allInSlotData childTys₁ C = RegionAbs.allInSlotData childTys₂ C := by
      dsimp only [RegionAbs.allInSlotData]
      rw [RegionAbs.childOutSlotData_congr_childTys childTys₁ childTys₂ C hC]
    have h2 : RegionAbs.allInSlotData childTys₁ (C.removeWaitsOn childId) =
        RegionAbs.allInSlotData childTys₂ (C.removeWaitsOn childId) := by
      dsimp only [RegionAbs.allInSlotData]
      rw [RegionAbs.childOutSlotData_congr_childTys childTys₁ childTys₂ (C.removeWaitsOn childId)
        (fun cid hcid => hC cid (List.mem_filter.mp hcid).1)]
    simp only [h1, h2]
    exact ih _ fun D hD => hct D (.tail _ hD)

private theorem State.childTysOf_eq_of_mem {Ω : State} (hnd : (Ω.abs.map RegionAbs.absId).Nodup)
    {B : RegionAbs} (hB : B ∈ Ω.abs) : Ω.childTysOf B.absId = B.childOutTys := by
  dsimp only [State.childTysOf, State.findAbs?]
  cases hf : Ω.abs.find? (fun C => C.absId == B.absId) with
  | none =>
    exact False.elim (by simpa using List.find?_eq_none.mp hf B hB)
  | some C =>
    have hC := List.mem_of_find?_eq_some hf
    have hid : C.absId = B.absId := beq_iff_eq.mp (List.find?_some (p := fun D : RegionAbs => D.absId == B.absId) hf)
    rw [abs_eq_of_nodup hnd hC hB hid]

private theorem extraInsEval_perm {ctx : NestedResCtx GF}
    {xs ys : List (AbsId × (List DataVal → IProp GF))}
    {inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    (hp : xs.Perm ys) :
    extraInsEval (GF := GF) ctx xs inTable ⊣⊢ extraInsEval ctx ys inTable := by
  induction hp with
  | nil => exact .rfl
  | cons _ _ ih =>
    dsimp only [extraInsEval, List.foldr_cons]; exact BI.sep_congr_right ih
  | swap _ _ _ =>
    dsimp only [extraInsEval, List.foldr_cons]; exact BI.sep_left_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem bigSepL_perm {α : Type _} (f : α → IProp GF) :
    ∀ {xs ys : List α}, xs.Perm ys → ([∗list] x ∈ xs, f x) ⊣⊢ ([∗list] x ∈ ys, f x)
  | _, _, .nil => .rfl
  | _, _, .cons _ h => BI.sep_congr_right (bigSepL_perm f h)
  | _, _, .swap _ _ _ => BI.sep_left_comm
  | _, _, .trans h₁ h₂ => (bigSepL_perm f h₁).trans (bigSepL_perm f h₂)

private theorem list_perm_filter_split {α : Type _} (p : α → Bool) :
    ∀ xs : List α, xs.Perm (xs.filter p ++ xs.filter (fun x => !p x))
  | [] => .nil
  | x :: xs => by
    cases hx : p x <;> simp only [List.filter_cons, hx, Bool.not_true, Bool.not_false, ↓reduceIte]
    · exact (List.Perm.cons x (list_perm_filter_split p xs)).trans List.perm_middle.symm
    · exact .cons x (list_perm_filter_split p xs)

private theorem split_prodEdges_by_abs {childId : AbsId} {childVals : List DataVal} :
    ∀ (rem : List RegionAbs) (prodEs : List (HandoffEdge GF)),
      (rem.map RegionAbs.absId).Nodup →
      (∀ e ∈ prodEs, e.prodId = childId ∧ ∃ C ∈ rem, C.absId = e.consId) →
      ([∗list] e ∈ prodEs, e.pred childVals) ⊢
        [∗list] C ∈ rem, [∗list] e ∈ (prodEs.filter fun e => e.consId == C.absId), e.pred childVals
  | [], prodEs, _, hdom => by
    cases prodEs with
    | nil => exact .rfl
    | cons e _ => obtain ⟨_, C, hC, _⟩ := hdom e (.head _); cases hC
  | C :: rest, prodEs, hnd, hdom => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hperm : prodEs.Perm
        ((prodEs.filter fun e => e.consId == C.absId) ++ (prodEs.filter fun e => !(e.consId == C.absId))) :=
      list_perm_filter_split (fun e => e.consId == C.absId) prodEs
    have hdom_rest : ∀ e ∈ prodEs.filter (fun e => !(e.consId == C.absId)),
        e.prodId = childId ∧ ∃ D ∈ rest, D.absId = e.consId := by
      intro e he
      rw [List.mem_filter] at he
      obtain ⟨hp, D, hD, hDeq⟩ := hdom e he.1
      rcases List.mem_cons.mp hD with rfl | hD'
      · simp [hDeq] at he
      · exact ⟨hp, D, hD', hDeq⟩
    have hfilt_rest : ∀ D ∈ rest,
        (prodEs.filter fun e => e.consId == D.absId) =
          ((prodEs.filter fun e => !(e.consId == C.absId)).filter fun e => e.consId == D.absId) := by
      intro D hD; rw [List.filter_filter]
      refine List.filter_congr fun e _ => ?_
      cases h1 : (e.consId == D.absId)
      · simp
      · have hne : C.absId ≠ D.absId := fun heq => hnd.1 ⟨D, hD, heq.symm⟩
        rw [beq_iff_eq] at h1; simp [h1, hne.symm]
    iintro H
    icases (bigSepL_perm (fun e : HandoffEdge GF => e.pred childVals) hperm).mp.trans
        (BI.BigSepL.bigSepL_append).mp $$ H with ⟨HC, Hrest⟩
    iapply (BI.BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [HC]; · iexact HC
    have Hih := @split_prodEdges_by_abs _ childId childVals rest (prodEs.filter fun e => !(e.consId == C.absId)) hnd.2 hdom_rest
    ihave Hout := Hih $$ Hrest
    ihave Hfinal := (BI.BigSepL.bigSepL_mono (PROP := IProp GF) (l := rest) fun {k D} hk => by
      rw [← hfilt_rest D (List.mem_of_getElem? hk)]) $$ Hout
    iexact Hfinal

private theorem distribute_remAbs_by_waitsOn {ctx : NestedResCtx GF} {childId : AbsId}
    {childVals : List DataVal} :
    ∀ (rem : List RegionAbs),
      ⌜(∀ vs, ctx.remAbs childId vs ⊢ ctx.remAbs childId vs ∗ ctx.remAbs childId vs) ∨
        (rem.countP fun C => C.waitsOn.contains childId) ≤ 1⌝ -∗
      ctx.remAbs childId childVals -∗
      [∗list] C ∈ rem, if C.waitsOn.contains childId then ctx.remAbs childId childVals else iprop(emp)
  | [] => by iintro _ _; iapply (BI.BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; ipureintro; trivial
  | C :: rest => by
    iintro %hremAbs Hrem
    iapply (BI.BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    cases hc : C.waitsOn.contains childId <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · isplitl []; · ipureintro; trivial
      have hsub : (∀ vs, ctx.remAbs childId vs ⊢ ctx.remAbs childId vs ∗ ctx.remAbs childId vs) ∨
          (rest.countP fun D => D.waitsOn.contains childId) ≤ 1 :=
        hremAbs.elim .inl fun h => .inr (by
          simp only [List.countP_cons, hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h; exact h)
      iapply distribute_remAbs_by_waitsOn $$ %hsub Hrem
    · rcases hremAbs with hdup | hcnt
      · ihave ⟨H1, H2⟩ := (hdup childVals) $$ Hrem
        isplitl [H1]; · iexact H1
        iapply distribute_remAbs_by_waitsOn $$ %(.inl hdup) H2
      · have hzero : (rest.countP fun D => D.waitsOn.contains childId) = 0 := by
          simp only [List.countP_cons, hc, ↓reduceIte] at hcnt; omega
        isplitl [Hrem]; · iexact Hrem
        have hfalse : ∀ D ∈ rest, D.waitsOn.contains childId = Bool.false := fun D hD => by
          rw [List.countP_eq_zero] at hzero
          exact Bool.eq_false_iff.mpr (hzero D hD)
        iapply (BI.BigSepL.bigSepL_mono (PROP := IProp GF) (l := rest) (Φ := fun _ _ => iprop(emp)) fun {k D} hk => by
          rw [hfalse D (List.mem_of_getElem? hk)]; exact .rfl)
        iapply (BI.BigSepL.bigSepL_emp (PROP := IProp GF) (l := rest)).mpr
        ipureintro; trivial

private theorem mapIdx_childOut_nodup_local (childTys : AbsId → List DataTy) (cid : AbsId) :
    ((childTys cid).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut cid i, dty)).Nodup := by
  have h := childOutSlotData_nodup (A := { absId := 0, regions := [], vals := [], projs := [], waitsOn := [cid] })
    childTys (by simp)
  simpa [LLBCSharp.RegionAbs.childOutSlotData] using h

private theorem absChildOutInputs_split_remove {ctx : NestedResCtx GF} {childId : AbsId}
    {childOuts : List DataVal}
    (hlen : childOuts.length = (ctx.childTys childId).length)
    {appliedExtra : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    (happ : appliedExtra = ((ctx.childTys childId).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut childId i, dty)).zip childOuts) :
    ∀ {cids : List AbsId} {remSlots : List (LLBCSharp.SlotKey × DataTy)} {remIns : List DataVal},
      cids.Nodup →
      childId ∈ cids →
      remSlots.Nodup →
      remIns.length = remSlots.length →
      (∀ e ∈ remSlots, ∀ i, e.1 ≠ LLBCSharp.SlotKey.childOut childId i) →
      (∀ cid ∈ cids, cid ≠ childId →
        ((ctx.childTys cid).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut cid i, dty)).Sublist remSlots) →
      absChildOutInputs ctx cids
        ((cids.flatMap (fun cid => (ctx.childTys cid).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut cid i, dty))).map
          (lookupSlotDataVal (appliedExtra ++ remSlots.zip remIns))) ⊣⊢
        ctx.remAbs childId childOuts ∗
        absChildOutInputs ctx (cids.filter (· != childId))
          (((cids.filter (· != childId)).flatMap (fun cid => (ctx.childTys cid).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut cid i, dty))).map
            (lookupSlotDataVal (remSlots.zip remIns)))
  | [], _, _, _, hmem, _, _, _, _ => by cases hmem
  | c :: cs, remSlots, remIns, hnd, hmem, hnd_rem, hlen_rem, hno_cid, hsub => by
    rw [List.nodup_cons] at hnd
    have hnd_app : ((ctx.childTys childId).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut childId i, dty)).Nodup :=
      mapIdx_childOut_nodup_local ctx.childTys childId
    have hself_vals : ((ctx.childTys childId).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut childId i, dty)).map
          (lookupSlotDataVal (appliedExtra ++ remSlots.zip remIns)) = childOuts := by
      rw [happ]
      exact map_lookupSlotDataVal_pfx_zip_append [] _ _ (remSlots.zip remIns) (fun _ _ _ hq => nomatch hq) hnd_app (by simp [hlen])
    by_cases hcc : c = childId
    · subst c
      have hfilt_cs : cs.filter (· != childId) = cs :=
        List.filter_eq_self.mpr fun a ha => bne_iff_ne.mpr (fun he => hnd.1 (he ▸ ha))
      have hrest_vals : (cs.flatMap (fun cid => (ctx.childTys cid).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut cid i, dty))).map
            (lookupSlotDataVal (appliedExtra ++ remSlots.zip remIns)) =
          (cs.flatMap (fun cid => (ctx.childTys cid).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut cid i, dty))).map
            (lookupSlotDataVal (remSlots.zip remIns)) := by
        refine List.map_congr_left fun p hp => ?_
        rw [List.mem_flatMap] at hp; obtain ⟨cid, hcid, hpm⟩ := hp
        obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hpm
        refine lookupSlotDataVal_append_left appliedExtra (remSlots.zip remIns) _ fun e he heq => ?_
        rw [happ] at he
        have he1 := (List.of_mem_zip he).1
        obtain ⟨j, _, hj⟩ := List.mem_mapIdx.mp he1
        have heq1 := (congrArg Prod.fst hj).trans (congrArg Prod.fst heq)
        exact hnd.1 ((LLBCSharp.SlotKey.childOut.inj heq1).1 ▸ hcid)
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        List.flatMap_cons, List.map_append, hself_vals, hrest_vals]
      rw [hfilt_cs]
      dsimp only [absChildOutInputs]
      have htake_c : (childOuts ++ (cs.flatMap fun cid => (ctx.childTys cid).mapIdx
          fun i dty => (LLBCSharp.SlotKey.childOut cid i, dty)).map (lookupSlotDataVal (remSlots.zip remIns))).take
          (ctx.childTys childId).length = childOuts :=
        List.take_append_of_le_length (by omega) |>.trans (List.take_of_length_le (by omega))
      have hdrop_c : (childOuts ++ (cs.flatMap fun cid => (ctx.childTys cid).mapIdx
          fun i dty => (LLBCSharp.SlotKey.childOut cid i, dty)).map (lookupSlotDataVal (remSlots.zip remIns))).drop
          (ctx.childTys childId).length =
          (cs.flatMap fun cid => (ctx.childTys cid).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut cid i, dty)).map
            (lookupSlotDataVal (remSlots.zip remIns)) :=
        List.drop_append_of_le_length (by omega) |>.trans (by simp [hlen])
      have hle_c : (ctx.childTys childId).length ≤
          (childOuts ++ (cs.flatMap fun cid => (ctx.childTys cid).mapIdx
            fun i dty => (LLBCSharp.SlotKey.childOut cid i, dty)).map (lookupSlotDataVal (remSlots.zip remIns))).length := by
        simp [hlen]
      simp only [hle_c, ↓reduceIte]
      rw [htake_c, hdrop_c]; exact .rfl
    · have hmem_cs : childId ∈ cs := (List.mem_cons.mp hmem).elim (fun h => absurd h.symm hcc) id
      have hc_vals_eq : ((ctx.childTys c).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut c i, dty)).map
            (lookupSlotDataVal (appliedExtra ++ remSlots.zip remIns)) =
          ((ctx.childTys c).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut c i, dty)).map
            (lookupSlotDataVal (remSlots.zip remIns)) := by
        refine List.map_congr_left fun p hp => ?_
        obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hp
        refine lookupSlotDataVal_append_left appliedExtra (remSlots.zip remIns) _ fun e he heq => ?_
        rw [happ] at he
        obtain ⟨j, _, hj⟩ := List.mem_mapIdx.mp (List.of_mem_zip he).1
        exact hcc (LLBCSharp.SlotKey.childOut.inj ((congrArg Prod.fst hj).trans (congrArg Prod.fst heq))).1.symm
      have hlen_c_map : (((ctx.childTys c).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut c i, dty)).map
            (lookupSlotDataVal (remSlots.zip remIns))).length = (ctx.childTys c).length := by simp
      have hih := absChildOutInputs_split_remove hlen happ hnd.2 hmem_cs hnd_rem hlen_rem hno_cid
        (fun cid hcid hne => hsub cid (.tail _ hcid) hne)
      simp only [List.filter_cons, bne_iff_ne.mpr hcc, ↓reduceIte, List.flatMap_cons, List.map_append, hc_vals_eq]
      dsimp only [absChildOutInputs]
      have hle_lhs : (ctx.childTys c).length ≤
          (((ctx.childTys c).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut c i, dty)).map
              (lookupSlotDataVal (remSlots.zip remIns)) ++
            (cs.flatMap fun cid => (ctx.childTys cid).mapIdx
              fun i dty => (LLBCSharp.SlotKey.childOut cid i, dty)).map
              (lookupSlotDataVal (appliedExtra ++ remSlots.zip remIns))).length := by simp
      have hle_rhs : (ctx.childTys c).length ≤
          (((ctx.childTys c).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut c i, dty)).map
              (lookupSlotDataVal (remSlots.zip remIns)) ++
            ((cs.filter (· != childId)).flatMap fun cid => (ctx.childTys cid).mapIdx
              fun i dty => (LLBCSharp.SlotKey.childOut cid i, dty)).map
              (lookupSlotDataVal (remSlots.zip remIns))).length := by simp
      simp only [hle_lhs, hle_rhs, ↓reduceIte]
      rw [List.take_append_of_le_length (Nat.le_of_eq hlen_c_map.symm),
        List.take_of_length_le (Nat.le_of_eq hlen_c_map),
        List.drop_append_of_le_length (Nat.le_of_eq hlen_c_map.symm),
        List.drop_of_length_le (Nat.le_of_eq hlen_c_map), List.nil_append,
        List.take_append_of_le_length (Nat.le_of_eq hlen_c_map.symm),
        List.take_of_length_le (Nat.le_of_eq hlen_c_map),
        List.drop_append_of_le_length (Nat.le_of_eq hlen_c_map.symm),
        List.drop_of_length_le (Nat.le_of_eq hlen_c_map), List.nil_append]
      exact (BI.sep_congr_right hih).trans BI.sep_left_comm

private theorem partialApplyChildOut_childTable_eq {childTys : AbsId → List DataTy}
    {C : RegionAbs} {childId : AbsId} {childVals : List DataVal}
    (hwaits_nd : C.waitsOn.Nodup) (hmem : childId ∈ C.waitsOn)
    (hlen : childVals.length = (childTys childId).length) :
    ((C.allInSlotData childTys).filter (fun (k, _) => match k with | .childOut cid _ => cid == childId | _ => false)).map
        (fun (k, dty) =>
          ((k, dty), match k with | .childOut _ idx => childVals[idx]?.getD (defaultValOfDataTy dty) | _ => defaultValOfDataTy dty)) =
      ((childTys childId).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut childId i, dty)).zip childVals := by
  have hf_in : C.inSlotData.filter (fun (k, _) => match k with | .childOut cid _ => cid == childId | _ => false) = [] := by
    rw [List.filter_eq_nil_iff]; intro ⟨k, d⟩ hk
    rcases mem_inSlotData_slotKey hk with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  have hf_pend : C.pendingProjLoansData.filter (fun (k, _) => match k with | .childOut cid _ => cid == childId | _ => false) = [] := by
    rw [List.filter_eq_nil_iff]; intro ⟨k, d⟩ hk
    obtain ⟨_, _, rfl⟩ := mem_pendingProjLoansData_slotKey hk; simp
  have hf_ch : (C.childOutSlotData childTys).filter (fun (k, _) => match k with | .childOut cid _ => cid == childId | _ => false) =
      (childTys childId).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut childId i, dty) := by
    dsimp only [LLBCSharp.RegionAbs.childOutSlotData]
    suffices hgen : ∀ l : List AbsId, l.Nodup → childId ∈ l →
        (l.flatMap fun cid => (childTys cid).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut cid i, dty)).filter
          (fun (k, _) => match k with | .childOut cid _ => cid == childId | _ => false) =
          (childTys childId).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut childId i, dty) from
      hgen C.waitsOn hwaits_nd hmem
    intro l hnd_l hmem_l
    induction l with
    | nil => cases hmem_l
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd_l
      rw [List.flatMap_cons, List.filter_append]
      by_cases ha : a = childId
      · rcases ha with rfl
        have hf_a : ((childTys a).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut a i, dty)).filter
            (fun (k, _) => match k with | .childOut cid _ => cid == a | _ => false) =
            (childTys a).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut a i, dty) :=
          List.filter_eq_self.mpr fun p hp => by obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hp; simp
        have hf_tl : (tl.flatMap fun cid => (childTys cid).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut cid i, dty)).filter
            (fun (k, _) => match k with | .childOut cid _ => cid == a | _ => false) = [] := by
          rw [List.filter_eq_nil_iff]; intro p hp
          rw [List.mem_flatMap] at hp; obtain ⟨cid, hcid, hpm⟩ := hp
          obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hpm
          have hne : cid ≠ a := fun he => hnd_l.1 (he ▸ hcid)
          simp [beq_false_of_ne hne]
        rw [hf_a, hf_tl, List.append_nil]
      · have hf_a : ((childTys a).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut a i, dty)).filter
            (fun (k, _) => match k with | .childOut cid _ => cid == childId | _ => false) = [] := by
          rw [List.filter_eq_nil_iff]; intro p hp
          obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hp; simp [beq_false_of_ne ha]
        rw [hf_a, List.nil_append]
        exact ih hnd_l.2 ((List.mem_cons.mp hmem_l).elim (fun h => absurd h.symm ha) id)
  dsimp only [LLBCSharp.RegionAbs.allInSlotData]
  rw [List.filter_append, List.filter_append, hf_in, hf_pend, hf_ch, List.nil_append, List.nil_append]
  refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
  have hi' : i < (childTys childId).length := by simpa using hi
  simp [List.getElem_mapIdx, hi', hlen]

private theorem applyChildOutsNested_list_loop {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {edges edges' : List (HandoffEdge GF)}
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ctx : NestedResCtx GF} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {childId : AbsId} {childVals : List DataVal}
    (hedges' : edges' = edges.filter (fun e => e.prodId != childId))
    (hlen_child : childVals.length = (ctx.childTys childId).length) :
    ∀ (rem : List RegionAbs) (ρ_cur : SemEnv Eff),
      (rem.map RegionAbs.absId).Nodup →
      (∀ B ∈ rem, (ρ_cur.getBack B.absId).isSome = Bool.true) →
      (∀ B ∈ rem, B.inSlotData.Nodup ∧ B.pendingProjLoansData.Nodup ∧ B.waitsOn.Nodup) →
      (∀ B ∈ rem, B.absId ≠ childId) →
      (∀ e ∈ edges, ∀ B ∈ rem, e.consId = B.absId → e.prodId ∈ B.waitsOn) →
      OwnAbsListNested (GF := GF) γt M L S S_sym ρ_cur ctx fracsAbsReq fracsAbsOut rem
        (edgesExtraOuts edges) (edgesExtraIns edges) -∗
      ([∗list] C ∈ rem,
        (if C.waitsOn.contains childId then ctx.remAbs childId childVals else iprop(emp)) ∗
        ([∗list] e ∈ ((edges.filter fun e => e.prodId == childId).filter fun e => e.consId == C.absId),
          e.pred childVals)) -∗
      OwnAbsListNested γt M L S S_sym
        (applyChildOutsITree childId childVals ctx.childTys rem ρ_cur)
        ctx fracsAbsReq fracsAbsOut
        (rem.map (RegionAbs.removeWaitsOn childId))
        (edgesExtraOuts edges') (edgesExtraIns edges')
  | [], ρ_cur, _, _, _, _, _ => by
    iintro _ _
    rw [List.map_nil]
    dsimp only [OwnAbsListNested, applyChildOutsITree]
    iapply (BI.BigSepL.bigSepL_nil (PROP := IProp GF)).mpr
    ipureintro; trivial
  | C :: rest, ρ_cur, hnd, hbacks, hnd_in, hno_c, hcons_mem => by
    rw [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hno_C : C.absId ≠ childId := hno_c C (.head _)
    have houts_C : edgesExtraOuts edges' C.absId = edgesExtraOuts edges C.absId := by
      dsimp only [edgesExtraOuts]; rw [hedges', List.filter_filter]
      congr 1; refine List.filter_congr fun e _ => ?_
      cases heq : (e.prodId == C.absId)
      · simp
      · simp [beq_iff_eq.mp heq, bne_iff_ne.mpr hno_C]
    iintro Habs Hextra
    irevert Habs; dsimp only [OwnAbsListNested]; iintro Habs
    icases (BI.BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Habs with ⟨HC, Hrest⟩
    ihave Hrest_w : OwnAbsListNested (GF := GF) γt M L S S_sym ρ_cur ctx fracsAbsReq fracsAbsOut rest
        (edgesExtraOuts edges) (edgesExtraIns edges) $$ [Hrest]
    · dsimp only [OwnAbsListNested]; iexact Hrest
    icases (BI.BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hextra with ⟨⟨Hrem_C, Hprod_C⟩, Hextra_rest⟩
    dsimp only [applyChildOutsITree]
    cases hcw : C.waitsOn.contains childId
    · have hnot_mem : childId ∉ C.waitsOn := fun hm => by simp at hcw; exact hcw hm
      have hC_eq : C.removeWaitsOn childId = C := RegionAbs.removeWaitsOn_of_not_mem hnot_mem
      have hins_C : edgesExtraIns edges' C.absId = edgesExtraIns edges C.absId := by
        dsimp only [edgesExtraIns]; rw [hedges', List.filter_filter]
        congr 1; refine List.filter_congr fun e he => ?_
        cases hc_id : (e.consId == C.absId)
        · simp
        · have hw := hcons_mem e he C (.head _) (beq_iff_eq.mp hc_id)
          have hne : e.prodId ≠ childId := fun hpe => hnot_mem (hpe ▸ hw)
          simp [bne_iff_ne.mpr hne]
      have hback_C : (applyChildOutsITree childId childVals ctx.childTys rest ρ_cur).getBack C.absId = ρ_cur.getBack C.absId :=
        applyChildOutsITree_getBack_not_mem childId childVals ctx.childTys rest ρ_cur
          fun B hB heq => hnd.1 ⟨B, hB, heq⟩
      ihave HC' : OwnAbsEntryNested (GF := GF) γt M L S S_sym
          (applyChildOutsITree childId childVals ctx.childTys rest ρ_cur) ctx
          (fracsAbsReq C.absId) (fracsAbsOut C.absId) (C.removeWaitsOn childId)
          (edgesExtraOuts edges' C.absId) (edgesExtraIns edges' C.absId) $$ [HC]
      · rw [hC_eq, houts_C, hins_C]
        iapply (OwnAbsEntryNested.congr_env hback_C) $$ HC
      ihave Hrest' := applyChildOutsNested_list_loop hedges' hlen_child rest ρ_cur hnd.2
          (fun B hB => hbacks B (.tail _ hB)) (fun B hB => hnd_in B (.tail _ hB))
          (fun B hB => hno_c B (.tail _ hB)) (fun e he B hB => hcons_mem e he B (.tail _ hB))
          $$ Hrest_w Hextra_rest
      dsimp only [OwnAbsListNested]; simp only [List.map_cons]
      iapply (BI.BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [HC']
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (C.removeWaitsOn childId).absId = C.absId from rfl]
        iexact HC'
      · simp only [Bool.false_eq_true, ↓reduceIte]
        iexact Hrest'
    · cases hbC : ρ_cur.getBack C.absId with
      | none =>
        have hsb := hbacks C (.head _); rw [hbC] at hsb; cases hsb
      | some backC =>
        let C_after := C.removeWaitsOn childId
        let ρ₁ := ρ_cur.setBack C.absId (BackClosure.partialApplyChildOut childId childVals
          (C.allInSlotData ctx.childTys) (C_after.allInSlotData ctx.childTys) backC)
        let prodC := (edges.filter fun e => e.prodId == childId).filter fun e => e.consId == C.absId
        let appliedExtra := ((ctx.childTys childId).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut childId i, dty)).zip childVals
        have hmem_w : childId ∈ C.waitsOn := List.contains_iff_mem.mp hcw
        have hnd_C := hnd_in C (.head _)
        have hnd_after_w : C_after.waitsOn.Nodup := hnd_C.2.2.sublist List.filter_sublist
        have hnd_after_all : (C_after.allInSlotData ctx.childTys).Nodup :=
          allInSlotData_nodup ctx.childTys hnd_C.1 hnd_C.2.1 hnd_after_w
        have hnd_C_all : (C.allInSlotData ctx.childTys).Nodup :=
          allInSlotData_nodup ctx.childTys hnd_C.1 hnd_C.2.1 hnd_C.2.2
        have hnd_app : ((ctx.childTys childId).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut childId i, dty)).Nodup :=
          mapIdx_childOut_nodup_local ctx.childTys childId
        have hnot_w_after : childId ∉ C_after.waitsOn := fun hm => by
          simp [C_after, LLBCSharp.RegionAbs.removeWaitsOn, List.mem_filter] at hm
        have hno_cid_after : ∀ s ∈ C_after.allInSlotData ctx.childTys, ∀ i,
            s.1 ≠ LLBCSharp.SlotKey.childOut childId i := by
          intro s hs i heq
          dsimp only [LLBCSharp.RegionAbs.allInSlotData] at hs
          rcases List.mem_append.mp hs with h1 | h3
          · rcases List.mem_append.mp h1 with h1a | h2a
            · rcases mem_inSlotData_slotKey h1a with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h ▸ heq
            · obtain ⟨_, _, h⟩ := mem_pendingProjLoansData_slotKey h2a; cases h ▸ heq
          · rw [LLBCSharp.RegionAbs.childOutSlotData, List.mem_flatMap] at h3
            obtain ⟨cid, hcid, hpm⟩ := h3
            obtain ⟨j, _, rfl⟩ := List.mem_mapIdx.mp hpm
            exact hnot_w_after ((LLBCSharp.SlotKey.childOut.inj heq).1 ▸ hcid)
        have hsub_rem : ∀ cid ∈ C.waitsOn, cid ≠ childId →
            ((ctx.childTys cid).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut cid i, dty)).Sublist
              (C_after.allInSlotData ctx.childTys) := by
          intro cid hcid hne
          have hmem_a : cid ∈ C_after.waitsOn := List.mem_filter.mpr ⟨hcid, bne_iff_ne.mpr hne⟩
          refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
          dsimp only [LLBCSharp.RegionAbs.childOutSlotData]
          suffices hgen : ∀ ws : List AbsId, cid ∈ ws →
              ((ctx.childTys cid).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut cid i, dty)).Sublist
                (ws.flatMap fun cid' => (ctx.childTys cid').mapIdx fun i dty => (LLBCSharp.SlotKey.childOut cid' i, dty)) from
            hgen C_after.waitsOn hmem_a
          intro ws hws
          induction ws with
          | nil => cases hws
          | cons w ws ihw =>
            rw [List.flatMap_cons]
            rcases List.mem_cons.mp hws with rfl | htl
            · exact List.sublist_append_left _ _
            · exact List.Sublist.trans (ihw htl) (List.sublist_append_right _ _)
        have hperm_ins : (edgesExtraIns edges C.absId).Perm
            (edgesExtraIns edges' C.absId ++ prodC.map fun e => (e.prodId, e.pred)) := by
          dsimp only [edgesExtraIns, prodC]; rw [hedges']
          have hp := list_perm_filter_split (fun e : HandoffEdge GF => e.prodId != childId)
            (edges.filter fun e => e.consId == C.absId)
          have hf1 : (edges.filter fun e => e.consId == C.absId).filter (fun e => e.prodId != childId) =
              (edges.filter fun e => e.prodId != childId).filter fun e => e.consId == C.absId := by
            rw [List.filter_filter, List.filter_filter]
            refine List.filter_congr fun e _ => Bool.and_comm _ _
          have hf2 : (edges.filter fun e => e.consId == C.absId).filter (fun e => !(e.prodId != childId)) =
              (edges.filter fun e => e.prodId == childId).filter fun e => e.consId == C.absId := by
            rw [List.filter_filter, List.filter_filter]
            refine List.filter_congr fun e _ => by
              cases h1 : (e.prodId == childId) <;> cases h2 : (e.consId == C.absId) <;> simp_all [bne]
          rw [hf1, hf2] at hp
          simpa [List.map_append] using hp.map (fun e => (e.prodId, e.pred))
        have hct_eq := partialApplyChildOut_childTable_eq (childTys := ctx.childTys) hnd_C.2.2 hmem_w hlen_child
        irevert Hrem_C; simp only [↓reduceIte]; iintro Hrem_C
        ihave HC_after : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ₁ ctx (fracsAbsReq C.absId) (fracsAbsOut C.absId)
            C_after (edgesExtraOuts edges' C.absId) (edgesExtraIns edges' C.absId) $$ [HC Hrem_C Hprod_C]
        · rw [houts_C]
          iapply (OwnAbsEntryNested.transform_waitsOn (A := C) (A_new := C_after)
            (extraIn := edgesExtraIns edges C.absId) (extraIn_new := edgesExtraIns edges' C.absId)
            appliedExtra iprop(ctx.remAbs childId childVals ∗ [∗list] e ∈ prodC, e.pred childVals)
            ⟨rfl, rfl, rfl⟩ (fun aid haid => (List.mem_filter.mp haid).1)
            (fun e he aid haid i heq => by
              have he1 := (List.of_mem_zip he).1
              obtain ⟨j, _, hj⟩ := List.mem_mapIdx.mp he1
              have hc_eq := (LLBCSharp.SlotKey.childOut.inj ((congrArg Prod.fst hj).trans heq)).1
              exact absurd hc_eq.symm (bne_iff_ne.mp (List.mem_filter.mp haid).2))
            (fun p hp => by
              dsimp only [edgesExtraIns] at hp
              obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
              rw [hedges', List.mem_filter, List.mem_filter] at he
              have hw := hcons_mem e he.1.1 C (.head _) (beq_iff_eq.mp he.2)
              exact List.mem_filter.mpr ⟨hw, he.1.2⟩)
            (fun v_back hvb => by
              have hvb_eq : v_back = backC := Option.some.inj (hvb.symm.trans hbC)
              subst hvb_eq
              refine ⟨BackClosure.partialApplyChildOut childId childVals
                  (C.allInSlotData ctx.childTys) (C_after.allInSlotData ctx.childTys) v_back,
                by simp [ρ₁, SemEnv.getBack_setBack], ?_, ?_⟩
              · iintro _
                dsimp only [absChildOutShrInputs]; ipureintro; trivial
              · intro remIns hlen_rem appliedTable hdisj
                let remTable := (C_after.allInSlotData ctx.childTys).zip remIns
                let origIns := (C.allInSlotData ctx.childTys).map (lookupSlotDataVal (appliedExtra ++ remTable))
                have hback_eq : BackClosure.partialApplyChildOut childId childVals
                    (C.allInSlotData ctx.childTys) (C_after.allInSlotData ctx.childTys) v_back remIns =
                    v_back origIns := by
                  dsimp only [BackClosure.partialApplyChildOut, origIns]
                  erw [hct_eq]
                have hmap_rem : (C_after.allInSlotData ctx.childTys).map (lookupSlotDataVal (appliedExtra ++ remTable)) = remIns := by
                  have h1 : (C_after.allInSlotData ctx.childTys).map (lookupSlotDataVal (appliedExtra ++ remTable)) =
                      (C_after.allInSlotData ctx.childTys).map (lookupSlotDataVal remTable) := by
                    refine List.map_congr_left fun s hs => lookupSlotDataVal_append_left appliedExtra remTable s ?_
                    intro e he heq
                    obtain ⟨j, _, hj⟩ := List.mem_mapIdx.mp (List.of_mem_zip he).1
                    exact hno_cid_after s hs j ((congrArg Prod.fst hj).trans (congrArg Prod.fst heq)).symm
                  rw [h1]
                  have h2 := map_lookupSlotDataVal_pfx_zip_append [] (C_after.allInSlotData ctx.childTys) remIns []
                    (fun _ _ _ hq => nomatch hq) hnd_after_all hlen_rem
                  simpa [remTable] using h2
                have hpfx_eq : origIns.take (C.inSlotData.length + C.pendingProjLoansData.length) =
                    remIns.take (C_after.inSlotData.length + C_after.pendingProjLoansData.length) := by
                  have hpre_eq : C_after.inSlotData = C.inSlotData ∧ C_after.pendingProjLoansData = C.pendingProjLoansData :=
                    ⟨rfl, rfl⟩
                  have h1 : origIns.take (C.inSlotData.length + C.pendingProjLoansData.length) =
                      (C.inSlotData ++ C.pendingProjLoansData).map (lookupSlotDataVal (appliedExtra ++ remTable)) := by
                    dsimp only [origIns, LLBCSharp.RegionAbs.allInSlotData]
                    have hlen_p : ((C.inSlotData ++ C.pendingProjLoansData).map (lookupSlotDataVal (appliedExtra ++ remTable))).length =
                        C.inSlotData.length + C.pendingProjLoansData.length := (List.length_map _).trans List.length_append
                    rw [List.map_append, List.take_append_of_le_length (Nat.le_of_eq hlen_p.symm),
                      List.take_of_length_le (Nat.le_of_eq hlen_p)]
                  have h2 : remIns.take (C_after.inSlotData.length + C_after.pendingProjLoansData.length) =
                      (C_after.inSlotData ++ C_after.pendingProjLoansData).map (lookupSlotDataVal (appliedExtra ++ remTable)) := by
                    rw [← hmap_rem]
                    dsimp only [LLBCSharp.RegionAbs.allInSlotData]
                    have hlen_p : ((C_after.inSlotData ++ C_after.pendingProjLoansData).map (lookupSlotDataVal (appliedExtra ++ remTable))).length =
                        C_after.inSlotData.length + C_after.pendingProjLoansData.length := (List.length_map _).trans List.length_append
                    rw [List.map_append, List.take_append_of_le_length (Nat.le_of_eq hlen_p.symm),
                      List.take_of_length_le (Nat.le_of_eq hlen_p)]
                  rw [h1, h2, hpre_eq.1, hpre_eq.2]
                have htk_lm : origIns.take C.numLoansMut = remIns.take C_after.numLoansMut := by
                  change origIns.take C.numLoansMut = remIns.take C.numLoansMut
                  have hle : C.numLoansMut ≤ C.inSlotData.length + C.pendingProjLoansData.length := by
                    rw [RegionAbs.inSlotData_length]; change C.numLoansMutI ≤ _; omega
                  have h := congrArg (List.take C.numLoansMut) hpfx_eq
                  rw [List.take_take, List.take_take, Nat.min_eq_left hle] at h
                  have hle' : C.numLoansMut ≤ C_after.inSlotData.length + C_after.pendingProjLoansData.length := hle
                  rwa [Nat.min_eq_left hle'] at h
                have htk_pl : (origIns.drop C.numLoansMut).take C.projLoansData.length =
                    (remIns.drop C_after.numLoansMut).take C_after.projLoansData.length := by
                  change (origIns.drop C.numLoansMut).take C.projLoansData.length =
                    (remIns.drop C.numLoansMut).take C.projLoansData.length
                  have h := congrArg (fun xs => (xs.drop C.numLoansMut).take C.projLoansData.length) hpfx_eq
                  rw [List.drop_take, List.drop_take, List.take_take, List.take_take] at h
                  have hm1 : min C.projLoansData.length (C.inSlotData.length + C.pendingProjLoansData.length - C.numLoansMut) =
                      C.projLoansData.length := by
                    rw [RegionAbs.inSlotData_length]; change min _ (C.numLoansMutI + _ + _ - C.numLoansMutI) = _; omega
                  have hm2 : min C.projLoansData.length (C_after.inSlotData.length + C_after.pendingProjLoansData.length - C.numLoansMut) =
                      C.projLoansData.length := hm1
                  rwa [hm1, hm2] at h
                have htk_ppl : (origIns.drop C.numInSlots).take C.pendingProjLoansData.length =
                    (remIns.drop C_after.numInSlots).take C_after.pendingProjLoansData.length := by
                  change (origIns.drop C.numInSlots).take C.pendingProjLoansData.length =
                    (remIns.drop C.numInSlots).take C.pendingProjLoansData.length
                  have h := congrArg (fun xs => (xs.drop C.numInSlots).take C.pendingProjLoansData.length) hpfx_eq
                  rw [List.drop_take, List.drop_take, List.take_take, List.take_take] at h
                  have hs : C.inSlotData.length + C.pendingProjLoansData.length - C.numInSlots = C.pendingProjLoansData.length := by
                    rw [RegionAbs.numInSlots]; omega
                  have hs' : C_after.inSlotData.length + C_after.pendingProjLoansData.length - C.numInSlots =
                      C.pendingProjLoansData.length := hs
                  rw [hs, hs', Nat.min_self] at h
                  exact h
                have hlk_all : ∀ k : LLBCSharp.SlotKey × DataTy,
                    lookupSlotDataVal ((appliedTable ++ appliedExtra) ++ remTable) k =
                    lookupSlotDataVal (appliedTable ++ (C.allInSlotData ctx.childTys).zip origIns) k := by
                  intro k
                  by_cases hk_app : ∃ e ∈ appliedTable, e.1 == k
                  · obtain ⟨e, he, hbe⟩ := hk_app
                    suffices hgen : ∀ ts : List ((LLBCSharp.SlotKey × DataTy) × DataVal), e ∈ ts →
                        lookupSlotDataVal (ts ++ appliedExtra ++ remTable) k =
                        lookupSlotDataVal (ts ++ (C.allInSlotData ctx.childTys).zip origIns) k from
                      hgen appliedTable he
                    intro ts hts
                    induction ts with
                    | nil => cases hts
                    | cons x xs ihx =>
                      dsimp only [List.cons_append, lookupSlotDataVal, List.findSome?_cons]
                      cases hx : (x.1 == k)
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                        refine ihx ((List.mem_cons.mp hts).elim (fun h => ?_) id)
                        subst h; simp [hx] at hbe
                      · simp only [↓reduceIte]
                  · have hnone_app : ∀ e ∈ appliedTable, e.1 ≠ k := fun e he heq => hk_app ⟨e, he, beq_iff_eq.mpr heq⟩
                    rw [List.append_assoc, lookupSlotDataVal_append_left _ _ k hnone_app,
                      lookupSlotDataVal_append_left _ _ k hnone_app]
                    by_cases hk_in : ∃ i : Nat, ∃ hi : i < (ctx.childTys childId).length,
                        k = (LLBCSharp.SlotKey.childOut childId i, (ctx.childTys childId)[i])
                    · obtain ⟨i, hi, rfl⟩ := hk_in
                      have hmem_k : (LLBCSharp.SlotKey.childOut childId i, (ctx.childTys childId)[i]) ∈
                          C.allInSlotData ctx.childTys := by
                        dsimp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.childOutSlotData]
                        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨childId, hmem_w, ?_⟩)
                        exact List.mem_mapIdx.mpr ⟨i, hi, rfl⟩
                      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem_k
                      have hlhs : lookupSlotDataVal (appliedExtra ++ remTable)
                          (LLBCSharp.SlotKey.childOut childId i, (ctx.childTys childId)[i]) = childVals[i] := by
                        have hmap_ex := map_lookupSlotDataVal_pfx_zip_append []
                          ((ctx.childTys childId).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut childId i, dty))
                          childVals remTable (fun _ _ _ hq => nomatch hq) hnd_app (by rw [List.length_mapIdx, hlen_child])
                        have hlen_mi : i < ((ctx.childTys childId).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut childId i, dty)).length := by
                          simpa using hi
                        have hl := List.getElem_mapIdx (l := ctx.childTys childId)
                          (f := fun i dty => (LLBCSharp.SlotKey.childOut childId i, dty)) (i := i) (h := hlen_mi)
                        have hge := congrArg (fun xs => xs[i]?) hmap_ex
                        rw [List.getElem?_map, List.getElem?_eq_getElem hlen_mi, hl, Option.map_some,
                          List.getElem?_eq_getElem (by simpa [hlen_child] using hi)] at hge
                        exact Option.some.inj hge
                      have hrhs : lookupSlotDataVal ((C.allInSlotData ctx.childTys).zip origIns)
                          (LLBCSharp.SlotKey.childOut childId i, (ctx.childTys childId)[i]) = childVals[i] := by
                        have hlen_orig : (C.allInSlotData ctx.childTys).length = origIns.length := (List.length_map _).symm
                        have hzip := lookupSlotDataVal_zip_get hnd_C_all hlen_orig idx hidx
                        rw [hget] at hzip
                        rw [hzip]; dsimp only [origIns]; rw [List.getElem_map, hget]; exact hlhs
                      exact hlhs.trans hrhs.symm
                    · have hnone_ext : ∀ e ∈ appliedExtra, e.1 ≠ k := fun e he heq => by
                        obtain ⟨i, hi, hme⟩ := List.mem_mapIdx.mp (List.of_mem_zip he).1
                        exact hk_in ⟨i, hi, (hme.trans heq).symm⟩
                      rw [lookupSlotDataVal_append_left appliedExtra remTable k hnone_ext]
                      by_cases hk_c : k ∈ C_after.allInSlotData ctx.childTys
                      · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hk_c
                        have hlhs := lookupSlotDataVal_zip_get hnd_after_all hlen_rem.symm idx hidx
                        rw [hget] at hlhs
                        have hmem_c : k ∈ C.allInSlotData ctx.childTys := by
                          rcases List.mem_append.mp hk_c with h1 | h3
                          · exact List.mem_append_left _ h1
                          · refine List.mem_append_right _ ?_
                            dsimp only [LLBCSharp.RegionAbs.childOutSlotData] at h3 ⊢
                            rw [List.mem_flatMap] at h3 ⊢
                            obtain ⟨cid, hcid, hpm⟩ := h3
                            exact ⟨cid, (List.mem_filter.mp hcid).1, hpm⟩
                        obtain ⟨idx', hidx', hget'⟩ := List.mem_iff_getElem.mp hmem_c
                        have hlen_orig : (C.allInSlotData ctx.childTys).length = origIns.length := (List.length_map _).symm
                        have hrhs := lookupSlotDataVal_zip_get hnd_C_all hlen_orig idx' hidx'
                        rw [hget'] at hrhs
                        rw [hlhs, hrhs]; dsimp only [origIns]; rw [List.getElem_map, hget']
                        rw [lookupSlotDataVal_append_left appliedExtra remTable k hnone_ext, ← hget]
                        exact (lookupSlotDataVal_zip_get hnd_after_all hlen_rem.symm idx hidx).symm
                      · have hk_not_c : k ∉ C.allInSlotData ctx.childTys := fun hm => by
                          rcases List.mem_append.mp hm with h1 | h3
                          · exact hk_c (List.mem_append_left _ h1)
                          · rw [LLBCSharp.RegionAbs.childOutSlotData, List.mem_flatMap] at h3
                            obtain ⟨cid, hcid, hpm⟩ := h3
                            by_cases hcc : cid = childId
                            · subst hcc; obtain ⟨i, hi, hme⟩ := List.mem_mapIdx.mp hpm
                              exact hk_in ⟨i, hi, hme.symm⟩
                            · exact hk_c (List.mem_append_right _ (List.mem_flatMap.mpr ⟨cid,
                                List.mem_filter.mpr ⟨hcid, bne_iff_ne.mpr hcc⟩, hpm⟩))
                        have hnone_l : ∀ e ∈ remTable, e.1 ≠ k := fun e he heq =>
                          hk_c (heq ▸ (List.of_mem_zip he).1)
                        have hnone_r : ∀ e ∈ (C.allInSlotData ctx.childTys).zip origIns, e.1 ≠ k := fun e he heq =>
                          hk_not_c (heq ▸ (List.of_mem_zip he).1)
                        have hnone_def : ∀ ts : List ((LLBCSharp.SlotKey × DataTy) × DataVal),
                            (∀ e ∈ ts, e.1 ≠ k) → lookupSlotDataVal ts k = defaultValOfDataTy k.2 := by
                          intro ts hnts; induction ts with
                          | nil => rfl
                          | cons x xs ihx =>
                            have hne := beq_false_of_ne (hnts x (.head _))
                            simp only [lookupSlotDataVal, List.findSome?_cons, hne]
                            exact ihx fun e he => hnts e (.tail _ he)
                        rw [hnone_def _ hnone_l, hnone_def _ hnone_r]
                iintro ⟨Hch_after, ⟨Hrem_in, Hprod_in⟩, HexIn_after⟩
                iexists origIns
                isplitl []
                · ipureintro
                  refine ⟨by simp [origIns], htk_lm, htk_pl, htk_ppl, ?_, fun Φ_panic Ψ => ?_⟩
                  · intro ℓ τ R k _ _; dsimp only [remTable] at hlk_all; exact hlk_all (k, eraseTyData τ)
                  · rw [hback_eq]
                have horig_drop : origIns.drop (C.numInSlots + C.pendingProjLoansData.length) =
                    (C.childOutSlotData ctx.childTys).map (lookupSlotDataVal (appliedExtra ++ remTable)) := by
                  dsimp only [origIns, LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.numInSlots]
                  have hlen_p : ((C.inSlotData ++ C.pendingProjLoansData).map (lookupSlotDataVal (appliedExtra ++ remTable))).length =
                      C.inSlotData.length + C.pendingProjLoansData.length := (List.length_map _).trans List.length_append
                  rw [List.map_append, List.drop_append_of_le_length (Nat.le_of_eq hlen_p.symm),
                    ← hlen_p, List.drop_length, List.nil_append]
                have hrem_drop : remIns.drop (C_after.numInSlots + C_after.pendingProjLoansData.length) =
                    (C_after.childOutSlotData ctx.childTys).map (lookupSlotDataVal remTable) := by
                  rw [← hmap_rem]
                  dsimp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.numInSlots]
                  have hlen_p : ((C_after.inSlotData ++ C_after.pendingProjLoansData).map (lookupSlotDataVal (appliedExtra ++ remTable))).length =
                      C_after.inSlotData.length + C_after.pendingProjLoansData.length := (List.length_map _).trans List.length_append
                  rw [List.map_append, List.drop_append_of_le_length (Nat.le_of_eq hlen_p.symm),
                    ← hlen_p, List.drop_length, List.nil_append]
                  refine List.map_congr_left fun s hs => lookupSlotDataVal_append_left appliedExtra remTable s ?_
                  intro e he heq
                  obtain ⟨j, _, hj⟩ := List.mem_mapIdx.mp (List.of_mem_zip he).1
                  exact hno_cid_after s (List.mem_append_right _ hs) j ((congrArg Prod.fst hj).trans (congrArg Prod.fst heq)).symm
                rw [horig_drop]
                have hsplit_eq : absChildOutInputs ctx C.waitsOn
                    ((C.childOutSlotData ctx.childTys).map (lookupSlotDataVal (appliedExtra ++ remTable))) ⊣⊢
                    ctx.remAbs childId childVals ∗
                    absChildOutInputs ctx C_after.waitsOn
                      ((C_after.childOutSlotData ctx.childTys).map (lookupSlotDataVal remTable)) :=
                  absChildOutInputs_split_remove hlen_child rfl hnd_C.2.2 hmem_w hnd_after_all hlen_rem
                    (fun s hs i => hno_cid_after s hs i) hsub_rem
                isplitl [Hrem_in Hch_after]
                · iapply hsplit_eq.mpr
                  rw [← hrem_drop]; iframe Hrem_in Hch_after
                · iapply (extraInsEval_perm hperm_ins).mpr
                  iapply (extraInsEval_append ctx _ _ _).mpr
                  isplitl [HexIn_after]
                  · have hexIn_eq : extraInsEval ctx (edgesExtraIns edges' C.absId)
                        (appliedTable ++ (C.allInSlotData ctx.childTys).zip origIns) =
                        extraInsEval ctx (edgesExtraIns edges' C.absId)
                          ((appliedTable ++ appliedExtra) ++ remTable) :=
                      extraInsEval_congr_table ctx fun p _ => by
                        dsimp only [extractChildVals]; exact List.map_congr_left fun q _ => (hlk_all q).symm
                    dsimp only [remTable] at hexIn_eq
                    rw [hexIn_eq]
                    iexact HexIn_after
                  · have hch_vals : extractChildVals ctx.childTys childId
                        (appliedTable ++ (C.allInSlotData ctx.childTys).zip origIns) = childVals := by
                      have h1 : extractChildVals ctx.childTys childId
                          (appliedTable ++ (C.allInSlotData ctx.childTys).zip origIns) =
                          extractChildVals ctx.childTys childId ((appliedTable ++ appliedExtra) ++ remTable) := by
                        dsimp only [extractChildVals]; apply List.map_congr_left; intro q _; exact (hlk_all q).symm
                      rw [h1]
                      dsimp only [extractChildVals]
                      have h2 : ((ctx.childTys childId).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut childId i, dty)).map
                          (lookupSlotDataVal ((appliedTable ++ appliedExtra) ++ remTable)) =
                          ((ctx.childTys childId).mapIdx fun i dty => (LLBCSharp.SlotKey.childOut childId i, dty)).map
                          (lookupSlotDataVal (appliedExtra ++ remTable)) := by
                        rw [List.append_assoc]; refine List.map_congr_left fun q hq => ?_
                        obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hq
                        exact lookupSlotDataVal_append_left appliedTable _ _ fun x hx heq =>
                          hdisj x hx childId hmem_w i (congrArg Prod.fst heq)
                      rw [h2]
                      exact map_lookupSlotDataVal_pfx_zip_append [] _ _ remTable (fun _ _ _ hq => nomatch hq) hnd_app (by rw [List.length_mapIdx, hlen_child])
                    have hprod_eval : ([∗list] e ∈ prodC, e.pred childVals) ⊢
                        extraInsEval ctx (prodC.map fun e => (e.prodId, e.pred))
                          (appliedTable ++ (C.allInSlotData ctx.childTys).zip origIns) := by
                      have hprod_mem : ∀ e ∈ prodC, e.prodId = childId := fun e he =>
                        beq_iff_eq.mp (List.mem_filter.mp (List.mem_filter.mp he).1).2
                      suffices hgen : ∀ ps : List (HandoffEdge GF), (∀ e ∈ ps, e.prodId = childId) →
                          ([∗list] e ∈ ps, e.pred childVals) ⊢
                          extraInsEval ctx (ps.map fun e => (e.prodId, e.pred))
                            (appliedTable ++ (C.allInSlotData ctx.childTys).zip origIns) from
                        hgen prodC hprod_mem
                      intro ps hps
                      induction ps with
                      | nil => exact .rfl
                      | cons e es ihe =>
                        change ([∗list] e ∈ e :: es, e.pred childVals) ⊢
                          iprop(e.pred (extractChildVals ctx.childTys e.prodId
                              (appliedTable ++ (C.allInSlotData ctx.childTys).zip origIns)) ∗
                            extraInsEval ctx (es.map fun e => (e.prodId, e.pred))
                              (appliedTable ++ (C.allInSlotData ctx.childTys).zip origIns))
                        rw [hps e (.head _), hch_vals]
                        iintro Hlist
                        icases (BI.BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨He, Hes⟩
                        isplitl [He]; · iexact He
                        iapply (ihe (fun e' he' => hps e' (.tail _ he'))) $$ Hes
                    iapply hprod_eval $$ Hprod_in)) $$ [Hrem_C Hprod_C] HC
          · iframe Hrem_C Hprod_C
        have hback_C : (applyChildOutsITree childId childVals ctx.childTys rest ρ₁).getBack C_after.absId = ρ₁.getBack C_after.absId :=
          applyChildOutsITree_getBack_not_mem childId childVals ctx.childTys rest ρ₁
            fun B hB heq => hnd.1 ⟨B, hB, heq⟩
        have hbacks_rest : ∀ B ∈ rest, (ρ₁.getBack B.absId).isSome = Bool.true := fun B hB => by
          have hne : B.absId ≠ C.absId := fun heq => hnd.1 ⟨B, hB, heq⟩
          dsimp only [ρ₁]; rw [SemEnv.getBack_setBack, ite_eq_right_iff.mpr (fun heq => False.elim (hne heq))]
          exact hbacks B (.tail _ hB)
        ihave Hrest₁ : OwnAbsListNested (GF := GF) γt M L S S_sym ρ₁ ctx fracsAbsReq fracsAbsOut rest
            (edgesExtraOuts edges) (edgesExtraIns edges) $$ [Hrest_w]
        · iapply (OwnAbsListNested.congr_env fun B hB => by
            have hne : B.absId ≠ C.absId := fun heq => hnd.1 ⟨B, hB, heq⟩
            dsimp only [ρ₁]; rw [SemEnv.getBack_setBack, ite_eq_right_iff.mpr (fun heq => False.elim (hne heq))]) $$ Hrest_w
        ihave Hrest' := applyChildOutsNested_list_loop hedges' hlen_child rest ρ₁ hnd.2 hbacks_rest
          (fun B hB => hnd_in B (.tail _ hB)) (fun B hB => hno_c B (.tail _ hB))
          (fun e he B hB => hcons_mem e he B (.tail _ hB)) $$ Hrest₁ Hextra_rest
        dsimp only [OwnAbsListNested]; simp only [List.map_cons]
        iapply (BI.BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [HC_after]
        · rw [show (C.removeWaitsOn childId).absId = C.absId from rfl]
          iapply (OwnAbsEntryNested.congr_env hback_C) $$ HC_after
        · iexact Hrest'

private theorem applyChildOutsNested_loop {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {edges : List (HandoffEdge GF)}
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF} {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan} {S_ext : ShrCtx}
    {Ω_p : State} {ρ : SemEnv Eff} {childId : AbsId} {childVals : List DataVal}
    (hlen_child : childVals.length = (ctx.childTys childId).length)
    (hnd_in : ∀ B ∈ Ω_p.abs, B.inSlotData.Nodup ∧ B.pendingProjLoansData.Nodup ∧ B.waitsOn.Nodup)
    (hno_child : ∀ B ∈ Ω_p.abs, B.absId ≠ childId)
    (hremAbs : (∀ vs, ctx.remAbs childId vs ⊢ ctx.remAbs childId vs ∗ ctx.remAbs childId vs) ∨
      (Ω_p.abs.countP fun C => C.waitsOn.contains childId) ≤ 1) :
    ⊢ OwnStateNestedOpen (some childId) edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
          fracsAbsReq fracsAbsOut f_pool qTargets ls_pool (fun _ => none) S_ext Ω_p ρ -∗
        ctx.remAbs childId childVals -∗
        extraOutsEval (edgesExtraOuts edges childId) childVals -∗
        OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
          fracsAbsReq fracsAbsOut f_pool qTargets ls_pool (fun _ => none) S_ext
          (Ω_p.removeWaitsOnAll childId)
          (applyChildOutsITree childId childVals ctx.childTys Ω_p.abs ρ) := by
  iintro Hst Hrem HexOut
  icases OwnStateNestedOpen.extract_backs $$ Hst with ⟨%hbacks, Hst⟩
  irevert Hst; unfold OwnStateNestedOpen
  iintro ⟨⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls_nd, %hfp_mem, %hfp_pos,
      %hshr_eq, %hreq_le, %hq_ok, %hft_S, %hshr_val, %hagree, %hL_ext, %hS_ext, %hchildTys, %hremAbs_st⟩, %hedges⟩,
    Henv, Habs, Hpool, Hsb⟩
  let edges' := edges.filter (fun e => e.prodId != childId)
  let prodEs := edges.filter (fun e => e.prodId == childId)
  have hprod_dom : ∀ e ∈ prodEs, e.prodId = childId ∧ ∃ C ∈ Ω_p.abs, C.absId = e.consId := by
    intro e he
    rw [List.mem_filter] at he
    obtain ⟨_, C, hC, hCid, _⟩ := hedges e he.1
    exact ⟨beq_iff_eq.mp he.2, C, hC, hCid⟩
  have hcons_mem : ∀ e ∈ edges, ∀ B ∈ Ω_p.abs, e.consId = B.absId → e.prodId ∈ B.waitsOn := by
    intro e he B hB heq
    obtain ⟨_, C, hC, hCid, hw⟩ := hedges e he
    have hBC : C = B := abs_eq_of_nodup hnd hC hB (hCid.trans heq)
    subst hBC; exact hw
  have hexOut_eq : extraOutsEval (edgesExtraOuts edges childId) childVals =
      ([∗list] e ∈ prodEs, e.pred childVals) := by
    dsimp only [edgesExtraOuts]
    change extraOutsEval (prodEs.map fun e => (e.consId, e.pred)) childVals = _
    induction prodEs with
    | nil => rfl
    | cons e es ih =>
      change iprop(e.pred childVals ∗ extraOutsEval (es.map fun e => (e.consId, e.pred)) childVals) = _
      rw [ih]; rfl
  have hexOut_bis : extraOutsEval (edgesExtraOuts edges childId) childVals ⊢
      [∗list] C ∈ Ω_p.abs, [∗list] e ∈ (prodEs.filter fun e => e.consId == C.absId), e.pred childVals := by
    rw [hexOut_eq]; exact split_prodEdges_by_abs Ω_p.abs prodEs hnd hprod_dom
  ihave Hprod_split := hexOut_bis $$ HexOut
  ihave Hrem_split := distribute_remAbs_by_waitsOn Ω_p.abs $$ %hremAbs Hrem
  have hzip_extra :
      (([∗list] C ∈ Ω_p.abs, if C.waitsOn.contains childId then ctx.remAbs childId childVals else iprop(emp)) ∗
       ([∗list] C ∈ Ω_p.abs, [∗list] e ∈ (prodEs.filter fun e => e.consId == C.absId), e.pred childVals)) ⊢
      [∗list] C ∈ Ω_p.abs,
        (if C.waitsOn.contains childId then ctx.remAbs childId childVals else iprop(emp)) ∗
        ([∗list] e ∈ (prodEs.filter fun e => e.consId == C.absId), e.pred childVals) := by
    induction Ω_p.abs with
    | nil => iintro ⟨_, _⟩; iapply (BI.BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; ipureintro; trivial
    | cons C cs ih =>
      iintro ⟨HC_l, HC_r⟩
      icases (BI.BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ HC_l with ⟨H1, Ht1⟩
      icases (BI.BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ HC_r with ⟨H2, Ht2⟩
      iapply (BI.BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [H1 H2]; · iframe H1 H2
      iapply ih; iframe Ht1 Ht2
  ihave Hextra_all := hzip_extra $$ [Hrem_split Hprod_split]
  · iframe Hrem_split Hprod_split
  ihave Habs' := applyChildOutsNested_list_loop rfl hlen_child Ω_p.abs ρ hnd hbacks hnd_in hno_child hcons_mem
      $$ Habs Hextra_all
  have hvars : (applyChildOutsITree childId childVals ctx.childTys Ω_p.abs ρ).vars = ρ.vars :=
    applyChildOutsITree_vars childId childVals ctx.childTys Ω_p.abs ρ
  have hnd' : ((Ω_p.removeWaitsOnAll childId).abs.map RegionAbs.absId).Nodup := by
    dsimp only [LLBCSharp.State.removeWaitsOnAll]; rw [List.map_map]
    simpa [Function.comp_def, RegionAbs.removeWaitsOn_absId] using hnd
  have hsvs_eq : stateValSymBs (Ω_p.removeWaitsOnAll childId) = stateValSymBs Ω_p := by
    dsimp only [stateValSymBs, LLBCSharp.State.removeWaitsOnAll]
    simp [List.flatMap_map, RegionAbs.removeWaitsOn_vals]
  have hfold_eq : foldAbsFrac (Ω_p.removeWaitsOnAll childId).abs fracsAbsOut = foldAbsFrac Ω_p.abs fracsAbsOut := by
    dsimp only [foldAbsFrac, LLBCSharp.State.removeWaitsOnAll]; rw [List.foldr_map]; rfl
  have hfind_eq : ∀ ℓ, (Ω_p.removeWaitsOnAll childId).findSharedLoanVal? ℓ = Ω_p.findSharedLoanVal? ℓ := by
    intro ℓ; dsimp only [LLBCSharp.State.findSharedLoanVal?, LLBCSharp.State.removeWaitsOnAll, HOrElse.hOrElse, OrElse.orElse]
    congr 1; funext _; rw [List.findSome?_map]; rfl
  have hwf_edges' : HandoffEdgesWF (Ω_p.removeWaitsOnAll childId) edges' := by
    intro e he
    rw [List.mem_filter] at he
    obtain ⟨hP, C, hC, hCid, hwaits⟩ := hedges e he.1
    have hne : e.prodId ≠ childId := bne_iff_ne.mp he.2
    refine ⟨?_, ⟨C.removeWaitsOn childId, List.mem_map.mpr ⟨C, hC, rfl⟩, hCid, ?_⟩⟩
    · rcases hP with ⟨P, hP, hPid⟩ | hr
      · exact ⟨P.removeWaitsOn childId, List.mem_map.mpr ⟨P, hP, rfl⟩, hPid⟩
      · exact absurd (Option.some.inj hr).symm hne
    · exact List.mem_filter.mpr ⟨hwaits, bne_iff_ne.mpr hne⟩
  dsimp only [OwnStateNested]
  iexists edges'
  isplitl []
  · ipureintro
    refine ⟨⟨hnd', ?_, ?_, ?_, hls_nd, hfp_mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS_ext, ?_, ?_⟩, hwf_edges'⟩
    · rw [hsvs_eq]; exact hsb_nd
    · rw [hsvs_eq]; exact hsb_some
    · intro B hB p hp hnp
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      exact hproj_some B₀ hB₀ p hp hnp
    · intro ℓ hc; exact hfp_pos ℓ (containsLoanShr_removeWaitsOnAll_iff.mp hc)
    · intro ℓ hex; rw [hfold_eq]; exact hshr_eq ℓ hex
    · intro ℓ B hB hc
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      rw [hfold_eq]; exact hreq_le ℓ B₀ hB₀ hc
    · intro ℓ q hq
      obtain ⟨hbr, hnshr, hft⟩ := hq_ok ℓ q hq
      refine ⟨?_, fun hc => hnshr (containsLoanShr_removeWaitsOnAll_iff.mp hc), by rw [hfold_eq]; exact hft⟩
      rcases hbr with h1 | ⟨B, hB, hBc⟩
      · exact .inl h1
      · exact .inr ⟨B.removeWaitsOn childId, List.mem_map.mpr ⟨B, hB, rfl⟩, hBc⟩
    · intro ℓ hs; rw [hfold_eq] at hs; exact hft_S ℓ hs
    · intro ℓ v_shr hf; rw [hfind_eq] at hf
      obtain ⟨u_pl, hv_s, hS, hno, hm⟩ := hshr_val ℓ v_shr hf
      exact ⟨u_pl, hv_s, hS, hno, by rw [hvars]; exact hm⟩
    · rw [hvars]; exact hagree.congr_state (fun ℓ _ _ => hfind_eq ℓ) (fun ℓ _ => hfind_eq ℓ)
    · intro ℓ ℓ_pl hnone
      obtain ⟨hc1, hc2, hc3, hL⟩ := hL_ext ℓ ℓ_pl hnone
      exact ⟨containsLoan_removeWaitsOnAll_iff.mpr hc1,
        fun hc => hc2 (containsLoanShr_removeWaitsOnAll_iff.mp hc),
        fun hc => hc3 (containsLoanMut_removeWaitsOnAll_iff.mp hc), hL⟩
    · intro B hB
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      exact hchildTys B₀ hB₀
    · intro A₁ hA₁
      obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA₁
      rw [RegionAbs.removeWaitsOn_absId]
      rcases hremAbs_st A₀ hA₀ with hdup | hle
      · exact Or.inl hdup
      · refine Or.inr ?_
        have hne_c : A₀.absId ≠ childId := hno_child A₀ hA₀
        dsimp only [LLBCSharp.State.removeWaitsOnAll, LLBCSharp.State.removeAbs]
        rw [List.filter_map, List.countP_map]
        have hfn_w : ∀ C : RegionAbs, (C.removeWaitsOn childId).waitsOn.contains A₀.absId =
            C.waitsOn.contains A₀.absId := fun C => by
          rw [Bool.eq_iff_iff]; simp [LLBCSharp.RegionAbs.removeWaitsOn, hne_c]
        simp only [Function.comp_def, hfn_w]
        exact hle
  isplitl [Henv]; · dsimp only [LLBCSharp.State.removeWaitsOnAll]; rw [hvars]; iexact Henv
  isplitl [Habs']; · dsimp only [LLBCSharp.State.removeWaitsOnAll]; iexact Habs'
  isplitl [Hpool]; · iexact Hpool
  rw [hsvs_eq]; iexact Hsb

private theorem ReleaseAbsValsNestedI.keyPres_notInProjs {projs : List AbsProj} {Ω Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω vs Ω' pairs nestedPairs shrPairs kpPairs)
    {kp : SymId × SymId} (hkp : kp ∈ kpPairs) :
    (projs.any fun p => p.symId == kp.2) = Bool.false := by
  induction hrel with
  | nil => cases hkp
  | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih
  | mutBorrowPending _ _ _ _ _ _ _ ih => exact ih hkp
  | mutBorrowKeyPres _ _ _ _ hnot _ ih =>
    rcases List.mem_cons.mp hkp with rfl | htl
    · exact hnot
    · exact ih htl

private theorem ReleaseAbsValsNestedI.kp_snd_no_projLoans {projs : List AbsProj} {Ω Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω vs Ω' pairs nestedPairs shrPairs kpPairs)
    {s : SymId} (hkp : ∃ s_o, (s_o, s) ∈ kpPairs) :
    ∀ B ∈ Ω'.abs, ∀ p ∈ B.projs, p.isProjLoans = Bool.true → p.symId ≠ s := by
  induction hrel with
  | nil => obtain ⟨_, h⟩ := hkp; cases h
  | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih
  | mutBorrowPending _ _ _ _ _ _ _ ih => exact ih hkp
  | @mutBorrowKeyPres Ω₀ _ ℓ₀ u₀ σ_old σ_new τ _ _ _ _ _ hkp_find _ hfs hrest _ _ ih =>
    obtain ⟨s_o, hmem⟩ := hkp
    rcases List.mem_cons.mp hmem with heq | htl
    · have hs : s = σ_new := (Prod.mk.inj heq).2; subst s
      have hnf : ¬ (Ω₀.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ_new τ))).FreshSym σ_new := by
        intro hc; apply hc; exact .inl ⟨.unnamed u₀, .borrowMut ℓ₀ (.symB σ_new τ),
          by change (Ω₀.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ_new τ))).get? (.unnamed u₀) = some _; simp [State.set_apply],
          by simp [Val.containsSym]⟩
      have hno₀ : ∀ B ∈ (Ω₀.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ_new τ))).abs,
          ∀ τ' R', AbsProj.projLoans σ_new τ' R' ∉ B.projs := fun B hB τ' R' hp => by
        apply hfs; right; exact ⟨B, hB, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨_, hp, by dsimp [AbsProj.containsSym]; simp⟩⟩
      have hres := ReleaseAbsValsNestedI.not_freshSym_no_projLoans hrest hnf hno₀
      intro B hB p hp hpl heq_s
      cases p with
      | projLoans σ' τ' R' =>
        dsimp only [AbsProj.symId] at heq_s; subst heq_s
        exact hres B hB τ' R' hp
      | _ => simp [AbsProj.isProjLoans] at hpl
    · exact ih ⟨s_o, htl⟩

private theorem ReleaseAbsValsNestedI.projBorrows_mem {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs) :
    ∀ B ∈ Ω₀.abs, ∀ σ τ R, AbsProj.projBorrows σ τ R ∈ B.projs →
      ∃ C ∈ Ω'.abs, C.absId = B.absId ∧ AbsProj.projBorrows σ τ R ∈ C.projs := by
  induction hrel with
  | nil => intro B hB σ τ R hp; exact ⟨B, hB, rfl, hp⟩
  | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih
  | mutBorrowKeyPres _ _ _ _ _ _ ih => exact ih
  | mutBorrowPending _ _ _ _ _ _ _ ih =>
    intro B hB σ τ R hp
    refine ih _ (List.mem_map.mpr ⟨B, hB, rfl⟩) σ τ R
      (List.mem_map.mpr ⟨.projBorrows σ τ R, hp, rfl⟩)

private theorem ReleaseAbsProjsI.projBorrows_not_in_projs_local {Ω Ω' : State} {ps : List AbsProj}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (hrel : ReleaseAbsProjsI Ω ps kpPairs Ω' links) (hall : Ω.AllUniqueAbs)
    {σ : SymId} {τ : Ty} {R : List RegionVar}
    (hmem : AbsProj.projBorrows σ τ R ∈ ps)
    (hnokp : ∀ s_o, (s_o, σ) ∉ kpPairs)
    (hnol : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, p.isProjLoans = Bool.true → p.symId ≠ σ) :
    False := by
  induction hrel with
  | nil _ _ => cases hmem
  | @keyPres Ω₀ _ _ σ_old σ_new _ _ _ ancId A_anc _ hkp hanc _ _ _ _ _ hrest ih =>
    rcases List.mem_cons.mp hmem with h1 | htl
    · cases h1
    · refine ih (updateAbsProjs_allUniqueAbs _ _ _ hall) htl hnokp
        fun B hB p hp hpl heqs => ?_
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : B₀.absId = ancId
      · have hAid := eq_of_beq (List.find?_some (p := fun X : RegionAbs => X.absId == ancId) hanc)
        have hBA : B₀ = A_anc := abs_eq_of_nodup hall hB₀ (List.mem_of_find?_eq_some hanc) (hBeq.trans hAid.symm)
        subst hBA; simp only [beq_iff_eq.mpr hBeq, ↓reduceIte, List.mem_map] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        cases q with
        | projLoans σ' _ _ =>
          dsimp at hpl heqs
          split at heqs
          · exact hnokp σ_old (heqs ▸ hkp)
          · exact hnol B₀ hB₀ _ hq rfl heqs
        | _ => dsimp at hpl; simp [AbsProj.isProjLoans] at hpl
      · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte] at hp
        exact hnol B₀ hB₀ p hp hpl heqs
  | @projBorrows Ω₀ _ σ₀ τ₀ τ' R₀ R' _ _ ancId A_anc pre suf _ _ hanc _ hprojs _ _ _ _ _ _ hrest ih =>
    rcases List.mem_cons.mp hmem with h1 | htl
    · cases h1
      exact hnol A_anc (List.mem_of_find?_eq_some hanc) (.projLoans σ τ' R')
        (by rw [hprojs]; simp) rfl rfl
    · refine ih (updateAbsProjs_allUniqueAbs _ _ _ hall) htl hnokp fun B hB p hp hpl heqs => ?_
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : B₀.absId = ancId
      · have hAid := eq_of_beq (List.find?_some (p := fun X : RegionAbs => X.absId == ancId) hanc)
        have hBA : B₀ = A_anc := abs_eq_of_nodup hall hB₀ (List.mem_of_find?_eq_some hanc) (hBeq.trans hAid.symm)
        subst hBA; simp only [beq_iff_eq.mpr hBeq, ↓reduceIte, List.mem_append] at hp
        refine hnol B₀ hB₀ p ?_ hpl heqs
        rw [hprojs]; simp only [List.mem_append]; rcases hp with h1 | h2; exact .inl (.inl h1); exact .inr h2
      · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte] at hp
        exact hnol B₀ hB₀ p hp hpl heqs
  | @projBorrowsEmpty Ω₀ _ σ₀ τ₀ τ' R₀ R' _ _ ancId A_anc pre suf _ hanc _ hprojs _ _ _ _ _ _ hrest ih =>
    rcases List.mem_cons.mp hmem with h1 | htl
    · cases h1
      exact hnol A_anc (List.mem_of_find?_eq_some hanc) (.projLoans σ τ' R')
        (by rw [hprojs]; simp) rfl rfl
    · refine ih (updateAbsProjs_allUniqueAbs _ _ _ hall) htl hnokp fun B hB p hp hpl heqs => ?_
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : B₀.absId = ancId
      · have hAid := eq_of_beq (List.find?_some (p := fun X : RegionAbs => X.absId == ancId) hanc)
        have hBA : B₀ = A_anc := abs_eq_of_nodup hall hB₀ (List.mem_of_find?_eq_some hanc) (hBeq.trans hAid.symm)
        subst hBA; simp only [beq_iff_eq.mpr hBeq, ↓reduceIte, List.mem_append] at hp
        refine hnol B₀ hB₀ p ?_ hpl heqs
        rw [hprojs]; simp only [List.mem_append]; rcases hp with h1 | h2; exact .inl (.inl h1); exact .inr h2
      · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte] at hp
        exact hnol B₀ hB₀ p hp hpl heqs

private theorem ReleaseAbsProjsI.preserves_projBorrows_noProjLoans_local {Ω Ω' : State} {ps : List AbsProj}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (hrel : ReleaseAbsProjsI Ω ps kpPairs Ω' links) (hall : Ω.AllUniqueAbs) {σ : SymId}
    (hbor : ∃ B ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs)
    (hnokp : ∀ s_o, (s_o, σ) ∉ kpPairs)
    (hnol : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, p.isProjLoans = Bool.true → p.symId ≠ σ) :
    (∃ B ∈ Ω'.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs) ∧
    (∀ B ∈ Ω'.abs, ∀ p ∈ B.projs, p.isProjLoans = Bool.true → p.symId ≠ σ) := by
  induction hrel with
  | nil _ _ => exact ⟨hbor, hnol⟩
  | @keyPres Ω₀ _ _ σ_old σ_new _ _ _ ancId A_anc _ hkp hanc _ _ _ _ _ hrest ih =>
    refine ih (updateAbsProjs_allUniqueAbs _ _ _ hall) ?_ hnokp
      fun B hB p hp hpl heqs => ?_
    · obtain ⟨B, hB, τ, R, hp⟩ := hbor
      refine ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, τ, R, ?_⟩
      by_cases hBeq : B.absId = ancId
      · have hAid := eq_of_beq (List.find?_some (p := fun X : RegionAbs => X.absId == ancId) hanc)
        have hBA : B = A_anc := abs_eq_of_nodup hall hB (List.mem_of_find?_eq_some hanc) (hBeq.trans hAid.symm)
        subst hBA; simp only [beq_iff_eq.mpr hBeq, ↓reduceIte, List.mem_map]; exact ⟨.projBorrows σ τ R, hp, rfl⟩
      · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte]; exact hp
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : B₀.absId = ancId
      · have hAid := eq_of_beq (List.find?_some (p := fun X : RegionAbs => X.absId == ancId) hanc)
        have hBA : B₀ = A_anc := abs_eq_of_nodup hall hB₀ (List.mem_of_find?_eq_some hanc) (hBeq.trans hAid.symm)
        subst hBA; simp only [beq_iff_eq.mpr hBeq, ↓reduceIte, List.mem_map] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        cases q with
        | projLoans σ' _ _ =>
          dsimp at hpl heqs; split at heqs
          · exact hnokp σ_old (heqs ▸ hkp)
          · exact hnol B₀ hB₀ _ hq rfl heqs
        | _ => dsimp at hpl; simp [AbsProj.isProjLoans] at hpl
      · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte] at hp
        exact hnol B₀ hB₀ p hp hpl heqs
  | @projBorrows Ω₀ _ σ₀ τ₀ τ' R₀ R' _ _ ancId A_anc pre suf _ _ hanc _ hprojs _ _ _ _ _ _ hrest ih =>
    refine ih (updateAbsProjs_allUniqueAbs _ _ _ hall) ?_ hnokp fun B hB p hp hpl heqs => ?_
    · obtain ⟨B, hB, τ, R, hp⟩ := hbor
      refine ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, τ, R, ?_⟩
      by_cases hBeq : B.absId = ancId
      · have hAid := eq_of_beq (List.find?_some (p := fun X : RegionAbs => X.absId == ancId) hanc)
        have hBA : B = A_anc := abs_eq_of_nodup hall hB (List.mem_of_find?_eq_some hanc) (hBeq.trans hAid.symm)
        subst hBA; simp only [beq_iff_eq.mpr hBeq, ↓reduceIte]; rw [hprojs] at hp
        simp only [List.mem_append] at hp ⊢
        rcases hp with (h1 | h2) | h3
        · exact .inl h1
        · simp at h2
        · exact .inr h3
      · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte]; exact hp
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : B₀.absId = ancId
      · have hAid := eq_of_beq (List.find?_some (p := fun X : RegionAbs => X.absId == ancId) hanc)
        have hBA : B₀ = A_anc := abs_eq_of_nodup hall hB₀ (List.mem_of_find?_eq_some hanc) (hBeq.trans hAid.symm)
        subst hBA; simp only [beq_iff_eq.mpr hBeq, ↓reduceIte, List.mem_append] at hp
        refine hnol B₀ hB₀ p ?_ hpl heqs
        rw [hprojs]; simp only [List.mem_append]; rcases hp with h1 | h2; exact .inl (.inl h1); exact .inr h2
      · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte] at hp
        exact hnol B₀ hB₀ p hp hpl heqs
  | @projBorrowsEmpty Ω₀ _ σ₀ τ₀ τ' R₀ R' _ _ ancId A_anc pre suf _ hanc _ hprojs _ _ _ _ _ _ hrest ih =>
    refine ih (updateAbsProjs_allUniqueAbs _ _ _ hall) ?_ hnokp fun B hB p hp hpl heqs => ?_
    · obtain ⟨B, hB, τ, R, hp⟩ := hbor
      refine ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, τ, R, ?_⟩
      by_cases hBeq : B.absId = ancId
      · have hAid := eq_of_beq (List.find?_some (p := fun X : RegionAbs => X.absId == ancId) hanc)
        have hBA : B = A_anc := abs_eq_of_nodup hall hB (List.mem_of_find?_eq_some hanc) (hBeq.trans hAid.symm)
        subst hBA; simp only [beq_iff_eq.mpr hBeq, ↓reduceIte]; rw [hprojs] at hp
        simp only [List.mem_append] at hp ⊢
        rcases hp with (h1 | h2) | h3
        · exact .inl h1
        · simp at h2
        · exact .inr h3
      · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte]; exact hp
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : B₀.absId = ancId
      · have hAid := eq_of_beq (List.find?_some (p := fun X : RegionAbs => X.absId == ancId) hanc)
        have hBA : B₀ = A_anc := abs_eq_of_nodup hall hB₀ (List.mem_of_find?_eq_some hanc) (hBeq.trans hAid.symm)
        subst hBA; simp only [beq_iff_eq.mpr hBeq, ↓reduceIte, List.mem_append] at hp
        refine hnol B₀ hB₀ p ?_ hpl heqs
        rw [hprojs]; simp only [List.mem_append]; rcases hp with h1 | h2; exact .inl (.inl h1); exact .inr h2
      · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte] at hp
        exact hnol B₀ hB₀ p hp hpl heqs

private theorem releaseAbsValsNested_fresh_no_projLoans :
    ∀ {ps : List AbsProj} {Ω₀ Ω₁ : State} {vs : List Val}
      {ps_r nps_r sps_r kps_r}, ReleaseAbsValsNestedI ps Ω₀ vs Ω₁ ps_r nps_r sps_r kps_r →
      ∀ {σ : SymId}, Ω₀.FreshSym σ → (∀ u ℓ τ, (u, ℓ, σ, τ) ∉ nps_r) →
      ∀ B ∈ Ω₁.abs, ∀ p ∈ B.projs, p.isProjLoans = Bool.true → p.symId ≠ σ := by
  intro ps Ω₀ Ω₁ vs ps_r nps_r sps_r kps_r hr
  induction hr with
  | nil =>
    intro σ hfs _ B hB p hp hpl heq
    cases p with
    | projLoans σ' τ' R' =>
      dsimp only [AbsProj.symId] at heq; subst heq
      exact hfs (.inr ⟨B, hB, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hp, by dsimp [AbsProj.containsSym]; simp⟩⟩)
    | _ => simp [AbsProj.isProjLoans] at hpl
  | plain _ _ ih => exact ih
  | @sharedBorrow _ _ _ _ _ u₀ _ _ _ _ _ _ ih =>
    intro σ hfs hnn; refine ih (fun hc => hfs ?_) hnn
    rcases hc with ⟨id, v, hg, hv⟩ | ⟨B, hB, hBs⟩
    · by_cases he : id = .unnamed u₀
      · subst he; rw [State.set_self] at hg; cases hg; simp [Val.containsSym] at hv
      · exact .inl ⟨id, v, by simpa [State.set_ne _ _ he] using hg, hv⟩
    · exact .inr ⟨B, hB, hBs⟩
  | @mutBorrow Ω₀_c _ ℓ₀ _ _ u₀ σ₀ _ _ _ _ _ _ _ hrest _ _ _ _ _ ih =>
    intro σ hfs hnn
    by_cases he : σ = σ₀
    · subst he
      have hno₀ : ∀ B ∈ Ω₀_c.abs, ∀ τ' R', AbsProj.projLoans σ τ' R' ∉ B.projs := fun B hB τ' R' hp =>
        hfs (.inr ⟨B, hB, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨_, hp, by simp [AbsProj.containsSym]⟩⟩)
      have hres := ReleaseAbsValsNestedI.not_freshSym_no_projLoans hrest
        (fun hf => hf (.inl ⟨.unnamed u₀, _, State.set_self _ _ _, by simp only [Val.containsSym, beq_self_eq_true]⟩)) hno₀
      intro B hB p hp hpl heq
      cases p with
      | projLoans _ _ _ => subst heq; exact hres B hB _ _ hp
      | _ => simp [AbsProj.isProjLoans] at hpl
    · refine ih (fun hc => hfs ?_) hnn
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨B, hB, hBs⟩
      · by_cases hid : id = .unnamed u₀
        · subst hid; rw [State.set_self] at hg; cases hg; simp [Val.containsSym, he] at hv
        · exact .inl ⟨id, v, by simpa [State.set_ne _ _ hid] using hg, hv⟩
      · exact .inr ⟨B, hB, hBs⟩
  | @mutBorrowKeyPres Ω₀_k _ _ u₀ _ σ_new _ _ _ _ _ _ _ _ _ hrest _ _ ih =>
    intro σ hfs hnn
    by_cases he : σ = σ_new
    · subst he
      have hno₀ : ∀ B ∈ Ω₀_k.abs, ∀ τ' R', AbsProj.projLoans σ τ' R' ∉ B.projs := fun B hB τ' R' hp =>
        hfs (.inr ⟨B, hB, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨_, hp, by simp [AbsProj.containsSym]⟩⟩)
      have hres := ReleaseAbsValsNestedI.not_freshSym_no_projLoans hrest
        (fun hf => hf (.inl ⟨.unnamed u₀, _, State.set_self _ _ _, by simp only [Val.containsSym, beq_self_eq_true]⟩)) hno₀
      intro B hB p hp hpl heq
      cases p with
      | projLoans _ _ _ => subst heq; exact hres B hB _ _ hp
      | _ => simp [AbsProj.isProjLoans] at hpl
    · refine ih (fun hc => hfs ?_) hnn
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨B, hB, hBs⟩
      · by_cases hid : id = .unnamed u₀
        · subst hid; rw [State.set_self] at hg; cases hg; simp [Val.containsSym, he] at hv
        · exact .inl ⟨id, v, by simpa [State.set_ne _ _ hid] using hg, hv⟩
      · exact .inr ⟨B, hB, hBs⟩
  | @mutBorrowPending _ _ ℓ₀ u₀ σ_new τ_in _ _ _ _ _ _ _ _ hfs₀ hrest _ _ ih =>
    intro σ hfs hnn
    have hne : σ ≠ σ_new := fun he => by subst he; exact hnn u₀ ℓ₀ τ_in (.head _)
    refine ih (fun hc => hfs ?_) (fun u ℓ τ hm => hnn u ℓ τ (.tail _ hm))
    rcases hc with ⟨id, v, hg, hv⟩ | ⟨B, hB, hBs⟩
    · rw [State.resolvePendingLoanProjs_vars] at hg
      by_cases hid : id = .unnamed u₀
      · subst hid; rw [State.set_self] at hg; cases hg; simp [Val.containsSym, hne] at hv
      · exact .inl ⟨id, v, by simpa [State.set_ne _ _ hid] using hg, hv⟩
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, RegionAbs.containsProjsSym,
        Bool.or_eq_true, List.any_eq_true] at hBs
      rcases hBs with h1 | ⟨q, hq, hcq⟩
      · exact .inr ⟨B₀, hB₀, by simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]; exact .inl h1⟩
      · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        cases q₀ with
        | pendingProjLoans ℓ' τ' R' =>
          dsimp [AbsProj.resolvePendingLoan] at hcq
          split at hcq
          · simp [AbsProj.containsSym] at hcq; exact absurd hcq hne
          · exact .inr ⟨B₀, hB₀, by
              simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
              exact .inr ⟨_, hq₀, hcq⟩⟩
        | _ => exact .inr ⟨B₀, hB₀, by
            simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inr ⟨_, hq₀, hcq⟩⟩

private theorem updateAbsProjs_removeProj_mem_sub {Ω₀ : State} {ancId : AbsId} {A_anc : RegionAbs}
    {σ : SymId} {τ' : Ty} {R' : List RegionVar} {pre suf : List AbsProj}
    (hall : Ω₀.AllUniqueAbs) (hanc : Ω₀.findAbs? ancId = some A_anc)
    (hprojs : A_anc.projs = pre ++ [.projLoans σ τ' R'] ++ suf) :
    ∀ B₁ ∈ (Ω₀.updateAbsProjs ancId (pre ++ suf)).abs, ∀ r ∈ B₁.projs, ∃ B₀ ∈ Ω₀.abs, r ∈ B₀.projs := by
  intro B₁ hB₁ r hr
  obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB₁
  by_cases hBeq : B₀.absId = ancId
  · have hAid : A_anc.absId = ancId := eq_of_beq (List.find?_some (p := fun X : RegionAbs => X.absId == ancId) hanc)
    have hBA := abs_eq_of_nodup hall hB₀ (List.mem_of_find?_eq_some hanc) (hBeq.trans hAid.symm)
    subst hBA
    simp only [beq_iff_eq.mpr hBeq, ↓reduceIte, List.mem_append] at hr
    refine ⟨B₀, hB₀, by rw [hprojs]; simp only [List.mem_append]; rcases hr with h1 | h2; exact .inl (.inl h1); exact .inr h2⟩
  · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte] at hr
    exact ⟨B₀, hB₀, hr⟩

private theorem inSlotData_nodup_remove_local (B : RegionAbs) (σ : SymId) (τ : Ty) (R : List RegionVar)
    (pre suf : List AbsProj) (hprojs : B.projs = pre ++ [.projLoans σ τ R] ++ suf)
    (hnd : B.inSlotData.Nodup) :
    ({ B with projs := pre ++ suf } : RegionAbs).inSlotData.Nodup := by
  dsimp only [RegionAbs.inSlotData, RegionAbs.projLoansData] at hnd ⊢
  rw [hprojs, List.filterMap_append, List.filterMap_append] at hnd
  rw [List.filterMap_append]
  refine List.Nodup.sublist ?_ hnd
  refine (List.Sublist.refl _).append ?_
  rw [List.append_assoc]
  exact (List.Sublist.refl _).append (by
    simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, List.filterMap_nil]
    cases giveBackDataTy? R τ <;> simp)

private theorem pendingProjLoansData_nodup_remove_local (B : RegionAbs) (σ : SymId) (τ : Ty) (R : List RegionVar)
    (pre suf : List AbsProj) (hprojs : B.projs = pre ++ [.projLoans σ τ R] ++ suf)
    (hnd : B.pendingProjLoansData.Nodup) :
    ({ B with projs := pre ++ suf } : RegionAbs).pendingProjLoansData.Nodup := by
  dsimp only [RegionAbs.pendingProjLoansData] at hnd ⊢
  rw [hprojs, List.filterMap_append, List.filterMap_append] at hnd
  simp only [List.filterMap_cons, AbsProj.pendingProjLoansSlotData?, List.filterMap_nil, List.append_nil] at hnd
  rw [List.filterMap_append]; exact hnd

private theorem releaseAbsProjsI_inSlotData_nodup {Ω_a Ω_b : State} {ps_x : List AbsProj}
    {kpPairs : List (SymId × SymId)} {lk_x : List ProjReleaseLink}
    (hr : ReleaseAbsProjsI Ω_a ps_x kpPairs Ω_b lk_x) (hall_a : Ω_a.AllUniqueAbs)
    (hkp_nodup : (kpPairs.map Prod.snd).Nodup)
    (hkp_no_chain : ∀ p₁ ∈ kpPairs, ∀ p₂ ∈ kpPairs, p₁.2 ≠ p₂.1)
    (hnd_a : ∀ B ∈ Ω_a.abs, B.inSlotData.Nodup ∧ B.pendingProjLoansData.Nodup ∧ B.waitsOn.Nodup)
    (hnodup_kp_a : ∀ s_o s_n, (s_o, s_n) ∈ kpPairs →
      (∃ B ∈ Ω_a.abs, ∃ p ∈ B.projs, p.isProjLoans = Bool.true ∧ p.symId = s_n) →
      ∀ B' ∈ Ω_a.abs, ∀ q ∈ B'.projs, q.isProjLoans = Bool.true → q.symId ≠ s_o) :
    ∀ B ∈ Ω_b.abs, B.inSlotData.Nodup ∧ B.pendingProjLoansData.Nodup ∧ B.waitsOn.Nodup := by
  have hkp_inj_snd : ∀ (ks : List (SymId × SymId)), (ks.map Prod.snd).Nodup →
      ∀ a b c, (a, c) ∈ ks → (b, c) ∈ ks → a = b := by
    intro ks hnd a b c hac hbc
    induction ks with
    | nil => cases hac
    | cons hd tl ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hac with heqa | hac' <;> rcases List.mem_cons.mp hbc with heqb | hbc'
      · exact (Prod.mk.inj (heqa.trans heqb.symm)).1
      · exact False.elim (hnd.1 ((congrArg Prod.snd heqa) ▸ List.mem_map.mpr ⟨(b, c), hbc', rfl⟩))
      · exact False.elim (hnd.1 ((congrArg Prod.snd heqb) ▸ List.mem_map.mpr ⟨(a, c), hac', rfl⟩))
      · exact ih hnd.2 hac' hbc'
  suffices hgen : ∀ {Ω_a Ω_b : State} {ps_x : List AbsProj} {kp_x : List (SymId × SymId)} {lk_x : List ProjReleaseLink},
      ReleaseAbsProjsI Ω_a ps_x kp_x Ω_b lk_x →
      Ω_a.AllUniqueAbs →
      (kp_x.map Prod.snd).Nodup →
      (∀ p₁ ∈ kp_x, ∀ p₂ ∈ kp_x, p₁.2 ≠ p₂.1) →
      (∀ B ∈ Ω_a.abs, B.inSlotData.Nodup ∧ B.pendingProjLoansData.Nodup ∧ B.waitsOn.Nodup) →
      (∀ s_o s_n, (s_o, s_n) ∈ kp_x →
        (∃ B ∈ Ω_a.abs, ∃ p ∈ B.projs, p.isProjLoans = Bool.true ∧ p.symId = s_n) →
        ∀ B' ∈ Ω_a.abs, ∀ q ∈ B'.projs, q.isProjLoans = Bool.true → q.symId ≠ s_o) →
      ∀ B ∈ Ω_b.abs, B.inSlotData.Nodup ∧ B.pendingProjLoansData.Nodup ∧ B.waitsOn.Nodup from
    hgen hr hall_a hkp_nodup hkp_no_chain hnd_a hnodup_kp_a
  intro Ω_a Ω_b ps_x kp_x lk_x hr' hall_a' hkp_nodup' hkp_no_chain' hnd_a' hnodup_kp_a'
  induction hr' with
  | nil => exact hnd_a'
  | @keyPres Ω₀ _ _ σ_old σ_new _ _ kp_rest ancId A_anc _ hkp_m hanc _ hhas huniqL _ _ _ ih =>
    have hAid : A_anc.absId = ancId := eq_of_beq (List.find?_some (p := fun X : RegionAbs => X.absId == ancId) hanc)
    have hno_new : ∀ B ∈ Ω₀.abs, ∀ p ∈ B.projs, p.isProjLoans = Bool.true → p.symId ≠ σ_new := by
      intro B hB p hp hpl heq
      rw [List.any_eq_true] at hhas; obtain ⟨q, hq, hqm⟩ := hhas
      simp only [Bool.and_eq_true, beq_iff_eq] at hqm
      exact hnodup_kp_a' σ_old σ_new hkp_m ⟨B, hB, p, hp, hpl, heq⟩ A_anc
        (List.mem_of_find?_eq_some hanc) q hq hqm.1 hqm.2
    refine ih (updateAbsProjs_allUniqueAbs _ _ _ hall_a') hkp_nodup' hkp_no_chain'
      (fun B hB => ?_) (fun s_o s_n hmk ⟨B, hB, p, hp, hpl, heqs⟩ B' hB' q hq hql hqeq => ?_)
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : B₀.absId = ancId
      · have hBA : B₀ = A_anc := abs_eq_of_nodup hall_a' hB₀ (List.mem_of_find?_eq_some hanc) (hBeq.trans hAid.symm)
        subst hBA; simp only [beq_iff_eq.mpr hBeq, ↓reduceIte]
        exact ⟨inSlotData_nodup_rename_local B₀ σ_old σ_new (hnd_a' B₀ hB₀).1 (hno_new B₀ hB₀),
          pendingProjLoansData_nodup_rename_local B₀ σ_old σ_new (hnd_a' B₀ hB₀).2.1, (hnd_a' B₀ hB₀).2.2⟩
      · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte]; exact hnd_a' B₀ hB₀
    · let projs' : List AbsProj := A_anc.projs.map fun
        | .projLoans σ' τ' R' => if σ' == σ_old then .projLoans σ_new τ' R' else .projLoans σ' τ' R'
        | p => p
      have hmem_orig : ∀ B₁ ∈ (Ω₀.updateAbsProjs ancId projs').abs, ∀ r ∈ B₁.projs,
          r.isProjLoans = Bool.true → (r.symId ≠ σ_new ∧ ∃ B₀ ∈ Ω₀.abs, ∃ r₀ ∈ B₀.projs, r₀.isProjLoans = Bool.true ∧ r₀.symId = r.symId) ∨
          r.symId = σ_new := by
        intro B₁ hB₁ r hr hrl
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB₁
        by_cases hBeq : B₀.absId = ancId
        · have hBA := abs_eq_of_nodup hall_a' hB₀ (List.mem_of_find?_eq_some hanc) (hBeq.trans hAid.symm)
          subst hBA; simp only [beq_iff_eq.mpr hBeq, ↓reduceIte, projs', List.mem_map] at hr
          obtain ⟨r₀, hr₀, rfl⟩ := hr
          cases r₀ with
          | projLoans σ' _ _ =>
            dsimp at hrl ⊢; split
            · exact .inr rfl
            · exact .inl ⟨hno_new B₀ hB₀ _ hr₀ rfl, B₀, hB₀, _, hr₀, rfl, rfl⟩
          | _ => simp [AbsProj.isProjLoans] at hrl
        · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte] at hr
          exact .inl ⟨hno_new B₀ hB₀ r hr hrl, B₀, hB₀, r, hr, hrl, rfl⟩
      have hnot_old : ∀ B₁ ∈ (Ω₀.updateAbsProjs ancId projs').abs, ∀ r ∈ B₁.projs,
          r.isProjLoans = Bool.true → r.symId ≠ σ_old := by
        intro B₁ hB₁ r hr hrl heq_old
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB₁
        by_cases hBeq : B₀.absId = ancId
        · have hBA := abs_eq_of_nodup hall_a' hB₀ (List.mem_of_find?_eq_some hanc) (hBeq.trans hAid.symm)
          subst hBA; simp only [beq_iff_eq.mpr hBeq, ↓reduceIte, projs', List.mem_map] at hr
          obtain ⟨r₀, hr₀, rfl⟩ := hr
          cases r₀ with
          | projLoans σ' _ _ =>
            dsimp only at hrl heq_old; split at heq_old
            · rename_i hσ; exact hno_new B₀ hB₀ _ hr₀ rfl ((beq_iff_eq.mp hσ).trans heq_old.symm)
            · rename_i hσ; exact hσ (beq_iff_eq.mpr heq_old)
          | _ => simp [AbsProj.isProjLoans] at hrl
        · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte] at hr
          exact huniqL B₀ hB₀ hBeq r hr ⟨hrl, heq_old⟩
      rcases hmem_orig B hB p hp hpl with ⟨_, B₀, hB₀, p₀, hp₀, hp₀l, hp₀s⟩ | hpnew
      · rcases hmem_orig B' hB' q hq hql with ⟨_, B'₀, hB'₀, q₀, hq₀, hq₀l, hq₀s⟩ | hqnew
        · exact hnodup_kp_a' s_o s_n hmk ⟨B₀, hB₀, p₀, hp₀, hp₀l, hp₀s.trans heqs⟩ B'₀ hB'₀ q₀ hq₀ hq₀l (hq₀s.trans hqeq)
        · exact absurd (hqeq.symm.trans hqnew) (hkp_no_chain' (σ_old, σ_new) hkp_m (s_o, s_n) hmk).symm
      · have hs_n_new : s_n = σ_new := heqs.symm.trans hpnew
        have hs_o_old : s_o = σ_old := hkp_inj_snd kp_rest hkp_nodup'
          s_o σ_old σ_new (hs_n_new ▸ hmk) hkp_m
        exact hnot_old B' hB' q hq hql (hqeq.trans hs_o_old)
  | projBorrows hanc _ hprojs _ _ _ _ _ _ _ ih | projBorrowsEmpty hanc _ hprojs _ _ _ _ _ _ _ ih =>
    refine ih (updateAbsProjs_allUniqueAbs _ _ _ hall_a') hkp_nodup' hkp_no_chain'
      (fun B hB => ?_) (fun s_o s_n hmk ⟨B, hB, p, hp, hpl, heqs⟩ B' hB' q hq hql hqeq => ?_)
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      split
      · rename_i hBeq
        have hBA := abs_eq_of_nodup hall_a' hB₀ (List.mem_of_find?_eq_some hanc)
          ((beq_iff_eq.mp hBeq).trans (eq_of_beq (List.find?_some (p := fun X : RegionAbs => X.absId == _) hanc)).symm)
        subst hBA
        exact ⟨inSlotData_nodup_remove_local B₀ _ _ _ _ _ hprojs (hnd_a' B₀ hB₀).1,
          pendingProjLoansData_nodup_remove_local B₀ _ _ _ _ _ hprojs (hnd_a' B₀ hB₀).2.1, (hnd_a' B₀ hB₀).2.2⟩
      · exact hnd_a' B₀ hB₀
    · obtain ⟨B₀, hB₀, hp₀⟩ := updateAbsProjs_removeProj_mem_sub hall_a' hanc hprojs B hB p hp
      obtain ⟨B'₀, hB'₀, hq₀⟩ := updateAbsProjs_removeProj_mem_sub hall_a' hanc hprojs B' hB' q hq
      exact hnodup_kp_a' s_o s_n hmk ⟨B₀, hB₀, p, hp₀, hpl, heqs⟩ B'₀ hB'₀ q hq₀ hql hqeq

private theorem ownStateNestedOpen_borrowMut_sym_ty {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {retiredId? : Option AbsId} {edges : List (HandoffEdge GF)}
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF} {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool qTargets : FracMap}
    {ls_pool : List Loan} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff}
    {u : Unnamed} {ℓ : Loan} {σ : SymId} {τ : Ty}
    (hlook : Ω (.unnamed u) = some (.borrowMut ℓ (.sym σ τ)) ∨
      Ω (.unnamed u) = some (.borrowMut ℓ (.symB σ τ))) :
    OwnStateNestedOpen (GF := GF) retiredId? edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
      fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
    ⌜∃ hv, ρ.vars.lookup? (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)⌝ ∗
      OwnStateNestedOpen (GF := GF) retiredId? edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  iintro Hst
  irevert Hst; unfold OwnStateNestedOpen
  iintro ⟨%hpure, Henv, Habs, Hpool, Hsb⟩
  rcases hlook with h1 | h2
  · icases (BI.BigSepM.bigSepM_lookup_acc (M := LLBCSharp.StateF) h1) $$ Henv with ⟨Hentry, Hclose⟩
    cases hu : uMap u with
    | none =>
      irevert Hentry; dsimp only [OwnIdEntry, OwnAnonEntry]; rw [hu]
      iintro ⟨%_, %_, ⟨%hnb, _⟩, _⟩; simp [valHasNoBorrowMutAndLoans] at hnb
    | some u_pl =>
      irevert Hentry; dsimp only [OwnIdEntry, OwnAnonEntry]; rw [hu]
      iintro ⟨%v_llbc, %hv, %hρ, Hpt, Hv⟩
      irevert Hv; dsimp only [OwnValLoanFrac]
      iintro ⟨%v_in, %hllbc, ⟨%hlook_sym, %hplain, %hsz, %hfb, %hfl⟩⟩
      isplitl []
      · ipureintro; exact ⟨hv, hlook_sym, hplain.valHasType⟩
      isplitl []; · ipureintro; exact hpure
      isplitl [Hpt Hclose]
      · iapply Hclose
        iexists v_llbc, hv; isplitl []; · ipureintro; exact hρ
        isplitl [Hpt]; · iexact Hpt
        iexists v_in; isplitl []; · ipureintro; exact hllbc
        ipureintro; exact ⟨hlook_sym, hplain, hsz, hfb, hfl⟩
      isplitl [Habs]; · iexact Habs
      isplitl [Hpool]; · iexact Hpool
      iexact Hsb
  · icases (BI.BigSepM.bigSepM_lookup_acc (M := LLBCSharp.StateF) h2) $$ Henv with ⟨Hentry, Hclose⟩
    cases hu : uMap u with
    | none =>
      irevert Hentry; dsimp only [OwnIdEntry, OwnAnonEntry]; rw [hu]
      iintro ⟨%_, %_, ⟨%hnb, _⟩, _⟩; simp [valHasNoBorrowMutAndLoans] at hnb
    | some u_pl =>
      irevert Hentry; dsimp only [OwnIdEntry, OwnAnonEntry]; rw [hu]
      iintro ⟨%v_llbc, %hv, %hρ, Hpt, Hv⟩
      irevert Hv; dsimp only [OwnValLoanFrac]
      iintro ⟨%v_in, %hllbc, %shrOrig, %hlook_sym, %hS_sym, %hm_own, %htok, %hsz, %hfb, %hfl⟩
      isplitl []
      · ipureintro; exact ⟨hv, hlook_sym, hm_own.valHasType⟩
      isplitl []; · ipureintro; exact hpure
      isplitl [Hpt Hclose]
      · iapply Hclose
        iexists v_llbc, hv; isplitl []; · ipureintro; exact hρ
        isplitl [Hpt]; · iexact Hpt
        iexists v_in; isplitl []; · ipureintro; exact hllbc
        iexists shrOrig; ipureintro; exact ⟨hlook_sym, hS_sym, hm_own, htok, hsz, hfb, hfl⟩
      isplitl [Habs]; · iexact Habs
      isplitl [Hpool]; · iexact Hpool
      iexact Hsb

private theorem ownStateNestedOpen_pairs_ty {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {retiredId? : Option AbsId} {edges : List (HandoffEdge GF)}
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF} {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool qTargets : FracMap}
    {ls_pool : List Loan} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} :
    ∀ (ps : List (Unnamed × SymId × Ty)),
      (∀ p ∈ ps, ∃ ℓ, Ω (.unnamed p.1) = some (.borrowMut ℓ (.sym p.2.1 p.2.2)) ∨
        Ω (.unnamed p.1) = some (.borrowMut ℓ (.symB p.2.1 p.2.2))) →
      OwnStateNestedOpen (GF := GF) retiredId? edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ⌜∀ p ∈ ps, ∃ hv, ρ.vars.lookup? (.sym p.2.1) = some hv ∧ DataValHasTy hv (eraseTyData p.2.2)⌝ ∗
        OwnStateNestedOpen (GF := GF) retiredId? edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
          fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ
  | [], _ => by iintro H; isplitl []; · { ipureintro; intro _ h; cases h }; iexact H
  | (u, σ, τ) :: rest, hps => by
    iintro H
    obtain ⟨ℓ, hl⟩ := hps (u, σ, τ) List.mem_cons_self
    icases (ownStateNestedOpen_borrowMut_sym_ty hl) $$ H with ⟨%h1, H⟩
    icases (ownStateNestedOpen_pairs_ty rest fun p hp => hps p (List.mem_cons_of_mem _ hp)) $$ H with ⟨%hrest, H⟩
    isplitl []
    · ipureintro; intro p hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact h1
      · exact hrest p htl
    · iexact H

private theorem endAbs_extSymCtxPin
    {S_sym_ext S_sym S_sym_mid : SymCtx} {Ω Ω_mid Ω_p : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    {links : List ProjReleaseLink}
    (hExt : ExtSymCtxPinNested S_sym_ext S_sym Ω)
    (hnd_abs : (Ω.abs.map RegionAbs.absId).Nodup)
    (hmemA : A ∈ Ω.abs)
    (hall_mid : Ω_mid.AllUniqueAbs)
    (hrel : ReleaseAbsValsNestedI A.projs (Ω.removeAbs A.absId) A.vals Ω_mid pairs nestedPairs shrPairs kpPairs)
    (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs kpPairs Ω_p links)
    (hnotInProjs_nested : ∀ u ℓ σ τ, (u, ℓ, σ, τ) ∈ nestedPairs → (A.projs.any fun p => p.symId == σ) = Bool.false)
    (hp_props : ∀ p ∈ pairs, (Ω.removeAbs A.absId).get? (.unnamed p.1) = none ∧
      (Ω.removeAbs A.absId).FreshSym p.2.1 ∧ ∃ ℓ,
        Ω_mid.get? (.unnamed p.1) = some (.borrowMut ℓ (.sym p.2.1 p.2.2)) ∨
        Ω_mid.get? (.unnamed p.1) = some (.borrowMut ℓ (.symB p.2.1 p.2.2)))
    (hnested_sub_pairs : ∀ q ∈ nestedPairs, (q.1, q.2.2.1, q.2.2.2) ∈ pairs)
    (hkp_fresh : ∀ p ∈ kpPairs, (Ω.removeAbs A.absId).FreshSym p.2)
    (hS_keep : ∀ σ, ¬ (Ω.removeAbs A.absId).FreshSym σ → S_sym_mid σ = S_sym σ) :
    ExtSymCtxPinNested S_sym_ext S_sym_mid (Ω_p.removeWaitsOnAll A.absId) := by
  intro σ sr hs
  obtain ⟨⟨B, hB, τ_b, R_b, hpB⟩, hnl, hnv, hss⟩ := hExt σ sr hs
  have hnokp : ∀ s_o, (s_o, σ) ∉ kpPairs := fun s_o hm_kp => by
    by_cases hBA : B.absId = A.absId
    · have hEq := abs_eq_of_nodup hnd_abs hB hmemA hBA; subst B
      have hnot := ReleaseAbsValsNestedI.keyPres_notInProjs hrel hm_kp
      have hany : (A.projs.any fun q => q.symId == σ) = Bool.true :=
        List.any_eq_true.mpr ⟨AbsProj.projBorrows σ τ_b R_b, hpB, by simp [AbsProj.symId]⟩
      rw [hnot] at hany; cases hany
    · exact hkp_fresh (s_o, σ) hm_kp (.inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBA⟩, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hpB, by simp [AbsProj.containsSym]⟩⟩)
  have hnn : ∀ u ℓ τ', (u, ℓ, σ, τ') ∉ nestedPairs := fun u ℓ τ' hmn => by
    by_cases hBA : B.absId = A.absId
    · have hEq := abs_eq_of_nodup hnd_abs hB hmemA hBA; subst B
      have hnot := hnotInProjs_nested u ℓ σ τ' hmn
      have hany : (A.projs.any fun q => q.symId == σ) = Bool.true :=
        List.any_eq_true.mpr ⟨AbsProj.projBorrows σ τ_b R_b, hpB, by simp [AbsProj.symId]⟩
      rw [hnot] at hany; cases hany
    · exact (hp_props (u, σ, τ') (hnested_sub_pairs _ hmn)).2.1
        (.inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBA⟩, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨_, hpB, by simp [AbsProj.containsSym]⟩⟩)
  have hfs_rem : ¬ (Ω.removeAbs A.absId).FreshSym σ := fun hfs => by
    by_cases hBA : B.absId = A.absId
    · have hEq := abs_eq_of_nodup hnd_abs hB hmemA hBA; subst B
      exact ReleaseAbsProjsI.projBorrows_not_in_projs_local hrelProjs hall_mid hpB hnokp
        (releaseAbsValsNested_fresh_no_projLoans hrel hfs hnn)
    · exact hfs (.inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBA⟩, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hpB, by simp [AbsProj.containsSym]⟩⟩)
  have hBne : B.absId ≠ A.absId := fun hBA => by
    have hEq := abs_eq_of_nodup hnd_abs hB hmemA hBA; subst B
    have hnl_mid := ReleaseAbsValsNestedI.not_freshSym_no_projLoans hrel hfs_rem
      fun C hC τ' R' hcp => hnl C (List.mem_filter.mp hC).1 _ hcp rfl rfl
    exact ReleaseAbsProjsI.projBorrows_not_in_projs_local hrelProjs hall_mid hpB hnokp
      fun C hC p hp hpl heq => by
        cases p with
        | projLoans _ _ _ => subst heq; exact hnl_mid C hC _ _ hp
        | _ => simp [AbsProj.isProjLoans] at hpl
  have hB_rem : B ∈ (Ω.removeAbs A.absId).abs := List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBne⟩
  obtain ⟨C_mid, hC_mid, _, hpb_mid⟩ := ReleaseAbsValsNestedI.projBorrows_mem hrel B hB_rem σ τ_b R_b hpB
  have hnl_mid : ∀ C ∈ Ω_mid.abs, ∀ p ∈ C.projs, p.isProjLoans = Bool.true → p.symId ≠ σ := by
    have h0 := ReleaseAbsValsNestedI.not_freshSym_no_projLoans hrel hfs_rem
      fun C hC τ' R' hcp => hnl C (List.mem_filter.mp hC).1 _ hcp rfl rfl
    intro C hC p hp hpl heq
    cases p with
    | projLoans _ _ _ => subst heq; exact h0 C hC _ _ hp
    | _ => simp [AbsProj.isProjLoans] at hpl
  obtain ⟨⟨C_p, hC_p, τ_p, R_p, hpb_p⟩, hnl_p⟩ :=
    ReleaseAbsProjsI.preserves_projBorrows_noProjLoans_local hrelProjs hall_mid ⟨C_mid, hC_mid, τ_b, R_b, hpb_mid⟩ hnokp hnl_mid
  refine ⟨⟨C_p.removeWaitsOn A.absId, List.mem_map.mpr ⟨C_p, hC_p, rfl⟩, τ_p, R_p, hpb_p⟩,
    fun C hC p hp hpl => by obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC; exact hnl_p C₀ hC₀ p hp hpl,
    fun hvs => ?_, (hS_keep σ hfs_rem).trans hss⟩
  rcases hvs with ⟨id, w, hg, hw⟩ | ⟨C, hC, hCw⟩
  · have hget_cases : ∀ {ps_r : List AbsProj} {Ω_a Ω_b : State} {vs_r ps_o nps_o sps_o kps_o},
        ReleaseAbsValsNestedI ps_r Ω_a vs_r Ω_b ps_o nps_o sps_o kps_o →
        ∀ {id w}, Ω_b id = some w →
          Ω_a id = some w ∨
          (∃ u σ₀ τ₀ ℓ₀, id = .unnamed u ∧ (u, σ₀, τ₀) ∈ ps_o ∧
            (w = .borrowMut ℓ₀ (.sym σ₀ τ₀) ∨ w = .borrowMut ℓ₀ (.symB σ₀ τ₀))) ∨
          (∃ u ℓ₀ τ₀, id = .unnamed u ∧ (u, ℓ₀, τ₀) ∈ sps_o ∧ w = .borrowShr ℓ₀ τ₀) := by
      intro ps_r Ω_a Ω_b vs_r ps_o nps_o sps_o kps_o hr
      induction hr with
      | nil => intro id w h; exact .inl h
      | plain _ _ ih => exact ih
      | @sharedBorrow _ _ ℓ₀ τ₀ _ u₀ _ _ _ _ _ _ ih =>
        intro id w h; rcases ih h with hg₀ | hm | hs
        · by_cases he : id = .unnamed u₀
          · subst he; rw [State.set_self] at hg₀; cases hg₀; exact .inr (.inr ⟨u₀, ℓ₀, τ₀, rfl, .head _, rfl⟩)
          · rw [State.set_ne _ _ he] at hg₀; exact .inl hg₀
        · exact .inr (.inl hm)
        · obtain ⟨u, ℓ', τ', hid, hm, hw⟩ := hs; exact .inr (.inr ⟨u, ℓ', τ', hid, .tail _ hm, hw⟩)
      | @mutBorrow _ _ ℓ₀ _ _ u₀ σ₀ τ₀ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
        intro id w h; rcases ih h with hg₀ | ⟨u, s, t, l, hid, hm, hw⟩ | hs
        · by_cases he : id = .unnamed u₀
          · subst he; rw [State.set_self] at hg₀; cases hg₀
            exact .inr (.inl ⟨u₀, σ₀, τ₀, ℓ₀, rfl, .head _, .inl rfl⟩)
          · rw [State.set_ne _ _ he] at hg₀; exact .inl hg₀
        · exact .inr (.inl ⟨u, s, t, l, hid, .tail _ hm, hw⟩)
        · exact .inr (.inr hs)
      | @mutBorrowKeyPres _ _ ℓ₀ u₀ _ σ_new τ₀ _ _ _ _ _ _ _ _ _ _ _ ih =>
        intro id w h; rcases ih h with hg₀ | ⟨u, s, t, l, hid, hm, hw⟩ | hs
        · by_cases he : id = .unnamed u₀
          · subst he; rw [State.set_self] at hg₀; cases hg₀
            exact .inr (.inl ⟨u₀, σ_new, τ₀, ℓ₀, rfl, .head _, .inr rfl⟩)
          · rw [State.set_ne _ _ he] at hg₀; exact .inl hg₀
        · exact .inr (.inl ⟨u, s, t, l, hid, .tail _ hm, hw⟩)
        · exact .inr (.inr hs)
      | @mutBorrowPending _ _ ℓ₀ u₀ σ_new τ_in _ _ _ _ _ _ _ _ _ _ _ _ ih =>
        intro id w h; rcases ih h with hg₀ | ⟨u, s, t, l, hid, hm, hw⟩ | hs
        · rw [State.resolvePendingLoanProjs_vars] at hg₀
          by_cases he : id = .unnamed u₀
          · subst he; rw [State.set_self] at hg₀; cases hg₀
            exact .inr (.inl ⟨u₀, σ_new, τ_in, ℓ₀, rfl, .head _, .inr rfl⟩)
          · rw [State.set_ne _ _ he] at hg₀; exact .inl hg₀
        · exact .inr (.inl ⟨u, s, t, l, hid, .tail _ hm, hw⟩)
        · exact .inr (.inr hs)
    have hg' : Ω_mid id = some w := (ReleaseAbsProjsI.env_eq hrelProjs id).symm ▸ hg
    rcases hget_cases hrel hg' with
      hg₀ | ⟨u, σ₀, τ₀, ℓ₀, rfl, hm_p, hw₀ | hw₀⟩ | ⟨u, ℓ₀, τ₀, rfl, _, rfl⟩
    · exact hnv (.inl ⟨id, w, hg₀, hw⟩)
    · subst hw₀; simp only [Val.containsSym, beq_iff_eq] at hw; subst hw
      exact hfs_rem (hp_props _ hm_p).2.1
    · subst hw₀; simp only [Val.containsSym, beq_iff_eq] at hw; subst hw
      exact hfs_rem (hp_props _ hm_p).2.1
    · simp [Val.containsSym] at hw
  · obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
    obtain ⟨C₁, hC₁, _, _, hvals₁⟩ := (ReleaseAbsProjsI.abs_vals_mem hrelProjs).1 C₀ hC₀
    obtain ⟨C₂, hC₂, _, hv_eq, _⟩ := (ReleaseAbsValsNestedI.abs_vals_mem hrel).1 C₁ hC₁
    dsimp [RegionAbs.removeWaitsOn, RegionAbs.containsValsSym] at hCw
    exact hnv (.inr ⟨C₂, (List.mem_filter.mp hC₂).1, by simpa [RegionAbs.containsValsSym, ← hv_eq, ← hvals₁] using hCw⟩)

private theorem releaseAbsValsNested_nestedPairs_mem_vals {ps : List AbsProj} {Ω₀ Ω₁ : State}
    {vs : List Val} {prs nps sps kps}
    (hr : ReleaseAbsValsNestedI ps Ω₀ vs Ω₁ prs nps sps kps) :
    ∀ u ℓ σ τ_in, (u, ℓ, σ, τ_in) ∈ nps → Val.borrowMut ℓ (.ignored τ_in) ∈ vs := by
  induction hr with
  | nil => intro _ _ _ _ hm; cases hm
  | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih
  | mutBorrowKeyPres _ _ _ _ _ _ ih =>
    intro u ℓ σ τ_in hm; exact List.mem_cons_of_mem _ (ih u ℓ σ τ_in hm)
  | @mutBorrowPending _ _ ℓ₀ u₀ σ₀ τ₀ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro u ℓ σ τ_in hm
    rcases List.mem_cons.mp hm with heq | htl
    · cases heq; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih u ℓ σ τ_in htl)

private theorem pendingProjLoans_ty_eq_of_borrowMut_mem {Ω : State} {A B' : RegionAbs}
    {ℓ : Loan} {τ τ_in : Ty}
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup)
    (hubm : (Ω.abs.map fun C => (C.vals.map (Val.countBorrowMut ℓ)).sum).sum ≤ 1)
    (hmemA : A ∈ Ω.abs) (hmemB : B' ∈ Ω.abs)
    (hbm_in : Val.borrowMut ℓ (.ignored τ_in) ∈ A.vals)
    (hbm' : Val.borrowMut ℓ (.ignored τ) ∈ B'.vals) :
    τ = τ_in := by
  have hge_one : ∀ {vs : List Val} {w : Ty},
      Val.borrowMut ℓ (.ignored w) ∈ vs → 1 ≤ (vs.map (Val.countBorrowMut ℓ)).sum := by
    intro vs w hm
    have hle := le_sum_of_mem_nat (Val.countBorrowMut ℓ) hm
    have hc : Val.countBorrowMut ℓ (Val.borrowMut ℓ (.ignored w)) = 1 := by
      simp [Val.countBorrowMut]
    omega
  have hBA' : B'.absId = A.absId := Classical.byContradiction fun hne => by
    have hsplit : ∀ (xs : List RegionAbs) (X Y : RegionAbs),
        (xs.map RegionAbs.absId).Nodup → X ∈ xs → Y ∈ xs → X.absId ≠ Y.absId →
        (X.vals.map (Val.countBorrowMut ℓ)).sum + (Y.vals.map (Val.countBorrowMut ℓ)).sum ≤
          (xs.map fun C => (C.vals.map (Val.countBorrowMut ℓ)).sum).sum := by
      intro xs X Y hndx hmX hmY hneXY
      induction xs with
      | nil => cases hmX
      | cons Z zs ihz =>
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hndx
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmX with rfl | hmX' <;> rcases List.mem_cons.mp hmY with hmY0 | hmY'
        · exact False.elim (hneXY (congrArg RegionAbs.absId hmY0).symm)
        · have hleY := le_sum_of_mem_nat (fun C => (C.vals.map (Val.countBorrowMut ℓ)).sum) hmY'; omega
        · rw [hmY0]; have hleX := le_sum_of_mem_nat (fun C => (C.vals.map (Val.countBorrowMut ℓ)).sum) hmX'; omega
        · have ihle := ihz hndx.2 hmX' hmY'; omega
    have hgeA := hge_one hbm_in
    have hgeB := hge_one hbm'
    have hle := Nat.le_trans (hsplit Ω.abs A B' hnd hmemA hmemB (Ne.symm hne)) hubm
    omega
  have hBeq := abs_eq_of_nodup hnd hmemB hmemA hBA'
  rw [hBeq] at hbm'
  have hnd_A : (A.vals.map (Val.countBorrowMut ℓ)).sum ≤ 1 :=
    Nat.le_trans (le_sum_of_mem_nat (fun C => (C.vals.map (Val.countBorrowMut ℓ)).sum) hmemA) hubm
  have hval_eq : ∀ (vs : List Val), (vs.map (Val.countBorrowMut ℓ)).sum ≤ 1 →
      Val.borrowMut ℓ (.ignored τ) ∈ vs → Val.borrowMut ℓ (.ignored τ_in) ∈ vs → τ = τ_in := by
    intro vs hsum h1 h2
    induction vs with
    | nil => cases h1
    | cons x xs ihx =>
      simp only [List.map_cons, List.sum_cons] at hsum
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with h20 | h2'
      · exact (Val.ignored.inj (Val.borrowMut.inj h20).2).symm
      · have hge := hge_one h2'
        have hc : Val.countBorrowMut ℓ (Val.borrowMut ℓ (.ignored τ)) = 1 := by simp [Val.countBorrowMut]
        omega
      · have hge := hge_one h1'
        have hc : Val.countBorrowMut ℓ (Val.borrowMut ℓ (.ignored τ_in)) = 1 := by simp [Val.countBorrowMut]
        rw [← h20] at hsum; omega
      · exact ihx (by omega) h1' h2'
  exact hval_eq A.vals hnd_A hbm' hbm_in

theorem reorg_endAbstractionNested_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} {m : SymMode}
    {ctx : NestedResCtx GF} {Ω Ω_mid Ω_p : State} {ρ : SemEnv Eff} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    {links : List ProjReleaseLink} {R : Type} {Φ_panic : IProp GF}
    {k k_shr : ContITree Eff R} {Φ : R → IProp GF}
    (hwf : NestedReorgWF Ω ρ) (_hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hA : Ω.findAbs? A.absId = some A)
    (hnoLoans : A.hasNoActiveLoans = Bool.true)
    (hwaits : A.waitsOn = [])
    (hrel : ReleaseAbsValsNestedI A.projs (Ω.removeAbs A.absId) A.vals Ω_mid
      pairs nestedPairs shrPairs kpPairs)
    (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs kpPairs Ω_p links)
    (hshr : BindShrReleasesITree (Ω.removeAbs A.absId) shrPairs k k_shr)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hctxWF : UniversalNestedCtxWF ctx)
    (hresolved : ∀ ℓ τ R, (∃ C ∈ (Ω.removeAbs A.absId).abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
      Val.borrowMut ℓ (.ignored τ) ∈ A.vals → ∃ u σ_new τ', (u, ℓ, σ_new, τ') ∈ nestedPairs)
    (hnotInProjs_nested : ∀ u ℓ σ τ, (u, ℓ, σ, τ) ∈ nestedPairs →
      (A.projs.any fun p => p.symId == σ) = Bool.false) :
    ⊢ OwnStateNestedFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith M Φ_panic
        (applyReorgEndAbsNestedITree A (Ω.removeAbs A.absId).abs Ω_p links pairs nestedPairs k_shr ρ) Φ -∗
      LLBC.Iris.LUpd γt M iprop(∃ ρ', ⌜NestedReorgWF (Ω_p.removeWaitsOnAll A.absId) ρ'⌝ ∗
        OwnStateNestedFrameAt γt M bMap qTargets L_ext S_ext ctx (Ω_p.removeWaitsOnAll A.absId) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith M Φ_panic (k ρ') Φ) := by
  have hrel_nonNested : ∀ u σ τ, (u, σ, τ) ∈ pairs →
      (∀ kp ∈ kpPairs, kp.2 ≠ σ) → (∀ ℓ, (u, ℓ, σ, τ) ∉ nestedPairs) →
      (τ.hasBorrows && τ.flatMut) = Bool.false := by
    have hgo : ∀ {ps : List AbsProj} {Ω₀ Ω₁ : State} {vs : List Val}
        {ps_r nps_r sps_r kps_r},
        ReleaseAbsValsNestedI ps Ω₀ vs Ω₁ ps_r nps_r sps_r kps_r →
        ∀ u σ τ, (u, σ, τ) ∈ ps_r →
          (∀ kp ∈ kps_r, kp.2 ≠ σ) → (∀ ℓ, (u, ℓ, σ, τ) ∉ nps_r) →
          (τ.hasBorrows && τ.flatMut) = Bool.false := by
      intro ps Ω₀ Ω₁ vs ps_r nps_r sps_r kps_r hr
      induction hr with
      | nil => intro _ _ _ hm; cases hm
      | plain _ _ ih | sharedBorrow _ _ ih => exact ih
      | @mutBorrow _ _ _ _ _ u₀ σ₀ τ₀ _ _ _ _ _ _ _ _ _ _ _ hnn ih =>
        intro u σ τ hm hkp hnp
        rcases List.mem_cons.mp hm with heq | htl
        · cases heq; exact hnn
        · exact ih u σ τ htl hkp hnp
      | @mutBorrowKeyPres _ _ _ u₀ _ σ_new τ₀ _ _ _ _ _ _ _ _ _ _ _ ih =>
        intro u σ τ hm hkp hnp
        rcases List.mem_cons.mp hm with heq | htl
        · cases heq; exact False.elim (hkp _ (.head _) rfl)
        · exact ih u σ τ htl (fun kp hk => hkp kp (.tail _ hk)) hnp
      | @mutBorrowPending _ _ ℓ₀ u₀ σ_new τ₀ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
        intro u σ τ hm hkp hnp
        rcases List.mem_cons.mp hm with heq | htl
        · cases heq; exact False.elim (hnp ℓ₀ (.head _))
        · exact ih u σ τ htl hkp (fun ℓ₁ hm₁ => hnp ℓ₁ (.tail _ hm₁))
    exact hgo hrel
  have hloanChild := hctxWF.loanChildSlot_isChildOut
  have hresBor : ∀ ℓ, (∀ v shr, ctx.resBor ℓ v shr ⊢ ctx.resBor ℓ v shr ∗ ctx.resBor ℓ v shr) ∨
      ((Ω.removeAbs A.absId).abs.map fun C => C.projs.countP fun p => p.isPendingProjLoans && p.containsLoan ℓ).sum ≤ 1 :=
    fun ℓ => .inl (hctxWF.hresBor_dup ℓ)
  have hmemA : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hA_noProjLoans : ∀ p ∈ A.projs, p.isProjLoans = Bool.false := by
    have h := hnoLoans
    simp only [RegionAbs.hasNoActiveLoans, RegionAbs.hasNoLoans, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at h
    intro p hp; have := h.2 p hp; cases p <;> simp_all [AbsProj.isActiveProj, AbsProj.isProjLoans]
  have hA_noPending := ReleaseAbsProjsI.projs_no_pending hrelProjs
  have hA_nil_inSlots : A.projs.filterMap AbsProj.projLoansSlotData? = [] := by
    rw [List.filterMap_eq_nil_iff]; intro p hp
    cases p with
    | projLoans _ _ _ => have := hA_noProjLoans _ hp; simp [AbsProj.isProjLoans] at this
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => rfl
  have hA_nil_pendLoans : A.pendingProjLoansData = [] := by
    dsimp only [RegionAbs.pendingProjLoansData]
    rw [List.filterMap_eq_nil_iff]; intro p hp
    cases p with
    | pendingProjLoans _ _ _ => have := hA_noPending _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => rfl
  have hA_nil_pendBorrows : A.pendingProjBorrowsData = [] := by
    dsimp only [RegionAbs.pendingProjBorrowsData]
    rw [List.filterMap_eq_nil_iff]; intro p hp
    cases p with
    | pendingProjBorrows _ _ _ => have := hA_noPending _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | keyPres _ _ _ => rfl
  have hA_allOut_eq : A.allOutSlotData = A.outSlotData :=
    RegionAbs.allOutSlotData_eq_of_no_pending hA_noPending
  obtain ⟨hnd_u_all, hnd_sym, hp_props, hnested_sub_pairs, hq_props⟩ := ReleaseAbsValsNestedI.props hrel
  have hnd_u : (pairs.map Prod.fst).Nodup := (List.nodup_append.mp hnd_u_all).1
  have hnd_shr_u : (shrPairs.map Prod.fst).Nodup := (List.nodup_append.mp hnd_u_all).2.1
  have hdisj_u : ∀ p ∈ pairs, ∀ q ∈ shrPairs, p.1 ≠ q.1 := fun p hp q hq heq =>
    (List.nodup_append.mp hnd_u_all).2.2 p.1 (List.mem_map_of_mem hp) q.1 (List.mem_map_of_mem hq) heq
  obtain ⟨hvals_lm, hvals_bm_len, hshr_mem⟩ := ReleaseAbsValsNestedI.abs_props hrel
  have hA_no_shr : ∀ ℓ, A.containsLoanShr ℓ = Bool.false := fun ℓ => by
    cases hc : A.containsLoanShr ℓ
    · rfl
    · simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
      rcases hc with ⟨z, hz, hc⟩
      have h0 := ReleaseAbsValsNestedI.vals_countLoanShr_zero hrel hz ℓ
      have hfalse : ∀ w : Val, w.countLoanShr ℓ = 0 → w.containsLoanShr ℓ = Bool.false := by
        intro w hw; induction w <;> simp_all [Val.countLoanShr, Val.containsLoanShr]
      rw [hfalse z h0] at hc; cases hc
  have hA_lm : regionAbsLoanMutTys A = [] := hvals_lm
  have hA_numLm : A.numLoansMut = 0 := by rw [← regionAbsLoanMutTys_length A, hA_lm]; rfl
  have hA_numIn : A.numInSlots = 0 := by
    rw [RegionAbs.numInSlots_eq, hA_numLm]
    change 0 + (A.projs.filterMap AbsProj.projLoansSlotData?).length = 0
    rw [hA_nil_inSlots]; rfl
  have hA_lm_data : A.vals.flatMap Val.activeLoansMutData = [] := by
    have h0 : ∀ w : Val, activeLoanMutTys w = [] → w.activeLoansMutData = [] := by
      intro w hw; induction w <;> simp_all [activeLoanMutTys, Val.activeLoansMutData]
    rw [List.flatMap_eq_nil_iff] at hvals_lm ⊢
    intro z hz; exact h0 z (hvals_lm z hz)
  have hA_allIn_nil : A.allInSlotData ctx.childTys = [] := by
    dsimp only [RegionAbs.allInSlotData, RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData,
      RegionAbs.childOutSlotData]
    rw [hA_lm_data, hA_nil_inSlots, hA_nil_pendLoans, hwaits]; rfl
  have hfind_rem : ∀ ℓ', (Ω.removeAbs A.absId).findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ' := by
    intro ℓ'
    refine findSharedLoanVal?_removeAbs_no_loanShr hwf.allUniqueAbs hwf.uniqueLoanShr hA
      fun z hz => ReleaseAbsValsNestedI.vals_countLoanShr_zero hrel hz ℓ'
  unfold OwnStateNestedFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hExt, Hst⟩ Hwp
  icases OwnStateNested.extract_backs_n $$ Hst with ⟨%hbacks, Hst⟩
  icases OwnStateNested.extract_pure_n $$ Hst with
    ⟨⟨%hnd_abs, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hchildTys, %hremAbs_st⟩, Hst⟩
  have hremAbs := hremAbs_st A hmemA
  ihave Hst_w := OwnStateNested.weaken_L_ext $$ Hst
  icases (OwnStateNested.removeAbs_nested hmemA hwaits) $$ Hst_w with
    ⟨%edges, HA, _Hsb_A, Hpool, Hclose_rem⟩
  irevert HA; dsimp only [OwnAbsEntryNested, InterpAbsNested]
  iintro ⟨_, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hback_look, %hq_req_sub, _, _⟩, Hraw, Hpsh_held, Hpmut_held, Hres_held, %hf_out_sub, Hinter_both⟩
  icases BI.and_elim_r $$ Hinter_both with Hinter
  have hq_req_none : ∀ ℓ, fracsReq A.absId ℓ = none := fun ℓ => by
    cases h : fracsReq A.absId ℓ
    · rfl
    · have hc := hq_req_sub ℓ (by simp [h]); rw [hA_no_shr ℓ] at hc; cases hc
  let Ψ_end : List DataVal → IProp GF := fun allOuts =>
    let outVals := allOuts.take A.allOutSlotData.length
    let childVals := allOuts.drop A.allOutSlotData.length
    let ρ₁ := bindEndAbsPairs outVals pairs 0 ρ
    let ρ₂ := applyPendingLoanWrapsITree ctx.childTys (Ω.removeAbs A.absId).abs nestedPairs ρ₁
    match applyProjLinksNestedITree ctx.childTys Ω_p.abs (A.allOutSlotData.zip outVals) links ρ₂ with
    | some ρ₃ =>
      let ρ₄ := applyChildOutsITree A.absId childVals ctx.childTys Ω_p.abs ρ₃
      LeanDev.ITree.Iris.wpMWith M Φ_panic (k_shr ρ₄) Φ
    | none => iprop(|={M}=> Φ_panic)
  ihave Hwp_app' : LeanDev.ITree.Iris.wpMWith M Φ_panic (v_back []) Ψ_end $$ [Hwp]
  · irevert Hwp
    dsimp only [LeanDev.ITree.Iris.wpMWith, Ψ_end]
    rw [wpWith_applyReorgEndAbsNestedITree _ M Φ_panic A (Ω.removeAbs A.absId).abs Ω_p links pairs nestedPairs k_shr ρ hback_look Φ]
    dsimp only
    have hrel_childOut : ∀ {ps_r : List AbsProj} {Ω_a Ω_b : State} {vs_r ps₁ nps₁ sps₁ kps₁},
        ReleaseAbsValsNestedI ps_r Ω_a vs_r Ω_b ps₁ nps₁ sps₁ kps₁ →
        ∀ B ∈ Ω_a.abs, ∃ B' ∈ Ω_b.abs, B'.absId = B.absId ∧ B'.childOutTys = B.childOutTys ∧ B'.waitsOn = B.waitsOn := by
      intro ps_r Ω_a Ω_b vs_r ps₁ nps₁ sps₁ kps₁ hr
      induction hr with
      | nil => intro B hB; exact ⟨B, hB, rfl, rfl, rfl⟩
      | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih
      | mutBorrowKeyPres _ _ _ _ _ _ ih => exact ih
      | mutBorrowPending _ _ _ _ _ _ _ ih =>
        intro B hB
        obtain ⟨B', hB', h1, h2, h3⟩ := ih _ (List.mem_map.mpr ⟨B, hB, rfl⟩)
        exact ⟨B', hB', h1, h2, h3⟩
    have hprojs_childOut : ∀ {Ω_a Ω_b : State} {ps_x kp_x lk_x},
        ReleaseAbsProjsI Ω_a ps_x kp_x Ω_b lk_x →
        ∀ B ∈ Ω_a.abs, ∃ B' ∈ Ω_b.abs, B'.absId = B.absId ∧ B'.childOutTys = B.childOutTys ∧ B'.waitsOn = B.waitsOn := by
      intro Ω_a Ω_b ps_x kp_x lk_x hr
      induction hr with
      | nil => intro B hB; exact ⟨B, hB, rfl, rfl, rfl⟩
      | keyPres _ _ _ _ _ _ _ _ ih | projBorrows _ _ _ _ _ _ _ _ _ _ ih
      | projBorrowsEmpty _ _ _ _ _ _ _ _ _ _ ih =>
        intro B hB
        obtain ⟨B', hB', h1, h2, h3⟩ := ih _ (List.mem_map.mpr ⟨B, hB, rfl⟩)
        refine ⟨B', hB', ?_, ?_, ?_⟩
        · exact h1.trans (by split <;> rfl)
        · exact h2.trans (by split <;> rfl)
        · exact h3.trans (by split <;> rfl)
    have hmap_p : Ω_p.abs.map RegionAbs.absId = (Ω.removeAbs A.absId).abs.map RegionAbs.absId := by
      have hprojs_map : ∀ {Ω_a Ω_b : State} {ps_x kp_x lk_x},
          ReleaseAbsProjsI Ω_a ps_x kp_x Ω_b lk_x →
          Ω_b.abs.map RegionAbs.absId = Ω_a.abs.map RegionAbs.absId := by
        intro Ω_a Ω_b ps_x kp_x lk_x hr
        induction hr with
        | nil => rfl
        | keyPres _ _ _ _ _ _ _ _ ih | projBorrows _ _ _ _ _ _ _ _ _ _ ih
        | projBorrowsEmpty _ _ _ _ _ _ _ _ _ _ ih =>
          rw [ih]; simp [State.updateAbsProjs, List.map_map, Function.comp_def]
          intro B _; split <;> rfl
      exact (hprojs_map hrelProjs).trans (ReleaseAbsValsNestedI.abs_map_absId hrel)
    have hnd_p : (Ω_p.abs.map RegionAbs.absId).Nodup := by
      rw [hmap_p]; exact (List.filter_sublist.map RegionAbs.absId).nodup hnd_abs
    let childTys_itree : AbsId → List DataTy := fun id =>
      if id == A.absId then A.childOutTys else Ω_p.childTysOf id
    have hct_A : childTys_itree A.absId = ctx.childTys A.absId := by
      simp [childTys_itree, hchildTys A hmemA]
    have hct_of_mem : ∀ C ∈ Ω.abs, childTys_itree C.absId = ctx.childTys C.absId := by
      intro C hC
      by_cases hCA : C.absId = A.absId
      · rw [hCA]; exact hct_A
      · have hC_rem : C ∈ (Ω.removeAbs A.absId).abs := List.mem_filter.mpr ⟨hC, bne_iff_ne.mpr hCA⟩
        obtain ⟨C_mid, hC_mid, hid₁, hct₁, _⟩ := hrel_childOut hrel C hC_rem
        obtain ⟨C_p, hC_p, hid₂, hct₂, _⟩ := hprojs_childOut hrelProjs C_mid hC_mid
        have heq_id : C_p.absId = C.absId := hid₂.trans hid₁
        simp only [childTys_itree, beq_false_of_ne hCA, Bool.false_eq_true, ↓reduceIte]
        rw [← heq_id, State.childTysOf_eq_of_mem hnd_p hC_p, hct₂, hct₁, heq_id, hchildTys C hC]
    have hct_rem : ∀ C ∈ (Ω.removeAbs A.absId).abs, ∀ cid ∈ C.waitsOn,
        childTys_itree cid = ctx.childTys cid := by
      intro C hC cid hcid
      obtain ⟨D, hD, rfl⟩ := hwf.waitsTargetsExist C (List.mem_filter.mp hC).1 cid hcid
      exact hct_of_mem D hD
    have hct_p : ∀ C ∈ Ω_p.abs, ∀ cid ∈ C.waitsOn,
        childTys_itree cid = ctx.childTys cid := by
      intro C hC cid hcid
      have hsub : ∀ {Ω_a Ω_b : State} {ps_x kp_x lk_x},
          ReleaseAbsProjsI Ω_a ps_x kp_x Ω_b lk_x →
          ∀ D ∈ Ω_b.abs, ∃ D₀ ∈ Ω_a.abs, D₀.waitsOn = D.waitsOn := by
        intro Ω_a Ω_b ps_x kp_x lk_x hr
        induction hr with
        | nil => intro D hD; exact ⟨D, hD, rfl⟩
        | keyPres _ _ _ _ _ _ _ _ ih | projBorrows _ _ _ _ _ _ _ _ _ _ ih
        | projBorrowsEmpty _ _ _ _ _ _ _ _ _ _ ih =>
          intro D hD
          obtain ⟨D₁, hD₁, hw₁⟩ := ih D hD
          obtain ⟨D₀, hD₀, rfl⟩ := List.mem_map.mp hD₁
          exact ⟨D₀, hD₀, by rw [← hw₁]; split <;> rfl⟩
      obtain ⟨C_mid, hC_mid, hwm⟩ := hsub hrelProjs C hC
      obtain ⟨C₀, hC₀, _, _, hw₀⟩ := (ReleaseAbsValsNestedI.abs_vals_mem hrel).1 C_mid hC_mid
      obtain ⟨D, hD, rfl⟩ := hwf.waitsTargetsExist C₀ (List.mem_filter.mp hC₀).1 cid (hw₀ ▸ hwm ▸ hcid)
      exact hct_of_mem D hD
    have hcongr_fn : (fun allOuts : List DataVal =>
        let outVals := allOuts.take A.allOutSlotData.length
        let childVals := allOuts.drop A.allOutSlotData.length
        let ρ₁ := bindEndAbsPairs outVals pairs 0 ρ
        let ρ₂ := applyPendingLoanWrapsITree childTys_itree (Ω.removeAbs A.absId).abs nestedPairs ρ₁
        match applyProjLinksNestedITree childTys_itree Ω_p.abs (A.allOutSlotData.zip outVals) links ρ₂ with
        | some ρ₃ =>
          let ρ₄ := applyChildOutsITree A.absId childVals childTys_itree Ω_p.abs ρ₃
          LeanDev.ITree.Iris.wpMWith M Φ_panic (k_shr ρ₄) Φ
        | none => iprop(|={M}=> Φ_panic)) = Ψ_end := by
      funext allOuts
      dsimp only [Ψ_end]
      rw [applyPendingLoanWrapsITree_congr_childTys childTys_itree ctx.childTys (Ω.removeAbs A.absId).abs nestedPairs _ hct_rem]
      rw [applyProjLinksNestedITree_congr_childTys childTys_itree ctx.childTys Ω_p.abs _ links _ hct_p]
      cases applyProjLinksNestedITree ctx.childTys Ω_p.abs (A.allOutSlotData.zip (allOuts.take A.allOutSlotData.length)) links
          (applyPendingLoanWrapsITree ctx.childTys (Ω.removeAbs A.absId).abs nestedPairs
            (bindEndAbsPairs (allOuts.take A.allOutSlotData.length) pairs 0 ρ)) with
      | none => rfl
      | some ρ₃ => dsimp only; rw [applyChildOutsITree_congr_childTys A.absId (allOuts.drop A.allOutSlotData.length) childTys_itree ctx.childTys Ω_p.abs ρ₃ hct_p]
    have hwp_ent :
        LeanDev.ITree.Iris.wpWith (LeanDev.ITree.Iris.HasMagicSpecs.mspecs (GF := GF) (E := Eff)) M Φ_panic
          (v_back []) (fun allOuts : List DataVal =>
            let outVals := allOuts.take A.allOutSlotData.length
            let childVals := allOuts.drop A.allOutSlotData.length
            let ρ₁ := bindEndAbsPairs outVals pairs 0 ρ
            let ρ₂ := applyPendingLoanWrapsITree childTys_itree (Ω.removeAbs A.absId).abs nestedPairs ρ₁
            match applyProjLinksNestedITree childTys_itree Ω_p.abs (A.allOutSlotData.zip outVals) links ρ₂ with
            | some ρ₃ =>
              let ρ₄ := applyChildOutsITree A.absId childVals childTys_itree Ω_p.abs ρ₃
              LeanDev.ITree.Iris.wpMWith M Φ_panic (k_shr ρ₄) Φ
            | none => iprop(|={M}=> Φ_panic)) ⊢
        LeanDev.ITree.Iris.wpWith (LeanDev.ITree.Iris.HasMagicSpecs.mspecs (GF := GF) (E := Eff)) M Φ_panic
          (v_back []) Ψ_end := by
      rw [hcongr_fn]
    iintro Hwp
    iapply hwp_ent
    iexact Hwp
  ihave Hmi : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys A) (List.take A.numLoansMut []) [] $$ []
  · rw [hA_lm, List.take_nil]; dsimp only [absMutLoanInputsNested]; ipureintro; trivial
  ihave Hpm_in : absProjMutInputs (GF := GF) γt S_sym A.projs ((List.drop A.numLoansMut []).take A.projLoansData.length) $$ []
  · rw [List.drop_nil, List.take_nil]; iapply (absProjMutInputs_emp_of_nil_slots hA_nil_inSlots); ipureintro; trivial
  ihave Hpend_in : absPendingProjInputs (GF := GF) γt ctx A.projs ((List.drop A.numInSlots []).take A.pendingProjLoansData.length) $$ []
  · rw [List.drop_nil, List.take_nil]
    have hnp_ppl : ∀ p ∈ A.projs, p.isPendingProjLoans = Bool.false := fun p hp => by
      have hp_f := hA_noPending p hp
      cases p with
      | pendingProjLoans _ _ _ => simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at hp_f
      | pendingProjBorrows _ _ _ => simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at hp_f
      | _ => rfl
    iapply (absPendingProjInputs_emp_of_noPending hnp_ppl)
    ipureintro; trivial
  ihave Hchild_in : absChildOutInputs ctx A.waitsOn (List.drop (A.numInSlots + A.pendingProjLoansData.length) []) $$ []
  · rw [hwaits, List.drop_nil]; dsimp only [absChildOutInputs]; ipureintro; trivial
  ihave Hps_in : absProjShrInputs (GF := GF) γt S_sym A.projs $$ []
  · iapply (absProjShrInputs_emp_of_noProjLoans hA_noProjLoans); ipureintro; trivial
  ihave Hpend_shr_in : absPendingProjShrInputs (GF := GF) γt ctx A.projs $$ []
  · have hnp_ppl : ∀ p ∈ A.projs, p.isPendingProjLoans = Bool.false := fun p hp => by
      have hp_f := hA_noPending p hp
      cases p with
      | pendingProjLoans _ _ _ => simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at hp_f
      | pendingProjBorrows _ _ _ => simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at hp_f
      | _ => rfl
    iapply (absPendingProjShrInputs_emp_of_noPending hnp_ppl)
    ipureintro; trivial
  ihave Hchild_shr_in : absChildOutShrInputs ctx A.waitsOn $$ []
  · rw [hwaits]; dsimp only [absChildOutShrInputs]; ipureintro; trivial
  ihave Hsq : shrTokBag (GF := GF) γt L S (fracsReq A.absId) [] $$ []
  · dsimp only [shrTokBag]; ipureintro; trivial
  ihave HexIn_emp : extraInsEval (GF := GF) ctx [] (appliedTable ++ (A.allInSlotData ctx.childTys).zip []) $$ []
  · dsimp only [extraInsEval, List.foldr_nil]; ipureintro; trivial
  ihave Hvs_out : LLBC.Iris.LUpd γt M iprop(∃ allOuts ls_out,
      ⌜allOuts.length = A.allOutSlotData.length + (ctx.childTys A.absId).length ∧
        ls_out.Nodup ∧ (∀ ℓ, (fracsOut A.absId ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
      Ψ_end allOuts ∗
      absMutBorrowOutputsWithKPNested γt L S_sym ctx A.projs (regionAbsBorrowMutTys A)
        ((allOuts.take A.allOutSlotData.length).take A.numBorrowsMut) ∗
      absProjMutOutputs γt S_sym A.projs
        (((allOuts.take A.allOutSlotData.length).take A.numOutSlots).drop A.numBorrowsMut) ∗
      absPendingProjOutputs γt M ctx (appliedTable ++ (A.allInSlotData ctx.childTys).zip []) A.projs
        ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) ∗
      absNestedLoanResiduals ctx (regionAbsLoanMutTys A) (List.take A.numLoansMut []) [] ∗
      ctx.remAbs A.absId (allOuts.drop A.allOutSlotData.length) ∗
      shrTokBag γt L S (fracsOut A.absId) ls_out ∗
      absProjShrOutputs γt S_sym A.projs ∗
      extraOutsEval (edgesExtraOuts edges A.absId) (allOuts.drop A.allOutSlotData.length)) $$
      [Hinter Hwp_app' Hmi Hpm_in Hpend_in Hchild_in Hpmut_held Hres_held HexIn_emp Hsq Hraw Hpsh_held Hps_in]
  · iapply LLBC.Iris.fupd_LUpd
    iapply Hinter $$ %([] : List DataVal) %([] : List (LLBC.Val × ShrList)) %Φ_panic %Ψ_end %([] : List Loan)
      %⟨by rw [hA_allIn_nil]; rfl, .nil, fun ℓ hs => by simp [hq_req_none ℓ] at hs⟩
      Hwp_app' Hmi Hpm_in Hpend_in Hchild_in Hpmut_held Hres_held HexIn_emp Hsq Hraw Hpsh_held Hps_in
  imod Hvs_out with ⟨%allOuts, %ls_out, ⟨%hret_len, %hls_out, %hcov_out⟩,
    Hwp_end, Hout_mut, Hproj_mut_out, _Hpout_pend, _Hres_out, Hrem_child, Hbag_out, Hproj_shr_out, HexOut⟩
  let outVals := allOuts.take A.allOutSlotData.length
  let childVals := allOuts.drop A.allOutSlotData.length
  have houtVals_len : outVals.length = A.numOutSlots := by
    have hle : A.allOutSlotData.length ≤ allOuts.length := by rw [hret_len]; omega
    rw [List.length_take_of_le hle, hA_allOut_eq, RegionAbs.numOutSlots]
  have hproj_mut_eq : ((allOuts.take A.allOutSlotData.length).take A.numOutSlots).drop A.numBorrowsMut =
      outVals.drop A.numBorrowsMut := by
    change (outVals.take A.numOutSlots).drop A.numBorrowsMut = outVals.drop A.numBorrowsMut
    rw [List.take_of_length_le (Nat.le_of_eq houtVals_len)]
  irevert Hproj_mut_out; rw [hproj_mut_eq]; iintro Hproj_mut_out
  have hchildVals_len : childVals.length = (ctx.childTys A.absId).length := by
    rw [List.length_drop, hret_len]; omega
  have hbm_le : A.numBorrowsMut ≤ outVals.length := by
    rw [houtVals_len, RegionAbs.numOutSlots_eq]; omega
  have htake_len : (outVals.take A.numBorrowsMut).length = A.numBorrowsMut :=
    List.length_take_of_le hbm_le
  have hlen_pairs : (outVals.take A.numBorrowsMut).length = pairs.length :=
    htake_len.trans ((regionAbsBorrowMutTys_length A).symm.trans hvals_bm_len)
  have hdrop_len : (outVals.drop A.numBorrowsMut).length = (A.projs.filterMap AbsProj.projBorrowsSlotData?).length := by
    rw [List.length_drop, houtVals_len, RegionAbs.numOutSlots_eq]; omega
  let f_pool' := FracMap.add f_pool (fracsOut A.absId)
  let ls_pool' := mergeLoanList ls_pool ls_out
  have hft_rem : FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.removeAbs A.absId).env fracsEnv)
      (foldAbsFrac (Ω.removeAbs A.absId).abs fracsOut)) =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut)) := by
    dsimp only [State.removeAbs]
    rw [foldAbsFrac_removeAbs fracsOut hmemA hnd_abs]
    funext ℓ; simp only [f_pool', FracMap.add_apply]
    rw [optQpAdd_assoc (f_pool ℓ) (fracsOut A.absId ℓ),
      ← optQpAdd_assoc (fracsOut A.absId ℓ) (foldEnvFrac Ω.env fracsEnv ℓ),
      optQpAdd_comm (fracsOut A.absId ℓ) (foldEnvFrac Ω.env fracsEnv ℓ),
      optQpAdd_assoc]
  have hagree_rem : ShrCtxLocalEvalAgree qTargets (Ω.removeAbs A.absId) ρ.vars S :=
    hagree.congr_state (fun ℓ _ _ => hfind_rem ℓ) (fun ℓ _ => hfind_rem ℓ)
  ihave Hbag' : shrTokBag (GF := GF) γt L S f_pool' ls_pool' $$ [Hpool Hbag_out]
  · iapply (shrTokBag_merge hls hls_out hcov hcov_out); iframe Hpool Hbag_out
  have hshr_has_loan : ∀ q ∈ shrPairs, Ω.containsLoanShr q.2.1 := fun q hq_mem => by
    obtain ⟨w₀, hw₀⟩ := BindShrReleasesITree.findSharedLoanVal?_of_mem hshr hq_mem
    have hcs_find : ∀ (z : Val) {w : Val}, z.findSharedLoan? q.2.1 = some w → z.containsLoanShr q.2.1 = true := by
      intro z; induction z with
      | loanShr ℓ' v' ih =>
        intro w hfz; simp only [Val.findSharedLoan?] at hfz; split at hfz
        · rename_i hbeq; simp [Val.containsLoanShr, (beq_iff_eq.mp hbeq).symm]
        · simp [Val.containsLoanShr, ih hfz]
      | pair v₀ v₁ ih₀ ih₁ =>
        intro w hfz; simp only [Val.findSharedLoan?] at hfz
        cases h₀ : v₀.findSharedLoan? q.2.1 with
        | some _ => simp [Val.containsLoanShr, ih₀ h₀]
        | none => rw [h₀] at hfz; simp [Val.containsLoanShr, ih₁ hfz]
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih => intro w hfz; exact ih hfz
      | _ => intro w hfz; simp [Val.findSharedLoan?] at hfz
    rcases (State.findSharedLoanVal?_eq_some_iff ((hwf.uniqueLoanShr q.2.1).of_removeAbs A.absId)).mp hw₀ with
      ⟨id, z, hg, hfz⟩ | ⟨B, hB, z, hz, hfz⟩
    · exact Or.inl ⟨id, z, hg, hcs_find z hfz⟩
    · exact Or.inr ⟨B, (List.mem_filter.mp hB).1, List.any_eq_true.mpr ⟨z, hz, hcs_find z hfz⟩⟩
  have hqt_shr_none : ∀ q ∈ shrPairs, qTargets q.2.1 = none := fun q hq_mem => by
    cases hqt_q : qTargets q.2.1 with
    | none => rfl
    | some q₀ => exact False.elim ((hqt q.2.1 q₀ hqt_q).2.1 (hshr_has_loan q hq_mem))
  ihave Hst_rem : OwnStateNestedOpen (some A.absId) edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
      fracsReq fracsOut f_pool' qTargets ls_pool' (fun _ => none) S_ext (Ω.removeAbs A.absId) ρ $$ [Hclose_rem Hbag']
  · iapply Hclose_rem
    · ipureintro
      refine ⟨mergeLoanList_nodup hls, fun ℓ hs => ?_, fun ℓ hc => ?_,
        fun ℓ h => by rw [hft_rem]; exact hshr_e ℓ h,
        fun ℓ B hB hcB => by rw [hft_rem]; exact hshr_a ℓ B (List.mem_filter.mp hB).1 hcB,
        fun ℓ q hq => ?_,
        fun ℓ hs => by rw [hft_rem] at hs; exact hS ℓ hs,
        fun ℓ v_shr hf => by rw [hfind_rem] at hf; exact hval ℓ v_shr hf,
        hagree_rem, (fun _ _ h => by cases h)⟩
      · rw [FracMap.isSome_add, Bool.or_eq_true] at hs
        rcases hs with h₁ | h₂
        · exact mem_mergeLoanList.mpr (.inl (hcov ℓ h₁))
        · exact mem_mergeLoanList.mpr (.inr (hcov_out ℓ h₂))
      · have hΩ_c : Ω.containsLoanShr ℓ := hc.elim Or.inl fun ⟨B, hB, hcB⟩ =>
          Or.inr ⟨B, (List.mem_filter.mp hB).1, hcB⟩
        exact optFracIsPos_add_left (hpool_res ℓ hΩ_c)
      · obtain ⟨hcbr, hnoc, hft_q⟩ := hqt ℓ q hq
        refine ⟨?_, fun hc => hnoc (hc.elim Or.inl fun ⟨B, hB, hcw⟩ => Or.inr ⟨B, (List.mem_filter.mp hB).1, hcw⟩),
          by rw [hft_rem]; exact hft_q⟩
        rcases hcbr with ⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩
        · exact Or.inl ⟨id, w, hg, hcw⟩
        · by_cases hBA : B.absId = A.absId
          · have heq := abs_eq_of_nodup hnd_abs hB hmemA hBA
            subst heq
            obtain ⟨z, hz, hcz⟩ := List.any_eq_true.mp hcw
            obtain ⟨u₀, τ₀, hm_shr⟩ := ReleaseAbsValsNestedI.vals_containsBorrowShrRes_imp hrel hz hcz
            rw [hqt_shr_none (u₀, ℓ, τ₀) hm_shr] at hq; cases hq
          · exact Or.inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBA⟩, hcw⟩
    · iexact Hbag'
  · let ρ₁ := bindEndAbsPairs outVals pairs 0 ρ
    let ρ₂ := applyPendingLoanWrapsITree ctx.childTys (Ω.removeAbs A.absId).abs nestedPairs ρ₁
    have hpairs_len : pairs.length = A.numBorrowsMut :=
      hvals_bm_len.symm.trans (regionAbsBorrowMutTys_length A)
    have hρ_pairs_unk : ∀ x, (∀ p ∈ pairs, x ≠ .sym p.2.1 ∧ x ≠ .anon p.1) →
        ρ₁.vars.lookup? x = ρ.vars.lookup? x := fun _ hx =>
      bindEndAbsPairs_lookup_ne outVals pairs 0 ρ hx
    have hρ_pairs_for : List.Forall₂ (fun p hv => ρ₁.vars.lookup? (.sym p.2.1) = some hv ∧
        ρ₁.vars.lookup? (.anon p.1) = some hv) pairs (outVals.take A.numBorrowsMut) := by
      have h := bindEndAbsPairs_forall₂ outVals pairs 0 ρ hnd_u hnd_sym (by omega)
      simpa [List.drop_zero, hpairs_len] using h
    have hsym_pairs : ∀ σ, ¬ (Ω.removeAbs A.absId).FreshSym σ →
        ρ₁.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := fun σ hnf =>
      hρ_pairs_unk (.sym σ) fun p hp =>
        ⟨fun he => hnf ((VarKey.sym.inj he).symm ▸ (hp_props p hp).2.1), fun he => by cases he⟩
    have hagree_pairs := hagree_rem.congr_env fun σ hnf => (hsym_pairs σ hnf).symm
    have hshr_ev : ∀ q ∈ shrPairs, optFracIsPos (f_pool' q.2.1) ∧
        ∃ u_pl hv_s, S q.2.1 = some (u_pl, hv_s) ∧
          EvalValData (Ω.removeAbs A.absId) ρ₁.vars (.borrowShr q.2.1 q.2.2) (some hv_s) := by
      intro q hq
      have hfq_pool : optFracIsPos (f_pool' q.2.1) :=
        optFracIsPos_add_left (hpool_res q.2.1 (hshr_has_loan q hq))
      have hS_q : (S q.2.1).isSome = Bool.true := by
        refine hS q.2.1 ?_; rw [← hft_rem, FracMap.isSome_add, hfq_pool.isSome, Bool.true_or]
      cases hSq : S q.2.1 with
      | none => rw [hSq] at hS_q; cases hS_q
      | some p =>
        rcases p with ⟨u_pl, hv_s⟩
        obtain ⟨w, hfind_w, hev_w⟩ := hagree_pairs q.2.1 u_pl hv_s (hqt_shr_none q hq) hSq
        exact ⟨hfq_pool, u_pl, hv_s, rfl, .borrowShr q.2.2 hfind_w hev_w⟩
    have hvars₂ : ρ₂.vars = ρ₁.vars :=
      applyPendingLoanWrapsITree_vars ctx.childTys (Ω.removeAbs A.absId).abs nestedPairs ρ₁
    have hbacks_rem : ∀ B ∈ (Ω.removeAbs A.absId).abs, (ρ₂.getBack B.absId).isSome = Bool.true := by
      intro B hB
      have hB0 : B ∈ Ω.abs := (List.mem_filter.mp hB).1
      -- pending wraps preserve getBack isSome
      have hpres : ∀ (np : List (Unnamed × Loan × SymId × Ty)) (absL : List RegionAbs) (ρc : SemEnv Eff),
          (∀ D ∈ (Ω.removeAbs A.absId).abs, (ρc.getBack D.absId).isSome = Bool.true) →
          ∀ D ∈ (Ω.removeAbs A.absId).abs,
            ((applyPendingLoanWrapsITree ctx.childTys absL np ρc).getBack D.absId).isSome = Bool.true := by
        intro np absL ρc hbc D hD
        induction np generalizing absL ρc with
        | nil => exact hbc D hD
        | cons hd tl iht =>
          dsimp only [applyPendingLoanWrapsITree]
          refine iht _ _ fun E hE => ?_
          clear iht tl
          induction absL generalizing ρc E with
          | nil => exact hbc E hE
          | cons X Xs ihX =>
            dsimp only [List.foldl_cons]
            refine ihX _ (fun Y hY => ?_) E hE
            split
            · cases hbX : ρc.getBack X.absId with
              | none => exact hbc Y hY
              | some _ =>
                by_cases hYX : Y.absId = X.absId
                · simp [SemEnv.getBack_setBack, hYX]
                · simp [SemEnv.getBack_setBack, hYX, hbc Y hY]
            · exact hbc Y hY
      exact hpres nestedPairs (Ω.removeAbs A.absId).abs ρ₁
        (fun D hD => by rw [bindEndAbsPairs_getBack]; exact hbacks D (List.mem_filter.mp hD).1) B hB
    have hlink_backs₂ : ∀ link ∈ links, (ρ₂.getBack link.ancId).isSome = Bool.true := by
      intro link hl
      have hmem_anc := ReleaseAbsProjsI.links_ancId_mem hrelProjs link hl
      obtain ⟨B_mid, hB_mid, hB_mid_id⟩ := List.mem_map.mp hmem_anc
      obtain ⟨B_rem, hB_rem, hBid, _, _⟩ := (ReleaseAbsValsNestedI.abs_vals_mem hrel).1 B_mid hB_mid
      rw [← hB_mid_id, hBid]; exact hbacks_rem B_rem hB_rem
    obtain ⟨ρ₃, hlinks₃⟩ := applyProjLinksNestedITree_exists_of_backs ctx.childTys Ω_p.abs
      (A.allOutSlotData.zip outVals) links ρ₂ hlink_backs₂
    let ρ₄ := applyChildOutsITree A.absId childVals ctx.childTys Ω_p.abs ρ₃
    have hvars₃ : ρ₃.vars = ρ₂.vars := applyProjLinksNestedITree_vars ctx.childTys Ω_p.abs _ links hlinks₃
    have hvars₄ : ρ₄.vars = ρ₃.vars := applyChildOutsITree_vars A.absId childVals ctx.childTys Ω_p.abs ρ₃
    have hshr_ev₄ : ∀ q ∈ shrPairs, optFracIsPos (f_pool' q.2.1) ∧
        ∃ u_pl hv_s, S q.2.1 = some (u_pl, hv_s) ∧
          EvalValData (Ω.removeAbs A.absId) ρ₄.vars (.borrowShr q.2.1 q.2.2) (some hv_s) := by
      simpa [hvars₄, hvars₃, hvars₂] using hshr_ev
    obtain ⟨ρ_out, hbind_env, hsym_out, hunk_out, hback_out, hmem_out⟩ := BindShrReleasesEnvI.exists_of_eval hnd_shr_u
      fun q hq => let ⟨_, _, hv_s, _, hev⟩ := hshr_ev₄ q hq; ⟨hv_s, hev⟩
    obtain ⟨ρ_mid, hbind_mid, hsym_mid, hunk_mid, hback_mid, hmem_mid⟩ := BindShrReleasesEnvI.exists_of_eval hnd_shr_u
      fun q hq => let ⟨_, _, hv_s, _, hev⟩ := hshr_ev q hq; ⟨hv_s, hev⟩
    irevert Hwp_end
    dsimp only [LeanDev.ITree.Iris.wpMWith, Ψ_end]
    rw [hlinks₃]; dsimp only
    rw [wpWith_bindShrReleasesITree _ M Φ_panic hshr hbind_env
      (fun u ℓ τ hm => by obtain ⟨_, _, hv_s, _, hev⟩ := hshr_ev₄ (u, ℓ, τ) hm; exact ⟨hv_s, hev⟩) Φ]
    iintro Hwp
    have hsym_mid' : ∀ σ, ¬ (Ω.removeAbs A.absId).FreshSym σ →
        ρ_mid.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) :=
      fun σ hnf => (hsym_mid σ).trans (hsym_pairs σ hnf)
    have hid_mid' : ∀ id v, (Ω.removeAbs A.absId) id = some v → v.isBot = Bool.false →
        ρ_mid.vars.lookup? (identKey id) = ρ.vars.lookup? (identKey id) := fun id v hid _ => by
      refine (hunk_mid (identKey id) fun q hq heq => ?_).trans
        (hρ_pairs_unk (identKey id) fun p hp => ⟨identKey_ne_sym id p.2.1, fun heq => ?_⟩)
      · cases id with | var _ => simp [identKey] at heq | unnamed _ =>
        simp [identKey] at heq; subst heq; rw [(hq_props q hq).1] at hid; cases hid
      · cases id with | var _ => simp [identKey] at heq | unnamed _ =>
        simp [identKey] at heq; subst heq; rw [(hp_props p hp).1] at hid; cases hid
    have hback_mid' : ∀ B ∈ (Ω.removeAbs A.absId).abs, ρ_mid.getBack B.absId = ρ.getBack B.absId := fun B _ =>
      (hback_mid B.absId).trans (bindEndAbsPairs_getBack outVals pairs 0 ρ B.absId)
    ihave Hst_rem_mid : OwnStateNestedOpen (some A.absId) edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsReq fracsOut f_pool' qTargets ls_pool' (fun _ => none) S_ext (Ω.removeAbs A.absId) ρ_mid $$ [Hst_rem]
    · iapply (OwnStateNestedOpen.congr_env hsym_mid' hid_mid' hback_mid') $$ Hst_rem
    have hfor_mid : List.Forall₂ (fun p hv => ρ_mid.vars.lookup? (.sym p.2.1) = some hv ∧
        ρ_mid.vars.lookup? (.anon p.1) = some hv) pairs (outVals.take A.numBorrowsMut) := by
      have hm : ∀ p ∈ pairs, ρ_mid.vars.lookup? (.anon p.1) = ρ₁.vars.lookup? (.anon p.1) :=
        fun p hp => hunk_mid (.anon p.1) fun q hq heq => hdisj_u p hp q hq (VarKey.anon.inj heq)
      suffices hgen : ∀ (ps : List (Unnamed × SymId × Ty)) (vs : List DataVal),
          (∀ p ∈ ps, p ∈ pairs) →
          List.Forall₂ (fun p hv => ρ₁.vars.lookup? (.sym p.2.1) = some hv ∧ ρ₁.vars.lookup? (.anon p.1) = some hv) ps vs →
          List.Forall₂ (fun p hv => ρ_mid.vars.lookup? (.sym p.2.1) = some hv ∧ ρ_mid.vars.lookup? (.anon p.1) = some hv) ps vs from
        hgen pairs (outVals.take A.numBorrowsMut) (fun _ h => h) hρ_pairs_for
      intro ps vs hsub hfa
      induction hfa with
      | nil => exact .nil
      | cons hhd _ ih =>
        exact .cons ⟨(hsym_mid _).trans hhd.1, (hm _ (hsub _ List.mem_cons_self)).trans hhd.2⟩
          (ih fun q hq => hsub q (List.mem_cons_of_mem _ hq))
    have hshr_loop : ∀ q ∈ shrPairs, ∃ hv, EvalValData (Ω.removeAbs A.absId) ρ_mid.vars (.borrowShr q.2.1 q.2.2) (some hv) ∧
        ρ_mid.vars.lookup? (.anon q.1) = some hv := fun q hq => by
      obtain ⟨_, _, hv_s, _, hev_s⟩ := hshr_ev q hq
      obtain ⟨hv_mid, hev_mid, hlook_mid⟩ := hmem_mid q hq
      cases EvalValData.det hev_s hev_mid
      have hev_mid' : EvalValData (Ω.removeAbs A.absId) ρ_mid.vars (.borrowShr q.2.1 q.2.2) (some hv_s) :=
        evalValData_congr_vars hev_mid (fun σ hc => by simp [Val.containsSym] at hc)
          (fun σ _ => (hsym_mid σ).symm)
      exact ⟨hv_s, hev_mid', hlook_mid⟩
    have hu_rem : (Ω.removeAbs A.absId).UniqueLoanShr := fun ℓ => (hwf.uniqueLoanShr ℓ).of_removeAbs A.absId
    have hnested_no_kp : ∀ u ℓ σ τ, (u, ℓ, σ, τ) ∈ nestedPairs → AbsProj.findKeyPres? ℓ A.projs = none := by
      intro u ℓ σ τ hmn
      have hnd_bor : ∀ ℓ', (A.vals.map (Val.countBorrowMut ℓ')).sum ≤ 1 := fun ℓ' => by
        have hle := (hwf.uniqueBorrowMut ℓ').2.2.1
        exact Nat.le_trans (le_sum_of_mem_nat (fun B => (B.vals.map (Val.countBorrowMut ℓ')).sum) hmemA) hle
      exact ReleaseAbsValsNestedI.nested_no_keyPres hrel hrelProjs
        (fun ℓ₁ σ τ₁ ℓ₂ τ₂ h₁ h₂ => hwf.keyPresUniqueLoan A hmemA ℓ₁ σ τ₁ h₁ ℓ₂ τ₂ h₂) hnd_bor hmn
    have hnd_bor_sum : ∀ ℓ', (A.vals.map (Val.countBorrowMut ℓ')).sum ≤ 1 := fun ℓ' =>
      Nat.le_trans (le_sum_of_mem_nat (fun B => (B.vals.map (Val.countBorrowMut ℓ')).sum) hmemA)
        (hwf.uniqueBorrowMut ℓ').2.2.1
    have hkp_nf : ∀ ℓ σ_old τ_kp, .keyPres ℓ σ_old τ_kp ∈ A.projs → ¬ (Ω.removeAbs A.absId).FreshSym σ_old := by
      intro ℓ σ_old τ_kp hm hfs
      have hmore := hwf.keyPresHasMoreProjLoans A hmemA ℓ σ_old τ_kp hm
      have hpos : 0 < (Ω.abs.map fun B => B.projs.countP fun q => q.isProjLoans && (q.symId == σ_old)).sum := by omega
      have hex : ∃ B ∈ Ω.abs, 0 < B.projs.countP fun q => q.isProjLoans && (q.symId == σ_old) := by
        by_cases hf : ∃ B ∈ Ω.abs, 0 < B.projs.countP fun q => q.isProjLoans && (q.symId == σ_old)
        · exact hf
        · exfalso
          have hz : ∀ xs : List RegionAbs,
              (∀ B ∈ xs, ¬ 0 < B.projs.countP fun q => q.isProjLoans && (q.symId == σ_old)) →
              (xs.map fun B => B.projs.countP fun q => q.isProjLoans && (q.symId == σ_old)).sum = 0 := by
            intro xs hxs
            induction xs with
            | nil => rfl
            | cons x xs ixs =>
              simp only [List.map_cons, List.sum_cons]
              have hx0 := Nat.eq_zero_of_not_pos (hxs x List.mem_cons_self)
              rw [hx0, ixs fun B hB hc => hxs B (List.mem_cons_of_mem _ hB) hc]
          have hz' := hz Ω.abs fun B hB hc => hf ⟨B, hB, hc⟩
          omega
      obtain ⟨B, hB, hc⟩ := hex
      have hBne : B.absId ≠ A.absId := fun he => by
        have hBA : B = A := abs_eq_of_nodup hnd_abs hB hmemA he; subst B
        have hz : A.projs.countP (fun q => q.isProjLoans && (q.symId == σ_old)) = 0 :=
          List.countP_eq_zero.mpr fun p hp => by simp [hA_noProjLoans p hp]
        omega
      have hmem_p : ∃ p ∈ B.projs, (p.isProjLoans && (p.symId == σ_old)) = Bool.true :=
        Classical.byContradiction fun hnone => by
          have hz : B.projs.countP (fun q => q.isProjLoans && (q.symId == σ_old)) = 0 :=
            List.countP_eq_zero.mpr fun p hp ht => hnone ⟨p, hp, ht⟩
          omega
      obtain ⟨p, hp, hpe⟩ := hmem_p
      simp only [Bool.and_eq_true, beq_iff_eq] at hpe
      exact hfs (.inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBne⟩, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        refine .inr ⟨p, hp, ?_⟩
        cases p <;> simp [AbsProj.isProjLoans, AbsProj.symId, AbsProj.containsSym] at hpe ⊢ <;> exact hpe.symm⟩)
    have hnd_rem_in : ∀ B ∈ (Ω.removeAbs A.absId).abs, B.inSlotData.Nodup := fun B hB =>
      hwf.inSlotNodup B (List.mem_filter.mp hB).1
    have hnd_rem_ppl : ∀ B ∈ (Ω.removeAbs A.absId).abs, B.pendingProjLoansData.Nodup := fun B hB =>
      hwf.pendingInSlotNodup B (List.mem_filter.mp hB).1
    have hnd_rem_waits : ∀ B ∈ (Ω.removeAbs A.absId).abs, B.waitsOn.Nodup := fun B hB =>
      hwf.waitsNodup B (List.mem_filter.mp hB).1
    have hresBor_rem : ∀ ℓ, (∀ v shr, ctx.resBor ℓ v shr ⊢ ctx.resBor ℓ v shr ∗ ctx.resBor ℓ v shr) ∨
        ((Ω.removeAbs A.absId).abs.map fun C => C.projs.countP fun p => p.isPendingProjLoans && p.containsLoan ℓ).sum ≤ 1 :=
      hresBor
    have hppl_ty_rem : ∀ B ∈ (Ω.removeAbs A.absId).abs, ∀ u ℓ σ τ_in, (u, ℓ, σ, τ_in) ∈ nestedPairs →
        ∀ τ R, AbsProj.pendingProjLoans ℓ τ R ∈ B.projs → τ = τ_in := by
      intro B hB u ℓ σ τ_in hmn τ R hp
      obtain ⟨B', hB', hbm', _⟩ := hwf.pendingProjWF.loan_borrow B (List.mem_filter.mp hB).1 ℓ τ R hp
      exact pendingProjLoans_ty_eq_of_borrowMut_mem hnd_abs (hwf.uniqueBorrowMut ℓ).2.2.1
        hmemA hB' (releaseAbsValsNested_nestedPairs_mem_vals hrel u ℓ σ τ_in hmn) hbm'
    let ρ_mid₂ := applyPendingLoanWrapsITree ctx.childTys (Ω.removeAbs A.absId).abs nestedPairs ρ_mid
    ihave Hloop : LLBC.Iris.LUpd γt M iprop(∃ S_sym_mid uMap' fracsEnv' loanFracsEnv' f_pool_fin ls_pool_fin,
        ⌜(∀ σ, ¬ (Ω.removeAbs A.absId).FreshSym σ → S_sym_mid σ = S_sym σ) ∧
          (∀ kp ∈ kpPairs, ∃ ℓ u τ r_old r_new, .keyPres ℓ kp.1 τ ∈ A.projs ∧ (u, kp.2, τ) ∈ pairs ∧
            S_sym kp.1 = some r_old ∧ S_sym_mid kp.2 = some r_new ∧
            KeyPresMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
              τ r_old.lv r_old.shrOrig r_new.lv r_new.shrOrig)⌝ ∗
        OwnStateNestedOpen (some A.absId) edges γt M L S S_sym_mid uMap' bMap ctx fracsEnv' loanFracsEnv'
          fracsReq fracsOut f_pool_fin qTargets ls_pool_fin (fun _ => none) S_ext Ω_mid ρ_mid₂) $$
        [Hst_rem_mid Hout_mut]
    · iapply (releaseAbsValsNested_insert_loop hrel hnested_no_kp hu_rem hnd_bor_sum hkp_nf
        (fun _ _ _ _ => rfl) hrel_nonNested hnd_rem_in hnd_rem_ppl hnd_rem_waits hresBor_rem hctxWF.hresLoan_indep
        hppl_ty_rem hfor_mid hshr_loop) $$ Hst_rem_mid
      irevert Hout_mut; dsimp only [regionAbsBorrowMutTys]; iintro Hout_mut; iexact Hout_mut
    imod Hloop with ⟨%S_sym_mid, %uMap', %fracsEnv', %loanFracsEnv', %f_pool_fin, %ls_pool_fin,
      ⟨%hS_keep, %hkp_map⟩, Hst_mid⟩
    icases (ownStateNestedOpen_pairs_ty pairs fun p hp => (hp_props p hp).2.2) $$ Hst_mid with ⟨%hsym_pairs_wf, Hst_mid⟩
    have hall_mid : Ω_mid.AllUniqueAbs := by
      unfold State.AllUniqueAbs; rw [ReleaseAbsValsNestedI.abs_map_absId hrel]
      exact (List.filter_sublist.map RegionAbs.absId).nodup hnd_abs
    have hS_projs : ∀ σ τ R, AbsProj.projBorrows σ τ R ∈ A.projs → S_sym_mid σ = S_sym σ := by
      intro σ τ R hm
      refine hS_keep σ fun hfs => ?_
      have hnokp : ∀ s_o, (s_o, σ) ∉ kpPairs := fun s_o hmk => by
        have hnot := ReleaseAbsValsNestedI.keyPres_notInProjs hrel hmk
        have hany : (A.projs.any fun p => p.symId == σ) = Bool.true :=
          List.any_eq_true.mpr ⟨.projBorrows σ τ R, hm, by simp [AbsProj.symId]⟩
        rw [hnot] at hany; cases hany
      have hnn : ∀ u ℓ τ', (u, ℓ, σ, τ') ∉ nestedPairs := fun u ℓ τ' hmn => by
        have hnot := hnotInProjs_nested u ℓ σ τ' hmn
        have hany : (A.projs.any fun p => p.symId == σ) = Bool.true :=
          List.any_eq_true.mpr ⟨.projBorrows σ τ R, hm, by simp [AbsProj.symId]⟩
        rw [hnot] at hany; cases hany
      exact ReleaseAbsProjsI.projBorrows_not_in_projs_local hrelProjs hall_mid hm hnokp
        (releaseAbsValsNested_fresh_no_projLoans hrel hfs hnn)
    ihave Hproj_shr_mid := (absProjShrOutputs_congr_symCtx hS_projs) $$ Hproj_shr_out
    ihave Hproj_mut_mid := (absProjMutOutputs_congr_symCtx fun σ τ R hm _ => hS_projs σ τ R hm) $$ Hproj_mut_out
    obtain ⟨ρ_mid₃, hlinks_mid₃, hback_eq₃⟩ := applyProjLinksNestedITree_eq_getBack ctx.childTys Ω_p.abs
      (A.allOutSlotData.zip outVals) links
      (applyPendingLoanWrapsITree_eq_getBack ctx.childTys (Ω.removeAbs A.absId).abs nestedPairs
        (fun b => (hback_mid b).symm)) hlinks₃
    have hin_nd_mid : ∀ B ∈ Ω_mid.abs, B.inSlotData.Nodup ∧ B.pendingProjLoansData.Nodup ∧ B.waitsOn.Nodup := by
      intro B hB
      obtain ⟨B_rem, hB_rem, _, hvals_eq, hwaits_eq⟩ := (ReleaseAbsValsNestedI.abs_vals_mem hrel).1 B hB
      have hB0 : B_rem ∈ Ω.abs := (List.mem_filter.mp hB_rem).1
      -- resolvePendingLoanProjs preserves inSlotData.Nodup and pendingProjLoansData.Nodup
      have hinv : ∀ {ps : List AbsProj} {Ω₀ Ω₁ : State} {vs : List Val} {ps_r nps_r sps_r kps_r},
          ReleaseAbsValsNestedI ps Ω₀ vs Ω₁ ps_r nps_r sps_r kps_r →
          (∀ C ∈ Ω₀.abs, C.inSlotData.Nodup ∧ C.pendingProjLoansData.Nodup ∧ C.waitsOn.Nodup) →
          ∀ C ∈ Ω₁.abs, C.inSlotData.Nodup ∧ C.pendingProjLoansData.Nodup ∧ C.waitsOn.Nodup := by
        intro ps Ω₀ Ω₁ vs ps_r nps_r sps_r kps_r hr h0
        induction hr with
        | nil => exact h0
        | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih
        | mutBorrowKeyPres _ _ _ _ _ _ ih => exact ih h0
        | @mutBorrowPending _ Ω₀_c ℓ₀ u₀ σ_new τ_in _ _ _ _ _ _ _ _ hfs₀ _ _ _ ih =>
          refine ih fun C hC => ?_
          obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
          have hc0 := h0 C₀ hC₀
          have hfr : ∀ p ∈ C₀.projs, p.containsSym σ_new = Bool.false := fun p hp => by
            cases hcs : p.containsSym σ_new
            · rfl
            · exfalso; exact hfs₀ (.inr ⟨C₀, hC₀, by
                simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
                exact .inr ⟨p, hp, hcs⟩⟩)
          exact ⟨RegionAbs.resolvePending_inSlotData_nodup (ℓ := ℓ₀) hfr hc0.1 hc0.2.1,
            RegionAbs.resolvePending_pendingProjLoansData_nodup hc0.2.1, hc0.2.2⟩
      exact hinv hrel (fun C hC => ⟨hwf.inSlotNodup C (List.mem_filter.mp hC).1,
        hwf.pendingInSlotNodup C (List.mem_filter.mp hC).1, hwf.waitsNodup C (List.mem_filter.mp hC).1⟩) B hB
    have hloanChild_mid : ∀ B ∈ Ω_mid.abs, ∀ ℓ τ R k, AbsProj.pendingProjBorrows ℓ τ R ∈ B.projs →
        ctx.loanChildSlot? ℓ = some k → ∃ cid i, k = .childOut cid i := fun _ _ ℓ _ _ k _ hk => hloanChild ℓ k hk
    obtain ⟨hkp_nodup, hkp_fresh⟩ := ReleaseAbsValsNestedI.keyPres_fresh_nodup hrel
    have hkp_no_chain : ∀ p₁ ∈ kpPairs, ∀ p₂ ∈ kpPairs, p₁.2 ≠ p₂.1 := by
      intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨ℓ_k, u_k, τ_k, hmem_k, _⟩ := (ReleaseAbsValsNestedI.keyPres_props hrel).1 p₂ hp₂
      have hmore := hwf.keyPresHasMoreProjLoans A hmemA ℓ_k p₂.1 τ_k hmem_k
      have hpos : 0 < (Ω.abs.map fun B => B.projs.countP fun q => q.isProjLoans && (q.symId == p₂.1)).sum := by omega
      have hex : ∃ B ∈ Ω.abs, 0 < B.projs.countP fun q => q.isProjLoans && (q.symId == p₂.1) := by
        by_cases hf : ∃ B ∈ Ω.abs, 0 < B.projs.countP fun q => q.isProjLoans && (q.symId == p₂.1)
        · exact hf
        · exfalso
          have hz : ∀ xs : List RegionAbs,
              (∀ B ∈ xs, ¬ 0 < B.projs.countP fun q => q.isProjLoans && (q.symId == p₂.1)) →
              (xs.map fun B => B.projs.countP fun q => q.isProjLoans && (q.symId == p₂.1)).sum = 0 := by
            intro xs hxs
            induction xs with
            | nil => rfl
            | cons x xs ixs =>
              simp only [List.map_cons, List.sum_cons]
              have hx0 := Nat.eq_zero_of_not_pos (hxs x List.mem_cons_self)
              rw [hx0, ixs fun B hB hc => hxs B (List.mem_cons_of_mem _ hB) hc]
          have hz' := hz Ω.abs fun B hB hc => hf ⟨B, hB, hc⟩
          omega
      obtain ⟨B, hB, hc⟩ := hex
      have hBne : B.absId ≠ A.absId := fun he => by
        have hBA : B = A := abs_eq_of_nodup hnd_abs hB hmemA he; subst B
        have hz : A.projs.countP (fun q => q.isProjLoans && (q.symId == p₂.1)) = 0 :=
          List.countP_eq_zero.mpr fun p hp => by simp [hA_noProjLoans p hp]
        omega
      have hmem_p : ∃ p ∈ B.projs, (p.isProjLoans && (p.symId == p₂.1)) = Bool.true :=
        Classical.byContradiction fun hnone => by
          have hz : B.projs.countP (fun q => q.isProjLoans && (q.symId == p₂.1)) = 0 :=
            List.countP_eq_zero.mpr fun p hp ht => hnone ⟨p, hp, ht⟩
          omega
      obtain ⟨p, hp, hpe⟩ := hmem_p
      simp only [Bool.and_eq_true, beq_iff_eq] at hpe
      exact hkp_fresh p₁ hp₁ (.inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBne⟩, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        refine .inr ⟨p, hp, ?_⟩
        cases p <;> simp [AbsProj.isProjLoans, AbsProj.symId, AbsProj.containsSym] at hpe ⊢ <;> exact (hpe.trans heq.symm).symm⟩)
    have hno_dup_kp_mid : ∀ s_o s_n, (s_o, s_n) ∈ kpPairs →
        (∃ B ∈ Ω_mid.abs, ∃ p ∈ B.projs, p.isProjLoans = Bool.true ∧ p.symId = s_n) →
        ∀ B' ∈ Ω_mid.abs, ∀ q ∈ B'.projs, q.isProjLoans = Bool.true → q.symId ≠ s_o := by
      intro s_o s_n hmk ⟨B, hB, p, hp, hpl, heqs⟩
      exact absurd heqs (ReleaseAbsValsNestedI.kp_snd_no_projLoans hrel ⟨s_o, hmk⟩ B hB p hp hpl)
    ihave Hst_p : OwnStateNestedOpen (some A.absId) edges γt M L S S_sym_mid uMap' bMap ctx fracsEnv' loanFracsEnv'
        fracsReq fracsOut f_pool_fin qTargets ls_pool_fin (fun _ => none) S_ext Ω_p ρ_mid₃ $$
        [Hst_mid Hproj_shr_mid Hproj_mut_mid]
    · iapply (releaseAbsProjsNested_loop hrelProjs hall_mid hin_nd_mid hloanChild_mid hA_noProjLoans
        (fun ℓ s_o τ hm => ⟨ℓ, hm⟩)
        (fun kp hmk => let ⟨ℓ, _, τ, r_old, r_new, h1, _, h3, h4, h5⟩ := hkp_map kp hmk;
          ⟨τ, r_old, r_new, ⟨ℓ, h1⟩, (hS_keep kp.1 (hkp_nf _ kp.1 _ h1)).trans h3, h4, h5⟩)
        (fun ℓ₁ s τ₁ ⟨ℓ₀, h₀⟩ τ₂ h₂ => hwf.keyPresUnique A hmemA ℓ₀ s τ₁ h₀ A hmemA ℓ₁ τ₂ h₂)
        hkp_nodup hkp_no_chain hno_dup_kp_mid
        (by rw [hA_allOut_eq]; unfold RegionAbs.outSlotData RegionAbs.projBorrowsData; rw [List.take_append_drop])
        (hwf.outSlotNodup A hmemA)
        (by rw [List.length_map, RegionAbs.borrowsMutData_length]; exact htake_len.symm)
        hdrop_len hlinks_mid₃) $$ Hst_mid Hproj_shr_mid Hproj_mut_mid
    have hin_nd_p : ∀ B ∈ Ω_p.abs, B.inSlotData.Nodup ∧ B.pendingProjLoansData.Nodup ∧ B.waitsOn.Nodup :=
      releaseAbsProjsI_inSlotData_nodup hrelProjs hall_mid hkp_nodup hkp_no_chain hin_nd_mid hno_dup_kp_mid
    have hno_A_p : ∀ B ∈ Ω_p.abs, B.absId ≠ A.absId := fun B hB heq => by
      obtain ⟨B_rem, hB_rem, hBid, _, _⟩ := (ReleaseAbsProjsI.abs_extra_inv hall_mid hrelProjs).1 B hB
      obtain ⟨B₀, hB₀, hB0id, _, _⟩ := (ReleaseAbsValsNestedI.abs_vals_mem hrel).1 B_rem hB_rem
      have hne := bne_iff_ne.mp (List.mem_filter.mp hB₀).2
      exact hne (hB0id.symm.trans (hBid.trans heq))
    have hremAbs_p : (∀ vs, ctx.remAbs A.absId vs ⊢ ctx.remAbs A.absId vs ∗ ctx.remAbs A.absId vs) ∨
        (Ω_p.abs.countP fun C => C.waitsOn.contains A.absId) ≤ 1 := by
      rcases hremAbs with hdup | hcnt
      · exact .inl hdup
      · refine .inr ?_
        have hwaits_rel : ∀ {ps_r : List AbsProj} {Ω_a Ω_b : State} {vs ps₁ nps₁ sps₁ kps₁},
            ReleaseAbsValsNestedI ps_r Ω_a vs Ω_b ps₁ nps₁ sps₁ kps₁ →
            (Ω_b.abs.map fun C => C.waitsOn.contains A.absId) = Ω_a.abs.map fun C => C.waitsOn.contains A.absId := by
          intro ps_r Ω_a Ω_b vs ps₁ nps₁ sps₁ kps₁ hr
          induction hr with
          | nil => rfl
          | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih
          | mutBorrowKeyPres _ _ _ _ _ _ ih => exact ih
          | mutBorrowPending _ _ _ _ _ _ _ ih =>
            rw [ih]; simp [State.resolvePendingLoanProjs, List.map_map, Function.comp_def]
        have hwaits_projs : ∀ {Ω_a Ω_b : State} {ps_x kp_x lk_x}, ReleaseAbsProjsI Ω_a ps_x kp_x Ω_b lk_x →
            (Ω_b.abs.map fun C => C.waitsOn.contains A.absId) = Ω_a.abs.map fun C => C.waitsOn.contains A.absId := by
          intro Ω_a Ω_b ps_x kp_x lk_x hr
          induction hr with
          | nil => rfl
          | keyPres _ _ _ _ _ _ _ _ ih | projBorrows _ _ _ _ _ _ _ _ _ _ ih
          | projBorrowsEmpty _ _ _ _ _ _ _ _ _ _ ih =>
            rw [ih]; simp [State.updateAbsProjs, List.map_map, Function.comp_def]
            intro C _; split <;> rfl
        have hcp : ∀ (xs : List RegionAbs), xs.countP (fun C => C.waitsOn.contains A.absId) =
            (xs.map fun C => C.waitsOn.contains A.absId).count Bool.true := fun xs => by
          induction xs with
          | nil => rfl
          | cons x xs ihx =>
            rw [List.countP_cons, List.map_cons, List.count_cons, ihx]
            cases h : x.waitsOn.contains A.absId <;> simp
        rw [hcp, hwaits_projs hrelProjs, hwaits_rel hrel, ← hcp]; exact hcnt
    let ρ_mid₄ := applyChildOutsITree A.absId childVals ctx.childTys Ω_p.abs ρ_mid₃
    ihave Hst_final_mid := applyChildOutsNested_loop hchildVals_len hin_nd_p hno_A_p hremAbs_p $$ Hst_p Hrem_child HexOut
    have hvars_final : ∀ x, ρ_out.vars.lookup? x = ρ_mid₄.vars.lookup? x := fun x => by
      have hm4 : ρ_mid₄.vars = ρ_mid.vars := by
        dsimp only [ρ_mid₄]
        rw [applyChildOutsITree_vars, applyProjLinksNestedITree_vars ctx.childTys Ω_p.abs _ links hlinks_mid₃,
          applyPendingLoanWrapsITree_vars]
      rw [hm4]
      by_cases hex : ∃ q ∈ shrPairs, x = .anon q.1
      · obtain ⟨q, hq, rfl⟩ := hex
        obtain ⟨hv_o, hev_o, hlook_o⟩ := hmem_out q hq
        obtain ⟨hv_m, hev_m, hlook_m⟩ := hmem_mid q hq
        rw [hvars₄, hvars₃, hvars₂] at hev_o
        cases EvalValData.det hev_o hev_m
        exact hlook_o.trans hlook_m.symm
      · have hnot_q : ∀ q ∈ shrPairs, x ≠ .anon q.1 := fun q hq he => hex ⟨q, hq, he⟩
        rw [hunk_out x hnot_q, hunk_mid x hnot_q, hvars₄, hvars₃, hvars₂]
    have hback_final : ∀ a, ρ_out.getBack a = ρ_mid₄.getBack a := fun a => by
      rw [hback_out a]
      exact applyChildOutsITree_eq_getBack A.absId childVals ctx.childTys Ω_p.abs (fun b => hback_eq₃ b) a
    ihave Hst_out : OwnStateNested (GF := GF) γt M L S S_sym_mid uMap' bMap ctx fracsEnv' loanFracsEnv'
        fracsReq fracsOut f_pool_fin qTargets ls_pool_fin (fun _ => none) S_ext (Ω_p.removeWaitsOnAll A.absId) ρ_out $$
        [Hst_final_mid]
    · iapply (OwnStateNested.congr_env_n
        (fun σ _ => hvars_final (.sym σ))
        (fun id _ _ _ => hvars_final (identKey id))
        (fun B _ => hback_final B.absId)) $$ Hst_final_mid
    have hsym_mid_out : ∀ σ, ¬ (Ω.removeAbs A.absId).FreshSym σ →
        ρ_out.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := fun σ hnf => by
      rw [hvars_final (.sym σ), applyChildOutsITree_vars,
        applyProjLinksNestedITree_vars ctx.childTys Ω_p.abs _ links hlinks_mid₃,
        applyPendingLoanWrapsITree_vars]
      exact hsym_mid' σ hnf
    have hsym_pairs_out : ∀ p ∈ pairs, ∃ hv, ρ_out.vars.lookup? (.sym p.2.1) = some hv ∧
        DataValHasTy hv (eraseTyData p.2.2) := fun p hp => by
      obtain ⟨hv, hm, hty⟩ := hsym_pairs_wf p hp
      rw [applyPendingLoanWrapsITree_vars] at hm
      have heq := hvars_final (.sym p.2.1)
      rw [applyChildOutsITree_vars, applyProjLinksNestedITree_vars ctx.childTys Ω_p.abs _ links hlinks_mid₃,
        applyPendingLoanWrapsITree_vars] at heq
      exact ⟨hv, heq.trans hm, hty⟩
    have hL_ext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
        (Ω_p.removeWaitsOnAll A.absId).containsLoan ℓ ∧
        ¬ (Ω_p.removeWaitsOnAll A.absId).containsLoanShr ℓ ∧
        ¬ (Ω_p.removeWaitsOnAll A.absId).containsLoanMut ℓ ∧
        L ℓ = ℓ_pl := by
      intro ℓ ℓ_pl hLe
      obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
      refine ⟨?_, ?_, ?_, heqL⟩
      · rw [containsLoan_removeWaitsOnAll_iff, ReleaseAbsProjsI.containsLoan_iff hrelProjs ℓ]
        rcases hcl with ⟨id, w, hg, hcw⟩ | ⟨B, hB, hcw⟩
        · exact ReleaseAbsValsNestedI.containsLoan_mono hrel (.inl ⟨id, w, hg, hcw⟩)
        · by_cases hBA : B.absId = A.absId
          · have heq := abs_eq_of_nodup hnd_abs hB hmemA hBA; subst B
            simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsKeyPresLoan,
              Bool.or_eq_true, List.any_eq_true] at hcw
            rcases hcw with ⟨z, hz, hcz⟩ | ⟨p_kp, hp_kp, hcl_kp⟩
            · rcases ReleaseAbsValsNestedI.vals_containsLoan_imp hrel hz hcz with ⟨u₀, τ₀, hm_shr⟩ | hc_m
              · exact False.elim (hnshr (hshr_has_loan (u₀, ℓ, τ₀) hm_shr))
              · exact hc_m
            · cases p_kp with
              | keyPres ℓ_k σ_old τ_k =>
                simp only [AbsProj.containsLoan, beq_iff_eq] at hcl_kp; subst hcl_kp
                obtain ⟨σ_new, hmk⟩ := ReleaseAbsProjsI.keyPres_mem hrelProjs ℓ σ_old τ_k hp_kp
                obtain ⟨ℓ', u, τ', hm_kp', _, _, _, hlook_mid⟩ := (ReleaseAbsValsNestedI.keyPres_props hrel).1 (σ_old, σ_new) hmk
                have hℓ_eq : ℓ' = ℓ := (hwf.keyPresUniqueLoan A hmemA ℓ σ_old τ_k hp_kp ℓ' τ' hm_kp').symm
                subst hℓ_eq
                exact .inl ⟨.unnamed u, .borrowMut ℓ' (.symB σ_new τ'), hlook_mid, by simp [Val.containsLoan]⟩
              | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                have hnp := hA_noPending _ hp_kp
                simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hnp
              | projLoans _ _ _ | projBorrows _ _ _ =>
                simp [AbsProj.containsLoan] at hcl_kp
          · exact ReleaseAbsValsNestedI.containsLoan_mono hrel (.inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBA⟩, hcw⟩)
      · rw [containsLoanShr_removeWaitsOnAll_iff, ReleaseAbsProjsI.containsLoanShr_iff hrelProjs ℓ]
        intro hc
        rcases ReleaseAbsValsNestedI.containsLoanShr_imp hrel hc with hE | ⟨B, hB, hcB⟩
        · exact hnshr (.inl hE)
        · exact hnshr (.inr ⟨B, (List.mem_filter.mp hB).1, hcB⟩)
      · rw [containsLoanMut_removeWaitsOnAll_iff, ReleaseAbsProjsI.containsLoanMut_iff hrelProjs ℓ]
        intro hc
        rcases ReleaseAbsValsNestedI.containsLoanMut_imp hrel hc with hE | ⟨B, hB, hcB⟩
        · exact hnmut (.inl hE)
        · exact hnmut (.inr ⟨B, (List.mem_filter.mp hB).1, hcB⟩)
    ihave Hst_fin := OwnStateNested.restore_L_ext hL_ext' $$ Hst_out
    have hExt' : ExtSymCtxPinNested S_sym_ext S_sym_mid (Ω_p.removeWaitsOnAll A.absId) :=
      endAbs_extSymCtxPin hExt hnd_abs hmemA hall_mid hrel hrelProjs hnotInProjs_nested
        hp_props hnested_sub_pairs hkp_fresh hS_keep
    iapply LLBC.Iris.LUpd_intro; iexists ρ_out
    isplitl []
    · ipureintro; exact hwf.preserves_endAbstractionNested (_m := m) hA hnoLoans hrel hrelProjs hshr huniq hresolved
        hsym_pairs_out hsym_mid_out
    isplitl [Hst_fin]
    · iexists L, S, S_sym_mid, uMap', fracsEnv', loanFracsEnv', fracsReq, fracsOut, f_pool_fin, ls_pool_fin
      isplitl []
      · ipureintro; exact hExt'
      · iexact Hst_fin
    · iexact Hwp

end EndAbsFinal

end LeanDev.LLBCSharp.IrisWP

