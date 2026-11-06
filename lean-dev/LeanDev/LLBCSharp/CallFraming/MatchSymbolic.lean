/-
  Global Symbolic Uniqueness (`GlobalSymUnique`), Value/State Coarsening (`ValCoarsen`, `StateCoarsen`),
  and `matchSymbolic_preserves` (Section 4 & Appendix D of arXiv:2404.02680).
-/
import LeanDev.LLBCSharp.CallFraming.IfSymbolic
import LeanDev.LLBCSharp.SubstAndFrame.Frame

namespace LeanDev.LLBCSharp

/-! ### 5B. Proof of `matchSymbolic_preserves` -/

theorem RewriteBorrowShr.preserves_allUniqueAbs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hu : Ω₁.AllUniqueAbs) :
    Ω₂.AllUniqueAbs := by
  induction hrew with
  | refl => exact hu
  | step _ _ hupd _ ih => exact ih.of_update hupd

theorem RewriteBorrowShrRes.preserves_allUniqueAbs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hu : Ω₁.AllUniqueAbs) :
    Ω₂.AllUniqueAbs := by
  induction hrew with
  | refl => exact hu
  | stepShr _ _ hupd _ ih => exact ih.of_update hupd
  | stepRes _ _ hupd _ ih => exact ih.of_update hupd

theorem RewriteBorrowShrList.preserves_allUniqueAbs {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hu : Ω₁.AllUniqueAbs) :
    Ω₂.AllUniqueAbs := by
  induction hrew with
  | nil => exact hu
  | cons hhead _ ih => exact ih (hhead.preserves_allUniqueAbs hu)

theorem RewriteBorrowShr.freshAbsId_iff {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (absId : AbsId) :
    Ω₂.FreshAbsId absId ↔ Ω₁.FreshAbsId absId := by
  have hmap : ∀ {Ω_a Ω_b : State} {h : Hole} {w : Val},
      Ω_a.update h w = some Ω_b → Ω_b.abs.map RegionAbs.absId = Ω_a.abs.map RegionAbs.absId := by
    intro Ω_a Ω_b h w hupd
    induction h generalizing w Ω_b with
    | id _ => simp [State.update] at hupd; subst hupd; rfl
    | abs a idx =>
      simp only [State.update] at hupd
      split at hupd <;> try contradiction
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd; subst hupd
      simp only [State.updateAbsVals, List.map_map]
      apply List.map_congr_left
      intro B _; simp only [Function.comp_apply]; split <;> rfl
    | step h₀ δ ih =>
      cases δ <;> simp only [State.update] at hupd <;>
        (split at hupd <;> try contradiction) <;> exact ih hupd
  have heq : Ω₂.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId := by
    induction hrew with
    | refl => rfl
    | step _ _ hupd _ ih => exact (hmap hupd).trans ih
  simp only [State.FreshAbsId, State.containsAbsId]
  constructor <;> intro hf ⟨B, hB, hId⟩ <;> apply hf
  · have hmem : absId ∈ Ω₁.abs.map RegionAbs.absId := hId ▸ List.mem_map_of_mem hB
    rw [← heq] at hmem
    obtain ⟨C, hC, hCId⟩ := List.mem_map.mp hmem
    exact ⟨C, hC, hCId⟩
  · have hmem : absId ∈ Ω₂.abs.map RegionAbs.absId := hId ▸ List.mem_map_of_mem hB
    rw [heq] at hmem
    obtain ⟨C, hC, hCId⟩ := List.mem_map.mp hmem
    exact ⟨C, hC, hCId⟩

theorem RewriteBorrowShrRes.freshAbsId_iff {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (absId : AbsId) :
    Ω₂.FreshAbsId absId ↔ Ω₁.FreshAbsId absId := by
  have hmap : ∀ {Ω_a Ω_b : State} {h : Hole} {w : Val},
      Ω_a.update h w = some Ω_b → Ω_b.abs.map RegionAbs.absId = Ω_a.abs.map RegionAbs.absId := by
    intro Ω_a Ω_b h w hupd
    induction h generalizing w Ω_b with
    | id _ => simp [State.update] at hupd; subst hupd; rfl
    | abs a idx =>
      simp only [State.update] at hupd
      split at hupd <;> try contradiction
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd; subst hupd
      simp only [State.updateAbsVals, List.map_map]
      apply List.map_congr_left
      intro B _; simp only [Function.comp_apply]; split <;> rfl
    | step h₀ δ ih =>
      cases δ <;> simp only [State.update] at hupd <;>
        (split at hupd <;> try contradiction) <;> exact ih hupd
  have heq : Ω₂.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId := by
    induction hrew with
    | refl => rfl
    | stepShr _ _ hupd _ ih => exact (hmap hupd).trans ih
    | stepRes _ _ hupd _ ih => exact (hmap hupd).trans ih
  simp only [State.FreshAbsId, State.containsAbsId]
  constructor <;> intro hf ⟨B, hB, hId⟩ <;> apply hf
  · have hmem : absId ∈ Ω₁.abs.map RegionAbs.absId := hId ▸ List.mem_map_of_mem hB
    rw [← heq] at hmem
    obtain ⟨C, hC, hCId⟩ := List.mem_map.mp hmem
    exact ⟨C, hC, hCId⟩
  · have hmem : absId ∈ Ω₂.abs.map RegionAbs.absId := hId ▸ List.mem_map_of_mem hB
    rw [heq] at hmem
    obtain ⟨C, hC, hCId⟩ := List.mem_map.mp hmem
    exact ⟨C, hC, hCId⟩

theorem State.AllUniqueAbs.of_stateRel {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (hu : Ω_l.AllUniqueAbs) :
    Ω_r.AllUniqueAbs :=
  hrel.preserves_allUniqueAbs hu


theorem RegionAbs.containsSym_eq_false_iff_totalSymCount_eq_zero (σ : SymId) (A : RegionAbs) :
    A.containsSym σ = Bool.false ↔ A.countSym σ = 0 := by
  simp only [RegionAbs.containsSym, RegionAbs.countSym, List.any_eq_false, Bool.not_eq_true,
    list_sum_eq_zero_iff, List.mem_map]
  constructor
  · rintro h _ ⟨v, hv, rfl⟩
    exact (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mp (h v hv)
  · intro h v hv
    exact (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mpr (h (v.countSym σ) ⟨v, hv, rfl⟩)

theorem State.forall_abs_containsSym_false_iff_absTotalSymCount_eq_zero (Ω : State) (σ : SymId) :
    (∀ A ∈ Ω.abs, A.containsSym σ = Bool.false) ↔ Ω.absCountSym σ = 0 := by
  simp only [State.absCountSym, list_sum_eq_zero_iff, List.mem_map]
  constructor
  · rintro h _ ⟨A, hA, rfl⟩
    exact (RegionAbs.containsSym_eq_false_iff_totalSymCount_eq_zero σ A).mp (h A hA)
  · intro h A hA
    exact (RegionAbs.containsSym_eq_false_iff_totalSymCount_eq_zero σ A).mpr (h (A.countSym σ) ⟨A, hA, rfl⟩)

theorem State.freshSym_iff_total_counts_zero (Ω : State) (σ : SymId) :
    Ω.FreshSym σ ↔
      (∀ id : Ident, Ω.idTotalSymCount id σ = 0) ∧
      Ω.absCountSym σ = 0 := by
  rw [State.freshSym_iff_counts_zero, State.forall_abs_containsSym_false_iff_absTotalSymCount_eq_zero]

theorem list_set_map_sum_add {α : Type _} (f : α → Nat) (xs : List α) {idx : Nat} {u : α}
    (hget : xs[idx]? = some u) (w : α) :
    ((xs.set idx w).map f).sum + f u = (xs.map f).sum + f w := by
  induction xs generalizing idx with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at hget
      have h := ih hget
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

theorem State.absTotalSymCount_updateAbsVals_add {Ω : State} {absId : AbsId} {A : RegionAbs}
    (huniq : Ω.UniqueAbsAt absId)
    (hfind : Ω.findAbs? absId = some A)
    (vals' : List Val) (σ : SymId) :
    (Ω.updateAbsVals absId vals').absCountSym σ + A.countSym σ =
      Ω.absCountSym σ + (vals'.map (Val.countSym σ)).sum := by
  rcases Ω with ⟨env, xs⟩
  simp only [State.UniqueAbsAt, State.findAbs?, State.updateAbsVals, State.absCountSym] at huniq hfind ⊢
  induction xs with
  | nil => simp at hfind
  | cons B Bs ih =>
    rw [List.find?_cons] at hfind
    rw [List.countP_cons] at huniq
    simp only [List.map_cons, List.sum_cons]
    cases hEq : B.absId == absId
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hfind huniq ⊢
      have h := ih huniq hfind
      omega
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hfind huniq ⊢
      subst hfind
      have hzero : Bs.countP (fun C => C.absId == absId) = 0 := by omega
      rw [List.countP_eq_zero] at hzero
      have hBs_eq : Bs.map (fun C => if C.absId == absId then { C with vals := vals' } else C) = Bs := by
        calc
          Bs.map (fun C => if C.absId == absId then { C with vals := vals' } else C)
            = Bs.map id := by
              apply List.map_congr_left
              intro C hC
              have hne : (C.absId == absId) = Bool.false :=
                Bool.not_eq_true _ |>.mp (hzero C hC)
              simp [hne]
          _ = Bs := List.map_id Bs
      rw [hBs_eq]
      simp only [RegionAbs.countSym]
      omega

theorem State.lookup_abs_totalSymCount_le {Ω : State} {h : Hole} {absId₀ : AbsId} {idx₀ : Nat} {u : Val}
    (hroot : h.root = .abs absId₀ idx₀) (hlook : Ω.lookup h = some u) (σ : SymId) :
    u.countSym σ ≤ Ω.absCountSym σ := by
  have hmem_le : ∀ { α : Type _ } (f : α → Nat) {x : α} {xs : List α}, x ∈ xs → f x ≤ (xs.map f).sum := by
    intro α f x xs hmem
    induction xs with
    | nil => nomatch hmem
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hmem with rfl | htl
      · omega
      · have := ih htl; omega
  induction h generalizing u with
  | id _ => cases hroot
  | abs absId idx =>
    simp only [State.lookup] at hlook
    split at hlook <;> try contradiction
    rename_i A hA
    have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
    have hu_mem : u ∈ A.vals := List.mem_of_getElem? hlook
    exact Nat.le_trans (hmem_le (Val.countSym σ) hu_mem)
      (hmem_le (RegionAbs.countSym σ) hA_mem)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hp; cases hlook; have h := ih hroot hp; simp only [Val.countSym] at h; omega
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hp; cases hlook; have h := ih hroot hp; simp only [Val.countSym] at h; omega
    · split at hlook <;> try contradiction
      rename_i v₀ _ hl; cases hlook; simpa [Val.countSym] using ih hroot hl
    · split at hlook <;> try contradiction
      rename_i v₀ _ hr; cases hlook; simpa [Val.countSym] using ih hroot hr
    · split at hlook <;> try contradiction
      rename_i _ v₀ hb; cases hlook; simpa [Val.countSym] using ih hroot hb
    · split at hlook <;> try contradiction
      rename_i _ v₀ hl; cases hlook; simpa [Val.countSym] using ih hroot hl

theorem State.update_abs_symCounts {Ω Ω' : State} {h : Hole} {absId₀ : AbsId} {idx₀ : Nat} {u w : Val}
    (hroot : h.root = .abs absId₀ idx₀)
    (huniq : h.UniqueAbsIn Ω)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω') (σ : SymId) :
    (∀ id : Ident, Ω' id = Ω id) ∧
    Ω'.absCountSym σ + u.countSym σ = Ω.absCountSym σ + w.countSym σ := by
  induction h generalizing u w Ω' with
  | id _ => cases hroot
  | abs absId idx =>
    injection hroot with ha hi; subst ha hi
    simp only [Hole.UniqueAbsIn, Hole.absId?] at huniq
    simp only [State.lookup, State.update] at hlook hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook hupd
      have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook).1
      simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd
      subst hupd
      refine ⟨fun _ => rfl, ?_⟩
      have hset := list_set_map_sum_add (Val.countSym σ) A.vals hlook w
      have habs := State.absTotalSymCount_updateAbsVals_add huniq hfind (A.vals.set idx w) σ
      simp only [RegionAbs.countSym] at habs
      omega
  | step h₀ δ ih =>
    have huniq₀ : h₀.UniqueAbsIn Ω := huniq
    cases δ <;> simp only [State.lookup] at hlook <;> simp only [State.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hp; cases hlook; rw [hp] at hupd
      obtain ⟨henv, habs⟩ := ih hroot huniq₀ hp hupd
      exact ⟨henv, by simp only [Val.countSym] at habs; omega⟩
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hp; cases hlook; rw [hp] at hupd
      obtain ⟨henv, habs⟩ := ih hroot huniq₀ hp hupd
      exact ⟨henv, by simp only [Val.countSym] at habs; omega⟩
    · split at hlook <;> try contradiction
      rename_i v₀ _ hl; cases hlook; rw [hl] at hupd
      obtain ⟨henv, habs⟩ := ih hroot huniq₀ hl hupd
      exact ⟨henv, by simpa [Val.countSym] using habs⟩
    · split at hlook <;> try contradiction
      rename_i v₀ _ hr; cases hlook; rw [hr] at hupd
      obtain ⟨henv, habs⟩ := ih hroot huniq₀ hr hupd
      exact ⟨henv, by simpa [Val.countSym] using habs⟩
    · split at hlook <;> try contradiction
      rename_i _ v₀ hb; cases hlook; rw [hb] at hupd
      obtain ⟨henv, habs⟩ := ih hroot huniq₀ hb hupd
      exact ⟨henv, by simpa [Val.countSym] using habs⟩
    · split at hlook <;> try contradiction
      rename_i _ v₀ hl; cases hlook; rw [hl] at hupd
      obtain ⟨henv, habs⟩ := ih hroot huniq₀ hl hupd
      exact ⟨henv, by simpa [Val.countSym] using habs⟩

def GlobalSymUnique (Ω : State) : Prop :=
  ∀ σ : SymId,
    (∀ id : Ident, Ω.idTotalSymCount id σ ≤ 1) ∧
    (∀ id₁ id₂ : Ident, id₁ ≠ id₂ → Ω.idTotalSymCount id₁ σ = 0 ∨ Ω.idTotalSymCount id₂ σ = 0) ∧
    Ω.absCountSym σ ≤ 1 ∧
    (∀ id : Ident, Ω.idTotalSymCount id σ = 0 ∨ Ω.absCountSym σ = 0)

theorem GlobalSymUnique.of_isConcrete {Ω : State} (hΩ : Ω.isConcrete) :
    GlobalSymUnique Ω := by
  intro σ
  have hid : ∀ id : Ident, Ω.idTotalSymCount id σ = 0 := by
    intro id
    simp only [State.idTotalSymCount]
    cases hget : Ω id with
    | none => rfl
    | some v =>
      exact (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mp
        (Val.containsSym_eq_false_of_isConcrete (hΩ.2 id v hget) σ)
  have habs : Ω.absCountSym σ = 0 := by simp [State.absCountSym, hΩ.1]
  exact ⟨fun id => by rw [hid id]; omega,
    fun id₁ _ _ => Or.inl (hid id₁),
    by rw [habs]; omega,
    fun id => Or.inl (hid id)⟩

theorem GlobalSymUnique.of_counts_le {Ω₁ Ω₂ : State}
    (hg : GlobalSymUnique Ω₁)
    (hid : ∀ σ id, Ω₂.idTotalSymCount id σ ≤ Ω₁.idTotalSymCount id σ)
    (habs : ∀ σ, Ω₂.absCountSym σ ≤ Ω₁.absCountSym σ) :
    GlobalSymUnique Ω₂ := by
  intro σ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hg σ
  refine ⟨fun id => Nat.le_trans (hid σ id) (h₁ id),
    fun id₁ id₂ hne => ?_,
    Nat.le_trans (habs σ) h₃,
    fun id => ?_⟩
  · rcases h₂ id₁ id₂ hne with hz | hz
    · left; have := hid σ id₁; omega
    · right; have := hid σ id₂; omega
  · rcases h₄ id with hz | hz
    · left; have := hid σ id; omega
    · right; have := habs σ; omega

theorem GlobalSymUnique.of_single_update_le {Ω₁ Ω₂ : State} {h : Hole} {u w : Val}
    (hg : GlobalSymUnique Ω₁)
    (huniq : h.UniqueAbsIn Ω₁)
    (hlook : Ω₁.lookup h = some u)
    (hupd : Ω₁.update h w = some Ω₂)
    (hle : ∀ σ, w.countSym σ ≤ u.countSym σ) :
    GlobalSymUnique Ω₂ := by
  apply GlobalSymUnique.of_counts_le hg
  · intro σ id
    rcases hroot : h.root with id₀ | ⟨absId₀, idx₀⟩
    · obtain ⟨_, hne_id, htot, _⟩ := State.update_id_symCounts hroot hlook hupd σ
      by_cases hEq : id = id₀
      · subst hEq; have := hle σ; omega
      · simp [State.idTotalSymCount, hne_id id hEq]
    · obtain ⟨henv, _⟩ := State.update_abs_symCounts hroot huniq hlook hupd σ
      simp [State.idTotalSymCount, henv id]
  · intro σ
    rcases hroot : h.root with id₀ | ⟨absId₀, idx₀⟩
    · obtain ⟨habs_eq, _, _, _⟩ := State.update_id_symCounts hroot hlook hupd σ
      simp [State.absCountSym, habs_eq]
    · obtain ⟨_, habs_tot⟩ := State.update_abs_symCounts hroot huniq hlook hupd σ
      have := hle σ; omega

theorem GlobalSymUnique.of_single_update_freshSym {Ω₁ Ω₂ : State} {h : Hole} {u w : Val} {σ₀ : SymId}
    (hg : GlobalSymUnique Ω₁)
    (huniq : h.UniqueAbsIn Ω₁)
    (hlook : Ω₁.lookup h = some u)
    (hupd : Ω₁.update h w = some Ω₂)
    (hfresh : Ω₁.FreshSym σ₀)
    (hw₀ : w.countSym σ₀ ≤ 1)
    (hw_ne : ∀ σ, σ ≠ σ₀ → w.countSym σ ≤ u.countSym σ) :
    GlobalSymUnique Ω₂ := by
  intro σ
  by_cases hσ : σ = σ₀
  · subst hσ
    obtain ⟨hid_z, habs_z⟩ := (State.freshSym_iff_total_counts_zero Ω₁ σ).mp hfresh
    rcases hroot : h.root with id₀ | ⟨absId₀, idx₀⟩
    · obtain ⟨habs_eq, hne_id, htot, _⟩ := State.update_id_symCounts hroot hlook hupd σ
      have hu_z : u.countSym σ = 0 := by
        have hle := State.lookup_id_totalSymCount_le hroot hlook σ
        have hz := hid_z id₀; omega
      have hid₀_le : Ω₂.idTotalSymCount id₀ σ ≤ 1 := by
        have hz := hid_z id₀; omega
      have hother_z : ∀ id, id ≠ id₀ → Ω₂.idTotalSymCount id σ = 0 := by
        intro id hne; simpa [State.idTotalSymCount, hne_id id hne] using hid_z id
      have habs₂_z : Ω₂.absCountSym σ = 0 := by
        simpa [State.absCountSym, habs_eq] using habs_z
      refine ⟨fun id => ?_, fun id₁ id₂ hne => ?_, by omega, fun _ => Or.inr habs₂_z⟩
      · by_cases hEq : id = id₀
        · subst hEq; exact hid₀_le
        · rw [hother_z id hEq]; omega
      · by_cases h₁ : id₁ = id₀
        · subst h₁; exact Or.inr (hother_z id₂ (Ne.symm hne))
        · exact Or.inl (hother_z id₁ h₁)
    · obtain ⟨henv, habs_tot⟩ := State.update_abs_symCounts hroot huniq hlook hupd σ
      have hu_z : u.countSym σ = 0 := by
        have hle := State.lookup_abs_totalSymCount_le hroot hlook σ
        omega
      have hid₂_z : ∀ id, Ω₂.idTotalSymCount id σ = 0 := by
        intro id; simpa [State.idTotalSymCount, henv id] using hid_z id
      refine ⟨fun id => by rw [hid₂_z id]; omega,
        fun id₁ _ _ => Or.inl (hid₂_z id₁),
        by omega,
        fun id => Or.inl (hid₂_z id)⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hg σ
    have hle := hw_ne σ hσ
    have hid_le : ∀ id, Ω₂.idTotalSymCount id σ ≤ Ω₁.idTotalSymCount id σ := by
      intro id
      rcases hroot : h.root with id₀ | ⟨absId₀, idx₀⟩
      · obtain ⟨_, hne_id, htot, _⟩ := State.update_id_symCounts hroot hlook hupd σ
        by_cases hEq : id = id₀
        · subst hEq; omega
        · simp [State.idTotalSymCount, hne_id id hEq]
      · obtain ⟨henv, _⟩ := State.update_abs_symCounts hroot huniq hlook hupd σ
        simp [State.idTotalSymCount, henv id]
    have habs_le : Ω₂.absCountSym σ ≤ Ω₁.absCountSym σ := by
      rcases hroot : h.root with id₀ | ⟨absId₀, idx₀⟩
      · obtain ⟨habs_eq, _, _, _⟩ := State.update_id_symCounts hroot hlook hupd σ
        simp [State.absCountSym, habs_eq]
      · obtain ⟨_, habs_tot⟩ := State.update_abs_symCounts hroot huniq hlook hupd σ
        omega
    refine ⟨fun id => Nat.le_trans (hid_le id) (h₁ id),
      fun id₁ id₂ hne => ?_,
      Nat.le_trans habs_le h₃,
      fun id => ?_⟩
    · rcases h₂ id₁ id₂ hne with hz | hz
      · left; have := hid_le id₁; omega
      · right; have := hid_le id₂; omega
    · rcases h₄ id with hz | hz
      · left; have := hid_le id; omega
      · right; omega

theorem GlobalSymUnique.of_moveLike {Ω_a Ω_mid : State} {h₀ : Hole} {v₀ w_hole w_anon : Val}
    {u : Unnamed}
    (hg : GlobalSymUnique Ω_a)
    (hnotAbs : h₀.insideAbs = Bool.false)
    (hlook : Ω_a.lookup h₀ = some v₀)
    (hupd : Ω_a.update h₀ w_hole = some Ω_mid)
    (hfreshAnon : Ω_mid (.unnamed u) = none)
    (hw_hole : ∀ σ, w_hole.countSym σ = 0)
    (hw_anon : ∀ σ, w_anon.countSym σ = v₀.countSym σ) :
    GlobalSymUnique (Ω_mid.set (.unnamed u) w_anon) := by
  obtain ⟨id₀, hroot⟩ := Hole.root_eq_id_of_not_insideAbs hnotAbs
  have hne_u : Ident.unnamed u ≠ id₀ := by
    intro hEq
    obtain ⟨v_r, hv_r⟩ := State.update_root_id_isSome hupd (hEq ▸ hroot)
    rw [hfreshAnon] at hv_r; simp at hv_r
  intro σ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hg σ
  obtain ⟨habs_eq, hne_id, htot_id, _⟩ := State.update_id_symCounts hroot hlook hupd σ
  have hwz := hw_hole σ
  have hwa := hw_anon σ
  have hv₀_le : v₀.countSym σ ≤ Ω_a.idTotalSymCount id₀ σ :=
    State.lookup_id_totalSymCount_le hroot hlook σ
  have hid₀_le₁ : Ω_a.idTotalSymCount id₀ σ ≤ 1 := h₁ id₀
  have hset_u : (Ω_mid.set (.unnamed u) w_anon).idTotalSymCount (.unnamed u) σ = v₀.countSym σ := by
    simp [State.idTotalSymCount, hwa]
  have hset_id₀ : (Ω_mid.set (.unnamed u) w_anon).idTotalSymCount id₀ σ + v₀.countSym σ =
      Ω_a.idTotalSymCount id₀ σ := by
    have heq := State.set_ne Ω_mid w_anon hne_u.symm
    simp only [State.idTotalSymCount, heq]
    simp only [State.idTotalSymCount] at htot_id ⊢
    omega
  have hset_other : ∀ id, id ≠ .unnamed u → id ≠ id₀ →
      (Ω_mid.set (.unnamed u) w_anon).idTotalSymCount id σ = Ω_a.idTotalSymCount id σ := by
    intro id hnu hnid₀
    simp [State.idTotalSymCount, State.set_ne _ _ hnu, hne_id id hnid₀]
  have habs_set : (Ω_mid.set (.unnamed u) w_anon).absCountSym σ = Ω_a.absCountSym σ := by
    simp [State.absCountSym, habs_eq]
  refine ⟨fun id => ?_, fun id₁ id₂ hne => ?_, by rw [habs_set]; exact h₃, fun id => ?_⟩
  · by_cases hu₁ : id = .unnamed u
    · subst id; omega
    · by_cases hid₁ : id = id₀
      · subst id; omega
      · rw [hset_other id hu₁ hid₁]; exact h₁ id
  · by_cases hu₁ : id₁ = .unnamed u
    · subst id₁
      by_cases hid₂ : id₂ = id₀
      · subst id₂; omega
      · rcases h₂ id₀ id₂ (Ne.symm hid₂) with hz | hz
        · left; omega
        · right; rw [hset_other id₂ hne.symm hid₂]; exact hz
    · by_cases hu₂ : id₂ = .unnamed u
      · subst id₂
        by_cases hid₁ : id₁ = id₀
        · subst id₁; omega
        · rcases h₂ id₁ id₀ hid₁ with hz | hz
          · left; rw [hset_other id₁ hu₁ hid₁]; exact hz
          · right; omega
      · by_cases hid₁ : id₁ = id₀
        · subst id₁
          rcases h₂ id₀ id₂ hne with hz | hz
          · left; omega
          · right; rw [hset_other id₂ hu₂ hne.symm]; exact hz
        · by_cases hid₂ : id₂ = id₀
          · subst id₂
            rcases h₂ id₁ id₀ hne with hz | hz
            · left; rw [hset_other id₁ hu₁ hne]; exact hz
            · right; omega
          · rcases h₂ id₁ id₂ hne with hz | hz
            · left; rw [hset_other id₁ hu₁ hid₁]; exact hz
            · right; rw [hset_other id₂ hu₂ hid₂]; exact hz
  · rw [habs_set]
    by_cases hu₁ : id = .unnamed u
    · subst id
      rcases h₄ id₀ with hz | hz
      · left; omega
      · right; exact hz
    · by_cases hid₁ : id = id₀
      · subst id
        rcases h₄ id₀ with hz | hz
        · left; omega
        · right; exact hz
      · rw [hset_other id hu₁ hid₁]; exact h₄ id

theorem flatMap_vals_totalSymCount_sum (σ : SymId) (As : List RegionAbs) :
    ((As.flatMap RegionAbs.vals).map (Val.countSym σ)).sum =
      (As.map (RegionAbs.countSym σ)).sum := by
  induction As with
  | nil => rfl
  | cons A tl ih =>
    simp [List.map_append, List.sum_append, RegionAbs.countSym, ih]

theorem ToAbs.totalSymCount_le {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) (σ : SymId) :
    (As.map (RegionAbs.countSym σ)).sum ≤ v.countSym σ := by
  induction hto with
  | empty _ => simp
  | plain _ _ _ => simp [RegionAbs.countSym]
  | sumLeft _ ih | sumRight _ ih => simpa [Val.countSym] using ih
  | pair _ _ _ ihl ihr =>
    simp only [List.map_append, List.sum_append, Val.countSym]
    omega
  | sharedBorrow _ _ _ | mutLoan _ _ _ _ =>
    simp [RegionAbs.countSym, Val.countSym]
  | sharedLoan _ _ _ _ =>
    simp [RegionAbs.countSym, Val.countSym]
  | mutBorrow _ _ _ _ _ _ _ ih =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      RegionAbs.countSym, List.map_cons, Val.countSym, Nat.zero_add,
      flatMap_vals_totalSymCount_sum]
    exact ih

theorem MergeAbs.totalSymCount_eq {A₀ A₁ A : RegionAbs}
    (hmerge : MergeAbs A₀ A₁ A) (σ : SymId) :
    A.countSym σ = A₀.countSym σ + A₁.countSym σ := by
  induction hmerge with
  | union _ _ _ =>
    simp [RegionAbs.countSym, List.map_append, List.sum_append]
  | mutCancel hvals₀ hvals₁ _ ih =>
    rw [ih]
    simp [RegionAbs.countSym, hvals₀, hvals₁, List.map_append, List.sum_append, Val.countSym]
  | sharedCancel _ hvals₁ _ ih =>
    rw [ih]
    simp [RegionAbs.countSym, hvals₁, List.map_append, List.sum_append, Val.countSym]

theorem list_removeAbs_sum_add_le (xs : List RegionAbs) {B : RegionAbs}
    (hB : B ∈ xs) (σ : SymId) :
    ((xs.filter (fun C => C.absId != B.absId)).map (RegionAbs.countSym σ)).sum + B.countSym σ ≤
      (xs.map (RegionAbs.countSym σ)).sum := by
  induction xs with
  | nil => nomatch hB
  | cons hd tl ih =>
    have hflt_le : ∀ ys : List RegionAbs,
        ((ys.filter (fun C => C.absId != B.absId)).map (RegionAbs.countSym σ)).sum ≤
          (ys.map (RegionAbs.countSym σ)).sum := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys' ihy =>
        cases h : (y.absId != B.absId) <;> simp [h] <;> omega
    rcases List.mem_cons.mp hB with rfl | htl
    · simp only [bne_self_eq_false, List.filter_cons_of_neg, Bool.false_eq_true, not_false_eq_true,
        List.map_cons, List.sum_cons]
      have := hflt_le tl; omega
    · have hih := ih htl
      cases hkeep : hd.absId != B.absId <;> simp [hkeep] <;> omega

theorem SharedReborrowVal.totalSymCount_cases {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (σ : SymId) :
    (Ω.FreshSym σ → v.countSym σ = 0 →
      v_k.countSym σ = 0 ∧ v_f.countSym σ ≤ 1) ∧
    (¬ Ω.FreshSym σ →
      v_k.countSym σ + v_f.countSym σ = v.countSym σ) := by
  induction h with
  | lit _ | borrowShr _ _ =>
    simp [Val.countSym]
  | @sym v₀ σ' τ _ hfs _ _ =>
    refine ⟨fun _ hvz => ⟨hvz, ?_⟩, fun hnf => ?_⟩
    · simp only [Val.countSym]; split <;> omega
    · have hne : σ ≠ σ' := fun hEq => hnf (hEq ▸ hfs)
      simp [Val.countSym, beq_false_of_ne hne]
  | left _ _ ih | right _ _ ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    exact ⟨fun hf hvz => by simpa [Val.countSym] using ih₁ hf (by simpa [Val.countSym] using hvz),
      fun hnf => by simpa [Val.countSym] using ih₂ hnf⟩
  | @pair a a_k a_f b b_k b_f _ _ _ _ hdisj iha ihb =>
    obtain ⟨iha₁, iha₂⟩ := iha
    obtain ⟨ihb₁, ihb₂⟩ := ihb
    refine ⟨fun hf hvz => ?_, fun hnf => ?_⟩
    · simp only [Val.countSym] at hvz
      obtain ⟨hak, haf⟩ := iha₁ hf (by omega)
      obtain ⟨hbk, hbf⟩ := ihb₁ hf (by omega)
      refine ⟨by simp [Val.countSym, hak, hbk], ?_⟩
      simp only [Val.countSym]
      rcases hdisj σ with ha_no | hb_no
      · have haz := (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ a_f).mp ha_no
        omega
      · have hbz := (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ b_f).mp hb_no
        omega
    · have ha_eq := iha₂ hnf
      have hb_eq := ihb₂ hnf
      simp only [Val.countSym]
      omega
  | loanShr_keep _ ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    exact ⟨fun hf hvz => by simpa [Val.countSym] using ih₁ hf (by simpa [Val.countSym] using hvz),
      fun hnf => by simpa [Val.countSym] using ih₂ hnf⟩
  | loanShr_fresh _ ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    exact ⟨fun hf hvz => by simpa [Val.countSym] using ih₁ hf (by simpa [Val.countSym] using hvz),
      fun hnf => by simpa [Val.countSym] using ih₂ hnf⟩
  | loanShr_split_keep _ ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    exact ⟨fun hf hvz => by simpa [Val.countSym] using ih₁ hf (by simpa [Val.countSym] using hvz),
      fun hnf => by simpa [Val.countSym] using ih₂ hnf⟩
  | loanShr_split_fresh _ ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    exact ⟨fun hf hvz => by simpa [Val.countSym] using ih₁ hf (by simpa [Val.countSym] using hvz),
      fun hnf => by simpa [Val.countSym] using ih₂ hnf⟩

theorem RewriteBorrowShr.totalSymCounts_eq {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hu₁ : Ω₁.AllUniqueAbs) (σ : SymId) :
    (∀ id : Ident, Ω₂.idTotalSymCount id σ = Ω₁.idTotalSymCount id σ) ∧
    Ω₂.absCountSym σ = Ω₁.absCountSym σ := by
  induction hrew with
  | refl => exact ⟨fun _ => rfl, rfl⟩
  | @step Ω_m Ω_n hr_h _ hprev hr_look hr_upd _ ih =>
    obtain ⟨ih_id, ih_abs⟩ := ih
    have hu_m := hprev.preserves_allUniqueAbs hu₁
    rcases hrr : hr_h.root with id₀ | ⟨absId₀, idx₀⟩
    · obtain ⟨habs_eq, hne_id, htot_id, _⟩ := State.update_id_symCounts hrr hr_look hr_upd σ
      refine ⟨fun id => ?_, ?_⟩
      · rw [← ih_id id]
        by_cases hid : id = id₀
        · subst hid; simp only [Val.countSym] at htot_id; omega
        · simp [State.idTotalSymCount, hne_id id hid]
      · rw [← ih_abs]; simp [State.absCountSym, habs_eq]
    · obtain ⟨henv, habs_tot⟩ := State.update_abs_symCounts hrr (hu_m.uniqueAbsIn hr_h) hr_look hr_upd σ
      refine ⟨fun id => ?_, ?_⟩
      · rw [← ih_id id]; simp [State.idTotalSymCount, henv id]
      · simp only [Val.countSym] at habs_tot; omega

theorem RewriteBorrowShrRes.totalSymCounts_eq {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hu₁ : Ω₁.AllUniqueAbs) (σ : SymId) :
    (∀ id : Ident, Ω₂.idTotalSymCount id σ = Ω₁.idTotalSymCount id σ) ∧
    Ω₂.absCountSym σ = Ω₁.absCountSym σ := by
  induction hrew with
  | refl => exact ⟨fun _ => rfl, rfl⟩
  | @stepShr Ω_m Ω_n hr_h _ hprev hr_look hr_upd _ ih | @stepRes Ω_m Ω_n hr_h _ hprev hr_look hr_upd _ ih =>
    obtain ⟨ih_id, ih_abs⟩ := ih
    have hu_m := hprev.preserves_allUniqueAbs hu₁
    rcases hrr : hr_h.root with id₀ | ⟨absId₀, idx₀⟩
    · obtain ⟨habs_eq, hne_id, htot_id, _⟩ := State.update_id_symCounts hrr hr_look hr_upd σ
      refine ⟨fun id => ?_, ?_⟩
      · rw [← ih_id id]
        by_cases hid : id = id₀
        · subst hid; simp only [Val.countSym] at htot_id; omega
        · simp [State.idTotalSymCount, hne_id id hid]
      · rw [← ih_abs]; simp [State.absCountSym, habs_eq]
    · obtain ⟨henv, habs_tot⟩ := State.update_abs_symCounts hrr (hu_m.uniqueAbsIn hr_h) hr_look hr_upd σ
      refine ⟨fun id => ?_, ?_⟩
      · rw [← ih_id id]; simp [State.idTotalSymCount, henv id]
      · simp only [Val.countSym] at habs_tot; omega

theorem RewriteBorrowShrList.totalSymCounts_eq {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hu₁ : Ω₁.AllUniqueAbs) (σ : SymId) :
    (∀ id : Ident, Ω₂.idTotalSymCount id σ = Ω₁.idTotalSymCount id σ) ∧
    Ω₂.absCountSym σ = Ω₁.absCountSym σ := by
  induction hrew with
  | nil => exact ⟨fun _ => rfl, rfl⟩
  | cons hhead _ ih =>
    obtain ⟨h₁_id, h₁_abs⟩ := hhead.totalSymCounts_eq hu₁ σ
    obtain ⟨ih_id, ih_abs⟩ := ih (hhead.preserves_allUniqueAbs hu₁)
    exact ⟨fun id => (ih_id id).trans (h₁_id id), ih_abs.trans h₁_abs⟩

theorem GlobalSymUnique.of_sharedReborrow_step {Ω_a Ω₁ Ω₂ : State}
    {h_loan : Hole} {ℓ₀ ℓ_h ℓ_b ℓ_a : Loan} {τ : Ty} {v w_hole w_abs : Val}
    {absId : AbsId} {regions : List RegionVar}
    (hg : GlobalSymUnique Ω_a)
    (hu_a : Ω_a.AllUniqueAbs)
    (hlook : Ω_a.lookup h_loan = some (.loanShr ℓ₀ v))
    (hupd : Ω_a.update h_loan (.loanShr ℓ_h w_hole) = some Ω₁)
    (hrew_eq : ∀ σ, (∀ id, Ω₂.idTotalSymCount id σ = Ω₁.idTotalSymCount id σ) ∧
      Ω₂.absCountSym σ = Ω₁.absCountSym σ)
    (hcases : ∀ σ,
      (Ω_a.FreshSym σ → v.countSym σ = 0 →
        w_hole.countSym σ + w_abs.countSym σ ≤ 1) ∧
      (¬ Ω_a.FreshSym σ →
        w_hole.countSym σ + w_abs.countSym σ = v.countSym σ)) :
    GlobalSymUnique (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ_b τ, .loanShr ℓ_a w_abs] }) := by
  let A_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ_b τ, .loanShr ℓ_a w_abs] }
  intro σ
  obtain ⟨hrew_id, hrew_abs⟩ := hrew_eq σ
  obtain ⟨hfr_case, hnfr_case⟩ := hcases σ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hg σ
  have hpush_id : ∀ id, (Ω₂.pushAbs A_new).idTotalSymCount id σ = Ω₁.idTotalSymCount id σ :=
    fun id => hrew_id id
  have hpush_abs : (Ω₂.pushAbs A_new).absCountSym σ = Ω₁.absCountSym σ + w_abs.countSym σ := by
    have hpush_abs₀ : (Ω₂.pushAbs A_new).absCountSym σ = Ω₂.absCountSym σ + w_abs.countSym σ := by
      simp [State.absCountSym, State.pushAbs, List.map_append, List.sum_append,
        A_new, RegionAbs.countSym, Val.countSym]
    rw [hpush_abs₀, hrew_abs]
  rcases hroot : h_loan.root with id₀ | ⟨absId₀, idx₀⟩
  · obtain ⟨habs_eq, hne_id, htot_id, _⟩ := State.update_id_symCounts hroot hlook hupd σ
    simp only [Val.countSym] at htot_id
    have habs₁ : Ω₁.absCountSym σ = Ω_a.absCountSym σ := by
      simp [State.absCountSym, habs_eq]
    have hv_le : v.countSym σ ≤ Ω_a.idTotalSymCount id₀ σ := by
      simpa [Val.countSym] using State.lookup_id_totalSymCount_le hroot hlook σ
    by_cases hfs : Ω_a.FreshSym σ
    · obtain ⟨hid_z, habs_z⟩ := (State.freshSym_iff_total_counts_zero Ω_a σ).mp hfs
      have hv_z : v.countSym σ = 0 := by have := hid_z id₀; omega
      have hsum_le := hfr_case hfs hv_z
      have hid₀_z := hid_z id₀
      have hother_z : ∀ id, id ≠ id₀ → (Ω₂.pushAbs A_new).idTotalSymCount id σ = 0 := by
        intro id hne; rw [hpush_id id]; simpa [State.idTotalSymCount, hne_id id hne] using hid_z id
      refine ⟨fun id => ?_, fun id₁ id₂ hne => ?_, by rw [hpush_abs, habs₁, habs_z]; omega, fun id => ?_⟩
      · by_cases hEq : id = id₀
        · subst id; rw [hpush_id id₀]; omega
        · rw [hother_z id hEq]; omega
      · by_cases he₁ : id₁ = id₀
        · subst id₁; exact Or.inr (hother_z id₂ (Ne.symm hne))
        · exact Or.inl (hother_z id₁ he₁)
      · by_cases he : id = id₀
        · subst id; rw [hpush_id id₀, hpush_abs, habs₁, habs_z]; omega
        · exact Or.inl (hother_z id he)
    · have hsum_eq := hnfr_case hfs
      have hid₀_le₁ := h₁ id₀
      refine ⟨fun id => ?_, fun id₁ id₂ hne => ?_, ?_, fun id => ?_⟩
      · rw [hpush_id id]
        by_cases hEq : id = id₀
        · subst id; omega
        · simpa [State.idTotalSymCount, hne_id id hEq] using h₁ id
      · rw [hpush_id id₁, hpush_id id₂]
        by_cases he₁ : id₁ = id₀
        · subst id₁
          have hne' : (Ω₁.idTotalSymCount id₂ σ) = Ω_a.idTotalSymCount id₂ σ := by
            simp [State.idTotalSymCount, hne_id id₂ (Ne.symm hne)]
          rw [hne']
          rcases h₂ id₀ id₂ hne with hz | hz
          · left; omega
          · right; exact hz
        · by_cases he₂ : id₂ = id₀
          · subst id₂
            have hne' : (Ω₁.idTotalSymCount id₁ σ) = Ω_a.idTotalSymCount id₁ σ := by
              simp [State.idTotalSymCount, hne_id id₁ he₁]
            rw [hne']
            rcases h₂ id₁ id₀ he₁ with hz | hz
            · left; exact hz
            · right; omega
          · simpa [State.idTotalSymCount, hne_id id₁ he₁, hne_id id₂ he₂] using h₂ id₁ id₂ hne
      · rw [hpush_abs, habs₁]
        rcases h₄ id₀ with hz | hz <;> omega
      · rw [hpush_id id, hpush_abs, habs₁]
        by_cases he : id = id₀
        · subst id
          rcases h₄ id₀ with hz | hz <;> omega
        · have heq_id : Ω₁.idTotalSymCount id σ = Ω_a.idTotalSymCount id σ := by
            simp [State.idTotalSymCount, hne_id id he]
          rw [heq_id]
          rcases h₂ id id₀ he with hz | hz
          · exact Or.inl hz
          · rcases h₄ id with hz' | hz'
            · exact Or.inl hz'
            · right; omega
  · obtain ⟨henv, habs_tot⟩ := State.update_abs_symCounts hroot (hu_a.uniqueAbsIn h_loan) hlook hupd σ
    simp only [Val.countSym] at habs_tot
    have hid₁_eq : ∀ id, (Ω₂.pushAbs A_new).idTotalSymCount id σ = Ω_a.idTotalSymCount id σ := by
      intro id; rw [hpush_id id]; simp [State.idTotalSymCount, henv id]
    have hv_le : v.countSym σ ≤ Ω_a.absCountSym σ := by
      simpa [Val.countSym] using State.lookup_abs_totalSymCount_le hroot hlook σ
    by_cases hfs : Ω_a.FreshSym σ
    · obtain ⟨hid_z, habs_z⟩ := (State.freshSym_iff_total_counts_zero Ω_a σ).mp hfs
      have hv_z : v.countSym σ = 0 := by omega
      have hsum_le := hfr_case hfs hv_z
      refine ⟨fun id => by rw [hid₁_eq id, hid_z id]; omega,
        fun id₁ _ _ => Or.inl (by rw [hid₁_eq id₁, hid_z id₁]),
        by rw [hpush_abs]; omega,
        fun id => Or.inl (by rw [hid₁_eq id, hid_z id])⟩
    · have hsum_eq := hnfr_case hfs
      refine ⟨fun id => by rw [hid₁_eq id]; exact h₁ id,
        fun id₁ id₂ hne => by rw [hid₁_eq id₁, hid₁_eq id₂]; exact h₂ id₁ id₂ hne,
        by rw [hpush_abs]; omega,
        fun id => ?_⟩
      rw [hid₁_eq id, hpush_abs]
      rcases h₄ id with hz | hz
      · exact Or.inl hz
      · right; omega

theorem GlobalSymUnique.of_stateRel {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (hu : Ω_l.AllUniqueAbs) (hg : GlobalSymUnique Ω_l) :
    GlobalSymUnique Ω_r := by
  induction hrel with
  | refl => exact hg
  | @trans Ω_a Ω_m _ h₁ _ ih₁ ih₂ =>
    exact ih₂ (hu.of_stateRel h₁) (ih₁ hu hg)
  | @toSymbolic Ω_a Ω_b h₀ v₀ σ₀ τ₀ hlook _ hfresh hupd _ _ huniq =>
    refine GlobalSymUnique.of_single_update_freshSym hg huniq hlook hupd hfresh
      (by simp [Val.countSym]) (fun σ hne => ?_)
    simp [Val.countSym, beq_false_of_ne hne]
  | moveValue hlook _ _ hnotInAbs hupd hfresh _ =>
    exact GlobalSymUnique.of_moveLike hg hnotInAbs hlook hupd hfresh (fun _ => rfl) (fun _ => rfl)
  | @toAbs Ω_a u v As hlook htoAbs _ _ =>
    intro σ
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hg σ
    have hv_eq : Ω_a.idTotalSymCount (.unnamed u) σ = v.countSym σ := by
      simp [State.idTotalSymCount, hlook]
    have hAs_le := htoAbs.totalSymCount_le σ
    have hid_er : ∀ id, ((Ω_a.erase (.unnamed u)).pushAbsList As).idTotalSymCount id σ =
        if id = .unnamed u then 0 else Ω_a.idTotalSymCount id σ := by
      intro id
      by_cases hEq : id = .unnamed u
      · subst hEq; simp [State.idTotalSymCount, State.pushAbsList_apply, State.erase_apply]
      · simp [State.idTotalSymCount, State.pushAbsList_apply, State.erase_apply, hEq]
    have habs_push : ((Ω_a.erase (.unnamed u)).pushAbsList As).absCountSym σ =
        Ω_a.absCountSym σ + (As.map (RegionAbs.countSym σ)).sum := by
      simp [State.absCountSym, State.pushAbsList, List.map_append, List.sum_append]
    have hu_le₁ := h₁ (.unnamed u)
    refine ⟨fun id => ?_, fun id₁ id₂ hne => ?_, ?_, fun id => ?_⟩
    · rw [hid_er id]; split
      · omega
      · exact h₁ id
    · rw [hid_er id₁, hid_er id₂]
      split
      · exact Or.inl rfl
      · split
        · exact Or.inr rfl
        · exact h₂ id₁ id₂ hne
    · rw [habs_push]
      rcases h₄ (.unnamed u) with hz | hz <;> omega
    · rw [hid_er id, habs_push]
      split
      · exact Or.inl rfl
      · rename_i hne_u
        rcases h₂ id (.unnamed u) hne_u with hz | hz
        · exact Or.inl hz
        · rcases h₄ id with hz' | hz'
          · exact Or.inl hz'
          · right; omega
  | @mergeAbs Ω_a A₀ A₁ A hA₀ hA₁ hne hmerge _ _ _ _ _ =>
    refine GlobalSymUnique.of_counts_le hg (fun _ _ => Nat.le_refl _) (fun σ => ?_)
    have hmem₀ : A₀ ∈ Ω_a.abs := List.mem_of_find?_eq_some hA₀
    have hmem₁ : A₁ ∈ (Ω_a.removeAbs A₀.absId).abs := by
      simp only [State.removeAbs, List.mem_filter]
      exact ⟨List.mem_of_find?_eq_some hA₁, bne_iff_ne.mpr hne.symm⟩
    have hle₀ := list_removeAbs_sum_add_le Ω_a.abs hmem₀ σ
    have hle₁ := list_removeAbs_sum_add_le (Ω_a.removeAbs A₀.absId).abs hmem₁ σ
    have hmer := hmerge.totalSymCount_eq σ
    simp only [State.absCountSym, State.pushAbs, State.removeAbs, List.map_append,
      List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hle₁ ⊢
    omega
  | @clearAbs Ω_a A _ _ _ =>
    refine GlobalSymUnique.of_counts_le hg (fun _ _ => Nat.le_refl _) (fun σ => ?_)
    simp only [State.absCountSym, State.removeAbs]
    induction Ω_a.abs with
    | nil => simp
    | cons hd tl ih => cases h : (hd.absId != A.absId) <;> simp [h] <;> omega
  | freshMutLoan hlook _ hupd hfreshAnon _ _ hnotInAbs =>
    exact GlobalSymUnique.of_moveLike hg hnotInAbs hlook hupd hfreshAnon (fun _ => rfl) (fun _ => rfl)
  | freshSharedLoan hlook _ hupd _ huniq _ =>
    exact GlobalSymUnique.of_single_update_le hg huniq hlook hupd (fun _ => Nat.le_refl _)
  | @reborrowMutBorrow _ _ _ _ _ _ _ u hlook _ hupd _ _ huniq =>
    have hg₁ := GlobalSymUnique.of_single_update_le hg huniq hlook hupd (fun _ => Nat.le_refl _)
    refine GlobalSymUnique.of_counts_le hg₁ (fun σ id => ?_) (fun _ => Nat.le_refl _)
    by_cases hEq : id = .unnamed u
    · subst id; simp [State.idTotalSymCount, Val.countSym]
    · simp [State.idTotalSymCount, State.set_ne _ _ hEq]
  | @freshSharedBorrow _ _ _ _ u _ _ =>
    refine GlobalSymUnique.of_counts_le hg (fun σ id => ?_) (fun _ => Nat.le_refl _)
    by_cases hEq : id = .unnamed u
    · subst id; simp [State.idTotalSymCount, Val.countSym]
    · simp [State.idTotalSymCount, State.set_ne _ _ hEq]
  | @reborrowSharedLoan Ω_a Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh _ _ _ hlook hpart _ _ hupd _ hrew _ _ _ _ _ _ _ hrewSplits =>
    have hu₁ := hu.of_update hupd
    have hu₂ := hrew.preserves_allUniqueAbs hu₁
    refine GlobalSymUnique.of_sharedReborrow_step hg hu hlook hupd
      (fun σ => ⟨fun id => ((hrewSplits.totalSymCounts_eq hu₂ σ).1 id).trans ((hrew.totalSymCounts_eq hu₁ σ).1 id),
        (hrewSplits.totalSymCounts_eq hu₂ σ).2.trans (hrew.totalSymCounts_eq hu₁ σ).2⟩) (fun σ => ?_)
    obtain ⟨hc₁, hc₂⟩ := hpart.totalSymCount_cases σ
    exact ⟨fun hf hvz => by obtain ⟨hk, hfr⟩ := hc₁ hf hvz; omega,
      fun hnf => by have := hc₂ hnf; omega⟩
  | absEndSharedLoan _ hlook _ hupd _ huniq =>
    exact GlobalSymUnique.of_single_update_le hg huniq hlook hupd (fun _ => Nat.le_refl _)
  | @absEndDupSharedBorrow Ω_a A ℓ τ₁ τ₂ pre suf hA hvals _ huniq =>
    refine GlobalSymUnique.of_counts_le hg (fun _ _ => Nat.le_refl _) (fun σ => ?_)
    have habs := State.absTotalSymCount_updateAbsVals_add huniq hA (pre ++ [.borrowShr ℓ τ₁] ++ suf) σ
    simp only [RegionAbs.countSym, hvals, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Val.countSym] at habs
    omega
  | @reborrowSharedBorrow Ω_a Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh _ _ _ hloan hpart _ _ hupd hrew _ _ _ _ _ _ hrewSplits =>
    have hu₁ := hu.of_update hupd
    have hu₂ := hrew.preserves_allUniqueAbs hu₁
    refine GlobalSymUnique.of_sharedReborrow_step hg hu hloan hupd
      (fun σ => ⟨fun id => ((hrewSplits.totalSymCounts_eq hu₂ σ).1 id).trans ((hrew.totalSymCounts_eq hu₁ σ).1 id),
        (hrewSplits.totalSymCounts_eq hu₂ σ).2.trans (hrew.totalSymCounts_eq hu₁ σ).2⟩) (fun σ => ?_)
    obtain ⟨hc₁, hc₂⟩ := hpart.totalSymCount_cases σ
    exact ⟨fun hf hvz => by obtain ⟨hk, hfr⟩ := hc₁ hf hvz; omega,
      fun hnf => by have := hc₂ hnf; omega⟩
  | @absClearValue Ω_a A v pre suf hA _ hvals huniq =>
    refine GlobalSymUnique.of_counts_le hg (fun _ _ => Nat.le_refl _) (fun σ => ?_)
    have habs := State.absTotalSymCount_updateAbsVals_add huniq hA (pre ++ suf) σ
    simp only [RegionAbs.countSym, hvals, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at habs
    omega
  | @absDeconstructPair Ω_a A v₀ v₁ pre suf hA hvals _ _ huniq =>
    refine GlobalSymUnique.of_counts_le hg (fun _ _ => Nat.le_refl _) (fun σ => ?_)
    have habs := State.absTotalSymCount_updateAbsVals_add huniq hA (pre ++ [v₀, v₁] ++ suf) σ
    simp only [RegionAbs.countSym, hvals, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Val.countSym] at habs
    omega
  | @absDeconstructSum Ω_a A w v τ pre suf hA hw hvals _ huniq =>
    refine GlobalSymUnique.of_counts_le hg (fun _ _ => Nat.le_refl _) (fun σ => ?_)
    have habs := State.absTotalSymCount_updateAbsVals_add huniq hA (pre ++ [v] ++ suf) σ
    have hw_eq : w.countSym σ = v.countSym σ := by
      rcases hw with rfl | rfl <;> rfl
    simp only [RegionAbs.countSym, hvals, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hw_eq] at habs
    omega
  | @anonValue _ u _ _ hclear =>
    refine GlobalSymUnique.of_counts_le hg (fun σ id => ?_) (fun _ => Nat.le_refl _)
    by_cases hEq : id = .unnamed u
    · subst id; simp [State.idTotalSymCount, Val.totalSymCount_eq_zero_of_isAnonClearable hclear]
    · simp [State.idTotalSymCount, State.set_ne _ _ hEq]
  | @absPerm Ω_a A vals' hA hperm huniq =>
    refine GlobalSymUnique.of_counts_le hg (fun _ _ => Nat.le_refl _) (fun σ => ?_)
    have habs := State.absTotalSymCount_updateAbsVals_add huniq hA vals' σ
    have hperm_sum : (vals'.map (Val.countSym σ)).sum = A.countSym σ := by
      have hp := hperm.map (Val.countSym σ)
      have hsum : ∀ {xs ys : List Nat}, xs.Perm ys → xs.sum = ys.sum := by
        intro xs ys h
        induction h with
        | nil => rfl
        | cons _ _ ih => simp [ih]
        | swap _ _ _ => simp; omega
        | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      exact (hsum hp).symm
    omega
  | @substLoan Ω_a ℓ_new ℓ_old _ _ =>
    apply GlobalSymUnique.of_counts_le hg
    · intro σ id
      simp only [State.idTotalSymCount, State.substLoan_apply]
      cases Ω_a id <;> simp [Val.totalSymCount_substLoan]
    · intro σ
      have hfn : (RegionAbs.countSym σ ∘ RegionAbs.substLoan ℓ_new ℓ_old) = RegionAbs.countSym σ := by
        funext B
        simp [RegionAbs.countSym, RegionAbs.substLoan, List.map_map, Function.comp_def,
          Val.totalSymCount_substLoan]
      simp [State.absCountSym, State.substLoan, List.map_map, hfn]
  | botCongr hlook hupd _ huniq =>
    exact GlobalSymUnique.of_single_update_le hg huniq hlook hupd (fun _ => Nat.le_refl _)
  | borrowCongr hv hlook hupd _ huniq =>
    exact GlobalSymUnique.of_single_update_le hg huniq hlook hupd
      (fun _ => by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Nat.le_refl _)

def Val.isSymFree : Val → Bool
  | .sym _ _ => Bool.false
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.isSymFree
  | .pair v₀ v₁ => v₀.isSymFree && v₁.isSymFree

theorem Val.isSymFree_of_isConcrete {v : Val} (h : v.isConcrete = Bool.true) :
    v.isSymFree = Bool.true := by
  induction v <;> simp_all [Val.isConcrete, Val.isSymFree]

theorem Val.isSymFree_of_isAnonClearable {v : Val} (h : v.isAnonClearable = Bool.true) :
    v.isSymFree = Bool.true := by
  induction v <;> simp_all [Val.isAnonClearable, Val.isSymFree]

theorem Val.containsSym_eq_false_of_isSymFree {v : Val} (h : v.isSymFree = Bool.true) (σ : SymId) :
    v.containsSym σ = Bool.false := by
  induction v with
  | sym _ _ => simp [Val.isSymFree] at h
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isSymFree, Bool.and_eq_true] at h
    simp [Val.containsSym, ih₀ h.1, ih₁ h.2]

theorem Val.totalSymCount_eq_zero_of_isSymFree {v : Val} (h : v.isSymFree = Bool.true) (σ : SymId) :
    v.countSym σ = 0 :=
  (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mp (Val.containsSym_eq_false_of_isSymFree h σ)

theorem Val.substLoan_eq_self_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true)
    (ℓ_new ℓ_old : Loan) :
    v.substLoan ℓ_new ℓ_old = v := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left _ _ ih => simp [Val.substLoan, ih h]
  | right _ _ ih => simp [Val.substLoan, ih h]
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.substLoan, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at h

inductive ValCoarsen : Val → Val → Prop where
  | toSym {v : Val} {σ : SymId} {τ : Ty}
      (hplain : v.isPlainVal = Bool.true)
      (hsf : v.isSymFree = Bool.true)
      (hsize : v.sizeof = τ.sizeof)
      (hty : v.ty = τ) :
      ValCoarsen v (.sym σ τ)
  | lit (l : Lit) : ValCoarsen (.lit l) (.lit l)
  | bot (τ : Ty) : ValCoarsen (.bot τ) (.bot τ)
  | ignored (τ : Ty) : ValCoarsen (.ignored τ) (.ignored τ)
  | loanMut (ℓ : Loan) (τ : Ty) : ValCoarsen (.loanMut ℓ τ) (.loanMut ℓ τ)
  | borrowShr (ℓ : Loan) (τ : Ty) : ValCoarsen (.borrowShr ℓ τ) (.borrowShr ℓ τ)
  | borrowRes (ℓ : Loan) (τ : Ty) : ValCoarsen (.borrowRes ℓ τ) (.borrowRes ℓ τ)
  | left {v_m v_a : Val} (τ₁ : Ty) (h : ValCoarsen v_m v_a) :
      ValCoarsen (.left v_m τ₁) (.left v_a τ₁)
  | right {v_m v_a : Val} (τ₀ : Ty) (h : ValCoarsen v_m v_a) :
      ValCoarsen (.right v_m τ₀) (.right v_a τ₀)
  | pair {a_m a_a b_m b_a : Val} (ha : ValCoarsen a_m a_a) (hb : ValCoarsen b_m b_a) :
      ValCoarsen (.pair a_m b_m) (.pair a_a b_a)
  | borrowMut (ℓ : Loan) {v_m v_a : Val} (h : ValCoarsen v_m v_a) :
      ValCoarsen (.borrowMut ℓ v_m) (.borrowMut ℓ v_a)
  | loanShr (ℓ : Loan) {v_m v_a : Val} (h : ValCoarsen v_m v_a) :
      ValCoarsen (.loanShr ℓ v_m) (.loanShr ℓ v_a)

theorem ValCoarsen.refl_of_isSymFree {v : Val} (hsf : v.isSymFree = Bool.true) :
    ValCoarsen v v := by
  induction v with
  | sym _ _ => simp [Val.isSymFree] at hsf
  | lit l => exact .lit l
  | bot τ => exact .bot τ
  | ignored τ => exact .ignored τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | borrowShr ℓ τ => exact .borrowShr ℓ τ
  | borrowRes ℓ τ => exact .borrowRes ℓ τ
  | left _ τ₁ ih => exact .left τ₁ (ih hsf)
  | right _ τ₀ ih => exact .right τ₀ (ih hsf)
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isSymFree, Bool.and_eq_true] at hsf
    exact .pair (ih₀ hsf.1) (ih₁ hsf.2)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih hsf)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih hsf)

theorem ValCoarsen.isSymFree_left {v_m v_a : Val} (hc : ValCoarsen v_m v_a) :
    v_m.isSymFree = Bool.true := by
  induction hc with
  | toSym _ hsf _ _ => exact hsf
  | lit _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | pair _ _ iha ihb => simp [Val.isSymFree, iha, ihb]

theorem ValCoarsen.ty_eq {v_m v_a : Val} (hc : ValCoarsen v_m v_a) :
    v_m.ty = v_a.ty := by
  induction hc with
  | toSym _ _ _ hty => exact hty
  | lit _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [Val.ty, ih]
  | pair _ _ iha ihb => simp [Val.ty, iha, ihb]

theorem ValCoarsen.sizeof_eq {v_m v_a : Val} (hc : ValCoarsen v_m v_a) :
    v_m.sizeof = v_a.sizeof := by
  rw [← Val.sizeof_ty v_m, ← Val.sizeof_ty v_a, hc.ty_eq]

theorem ValCoarsen.isPlainVal_eq {v_m v_a : Val} (hc : ValCoarsen v_m v_a) :
    v_m.isPlainVal = v_a.isPlainVal := by
  induction hc with
  | toSym hplain _ _ _ => exact hplain
  | lit _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [Val.isPlainVal, ih]
  | pair _ _ iha ihb => simp [Val.isPlainVal, iha, ihb]

theorem ValCoarsen.isBot_eq {v_m v_a : Val} (hc : ValCoarsen v_m v_a) :
    v_m.isBot = v_a.isBot := by
  induction hc with
  | @toSym v σ τ hplain _ _ _ =>
    cases v <;> try rfl
    change false = true at hplain
    cases hplain
  | _ => rfl

theorem ValCoarsen.canTakeImmBor_eq {v_m v_a : Val} (hc : ValCoarsen v_m v_a) :
    v_m.canTakeImmBor = v_a.canTakeImmBor := by
  induction hc with
  | toSym hplain _ _ _ => exact Val.canTakeImmBor_of_isPlainVal hplain
  | lit _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [Val.canTakeImmBor, ih]
  | pair _ _ iha ihb =>
    simp [Val.canTakeImmBor, iha, ihb]

theorem Val.plain_props {v : Val} (h : v.isPlainVal = Bool.true) :
    v.hasOuterLoan = Bool.false ∧
    v.hasNoLoansOrBorrows = Bool.true ∧
    v.hasNoBorrows = Bool.true ∧
    v.hasNoBorrowsOrBot = Bool.true ∧
    v.allLoansShr = [] ∧
    (∀ ℓ, v.containsLoan ℓ = Bool.false ∧
          v.containsLoanShr ℓ = Bool.false ∧
          v.containsLoanMut ℓ = Bool.false ∧
          v.containsBorrowMut ℓ = Bool.false ∧
          v.containsBorrowShrRes ℓ = Bool.false ∧
          v.countBorrowMut ℓ = 0) := by
  induction v with
  | lit _ =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | sym _ _ =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | left _ _ ih | right _ _ ih =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih h
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₅, ha₆⟩ := iha h.1
    obtain ⟨hb₁, hb₂, hb₃, hb₄, hb₅, hb₆⟩ := ihb h.2
    refine ⟨by simp [Val.hasOuterLoan, ha₁, hb₁],
      by simp [Val.hasNoLoansOrBorrows, ha₂, hb₂],
      by simp [Val.hasNoBorrows, ha₃, hb₃],
      by simp [Val.hasNoBorrowsOrBot, ha₄, hb₄],
      by simp [Val.allLoansShr, ha₅, hb₅],
      fun ℓ => ?_⟩
    obtain ⟨ca₁, ca₂, ca₃, ca₄, ca₅, ca₆⟩ := ha₆ ℓ
    obtain ⟨cb₁, cb₂, cb₃, cb₄, cb₅, cb₆⟩ := hb₆ ℓ
    exact ⟨by simp [Val.containsLoan, ca₁, cb₁],
      by simp [Val.containsLoanShr, ca₂, cb₂],
      by simp [Val.containsLoanMut, ca₃, cb₃],
      by simp [Val.containsBorrowMut, ca₄, cb₄],
      by simp [Val.containsBorrowShrRes, ca₅, cb₅],
      by simp [Val.countBorrowMut, ca₆, cb₆]⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at h

theorem ValCoarsen.invariants {v_m v_a : Val} (hc : ValCoarsen v_m v_a) :
    v_m.hasOuterLoan = v_a.hasOuterLoan ∧
    v_m.hasNoLoansOrBorrows = v_a.hasNoLoansOrBorrows ∧
    v_m.hasNoBorrows = v_a.hasNoBorrows ∧
    v_m.hasNoBorrowsOrBot = v_a.hasNoBorrowsOrBot ∧
    v_m.allLoansShr = v_a.allLoansShr ∧
    (∀ ℓ, v_m.containsLoan ℓ = v_a.containsLoan ℓ ∧
          v_m.containsLoanShr ℓ = v_a.containsLoanShr ℓ ∧
          v_m.containsLoanMut ℓ = v_a.containsLoanMut ℓ ∧
          v_m.containsBorrowMut ℓ = v_a.containsBorrowMut ℓ ∧
          v_m.containsBorrowShrRes ℓ = v_a.containsBorrowShrRes ℓ ∧
          v_m.countBorrowMut ℓ = v_a.countBorrowMut ℓ) := by
  induction hc with
  | toSym hplain _ _ _ =>
    exact Val.plain_props hplain
  | lit _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | left _ _ ih | right _ _ ih =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  | pair _ _ iha ihb =>
    obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₅, ha₆⟩ := iha
    obtain ⟨hb₁, hb₂, hb₃, hb₄, hb₅, hb₆⟩ := ihb
    refine ⟨by simp [Val.hasOuterLoan, ha₁, hb₁],
      by simp [Val.hasNoLoansOrBorrows, ha₂, hb₂],
      by simp [Val.hasNoBorrows, ha₃, hb₃],
      by simp [Val.hasNoBorrowsOrBot, ha₄, hb₄],
      by simp [Val.allLoansShr, ha₅, hb₅],
      fun ℓ => ?_⟩
    obtain ⟨ca₁, ca₂, ca₃, ca₄, ca₅, ca₆⟩ := ha₆ ℓ
    obtain ⟨cb₁, cb₂, cb₃, cb₄, cb₅, cb₆⟩ := hb₆ ℓ
    exact ⟨by simp [Val.containsLoan, ca₁, cb₁],
      by simp [Val.containsLoanShr, ca₂, cb₂],
      by simp [Val.containsLoanMut, ca₃, cb₃],
      by simp [Val.containsBorrowMut, ca₄, cb₄],
      by simp [Val.containsBorrowShrRes, ca₅, cb₅],
      by simp [Val.countBorrowMut, ca₆, cb₆]⟩
  | borrowMut ℓ _ ih =>
    obtain ⟨_, _, _, _, h₅, h₆⟩ := ih
    refine ⟨rfl, rfl, rfl, rfl, h₅, fun ℓ' => ?_⟩
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := h₆ ℓ'
    exact ⟨by simp [Val.containsLoan, c₁], c₂, c₃,
      by simp [Val.containsBorrowMut, c₄], c₅,
      by simp [Val.countBorrowMut, c₆]⟩
  | loanShr ℓ _ ih =>
    obtain ⟨_, _, h₃, h₄, h₅, h₆⟩ := ih
    refine ⟨rfl, rfl, h₃, h₄, by simp [Val.allLoansShr, h₅], fun ℓ' => ?_⟩
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := h₆ ℓ'
    exact ⟨by simp [Val.containsLoan, c₁],
      by simp [Val.containsLoanShr, c₂], c₃, c₄, c₅, c₆⟩

theorem ValCoarsen.substLoan {v_m v_a : Val} (hc : ValCoarsen v_m v_a)
    (ℓ_new ℓ_old : Loan) :
    ValCoarsen (v_m.substLoan ℓ_new ℓ_old) (v_a.substLoan ℓ_new ℓ_old) := by
  induction hc with
  | toSym hplain hsf hsize hty =>
    rw [Val.substLoan_eq_self_of_isPlainVal hplain]
    exact .toSym hplain hsf hsize hty
  | lit l => exact .lit l
  | bot τ => exact .bot τ
  | ignored τ => exact .ignored τ
  | loanMut _ τ => exact .loanMut _ τ
  | borrowShr _ _ => exact .borrowShr _ _
  | borrowRes _ _ => exact .borrowRes _ _
  | left τ₁ _ ih => exact .left τ₁ ih
  | right τ₀ _ ih => exact .right τ₀ ih
  | pair _ _ iha ihb => exact .pair iha ihb
  | borrowMut _ _ ih => exact .borrowMut _ ih
  | loanShr _ _ ih => exact .loanShr _ ih

structure AbsCoarsen (A_m A_a : RegionAbs) : Prop where
  absId_eq : A_m.absId = A_a.absId
  regions_eq : A_m.regions = A_a.regions
  vals_rel : List.Forall₂ ValCoarsen A_m.vals A_a.vals

theorem list_forall₂_any_eq {α β : Type _} {R : α → β → Prop}
    {f : α → Bool} {g : β → Bool} {xs : List α} {ys : List β}
    (hrel : List.Forall₂ R xs ys) (hfg : ∀ {x y}, R x y → f x = g y) :
    xs.any f = ys.any g := by
  induction hrel with
  | nil => rfl
  | cons hr _ ih => simp [hfg hr, ih]

theorem list_forall₂_sum_eq {α β : Type _} {R : α → β → Prop}
    {f : α → Nat} {g : β → Nat} {xs : List α} {ys : List β}
    (hrel : List.Forall₂ R xs ys) (hfg : ∀ {x y}, R x y → f x = g y) :
    (xs.map f).sum = (ys.map g).sum := by
  induction hrel with
  | nil => rfl
  | cons hr _ ih => simp [hfg hr, ih]

theorem AbsCoarsen.invariants {A_m A_a : RegionAbs} (hc : AbsCoarsen A_m A_a) (ℓ : Loan) :
    A_m.containsLoan ℓ = A_a.containsLoan ℓ ∧
    A_m.containsLoanShr ℓ = A_a.containsLoanShr ℓ ∧
    A_m.containsLoanMut ℓ = A_a.containsLoanMut ℓ ∧
    A_m.containsBorrowMut ℓ = A_a.containsBorrowMut ℓ ∧
    A_m.containsBorrowShrRes ℓ = A_a.containsBorrowShrRes ℓ ∧
    A_m.countBorrowMut ℓ = A_a.countBorrowMut ℓ :=
  ⟨list_forall₂_any_eq hc.vals_rel (fun hr => (hr.invariants.2.2.2.2.2 ℓ).1),
   list_forall₂_any_eq hc.vals_rel (fun hr => (hr.invariants.2.2.2.2.2 ℓ).2.1),
   list_forall₂_any_eq hc.vals_rel (fun hr => (hr.invariants.2.2.2.2.2 ℓ).2.2.1),
   list_forall₂_any_eq hc.vals_rel (fun hr => (hr.invariants.2.2.2.2.2 ℓ).2.2.2.1),
   list_forall₂_any_eq hc.vals_rel (fun hr => (hr.invariants.2.2.2.2.2 ℓ).2.2.2.2.1),
   list_forall₂_sum_eq hc.vals_rel (fun hr => (hr.invariants.2.2.2.2.2 ℓ).2.2.2.2.2)⟩

def OptValCoarsen : Option Val → Option Val → Prop
  | none, none => True
  | some v_m, some v_a => ValCoarsen v_m v_a
  | _, _ => False

structure StateCoarsen (Ω_m Ω_a : State) : Prop where
  env_rel : ∀ id : Ident, OptValCoarsen (Ω_m id) (Ω_a id)
  abs_rel : List.Forall₂ AbsCoarsen Ω_m.abs Ω_a.abs

theorem StateCoarsen.refl_of_isConcrete {Ω : State} (hΩ : Ω.isConcrete) :
    StateCoarsen Ω Ω := by
  refine ⟨fun id => ?_, ?_⟩
  · cases hget : Ω id with
    | none => trivial
    | some v => exact ValCoarsen.refl_of_isSymFree (Val.isSymFree_of_isConcrete (hΩ.2 id v hget))
  · rw [hΩ.1]; exact .nil

theorem StateCoarsen.none_iff {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a) (id : Ident) :
    Ω_m id = none ↔ Ω_a id = none := by
  have h := hc.env_rel id
  cases hm : Ω_m id <;> cases ha : Ω_a id <;> simp_all [OptValCoarsen]

theorem StateCoarsen.get_of_right {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a)
    {id : Ident} {v_a : Val} (hget : Ω_a id = some v_a) :
    ∃ v_m, Ω_m id = some v_m ∧ ValCoarsen v_m v_a := by
  have h := hc.env_rel id
  rw [hget] at h
  cases hget_m : Ω_m id with
  | none => rw [hget_m] at h; cases h
  | some v_m => rw [hget_m] at h; exact ⟨v_m, rfl, h⟩

theorem StateCoarsen.get_of_left {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a)
    {id : Ident} {v_m : Val} (hget : Ω_m id = some v_m) :
    ∃ v_a, Ω_a id = some v_a ∧ ValCoarsen v_m v_a := by
  have h := hc.env_rel id
  rw [hget] at h
  cases hget_a : Ω_a id with
  | none => rw [hget_a] at h; cases h
  | some v_a => rw [hget_a] at h; exact ⟨v_a, rfl, h⟩

theorem StateCoarsen.findAbs?_of_right {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a)
    {absId : AbsId} {A_a : RegionAbs} (hfind : Ω_a.findAbs? absId = some A_a) :
    ∃ A_m, Ω_m.findAbs? absId = some A_m ∧ AbsCoarsen A_m A_a := by
  rcases Ω_m with ⟨env_m, abs_m⟩
  rcases Ω_a with ⟨env_a, abs_a⟩
  have habs : List.Forall₂ AbsCoarsen abs_m abs_a := hc.abs_rel
  clear hc
  simp only [State.findAbs?] at hfind ⊢
  induction habs with
  | nil => simp at hfind
  | @cons B_m B_a tl_m tl_a hB _ ih =>
    rw [List.find?_cons] at hfind ⊢
    rw [hB.absId_eq]
    cases hEq : B_a.absId == absId
    · simp only [hEq] at hfind ⊢; exact ih hfind
    · simp only [hEq, Option.some.injEq] at hfind ⊢
      subst hfind; exact ⟨B_m, rfl, hB⟩

theorem StateCoarsen.map_absId_eq {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a) :
    Ω_m.abs.map RegionAbs.absId = Ω_a.abs.map RegionAbs.absId := by
  rcases Ω_m with ⟨_, abs_m⟩; rcases Ω_a with ⟨_, abs_a⟩
  have habs : List.Forall₂ AbsCoarsen abs_m abs_a := hc.abs_rel
  clear hc
  simp only
  induction habs with
  | nil => rfl
  | cons hB _ ih => simp [hB.absId_eq, ih]

theorem StateCoarsen.freshAbsId_iff {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a) (absId : AbsId) :
    Ω_m.FreshAbsId absId ↔ Ω_a.FreshAbsId absId := by
  have heq := hc.map_absId_eq
  simp only [State.FreshAbsId, State.containsAbsId]
  constructor <;> intro hf ⟨B, hB, hId⟩ <;> apply hf
  · have hmem : absId ∈ Ω_a.abs.map RegionAbs.absId := hId ▸ List.mem_map_of_mem hB
    rw [← heq] at hmem
    obtain ⟨C, hC, hCId⟩ := List.mem_map.mp hmem
    exact ⟨C, hC, hCId⟩
  · have hmem : absId ∈ Ω_m.abs.map RegionAbs.absId := hId ▸ List.mem_map_of_mem hB
    rw [heq] at hmem
    obtain ⟨C, hC, hCId⟩ := List.mem_map.mp hmem
    exact ⟨C, hC, hCId⟩

theorem StateCoarsen.uniqueAbsAt_iff {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a) (absId : AbsId) :
    Ω_m.UniqueAbsAt absId ↔ Ω_a.UniqueAbsAt absId := by
  have hcnt : Ω_m.abs.countP (fun B => B.absId == absId) = Ω_a.abs.countP (fun B => B.absId == absId) := by
    rcases Ω_m with ⟨_, abs_m⟩; rcases Ω_a with ⟨_, abs_a⟩
    have habs : List.Forall₂ AbsCoarsen abs_m abs_a := hc.abs_rel
    clear hc
    simp only
    induction habs with
    | nil => rfl
    | cons hB _ ih => simp [List.countP_cons, hB.absId_eq, ih]
  simp [State.UniqueAbsAt, hcnt]

theorem StateCoarsen.uniqueAbsIn_iff {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a) (h : Hole) :
    h.UniqueAbsIn Ω_m ↔ h.UniqueAbsIn Ω_a := by
  unfold Hole.UniqueAbsIn
  cases h.absId? with
  | none => exact Iff.rfl
  | some a => exact hc.uniqueAbsAt_iff a

theorem list_forall₂_exists_iff {α β : Type _} {R : α → β → Prop}
    {P : α → Prop} {Q : β → Prop} {xs : List α} {ys : List β}
    (hrel : List.Forall₂ R xs ys) (hPQ : ∀ {x y}, R x y → (P x ↔ Q y)) :
    (∃ x ∈ xs, P x) ↔ (∃ y ∈ ys, Q y) := by
  induction hrel with
  | nil => simp
  | cons hr _ ih =>
    simp only [List.mem_cons, exists_eq_or_imp, hPQ hr, ih]

theorem StateCoarsen.loan_invariants {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a) (ℓ : Loan) :
    (Ω_m.containsLoan ℓ ↔ Ω_a.containsLoan ℓ) ∧
    (Ω_m.FreshLoan ℓ ↔ Ω_a.FreshLoan ℓ) ∧
    (Ω_m.containsLoanShr ℓ ↔ Ω_a.containsLoanShr ℓ) ∧
    (Ω_m.containsLoanMut ℓ ↔ Ω_a.containsLoanMut ℓ) ∧
    (Ω_m.containsBorrowMut ℓ ↔ Ω_a.containsBorrowMut ℓ) ∧
    (Ω_m.containsBorrowShrRes ℓ ↔ Ω_a.containsBorrowShrRes ℓ) ∧
    Ω_m.absCountBorrowMut ℓ = Ω_a.absCountBorrowMut ℓ ∧
    (Ω_m.ValidSubstLoan ℓ ↔ Ω_a.ValidSubstLoan ℓ) := by
  have henv_iff : ∀ (f : Val → Bool),
      (∀ {v_m v_a}, ValCoarsen v_m v_a → f v_m = f v_a) →
      ((∃ id v, Ω_m id = some v ∧ f v = Bool.true) ↔ (∃ id v, Ω_a id = some v ∧ f v = Bool.true)) := by
    intro f hf
    constructor
    · rintro ⟨id, v_m, hget_m, hfm⟩
      obtain ⟨v_a, hget_a, hvc⟩ := hc.get_of_left hget_m
      exact ⟨id, v_a, hget_a, hf hvc ▸ hfm⟩
    · rintro ⟨id, v_a, hget_a, hfa⟩
      obtain ⟨v_m, hget_m, hvc⟩ := hc.get_of_right hget_a
      exact ⟨id, v_m, hget_m, (hf hvc).symm ▸ hfa⟩
  have habs_iff : ∀ (f : RegionAbs → Bool),
      (∀ {A_m A_a}, AbsCoarsen A_m A_a → f A_m = f A_a) →
      ((∃ A ∈ Ω_m.abs, f A = Bool.true) ↔ (∃ A ∈ Ω_a.abs, f A = Bool.true)) := by
    intro f hf
    exact list_forall₂_exists_iff hc.abs_rel (fun hr => by rw [hf hr])
  have hcl : Ω_m.containsLoan ℓ ↔ Ω_a.containsLoan ℓ :=
    or_congr
      (henv_iff (Val.containsLoan ℓ) (fun hr => (hr.invariants.2.2.2.2.2 ℓ).1))
      (habs_iff (RegionAbs.containsLoan ℓ) (fun hr => (hr.invariants ℓ).1))
  have hcls : Ω_m.containsLoanShr ℓ ↔ Ω_a.containsLoanShr ℓ :=
    or_congr
      (henv_iff (Val.containsLoanShr ℓ) (fun hr => (hr.invariants.2.2.2.2.2 ℓ).2.1))
      (habs_iff (RegionAbs.containsLoanShr ℓ) (fun hr => (hr.invariants ℓ).2.1))
  have hclm : Ω_m.containsLoanMut ℓ ↔ Ω_a.containsLoanMut ℓ :=
    or_congr
      (henv_iff (Val.containsLoanMut ℓ) (fun hr => (hr.invariants.2.2.2.2.2 ℓ).2.2.1))
      (habs_iff (RegionAbs.containsLoanMut ℓ) (fun hr => (hr.invariants ℓ).2.2.1))
  have hcbm : Ω_m.containsBorrowMut ℓ ↔ Ω_a.containsBorrowMut ℓ :=
    or_congr
      (henv_iff (Val.containsBorrowMut ℓ) (fun hr => (hr.invariants.2.2.2.2.2 ℓ).2.2.2.1))
      (habs_iff (RegionAbs.containsBorrowMut ℓ) (fun hr => (hr.invariants ℓ).2.2.2.1))
  have hcbsr : Ω_m.containsBorrowShrRes ℓ ↔ Ω_a.containsBorrowShrRes ℓ :=
    or_congr
      (henv_iff (Val.containsBorrowShrRes ℓ) (fun hr => (hr.invariants.2.2.2.2.2 ℓ).2.2.2.2.1))
      (habs_iff (RegionAbs.containsBorrowShrRes ℓ) (fun hr => (hr.invariants ℓ).2.2.2.2.1))
  have hacnt : Ω_m.absCountBorrowMut ℓ = Ω_a.absCountBorrowMut ℓ :=
    list_forall₂_sum_eq hc.abs_rel (fun hr => (hr.invariants ℓ).2.2.2.2.2)
  have hamo : Ω_m.AtMostOneBorrowMut ℓ ↔ Ω_a.AtMostOneBorrowMut ℓ := by
    have he₁ : (∀ id v, Ω_m id = some v → v.countBorrowMut ℓ ≤ 1) ↔
        (∀ id v, Ω_a id = some v → v.countBorrowMut ℓ ≤ 1) := by
      constructor <;> intro h id v hget
      · obtain ⟨v_m, hgm, hvc⟩ := hc.get_of_right hget
        rw [← (hvc.invariants.2.2.2.2.2 ℓ).2.2.2.2.2]
        exact h id v_m hgm
      · obtain ⟨v_a, hga, hvc⟩ := hc.get_of_left hget
        rw [(hvc.invariants.2.2.2.2.2 ℓ).2.2.2.2.2]
        exact h id v_a hga
    have he₂ : (∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ → Ω_m id₁ = some v₁ → Ω_m id₂ = some v₂ →
        v₁.containsBorrowMut ℓ = Bool.true → v₂.containsBorrowMut ℓ = Bool.false) ↔
        (∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ → Ω_a id₁ = some v₁ → Ω_a id₂ = some v₂ →
        v₁.containsBorrowMut ℓ = Bool.true → v₂.containsBorrowMut ℓ = Bool.false) := by
      constructor <;> intro h id₁ id₂ v₁ v₂ hne hg₁ hg₂ hb₁
      · obtain ⟨u₁, hgu₁, hvc₁⟩ := hc.get_of_right hg₁
        obtain ⟨u₂, hgu₂, hvc₂⟩ := hc.get_of_right hg₂
        rw [← (hvc₂.invariants.2.2.2.2.2 ℓ).2.2.2.1]
        exact h id₁ id₂ u₁ u₂ hne hgu₁ hgu₂ ((hvc₁.invariants.2.2.2.2.2 ℓ).2.2.2.1.symm ▸ hb₁)
      · obtain ⟨u₁, hgu₁, hvc₁⟩ := hc.get_of_left hg₁
        obtain ⟨u₂, hgu₂, hvc₂⟩ := hc.get_of_left hg₂
        rw [(hvc₂.invariants.2.2.2.2.2 ℓ).2.2.2.1]
        exact h id₁ id₂ u₁ u₂ hne hgu₁ hgu₂ ((hvc₁.invariants.2.2.2.2.2 ℓ).2.2.2.1 ▸ hb₁)
    have hex_bm := henv_iff (Val.containsBorrowMut ℓ) (fun hr => (hr.invariants.2.2.2.2.2 ℓ).2.2.2.1)
    simp only [State.AtMostOneBorrowMut, he₁, he₂, hacnt, hex_bm]
  have hfl : Ω_m.FreshLoan ℓ ↔ Ω_a.FreshLoan ℓ := not_congr hcl
  have hvsl : Ω_m.ValidSubstLoan ℓ ↔ Ω_a.ValidSubstLoan ℓ := by
    simp only [State.ValidSubstLoan, hclm, hamo, hcls, hcbsr, hcbm]
  exact ⟨hcl, hfl, hcls, hclm, hcbm, hcbsr, hacnt, hvsl⟩

theorem StateCoarsen.set {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a)
    (id : Ident) {w_m w_a : Val} (hw : ValCoarsen w_m w_a) :
    StateCoarsen (Ω_m.set id w_m) (Ω_a.set id w_a) := by
  refine ⟨fun id' => ?_, hc.abs_rel⟩
  simp only [State.set_apply]
  split
  · exact hw
  · exact hc.env_rel id'

theorem StateCoarsen.erase {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a) (id : Ident) :
    StateCoarsen (Ω_m.erase id) (Ω_a.erase id) := by
  refine ⟨fun id' => ?_, hc.abs_rel⟩
  simp only [State.erase_apply]
  split
  · trivial
  · exact hc.env_rel id'

theorem StateCoarsen.pushAbs {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a)
    {A_m A_a : RegionAbs} (hA : AbsCoarsen A_m A_a) :
    StateCoarsen (Ω_m.pushAbs A_m) (Ω_a.pushAbs A_a) :=
  ⟨hc.env_rel, hc.abs_rel.append (.cons hA .nil)⟩

theorem StateCoarsen.pushAbsList {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a)
    {As_m As_a : List RegionAbs} (hAs : List.Forall₂ AbsCoarsen As_m As_a) :
    StateCoarsen (Ω_m.pushAbsList As_m) (Ω_a.pushAbsList As_a) :=
  ⟨hc.env_rel, hc.abs_rel.append hAs⟩

theorem StateCoarsen.removeAbs {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a) (absId : AbsId) :
    StateCoarsen (Ω_m.removeAbs absId) (Ω_a.removeAbs absId) := by
  refine ⟨hc.env_rel, ?_⟩
  rcases Ω_m with ⟨_, abs_m⟩; rcases Ω_a with ⟨_, abs_a⟩
  have habs : List.Forall₂ AbsCoarsen abs_m abs_a := hc.abs_rel
  clear hc
  simp only [State.removeAbs]
  induction habs with
  | nil => exact .nil
  | @cons B_m B_a _ _ hB _ ih =>
    rw [List.filter_cons, List.filter_cons, hB.absId_eq]
    cases B_a.absId != absId
    · exact ih
    · exact .cons hB ih

theorem StateCoarsen.updateAbsVals {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a)
    (absId : AbsId) {vals_m vals_a : List Val} (hvals : List.Forall₂ ValCoarsen vals_m vals_a) :
    StateCoarsen (Ω_m.updateAbsVals absId vals_m) (Ω_a.updateAbsVals absId vals_a) := by
  refine ⟨hc.env_rel, ?_⟩
  rcases Ω_m with ⟨_, abs_m⟩; rcases Ω_a with ⟨_, abs_a⟩
  have habs : List.Forall₂ AbsCoarsen abs_m abs_a := hc.abs_rel
  clear hc
  simp only [State.updateAbsVals]
  induction habs with
  | nil => exact .nil
  | @cons B_m B_a _ _ hB _ ih =>
    simp only [List.map_cons, hB.absId_eq]
    split
    · exact .cons ⟨rfl, hB.regions_eq, hvals⟩ ih
    · exact .cons hB ih

theorem list_forall₂_getElem?_of_right {α β : Type _} {R : α → β → Prop}
    {xs : List α} {ys : List β} (hrel : List.Forall₂ R xs ys)
    {idx : Nat} {y : β} (hget : ys[idx]? = some y) :
    ∃ x, xs[idx]? = some x ∧ R x y := by
  induction hrel generalizing idx with
  | nil => simp at hget
  | cons hr _ ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget; exact ⟨_, rfl, hr⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hget ⊢
      exact ih hget

theorem list_forall₂_set {α β : Type _} {R : α → β → Prop}
    {xs : List α} {ys : List β} (hrel : List.Forall₂ R xs ys)
    (idx : Nat) {x : α} {y : β} (hxy : R x y) :
    List.Forall₂ R (xs.set idx x) (ys.set idx y) := by
  induction hrel generalizing idx with
  | nil => exact .nil
  | cons hr htl ih =>
    cases idx with
    | zero => exact .cons hxy htl
    | succ i => exact .cons hr (ih i)

theorem StateCoarsen.lookup_of_right {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a)
    {h : Hole} {v_a : Val} (hlook : Ω_a.lookup h = some v_a) :
    ∃ v_m, Ω_m.lookup h = some v_m ∧ ValCoarsen v_m v_a := by
  induction h generalizing v_a with
  | id i => exact hc.get_of_right hlook
  | abs absId idx =>
    simp only [State.lookup] at hlook ⊢
    cases hfind : Ω_a.findAbs? absId with
    | none => simp [hfind] at hlook
    | some A_a =>
      simp only [hfind] at hlook
      obtain ⟨A_m, hfind_m, hAbs⟩ := hc.findAbs?_of_right hfind
      simp only [hfind_m]
      exact list_forall₂_getElem?_of_right hAbs.vals_rel hlook
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook ⊢
    · split at hlook <;> try contradiction
      rename_i a_a b_a hp; injection hlook with hEq; subst hEq
      obtain ⟨u_m, hu_m, huvc⟩ := ih hp
      cases huvc with
      | pair ha _ => simp [hu_m]; exact ha
    · split at hlook <;> try contradiction
      rename_i a_a b_a hp; injection hlook with hEq; subst hEq
      obtain ⟨u_m, hu_m, huvc⟩ := ih hp
      cases huvc with
      | pair _ hb => simp [hu_m]; exact hb
    · split at hlook <;> try contradiction
      rename_i a_a _ hl; injection hlook with hEq; subst hEq
      obtain ⟨u_m, hu_m, huvc⟩ := ih hl
      cases huvc with
      | left _ ha => simp [hu_m]; exact ha
    · split at hlook <;> try contradiction
      rename_i a_a _ hr; injection hlook with hEq; subst hEq
      obtain ⟨u_m, hu_m, huvc⟩ := ih hr
      cases huvc with
      | right _ ha => simp [hu_m]; exact ha
    · split at hlook <;> try contradiction
      rename_i _ a_a hb; injection hlook with hEq; subst hEq
      obtain ⟨u_m, hu_m, huvc⟩ := ih hb
      cases huvc with
      | borrowMut _ ha => simp [hu_m]; exact ha
    · split at hlook <;> try contradiction
      rename_i _ a_a hl; injection hlook with hEq; subst hEq
      obtain ⟨u_m, hu_m, huvc⟩ := ih hl
      cases huvc with
      | loanShr _ ha => simp [hu_m]; exact ha

theorem StateCoarsen.update_of_right {Ω_m Ω_a Ω'_a : State} (hc : StateCoarsen Ω_m Ω_a)
    {h : Hole} {w_m w_a : Val} (hupd : Ω_a.update h w_a = some Ω'_a) (hw : ValCoarsen w_m w_a) :
    ∃ Ω'_m, Ω_m.update h w_m = some Ω'_m ∧ StateCoarsen Ω'_m Ω'_a := by
  induction h generalizing w_m w_a Ω'_a with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    exact ⟨Ω_m.set i w_m, rfl, hc.set i hw⟩
  | abs absId idx =>
    simp only [State.update] at hupd ⊢
    cases hfind : Ω_a.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A_a =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      rename_i hlt
      simp only [Option.some.injEq] at hupd
      subst hupd
      obtain ⟨A_m, hfind_m, hAbs⟩ := hc.findAbs?_of_right hfind
      have hlen : A_m.vals.length = A_a.vals.length := hAbs.vals_rel.length_eq
      simp only [hfind_m, hlen ▸ hlt, ↓reduceIte]
      exact ⟨_, rfl, hc.updateAbsVals absId (list_forall₂_set hAbs.vals_rel idx hw)⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd ⊢
    · split at hupd <;> try contradiction
      rename_i a_a b_a hp
      obtain ⟨u_m, hu_m, huvc⟩ := hc.lookup_of_right hp
      cases huvc with
      | pair _ hb => simp only [hu_m]; exact ih hupd (.pair hw hb)
    · split at hupd <;> try contradiction
      rename_i a_a b_a hp
      obtain ⟨u_m, hu_m, huvc⟩ := hc.lookup_of_right hp
      cases huvc with
      | pair ha _ => simp only [hu_m]; exact ih hupd (.pair ha hw)
    · split at hupd <;> try contradiction
      rename_i a_a τ₁ hl
      obtain ⟨u_m, hu_m, huvc⟩ := hc.lookup_of_right hl
      cases huvc with
      | left _ _ => simp only [hu_m]; exact ih hupd (.left τ₁ hw)
    · split at hupd <;> try contradiction
      rename_i a_a τ₀ hr
      obtain ⟨u_m, hu_m, huvc⟩ := hc.lookup_of_right hr
      cases huvc with
      | right _ _ => simp only [hu_m]; exact ih hupd (.right τ₀ hw)
    · split at hupd <;> try contradiction
      rename_i ℓ a_a hb
      obtain ⟨u_m, hu_m, huvc⟩ := hc.lookup_of_right hb
      cases huvc with
      | borrowMut _ _ => simp only [hu_m]; exact ih hupd (.borrowMut ℓ hw)
    · split at hupd <;> try contradiction
      rename_i ℓ a_a hl
      obtain ⟨u_m, hu_m, huvc⟩ := hc.lookup_of_right hl
      cases huvc with
      | loanShr _ _ => simp only [hu_m]; exact ih hupd (.loanShr ℓ hw)

theorem StateCoarsen.update {Ω_m Ω'_m Ω_a Ω'_a : State} (hc : StateCoarsen Ω_m Ω_a)
    {h : Hole} {w_m w_a : Val}
    (hupd_m : Ω_m.update h w_m = some Ω'_m)
    (hupd_a : Ω_a.update h w_a = some Ω'_a)
    (hw : ValCoarsen w_m w_a) :
    StateCoarsen Ω'_m Ω'_a := by
  obtain ⟨Ω''_m, hupd'', hc'⟩ := hc.update_of_right hupd_a hw
  rw [hupd_m] at hupd''
  injection hupd'' with hEq
  exact hEq ▸ hc'

theorem StateCoarsen.substLoan {Ω_m Ω_a : State} (hc : StateCoarsen Ω_m Ω_a)
    (ℓ_new ℓ_old : Loan) :
    StateCoarsen (Ω_m.substLoan ℓ_new ℓ_old) (Ω_a.substLoan ℓ_new ℓ_old) := by
  refine ⟨fun id => ?_, ?_⟩
  · simp only [State.substLoan_apply]
    have h := hc.env_rel id
    cases hm : Ω_m id <;> cases ha : Ω_a id <;> simp_all [OptValCoarsen]
    exact h.substLoan ℓ_new ℓ_old
  · rcases Ω_m with ⟨_, abs_m⟩; rcases Ω_a with ⟨_, abs_a⟩
    have habs : List.Forall₂ AbsCoarsen abs_m abs_a := hc.abs_rel
    clear hc
    simp only [State.substLoan]
    induction habs with
    | nil => exact .nil
    | @cons B_m B_a _ _ hB _ ih =>
      simp only [List.map_cons]
      refine .cons ⟨hB.absId_eq, hB.regions_eq, ?_⟩ ih
      simp only [RegionAbs.substLoan]
      have hvr := hB.vals_rel
      clear hB ih
      rcases B_m with ⟨_, _, vm⟩; rcases B_a with ⟨_, _, va⟩
      simp only at hvr ⊢
      induction hvr with
      | nil => exact .nil
      | cons hr _ ihv => exact .cons (hr.substLoan ℓ_new ℓ_old) ihv

theorem SharedReborrowVal.refl_of_plain_symFree (Ω : State) {v : Val}
    (hplain : v.isPlainVal = Bool.true) (hsf : v.isSymFree = Bool.true) :
    SharedReborrowVal Ω v v v [] := by
  induction v with
  | lit l => exact .lit l
  | left _ τ ih => exact .left τ (ih hplain hsf)
  | right _ τ ih => exact .right τ (ih hplain hsf)
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Val.isSymFree, Bool.and_eq_true] at hplain hsf
    exact .pair (iha hplain.1 hsf.1) (ihb hplain.2 hsf.2)
      (fun σ => Or.inl (Val.containsSym_eq_false_of_isSymFree hsf.1 σ))
  | sym _ _ => simp [Val.isSymFree] at hsf
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

theorem SharedReborrowVal.lift_valCoarsen (Ω_m : State) {Ω_a : State}
    {v_m v_a v_k_a v_f_a : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω_a v_a v_k_a v_f_a splits)
    (hvc : ValCoarsen v_m v_a) :
    ∃ v_k_m v_f_m,
      SharedReborrowVal Ω_m v_m v_k_m v_f_m splits ∧
      ValCoarsen v_k_m v_k_a ∧
      ValCoarsen v_f_m v_f_a := by
  induction hpart generalizing v_m with
  | lit l =>
    cases hvc with
    | lit _ => exact ⟨.lit l, .lit l, .lit l, .lit l, .lit l⟩
  | borrowShr ℓ τ =>
    cases hvc with
    | borrowShr _ _ => exact ⟨.borrowShr ℓ τ, .borrowShr ℓ τ, .borrowShr ℓ τ, .borrowShr ℓ τ, .borrowShr ℓ τ⟩
  | sym hplain _ hsize hty =>
    have hplain_m : v_m.isPlainVal = Bool.true := hvc.isPlainVal_eq.trans hplain
    have hsf_m : v_m.isSymFree = Bool.true := hvc.isSymFree_left
    exact ⟨v_m, v_m,
      SharedReborrowVal.refl_of_plain_symFree Ω_m hplain_m hsf_m,
      hvc,
      .toSym hplain_m hsf_m (hvc.sizeof_eq.trans hsize) (hvc.ty_eq.trans hty)⟩
  | left τ _ ih =>
    cases hvc with
    | left _ hvc₀ =>
      obtain ⟨vk, vf, hp, hck, hcf⟩ := ih hvc₀
      exact ⟨.left vk τ, .left vf τ, .left τ hp, .left τ hck, .left τ hcf⟩
  | right τ _ ih =>
    cases hvc with
    | right _ hvc₀ =>
      obtain ⟨vk, vf, hp, hck, hcf⟩ := ih hvc₀
      exact ⟨.right vk τ, .right vf τ, .right τ hp, .right τ hck, .right τ hcf⟩
  | pair _ _ _ iha ihb =>
    cases hvc with
    | pair hva hvb =>
      obtain ⟨ak, af, hpa, hcak, hcaf⟩ := iha hva
      obtain ⟨bk, bf, hpb, hcbk, hcbf⟩ := ihb hvb
      exact ⟨.pair ak bk, .pair af bf,
        .pair hpa hpb (fun σ => Or.inl (Val.containsSym_eq_false_of_isSymFree hcaf.isSymFree_left σ)),
        .pair hcak hcbk,
        .pair hcaf hcbf⟩
  | @loanShr_keep ℓ _ _ _ _ _ ih =>
    cases hvc with
    | loanShr _ hvc₀ =>
      obtain ⟨vk, vf, hp, hck, hcf⟩ := ih hvc₀
      exact ⟨.loanShr ℓ vk, vf, .loanShr_keep hp, .loanShr ℓ hck, hcf⟩
  | @loanShr_fresh ℓ _ _ _ _ _ ih =>
    cases hvc with
    | loanShr _ hvc₀ =>
      obtain ⟨vk, vf, hp, hck, hcf⟩ := ih hvc₀
      exact ⟨vk, .loanShr ℓ vf, .loanShr_fresh hp, hck, .loanShr ℓ hcf⟩
  | @loanShr_split_keep ℓ_a ℓ_r _ _ _ _ _ ih =>
    cases hvc with
    | loanShr _ hvc₀ =>
      obtain ⟨vk, vf, hp, hck, hcf⟩ := ih hvc₀
      exact ⟨.loanShr ℓ_a vk, .loanShr ℓ_r vf, .loanShr_split_keep hp, .loanShr ℓ_a hck, .loanShr ℓ_r hcf⟩
  | @loanShr_split_fresh ℓ_a ℓ_r _ _ _ _ _ ih =>
    cases hvc with
    | loanShr _ hvc₀ =>
      obtain ⟨vk, vf, hp, hck, hcf⟩ := ih hvc₀
      exact ⟨.loanShr ℓ_r vk, .loanShr ℓ_a vf, .loanShr_split_fresh hp, .loanShr ℓ_r hck, .loanShr ℓ_a hcf⟩

theorem list_forall₂_flatMap_vals {As_m As_a : List RegionAbs}
    (hrel : List.Forall₂ AbsCoarsen As_m As_a) :
    List.Forall₂ ValCoarsen (As_m.flatMap RegionAbs.vals) (As_a.flatMap RegionAbs.vals) := by
  induction hrel with
  | nil => exact .nil
  | cons hA _ ih => exact hA.vals_rel.append ih

theorem list_forall₂_map_absId {As_m As_a : List RegionAbs}
    (hrel : List.Forall₂ AbsCoarsen As_m As_a) :
    As_m.map RegionAbs.absId = As_a.map RegionAbs.absId := by
  induction hrel with
  | nil => rfl
  | cons hA _ ih => simp [hA.absId_eq, ih]

theorem ToAbs.lift_valCoarsen {v_m v_a : Val} {As_a : List RegionAbs}
    (hto : ToAbs v_a As_a) (hvc : ValCoarsen v_m v_a) :
    ∃ As_m, ToAbs v_m As_m ∧ List.Forall₂ AbsCoarsen As_m As_a := by
  induction hto generalizing v_m with
  | empty hplain =>
    exact ⟨[], .empty (hvc.invariants.2.1.trans hplain), .nil⟩
  | plain absId regions hplain =>
    exact ⟨[{ absId := absId, regions := regions, vals := [v_m] }],
      .plain absId regions (hvc.isPlainVal_eq.trans hplain),
      .cons ⟨rfl, rfl, .cons hvc .nil⟩ .nil⟩
  | sumLeft _ ih =>
    cases hvc with
    | left _ hvc₀ =>
      obtain ⟨As_m, hto_m, hAs⟩ := ih hvc₀
      exact ⟨As_m, .sumLeft hto_m, hAs⟩
  | sumRight _ ih =>
    cases hvc with
    | right _ hvc₀ =>
      obtain ⟨As_m, hto_m, hAs⟩ := ih hvc₀
      exact ⟨As_m, .sumRight hto_m, hAs⟩
  | pair _ _ hdisj ihl ihr =>
    cases hvc with
    | pair hvl hvr =>
      obtain ⟨As_lm, hto_lm, hAs_l⟩ := ihl hvl
      obtain ⟨As_rm, hto_rm, hAs_r⟩ := ihr hvr
      have hdisj_m : ∀ id ∈ As_lm.map RegionAbs.absId, id ∉ As_rm.map RegionAbs.absId := by
        rw [list_forall₂_map_absId hAs_l, list_forall₂_map_absId hAs_r]
        exact hdisj
      exact ⟨As_lm ++ As_rm, .pair hto_lm hto_rm hdisj_m, hAs_l.append hAs_r⟩
  | sharedBorrow absId regions ℓ τ =>
    cases hvc with
    | borrowShr _ _ =>
      exact ⟨[{ absId := absId, regions := regions, vals := [.borrowShr ℓ τ] }],
        .sharedBorrow absId regions ℓ τ,
        .cons ⟨rfl, rfl, .cons (.borrowShr ℓ τ) .nil⟩ .nil⟩
  | sharedLoan absId regions ℓ _ =>
    cases hvc with
    | loanShr _ hvc₀ =>
      exact ⟨[{ absId := absId, regions := regions, vals := [.loanShr ℓ _] }],
        .sharedLoan absId regions ℓ _,
        .cons ⟨rfl, rfl, .cons (.loanShr ℓ hvc₀) .nil⟩ .nil⟩
  | mutLoan absId regions ℓ τ =>
    cases hvc with
    | loanMut _ _ =>
      exact ⟨[{ absId := absId, regions := regions, vals := [.loanMut ℓ τ] }],
        .mutLoan absId regions ℓ τ,
        .cons ⟨rfl, rfl, .cons (.loanMut ℓ τ) .nil⟩ .nil⟩
  | @mutBorrow ℓ _ As absId regions τ hnoBorBot _ hnotMem hsize hty ih =>
    cases hvc with
    | borrowMut _ hvc₀ =>
      obtain ⟨As_m, hto_m, hAs⟩ := ih hvc₀
      have hnotMem_m : absId ∉ As_m.map RegionAbs.absId := by
        rw [list_forall₂_map_absId hAs]; exact hnotMem
      exact ⟨[{ absId := absId, regions := regions,
                vals := .borrowMut ℓ (.ignored τ) :: As_m.flatMap RegionAbs.vals }],
        .mutBorrow absId regions (hvc₀.invariants.2.2.2.1.trans hnoBorBot) hto_m hnotMem_m
          (hvc₀.sizeof_eq.trans hsize) (hvc₀.ty_eq.trans hty),
        .cons ⟨rfl, rfl, .cons (.borrowMut ℓ (.ignored τ)) (list_forall₂_flatMap_vals hAs)⟩ .nil⟩

theorem list_forall₂_append_inv_right {α β : Type _} {R : α → β → Prop}
    {xs : List α} {ys₁ ys₂ : List β} (hrel : List.Forall₂ R xs (ys₁ ++ ys₂)) :
    ∃ xs₁ xs₂, xs = xs₁ ++ xs₂ ∧ List.Forall₂ R xs₁ ys₁ ∧ List.Forall₂ R xs₂ ys₂ := by
  induction ys₁ generalizing xs with
  | nil => exact ⟨[], xs, rfl, .nil, hrel⟩
  | cons y tl ih =>
    cases hrel with
    | cons hr htl =>
      obtain ⟨xs₁, xs₂, rfl, h₁, h₂⟩ := ih htl
      exact ⟨_ :: xs₁, xs₂, rfl, .cons hr h₁, h₂⟩

theorem list_forall₂_mem_of_right {α β : Type _} {R : α → β → Prop}
    {xs : List α} {ys : List β} (hrel : List.Forall₂ R xs ys) {y : β} (hy : y ∈ ys) :
    ∃ x ∈ xs, R x y := by
  induction hrel with
  | nil => nomatch hy
  | cons hr _ ih =>
    rcases List.mem_cons.mp hy with rfl | htl
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨x, hx, hrx⟩ := ih htl
      exact ⟨x, List.mem_cons_of_mem _ hx, hrx⟩

theorem list_forall₂_perm_of_right {α β : Type _} {R : α → β → Prop}
    {xs : List α} {ys ys' : List β} (hrel : List.Forall₂ R xs ys) (hp : ys.Perm ys') :
    ∃ xs', xs.Perm xs' ∧ List.Forall₂ R xs' ys' := by
  induction hp generalizing xs with
  | nil =>
    cases hrel
    exact ⟨[], .nil, .nil⟩
  | cons _ _ ih =>
    cases hrel with
    | cons hr htl =>
      obtain ⟨xs', hpx, hrx⟩ := ih htl
      exact ⟨_ :: xs', .cons _ hpx, .cons hr hrx⟩
  | swap _ _ _ =>
    cases hrel with
    | cons hr₁ htl₁ =>
      cases htl₁ with
      | cons hr₂ htl₂ =>
        exact ⟨_ :: _ :: _, .swap _ _ _, .cons hr₂ (.cons hr₁ htl₂)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨xs₁, hp₁, hr₁⟩ := ih₁ hrel
    obtain ⟨xs₂, hp₂, hr₂⟩ := ih₂ hr₁
    exact ⟨xs₂, hp₁.trans hp₂, hr₂⟩

theorem MergeAbs.lift_absCoarsen {A₀_m A₀ A₁_m A₁ A : RegionAbs}
    (hmerge : MergeAbs A₀ A₁ A)
    (hc₀ : AbsCoarsen A₀_m A₀)
    (hc₁ : AbsCoarsen A₁_m A₁) :
    ∃ A_m, MergeAbs A₀_m A₁_m A_m ∧ AbsCoarsen A_m A := by
  induction hmerge generalizing A₀_m A₁_m with
  | union _ _ absId =>
    refine ⟨{ absId := absId, regions := A₀_m.regions ++ A₁_m.regions, vals := A₀_m.vals ++ A₁_m.vals },
      .union A₀_m A₁_m absId,
      ⟨rfl, by simp [hc₀.regions_eq, hc₁.regions_eq], hc₀.vals_rel.append hc₁.vals_rel⟩⟩
  | @mutCancel _ _ _ ℓ τ _ _ _ _ hvals₀ hvals₁ _ ih =>
    have hr₀ := hc₀.vals_rel
    rw [hvals₀, List.append_assoc] at hr₀
    obtain ⟨pre₀_m, mid_suf₀_m, hA₀_eq, hpre₀, hms₀⟩ := list_forall₂_append_inv_right hr₀
    cases hms₀ with
    | @cons _ _ suf₀_m _ hlm hsuf₀ =>
      cases hlm with
      | loanMut _ _ =>
        have hr₁ := hc₁.vals_rel
        rw [hvals₁, List.append_assoc] at hr₁
        obtain ⟨pre₁_m, mid_suf₁_m, hA₁_eq, hpre₁, hms₁⟩ := list_forall₂_append_inv_right hr₁
        cases hms₁ with
        | @cons _ _ suf₁_m _ hbm hsuf₁ =>
          cases hbm with
          | borrowMut _ hign =>
            cases hign with
            | ignored _ =>
              obtain ⟨A_m, hm_m, hcA⟩ := @ih
                { A₀_m with vals := pre₀_m ++ suf₀_m }
                { A₁_m with vals := pre₁_m ++ suf₁_m }
                ⟨hc₀.absId_eq, hc₀.regions_eq, hpre₀.append hsuf₀⟩
                ⟨hc₁.absId_eq, hc₁.regions_eq, hpre₁.append hsuf₁⟩
              have h₀' : A₀_m.vals = pre₀_m ++ [.loanMut ℓ τ] ++ suf₀_m := by
                simpa [List.append_assoc] using hA₀_eq
              have h₁' : A₁_m.vals = pre₁_m ++ [.borrowMut ℓ (.ignored τ)] ++ suf₁_m := by
                simpa [List.append_assoc] using hA₁_eq
              exact ⟨A_m, .mutCancel h₀' h₁' hm_m, hcA⟩
  | @sharedCancel _ _ _ ℓ τ _ _ _ hloan hvals₁ _ ih =>
    obtain ⟨u_loan, hu_mem, hul_vc⟩ := list_forall₂_mem_of_right hc₀.vals_rel hloan
    cases hul_vc with
    | loanShr ℓ _ =>
      have hr₁ := hc₁.vals_rel
      rw [hvals₁, List.append_assoc] at hr₁
      obtain ⟨pre₁_m, mid_suf₁_m, hA₁_eq, hpre₁, hms₁⟩ := list_forall₂_append_inv_right hr₁
      cases hms₁ with
      | @cons _ _ suf₁_m _ hbs hsuf₁ =>
        cases hbs with
        | borrowShr _ _ =>
          obtain ⟨A_m, hm_m, hcA⟩ := @ih A₀_m { A₁_m with vals := pre₁_m ++ suf₁_m }
            hc₀ ⟨hc₁.absId_eq, hc₁.regions_eq, hpre₁.append hsuf₁⟩
          refine ⟨A_m, .sharedCancel (τ := τ) hu_mem ?_ hm_m, hcA⟩
          simpa [List.append_assoc] using hA₁_eq

theorem RewriteBorrowShr.lift_stateCoarsen {ℓ₀ ℓ₁ : Loan} {Ω₁_m Ω₁_a Ω₂_a : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁_a Ω₂_a) (hc₁ : StateCoarsen Ω₁_m Ω₁_a) :
    ∃ Ω₂_m, RewriteBorrowShr ℓ₀ ℓ₁ Ω₁_m Ω₂_m ∧ StateCoarsen Ω₂_m Ω₂_a := by
  induction hrew with
  | refl => exact ⟨Ω₁_m, .refl Ω₁_m, hc₁⟩
  | @step Ω₁ Ω₂ h τ hprev hlook hupd huniq ih =>
    obtain ⟨Ω_mm, hrew_m, hc_m⟩ := ih
    obtain ⟨u_m, hlook_m, huvc⟩ := hc_m.lookup_of_right hlook
    cases huvc with
    | borrowShr _ _ =>
      obtain ⟨Ω'_m, hupd_m, hc'_m⟩ := hc_m.update_of_right hupd (.borrowShr ℓ₁ τ)
      exact ⟨Ω'_m, .step hrew_m hlook_m hupd_m ((hc_m.uniqueAbsIn_iff _).mpr huniq), hc'_m⟩

theorem RewriteBorrowShrRes.lift_stateCoarsen {ℓ₀ ℓ₁ : Loan} {Ω₁_m Ω₁_a Ω₂_a : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁_a Ω₂_a) (hc₁ : StateCoarsen Ω₁_m Ω₁_a) :
    ∃ Ω₂_m, RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁_m Ω₂_m ∧ StateCoarsen Ω₂_m Ω₂_a := by
  induction hrew with
  | refl => exact ⟨Ω₁_m, .refl Ω₁_m, hc₁⟩
  | @stepShr Ω₁ Ω₂ h τ hprev hlook hupd huniq ih =>
    obtain ⟨Ω_mm, hrew_m, hc_m⟩ := ih
    obtain ⟨u_m, hlook_m, huvc⟩ := hc_m.lookup_of_right hlook
    cases huvc with
    | borrowShr _ _ =>
      obtain ⟨Ω'_m, hupd_m, hc'_m⟩ := hc_m.update_of_right hupd (.borrowShr ℓ₁ τ)
      exact ⟨Ω'_m, .stepShr hrew_m hlook_m hupd_m ((hc_m.uniqueAbsIn_iff _).mpr huniq), hc'_m⟩
  | @stepRes Ω₁ Ω₂ h τ hprev hlook hupd huniq ih =>
    obtain ⟨Ω_mm, hrew_m, hc_m⟩ := ih
    obtain ⟨u_m, hlook_m, huvc⟩ := hc_m.lookup_of_right hlook
    cases huvc with
    | borrowRes _ _ =>
      obtain ⟨Ω'_m, hupd_m, hc'_m⟩ := hc_m.update_of_right hupd (.borrowRes ℓ₁ τ)
      exact ⟨Ω'_m, .stepRes hrew_m hlook_m hupd_m ((hc_m.uniqueAbsIn_iff _).mpr huniq), hc'_m⟩

theorem RewriteBorrowShrList.lift_stateCoarsen {splits : List (Loan × Loan)} {Ω₁_m Ω₁_a Ω₂_a : State}
    (hrew : RewriteBorrowShrList splits Ω₁_a Ω₂_a) (hc₁ : StateCoarsen Ω₁_m Ω₁_a) :
    ∃ Ω₂_m, RewriteBorrowShrList splits Ω₁_m Ω₂_m ∧ StateCoarsen Ω₂_m Ω₂_a := by
  induction hrew generalizing Ω₁_m with
  | nil => exact ⟨Ω₁_m, .nil Ω₁_m, hc₁⟩
  | cons hhead _ ih =>
    obtain ⟨Ω_mid_m, hhead_m, hc_mid⟩ := hhead.lift_stateCoarsen hc₁
    obtain ⟨Ω₂_m, htail_m, hc₂⟩ := ih hc_mid
    exact ⟨Ω₂_m, .cons hhead_m htail_m, hc₂⟩

theorem StateRel.factor_stateCoarsen {Ω_a Ω_b : State}
    (hrel : StateRel Ω_a Ω_b) :
    ∀ {Ω_m : State}, StateCoarsen Ω_m Ω_a →
      ∃ Ω'_m, StateRel Ω_m Ω'_m ∧ StateCoarsen Ω'_m Ω_b := by
  induction hrel with
  | refl =>
    intro Ω_m hc
    exact ⟨Ω_m, .refl Ω_m, hc⟩
  | trans _ _ ih₁ ih₂ =>
    intro Ω_m hc
    obtain ⟨Ω₁_m, hr₁, hc₁⟩ := ih₁ hc
    obtain ⟨Ω₂_m, hr₂, hc₂⟩ := ih₂ hc₁
    exact ⟨Ω₂_m, .trans hr₁ hr₂, hc₂⟩
  | @toSymbolic _ _ h _ σ τ hlook hplain _ hupd hsize hty huniq =>
    intro Ω_m hc
    obtain ⟨v_m, hlook_m, hvc⟩ := hc.lookup_of_right hlook
    have huniq_m : h.UniqueAbsIn Ω_m := (hc.uniqueAbsIn_iff h).mpr huniq
    have hupd_m : Ω_m.update h v_m = some Ω_m :=
      State.update_self_of_lookup_uniqueAbsIn huniq_m hlook_m
    have hvc_sym : ValCoarsen v_m (.sym σ τ) :=
      .toSym (hvc.isPlainVal_eq.trans hplain) hvc.isSymFree_left
        (hvc.sizeof_eq.trans hsize) (hvc.ty_eq.trans hty)
    exact ⟨Ω_m, .refl Ω_m, hc.update hupd_m hupd hvc_sym⟩
  | @moveValue _ _ h v u τ hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize hnotBot hty =>
    intro Ω_m hc
    obtain ⟨v_m, hlook_m, hvc⟩ := hc.lookup_of_right hlook
    obtain ⟨Ω₁_m, hupd_m, hc₁⟩ := hc.update_of_right hupd (.bot τ)
    have hfresh_m : Ω₁_m (.unnamed u) = none := (hc₁.none_iff _).mpr hfresh
    exact ⟨Ω₁_m.set (.unnamed u) v_m,
      .moveValue hlook_m (hvc.invariants.1.trans hnoOuter) hnotInBor hnotInAbs hupd_m hfresh_m
        (hvc.sizeof_eq.trans hsize) (by rwa [hvc.isBot_eq]) (by simpa [stateValTy, hvc.ty_eq] using hty),
      hc₁.set (.unnamed u) hvc⟩
  | @toAbs _ u _ _ hlook htoAbs _ hfresh =>
    intro Ω_m hc
    obtain ⟨v_m, hlook_m, hvc⟩ := hc.get_of_right hlook
    obtain ⟨As_m, hto_m, hAs⟩ := htoAbs.lift_valCoarsen hvc
    have hfresh_m : ∀ A ∈ As_m, Ω_m.FreshAbsId A.absId := by
      intro A hA
      have hmem : A.absId ∈ As_m.map RegionAbs.absId := List.mem_map_of_mem hA
      rw [list_forall₂_map_absId hAs] at hmem
      obtain ⟨B, hB, hBId⟩ := List.mem_map.mp hmem
      rw [← hBId]
      exact (hc.freshAbsId_iff B.absId).mpr (hfresh B hB)
    exact ⟨(Ω_m.erase (.unnamed u)).pushAbsList As_m,
      .toAbs hlook_m hto_m hto_m.nodup_absId hfresh_m,
      (hc.erase (.unnamed u)).pushAbsList hAs⟩
  | @mergeAbs Ω_l A₀ A₁ A hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    intro Ω_m hc
    obtain ⟨A₀_m, hA₀_m, hc₀⟩ := hc.findAbs?_of_right hA₀
    obtain ⟨A₁_m, hA₁_m, hc₁⟩ := hc.findAbs?_of_right hA₁
    obtain ⟨A_m, hmerge_m, hcA⟩ := hmerge.lift_absCoarsen hc₀ hc₁
    have hne_m : A₀_m.absId ≠ A₁_m.absId := by rw [hc₀.absId_eq, hc₁.absId_eq]; exact hne
    have huniq₀_m : Ω_m.UniqueAbsAt A₀_m.absId := by
      rw [hc₀.absId_eq]; exact (hc.uniqueAbsAt_iff _).mpr huniq₀
    have huniq₁_m : Ω_m.UniqueAbsAt A₁_m.absId := by
      rw [hc₁.absId_eq]; exact (hc.uniqueAbsAt_iff _).mpr huniq₁
    have hc_rem : StateCoarsen ((Ω_m.removeAbs A₀_m.absId).removeAbs A₁_m.absId)
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId) := by
      rw [hc₀.absId_eq, hc₁.absId_eq]
      exact (hc.removeAbs A₀.absId).removeAbs A₁.absId
    have hfreshAbs_m : ((Ω_m.removeAbs A₀_m.absId).removeAbs A₁_m.absId).FreshAbsId A_m.absId := by
      rw [hcA.absId_eq]; exact (hc_rem.freshAbsId_iff _).mpr hfreshAbs
    have hnoDupShr_m : ∀ ℓ : Loan,
        A₁_m.containsBorrowShrRes ℓ = Bool.true → A_m.containsBorrowShrRes ℓ = Bool.false →
          ¬ ((Ω_m.removeAbs A₀_m.absId).removeAbs A₁_m.absId).containsLoanShr ℓ := by
      intro ℓ h₁ h₂ hls
      rw [(hc₁.invariants ℓ).2.2.2.2.1] at h₁
      rw [(hcA.invariants ℓ).2.2.2.2.1] at h₂
      exact hnoDupShr ℓ h₁ h₂ ((hc_rem.loan_invariants ℓ).2.2.1.mp hls)
    have hnoDupMut_m : ∀ ℓ : Loan,
        A₀_m.containsLoanMut ℓ = Bool.true → A_m.containsLoanMut ℓ = Bool.false →
          ((Ω_m.removeAbs A₀_m.absId).removeAbs A₁_m.absId).FreshLoan ℓ ∧ A_m.containsLoan ℓ = Bool.false := by
      intro ℓ h₁ h₂
      rw [(hc₀.invariants ℓ).2.2.1] at h₁
      rw [(hcA.invariants ℓ).2.2.1] at h₂
      obtain ⟨hfl, hcl⟩ := hnoDupMut ℓ h₁ h₂
      exact ⟨(hc_rem.loan_invariants ℓ).2.1.mpr hfl, (hcA.invariants ℓ).1.trans hcl⟩
    refine ⟨((Ω_m.removeAbs A₀_m.absId).removeAbs A₁_m.absId).pushAbs A_m,
      .mergeAbs ?_ ?_ hne_m hmerge_m huniq₀_m huniq₁_m hfreshAbs_m hnoDupShr_m hnoDupMut_m,
      hc_rem.pushAbs hcA⟩
    · rwa [hc₀.absId_eq]
    · rwa [hc₁.absId_eq]
  | @clearAbs _ A hA hempty huniq =>
    intro Ω_m hc
    obtain ⟨A_m, hA_m, hcA⟩ := hc.findAbs?_of_right hA
    have hempty_m : A_m.vals = [] :=
      List.eq_nil_of_length_eq_zero (hcA.vals_rel.length_eq.trans (by simp [hempty]))
    have huniq_m : Ω_m.UniqueAbsAt A_m.absId := by
      rw [hcA.absId_eq]; exact (hc.uniqueAbsAt_iff _).mpr huniq
    refine ⟨Ω_m.removeAbs A_m.absId, .clearAbs ?_ hempty_m huniq_m, ?_⟩
    · rwa [hcA.absId_eq]
    · rw [hcA.absId_eq]; exact hc.removeAbs A.absId
  | @freshMutLoan _ _ h _ ℓ τ u hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty =>
    intro Ω_m hc
    obtain ⟨v_m, hlook_m, hvc⟩ := hc.lookup_of_right hlook
    obtain ⟨Ω₁_m, hupd_m, hc₁⟩ := hc.update_of_right hupd (.loanMut ℓ τ)
    exact ⟨Ω₁_m.set (.unnamed u) (.borrowMut ℓ v_m),
      .freshMutLoan hlook_m ((hc.loan_invariants ℓ).2.1.mpr hfreshLoan) hupd_m
        ((hc₁.none_iff _).mpr hfreshAnon) (hvc.sizeof_eq.trans hsize) hnotInShr hnotInAbs
        (by simpa [stateValTy, hvc.ty_eq] using hty),
      hc₁.set (.unnamed u) (.borrowMut ℓ hvc)⟩
  | @freshSharedLoan _ _ h _ ℓ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    intro Ω_m hc
    obtain ⟨v_m, hlook_m, hvc⟩ := hc.lookup_of_right hlook
    obtain ⟨Ω'_m, hupd_m, hc'⟩ := hc.update_of_right hupd (.loanShr ℓ hvc)
    have hnotLoanShr_m : ∀ ℓ₀ w, v_m ≠ .loanShr ℓ₀ w := by
      rintro ℓ₀ w rfl
      cases hvc with
      | toSym hplain _ _ _ => simp [Val.isPlainVal] at hplain
      | loanShr _ _ => exact hnotLoanShr ℓ₀ _ rfl
    exact ⟨Ω'_m,
      .freshSharedLoan hlook_m ((hc.loan_invariants ℓ).2.1.mpr hfreshLoan) hupd_m hnotLoanShr_m
        ((hc.uniqueAbsIn_iff h).mpr huniq) hnotStepShr (by rwa [hvc.canTakeImmBor_eq]),
      hc'⟩
  | @reborrowMutBorrow _ _ h ℓ₀ ℓ₁ _ τ u hlook hfreshLoan hupd hfreshAnon hsize huniq hty =>
    intro Ω_m hc
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | borrowMut _ hvc =>
      obtain ⟨Ω₁_m, hupd_m, hc₁⟩ := hc.update_of_right hupd (.borrowMut ℓ₁ hvc)
      exact ⟨Ω₁_m.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)),
        .reborrowMutBorrow hlook_m ((hc.loan_invariants ℓ₁).2.1.mpr hfreshLoan) hupd_m
          ((hc₁.none_iff _).mpr hfreshAnon) (hvc.sizeof_eq.trans hsize)
          ((hc.uniqueAbsIn_iff h).mpr huniq) (by simpa [stateValTy, hvc.ty_eq] using hty),
        hc₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))⟩
  | @freshSharedBorrow _ _ ℓ _ u τ hlook hfreshAnon hty =>
    intro Ω_m hc
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | loanShr _ hvc =>
      exact ⟨Ω_m.set (.unnamed u) (.borrowShr ℓ τ),
        .freshSharedBorrow hlook_m ((hc.none_iff _).mpr hfreshAnon) (hvc.ty_eq ▸ hty),
        hc.set (.unnamed u) (.borrowShr ℓ τ)⟩
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    intro Ω_m hc
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | loanShr _ hvc =>
      rename_i v_m
      obtain ⟨v_k_m, v_f_m, hpart_m, hck, hcf⟩ := hpart.lift_valCoarsen Ω_m hvc
      have hty_f : v_f_m.ty = v_fresh.ty := hcf.ty_eq
      obtain ⟨Ω₁_m, hupd_m, hc₁⟩ := hc.update_of_right hupd (.loanShr ℓ₁ hcf)
      have hall_eq : v_m.allLoansShr = v.allLoansShr := hvc.invariants.2.2.2.2.1
      have huniqInner_m : ∀ Ω_c, Ω_m.update h_loan (.lit .unit) = some Ω_c →
          ∀ ℓ' ∈ v_m.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' := by
        intro Ω_cm hupd_cm ℓ' hmem'
        obtain ⟨Ω_ca, hupd_ca, _⟩ := State.update_lookup_self hlook (.lit .unit)
        have hc_c := hc.update hupd_cm hupd_ca (.lit .unit)
        rw [hall_eq] at hmem'
        obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_ca hupd_ca ℓ' hmem'
        exact ⟨fun h => h₁ ((hc_c.loan_invariants ℓ').2.2.1.mp h),
          fun h => h₂ ((hc_c.loan_invariants ℓ').2.2.2.1.mp h),
          fun h => h₃ ((hc_c.loan_invariants ℓ').2.2.2.2.1.mp h)⟩
      have hfreshSplits_m : ∀ p ∈ splits, Ω_m.FreshLoan p.2 :=
        fun p hp => (hc.loan_invariants p.2).2.1.mpr (hfreshSplits p hp)
      rcases hnoMut with rfl | hnoMut_r
      · obtain ⟨Ω₃_m, hrewSplits_m, hc₃⟩ := hrewSplits.lift_stateCoarsen hc₁
        refine ⟨Ω₃_m.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_f_m.ty, .loanShr ℓ₀ v_k_m] },
          .reborrowSharedLoan hlook_m hpart_m ((hc.loan_invariants ℓ₁).2.1.mpr hfreshLoan)
            ((hc.freshAbsId_iff absId).mpr hfreshAbs) hupd_m
            (fun h => hnoLoanShr ((hc₁.loan_invariants ℓ₀).2.2.1.mp h))
            (.refl Ω₁_m) (Or.inl rfl) (hall_eq ▸ hnodupInner) huniqInner_m
            ((hc.uniqueAbsIn_iff h_loan).mpr huniq) hfreshSplits_m hneSplits hnodupSplits hrewSplits_m,
          hc₃.pushAbs ⟨rfl, rfl, by rw [hcf.ty_eq]; exact .cons (.borrowShr ℓ₁ _) (.cons (.loanShr ℓ₀ hck) .nil)⟩⟩
      · obtain ⟨Ω₂_m, hrew_m, hc₂⟩ := hrew.lift_stateCoarsen hc₁
        obtain ⟨Ω₃_m, hrewSplits_m, hc₃⟩ := hrewSplits.lift_stateCoarsen hc₂
        have hnoMut_m : ¬ Ω₂_m.containsBorrowShrRes ℓ₀ → Ω₂_m.FreshLoan ℓ₀ := by
          intro hnb
          exact (hc₂.loan_invariants ℓ₀).2.1.mpr
            (hnoMut_r (fun hb => hnb ((hc₂.loan_invariants ℓ₀).2.2.2.2.2.1.mpr hb)))
        refine ⟨Ω₃_m.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_f_m.ty, .loanShr ℓ₀ v_k_m] },
          .reborrowSharedLoan hlook_m hpart_m ((hc.loan_invariants ℓ₁).2.1.mpr hfreshLoan)
            ((hc.freshAbsId_iff absId).mpr hfreshAbs) hupd_m
            (fun h => hnoLoanShr ((hc₁.loan_invariants ℓ₀).2.2.1.mp h))
            hrew_m (Or.inr hnoMut_m) (hall_eq ▸ hnodupInner) huniqInner_m
            ((hc.uniqueAbsIn_iff h_loan).mpr huniq) hfreshSplits_m hneSplits hnodupSplits hrewSplits_m,
          hc₃.pushAbs ⟨rfl, rfl, by rw [hcf.ty_eq]; exact .cons (.borrowShr ℓ₁ _) (.cons (.loanShr ℓ₀ hck) .nil)⟩⟩
  | @absEndSharedLoan _ _ h ℓ _ hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    intro Ω_m hc
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | loanShr _ hvc =>
      obtain ⟨Ω'_m, hupd_m, hc'⟩ := hc.update_of_right hupd hvc
      exact ⟨Ω'_m,
        .absEndSharedLoan hinAbs hlook_m
          (fun hb => hnoBor ((hc.loan_invariants ℓ).2.2.2.2.2.1.mp hb))
          hupd_m ((hc'.loan_invariants ℓ).2.1.mpr hfreshLoan)
          ((hc.uniqueAbsIn_iff h).mpr huniq),
        hc'⟩
  | @absEndDupSharedBorrow _ A ℓ τ₁ τ₂ pre suf hA hvals hloan huniq =>
    intro Ω_m hc
    obtain ⟨A_m, hA_m, hcA⟩ := hc.findAbs?_of_right hA
    have hr := hcA.vals_rel
    rw [hvals, List.append_assoc] at hr
    obtain ⟨pre_m, mid_suf_m, hAm_eq, hpre, hms⟩ := list_forall₂_append_inv_right hr
    cases hms with
    | cons hbs₁ hms' =>
      cases hbs₁ with
      | borrowShr _ _ =>
        cases hms' with
        | @cons _ _ suf_m _ hbs₂ hsuf =>
          cases hbs₂ with
          | borrowShr _ _ =>
            obtain ⟨h_l, v_l, hlook_l⟩ := hloan
            obtain ⟨u_lm, hlook_lm, hulvc⟩ := hc.lookup_of_right hlook_l
            cases hulvc with
            | loanShr _ _ =>
              have huniq_m : Ω_m.UniqueAbsAt A_m.absId := by
                rw [hcA.absId_eq]; exact (hc.uniqueAbsAt_iff _).mpr huniq
              have hvals_m : A_m.vals = pre_m ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf_m := by
                simpa [List.append_assoc] using hAm_eq
              refine ⟨Ω_m.updateAbsVals A_m.absId (pre_m ++ [.borrowShr ℓ τ₁] ++ suf_m),
                .absEndDupSharedBorrow ?_ hvals_m ⟨h_l, _, hlook_lm⟩ huniq_m, ?_⟩
              · rwa [hcA.absId_eq]
              · rw [hcA.absId_eq]
                exact hc.updateAbsVals A.absId ((hpre.append (.cons (.borrowShr ℓ τ₁) .nil)).append hsuf)
  | @reborrowSharedBorrow Ω_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    intro Ω_m hc
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hloan
    cases huvc with
    | loanShr _ hvc =>
      rename_i v_m
      obtain ⟨v_k_m, v_f_m, hpart_m, hck, hcf⟩ := hpart.lift_valCoarsen Ω_m hvc
      have hty_k : v_k_m.ty = v_keep.ty := hck.ty_eq
      obtain ⟨Ω₁_m, hupd_m, hc₁⟩ := hc.update_of_right hupd (.loanShr ℓ₀ hck)
      obtain ⟨Ω₂_m, hrew_m, hc₂⟩ := hrew.lift_stateCoarsen hc₁
      obtain ⟨Ω₃_m, hrewSplits_m, hc₃⟩ := hrewSplits.lift_stateCoarsen hc₂
      have hall_eq : v_m.allLoansShr = v.allLoansShr := hvc.invariants.2.2.2.2.1
      have huniqInner_m : ∀ Ω_c, Ω_m.update h_loan (.lit .unit) = some Ω_c →
          ∀ ℓ' ∈ v_m.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' := by
        intro Ω_cm hupd_cm ℓ' hmem'
        obtain ⟨Ω_ca, hupd_ca, _⟩ := State.update_lookup_self hloan (.lit .unit)
        have hc_c := hc.update hupd_cm hupd_ca (.lit .unit)
        rw [hall_eq] at hmem'
        obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_ca hupd_ca ℓ' hmem'
        exact ⟨fun h => h₁ ((hc_c.loan_invariants ℓ').2.2.1.mp h),
          fun h => h₂ ((hc_c.loan_invariants ℓ').2.2.2.1.mp h),
          fun h => h₃ ((hc_c.loan_invariants ℓ').2.2.2.2.1.mp h)⟩
      have hfreshSplits_m : ∀ p ∈ splits, Ω_m.FreshLoan p.2 :=
        fun p hp => (hc.loan_invariants p.2).2.1.mpr (hfreshSplits p hp)
      exact ⟨Ω₃_m.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_k_m.ty, .loanShr ℓ₁ v_f_m] },
        .reborrowSharedBorrow hlook_m hpart_m ((hc.loan_invariants ℓ₁).2.1.mpr hfreshLoan)
          ((hc.freshAbsId_iff absId).mpr hfreshAbs) hupd_m hrew_m (hall_eq ▸ hnodupInner) huniqInner_m
          ((hc.uniqueAbsIn_iff h_loan).mpr huniq) hfreshSplits_m hneSplits hnodupSplits hrewSplits_m,
        hc₃.pushAbs ⟨rfl, rfl, by rw [hck.ty_eq]; exact .cons (.borrowShr ℓ₀ _) (.cons (.loanShr ℓ₁ hcf) .nil)⟩⟩
  | @absClearValue _ A v pre suf hA hplain hvals huniq =>
    intro Ω_m hc
    obtain ⟨A_m, hA_m, hcA⟩ := hc.findAbs?_of_right hA
    have hr := hcA.vals_rel
    rw [hvals, List.append_assoc] at hr
    obtain ⟨pre_m, mid_suf_m, hAm_eq, hpre, hms⟩ := list_forall₂_append_inv_right hr
    cases hms with
    | @cons v_m _ suf_m _ hvc hsuf =>
      have huniq_m : Ω_m.UniqueAbsAt A_m.absId := by
        rw [hcA.absId_eq]; exact (hc.uniqueAbsAt_iff _).mpr huniq
      have hvals_m : A_m.vals = pre_m ++ [v_m] ++ suf_m := by
        simpa [List.append_assoc] using hAm_eq
      refine ⟨Ω_m.updateAbsVals A_m.absId (pre_m ++ suf_m),
        .absClearValue ?_ (hvc.invariants.2.1.trans hplain) hvals_m huniq_m, ?_⟩
      · rwa [hcA.absId_eq]
      · rw [hcA.absId_eq]; exact hc.updateAbsVals A.absId (hpre.append hsuf)
  | @absDeconstructPair _ A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    intro Ω_m hc
    obtain ⟨A_m, hA_m, hcA⟩ := hc.findAbs?_of_right hA
    have hr := hcA.vals_rel
    rw [hvals, List.append_assoc] at hr
    obtain ⟨pre_m, mid_suf_m, hAm_eq, hpre, hms⟩ := list_forall₂_append_inv_right hr
    cases hms with
    | @cons _ _ suf_m _ hpvc hsuf =>
      cases hpvc with
      | @pair v₀_m _ v₁_m _ hvc₀ hvc₁ =>
        have huniq_m : Ω_m.UniqueAbsAt A_m.absId := by
          rw [hcA.absId_eq]; exact (hc.uniqueAbsAt_iff _).mpr huniq
        have hvals_m : A_m.vals = pre_m ++ [.pair v₀_m v₁_m] ++ suf_m := by
          simpa [List.append_assoc] using hAm_eq
        refine ⟨Ω_m.updateAbsVals A_m.absId (pre_m ++ [v₀_m, v₁_m] ++ suf_m),
          .absDeconstructPair ?_ hvals_m (hvc₀.invariants.2.2.1.trans hplain₀) (hvc₁.invariants.2.2.1.trans hplain₁) huniq_m,
          ?_⟩
        · rwa [hcA.absId_eq]
        · rw [hcA.absId_eq]
          exact hc.updateAbsVals A.absId ((hpre.append (.cons hvc₀ (.cons hvc₁ .nil))).append hsuf)
  | @absDeconstructSum _ A w v τ pre suf hA hw hvals hplain huniq =>
    intro Ω_m hc
    obtain ⟨A_m, hA_m, hcA⟩ := hc.findAbs?_of_right hA
    have hr := hcA.vals_rel
    rw [hvals, List.append_assoc] at hr
    obtain ⟨pre_m, mid_suf_m, hAm_eq, hpre, hms⟩ := list_forall₂_append_inv_right hr
    cases hms with
    | @cons _ _ suf_m _ hwvc hsuf =>
      have huniq_m : Ω_m.UniqueAbsAt A_m.absId := by
        rw [hcA.absId_eq]; exact (hc.uniqueAbsAt_iff _).mpr huniq
      rcases hw with rfl | rfl
      · cases hwvc with
        | @left v_m _ _ hvc =>
          have hvals_m : A_m.vals = pre_m ++ [.left v_m τ] ++ suf_m := by
            simpa [List.append_assoc] using hAm_eq
          refine ⟨Ω_m.updateAbsVals A_m.absId (pre_m ++ [v_m] ++ suf_m),
            .absDeconstructSum ?_ (Or.inl rfl) hvals_m (hvc.invariants.2.2.1.trans hplain) huniq_m, ?_⟩
          · rwa [hcA.absId_eq]
          · rw [hcA.absId_eq]
            exact hc.updateAbsVals A.absId ((hpre.append (.cons hvc .nil)).append hsuf)
      · cases hwvc with
        | @right v_m _ _ hvc =>
          have hvals_m : A_m.vals = pre_m ++ [.right v_m τ] ++ suf_m := by
            simpa [List.append_assoc] using hAm_eq
          refine ⟨Ω_m.updateAbsVals A_m.absId (pre_m ++ [v_m] ++ suf_m),
            .absDeconstructSum ?_ (Or.inr rfl) hvals_m (hvc.invariants.2.2.1.trans hplain) huniq_m, ?_⟩
          · rwa [hcA.absId_eq]
          · rw [hcA.absId_eq]
            exact hc.updateAbsVals A.absId ((hpre.append (.cons hvc .nil)).append hsuf)
  | @anonValue _ u v hfreshAnon hclear =>
    intro Ω_m hc
    exact ⟨Ω_m.set (.unnamed u) v,
      .anonValue ((hc.none_iff _).mpr hfreshAnon) hclear,
      hc.set (.unnamed u) (ValCoarsen.refl_of_isSymFree (Val.isSymFree_of_isAnonClearable hclear))⟩
  | @absPerm _ A vals' hA hperm huniq =>
    intro Ω_m hc
    obtain ⟨A_m, hA_m, hcA⟩ := hc.findAbs?_of_right hA
    obtain ⟨vals'_m, hperm_m, hvals'⟩ := list_forall₂_perm_of_right hcA.vals_rel hperm
    have huniq_m : Ω_m.UniqueAbsAt A_m.absId := by
      rw [hcA.absId_eq]; exact (hc.uniqueAbsAt_iff _).mpr huniq
    refine ⟨Ω_m.updateAbsVals A_m.absId vals'_m, .absPerm ?_ hperm_m huniq_m, ?_⟩
    · rwa [hcA.absId_eq]
    · rw [hcA.absId_eq]; exact hc.updateAbsVals A.absId hvals'
  | @substLoan _ ℓ_new ℓ_old hfresh hvalid =>
    intro Ω_m hc
    exact ⟨Ω_m.substLoan ℓ_new ℓ_old,
      .substLoan ((hc.loan_invariants ℓ_new).2.1.mpr hfresh) ((hc.loan_invariants ℓ_old).2.2.2.2.2.2.2.mpr hvalid),
      hc.substLoan ℓ_new ℓ_old⟩
  | @botCongr _ _ h τ₁ τ₂ hlook hupd hty huniq =>
    intro Ω_m hc
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | bot _ =>
      obtain ⟨Ω'_m, hupd_m, hc'⟩ := hc.update_of_right hupd (.bot τ₂)
      exact ⟨Ω'_m, .botCongr hlook_m hupd_m hty ((hc.uniqueAbsIn_iff h).mpr huniq), hc'⟩
  | @borrowCongr _ _ h ℓ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    intro Ω_m hc
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases huvc with
      | borrowShr _ _ =>
        obtain ⟨Ω'_m, hupd_m, hc'⟩ := hc.update_of_right hupd (.borrowShr ℓ τ₂)
        exact ⟨Ω'_m, .borrowCongr (Or.inl ⟨rfl, rfl⟩) hlook_m hupd_m hty ((hc.uniqueAbsIn_iff h).mpr huniq), hc'⟩
    · cases huvc with
      | borrowRes _ _ =>
        obtain ⟨Ω'_m, hupd_m, hc'⟩ := hc.update_of_right hupd (.borrowRes ℓ τ₂)
        exact ⟨Ω'_m, .borrowCongr (Or.inr ⟨rfl, rfl⟩) hlook_m hupd_m hty ((hc.uniqueAbsIn_iff h).mpr huniq), hc'⟩

theorem State.freshSym_of_update_zero {Ω Ω' : State} {h : Hole} {u w : Val} {σ : SymId}
    (hu : Ω.AllUniqueAbs)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (hfresh : Ω.FreshSym σ)
    (hw : w.countSym σ = 0) :
    Ω'.FreshSym σ := by
  obtain ⟨hid_z, habs_z⟩ := (State.freshSym_iff_total_counts_zero Ω σ).mp hfresh
  rw [State.freshSym_iff_total_counts_zero]
  rcases hroot : h.root with id₀ | ⟨absId₀, idx₀⟩
  · obtain ⟨habs_eq, hne_id, htot_id, _⟩ := State.update_id_symCounts hroot hlook hupd σ
    refine ⟨fun id => ?_, by simpa [State.absCountSym, habs_eq] using habs_z⟩
    by_cases hEq : id = id₀
    · subst id; have hz := hid_z id₀; omega
    · simpa [State.idTotalSymCount, hne_id id hEq] using hid_z id
  · obtain ⟨henv, habs_tot⟩ := State.update_abs_symCounts hroot (hu.uniqueAbsIn h) hlook hupd σ
    exact ⟨fun id => by simpa [State.idTotalSymCount, henv id] using hid_z id, by omega⟩

theorem StateRel.of_valCoarsen_at_hole {v_m v' : Val}
    (hvc : ValCoarsen v_m v') :
    ∀ {Ω Ω' : State} {h : Hole},
      Ω.AllUniqueAbs →
      Ω.lookup h = some v_m →
      Ω.update h v' = some Ω' →
      (∀ σ, v'.countSym σ ≤ 1) →
      (∀ σ, 1 ≤ v'.countSym σ → Ω.FreshSym σ) →
      StateRel Ω Ω' := by
  induction hvc with
  | @toSym v_m σ τ hplain _ hsize hty =>
    intro Ω Ω' h hu hlook hupd _ hf
    have hfs : Ω.FreshSym σ := hf σ (by simp [Val.countSym])
    exact .toSymbolic hlook hplain hfs hupd hsize hty (hu.uniqueAbsIn h)
  | lit _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    intro Ω Ω' h hu hlook hupd _ _
    have hself := State.update_self_of_lookup_uniqueAbsIn (hu.uniqueAbsIn h) hlook
    rw [hself] at hupd; injection hupd with hEq; exact hEq ▸ .refl Ω
  | left τ₁ _ ih =>
    intro Ω Ω' h hu hlook hupd hcnt hf
    exact ih hu (h := .step h .left)
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd])
      (fun σ => by simpa [Val.countSym] using hcnt σ)
      (fun σ hp => hf σ (by simpa [Val.countSym] using hp))
  | right τ₀ _ ih =>
    intro Ω Ω' h hu hlook hupd hcnt hf
    exact ih hu (h := .step h .right)
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd])
      (fun σ => by simpa [Val.countSym] using hcnt σ)
      (fun σ hp => hf σ (by simpa [Val.countSym] using hp))
  | borrowMut ℓ _ ih =>
    intro Ω Ω' h hu hlook hupd hcnt hf
    exact ih hu (h := .step h .borrowMut)
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd])
      (fun σ => by simpa [Val.countSym] using hcnt σ)
      (fun σ hp => hf σ (by simpa [Val.countSym] using hp))
  | loanShr ℓ _ ih =>
    intro Ω Ω' h hu hlook hupd hcnt hf
    exact ih hu (h := .step h .loanShr)
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd])
      (fun σ => by simpa [Val.countSym] using hcnt σ)
      (fun σ hp => hf σ (by simpa [Val.countSym] using hp))
  | @pair a_m a' b_m b' _ hb iha ihb =>
    intro Ω Ω' h hu hlook hupd hcnt hf
    obtain ⟨Ω₁, hupd₁, hlook₁⟩ := State.update_lookup_self hlook (.pair a' b_m)
    have hr₁ : StateRel Ω Ω₁ := iha hu (h := .step h .fst)
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd₁])
      (fun σ => by have := hcnt σ; simp only [Val.countSym] at this; omega)
      (fun σ hp => hf σ (by simp only [Val.countSym]; omega))
    have hu₁ : Ω₁.AllUniqueAbs := hu.of_update hupd₁
    have hupd₂ : Ω₁.update (.step h .snd) b' = some Ω' := by
      simp only [State.update, hlook₁]
      rw [State.update_idem hupd₁ (.pair a' b')]
      exact hupd
    have hr₂ : StateRel Ω₁ Ω' := ihb hu₁ (h := .step h .snd)
      (by simp [State.lookup, hlook₁])
      hupd₂
      (fun σ => by have := hcnt σ; simp only [Val.countSym] at this; omega)
      (fun σ hp => by
        have hle := hcnt σ
        simp only [Val.countSym] at hle
        have haz : a'.countSym σ = 0 := by omega
        have hbz : b_m.countSym σ = 0 :=
          Val.totalSymCount_eq_zero_of_isSymFree hb.isSymFree_left σ
        have hfs : Ω.FreshSym σ := hf σ (by simp only [Val.countSym]; omega)
        exact State.freshSym_of_update_zero hu hlook hupd₁ hfs
          (by simp [Val.countSym, haz, hbz]))
    exact .trans hr₁ hr₂

theorem StateCoarsen.absTotalSymCount_left_zero {Ω_m Ω_a : State}
    (hc : StateCoarsen Ω_m Ω_a) (σ : SymId) :
    Ω_m.absCountSym σ = 0 := by
  rcases Ω_m with ⟨_, abs_m⟩; rcases Ω_a with ⟨_, abs_a⟩
  have habs : List.Forall₂ AbsCoarsen abs_m abs_a := hc.abs_rel
  clear hc
  simp only [State.absCountSym]
  induction habs with
  | nil => rfl
  | @cons B_m B_a _ _ hB _ ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.add_zero]
    have hvr := hB.vals_rel
    clear hB ih
    rcases B_m with ⟨_, _, vm⟩; rcases B_a with ⟨_, _, va⟩
    simp only [RegionAbs.countSym] at hvr ⊢
    induction hvr with
    | nil => rfl
    | cons hr _ ihv =>
      simp [Val.totalSymCount_eq_zero_of_isSymFree hr.isSymFree_left σ, ihv]

theorem StateRel.of_stateCoarsen_env {Ω_mid Ω' : State}
    (hc : StateCoarsen Ω_mid Ω')
    (hu_mid : Ω_mid.AllUniqueAbs)
    (hg' : GlobalSymUnique Ω') :
    StateRel Ω_mid { env := Ω'.env, abs := Ω_mid.abs } := by
  let Ω_env : State := { env := Ω'.env, abs := Ω_mid.abs }
  let ks : List Ident := (Iris.Std.FiniteMap.toList (M := StateF) Ω_mid.env).map Prod.fst
  have hmain : ∀ (l : List Ident) (Ω : State),
      Ω.abs = Ω_mid.abs →
      (∀ id, Ω id = Ω_mid id ∨ Ω id = Ω' id) →
      (∀ id, id ∉ l → Ω id = Ω' id) →
      StateRel Ω Ω_env := by
    intro l
    induction l with
    | nil =>
      intro Ω habs _ hdone
      have heq : Ω = Ω_env := State.ext (fun id => hdone id (by simp)) habs
      exact heq ▸ .refl Ω
    | cons k tl ih =>
      intro Ω habs hchoice hdone
      by_cases hk : Ω k = Ω' k
      · refine ih Ω habs hchoice (fun id hnotMem => ?_)
        by_cases hEq : id = k
        · subst id; exact hk
        · exact hdone id (by simp [List.mem_cons, hEq, hnotMem])
      · have hΩk_mid : Ω k = Ω_mid k := by
          rcases hchoice k with h | h
          · exact h
          · exact False.elim (hk h)
        cases hmid_k : Ω_mid k with
        | none =>
          have h'k : Ω' k = none := (hc.none_iff k).mp hmid_k
          rw [hmid_k] at hΩk_mid
          exact False.elim (hk (hΩk_mid.trans h'k.symm))
        | some v_m =>
          obtain ⟨v', h'k, hvc⟩ := hc.get_of_left hmid_k
          have hΩk : Ω k = some v_m := hΩk_mid.trans hmid_k
          have hu_Ω : Ω.AllUniqueAbs := by
            unfold State.AllUniqueAbs at hu_mid ⊢
            rwa [habs]
          have hr₁ : StateRel Ω (Ω.set k v') :=
            StateRel.of_valCoarsen_at_hole hvc (h := .id k) hu_Ω hΩk rfl
              (fun σ => by
                have hle := (hg' σ).1 k
                simpa [State.idTotalSymCount, h'k] using hle)
              (fun σ hpos => by
                rw [State.freshSym_iff_total_counts_zero]
                have habs_z : Ω.absCountSym σ = 0 := by
                  simpa [State.absCountSym, habs] using hc.absTotalSymCount_left_zero σ
                refine ⟨fun id => ?_, habs_z⟩
                by_cases hEq : id = k
                · subst id
                  simp [State.idTotalSymCount, hΩk,
                    Val.totalSymCount_eq_zero_of_isSymFree hvc.isSymFree_left σ]
                · rcases hchoice id with hid_m | hid_'
                  · simp only [State.idTotalSymCount, hid_m]
                    cases hm : Ω_mid id with
                    | none => rfl
                    | some um =>
                      obtain ⟨_, _, um_vc⟩ := hc.get_of_left hm
                      exact Val.totalSymCount_eq_zero_of_isSymFree um_vc.isSymFree_left σ
                  · have hk_pos : 1 ≤ Ω'.idTotalSymCount k σ := by
                      simpa [State.idTotalSymCount, h'k] using hpos
                    rcases (hg' σ).2.1 id k hEq with hz | hz
                    · simpa [State.idTotalSymCount, hid_'] using hz
                    · omega)
          have hr₂ : StateRel (Ω.set k v') Ω_env := by
            refine ih (Ω.set k v') habs (fun id => ?_) (fun id hnotMem => ?_)
            · by_cases hEq : id = k
              · subst id; right; simp [h'k]
              · rw [State.set_ne _ _ hEq]; exact hchoice id
            · by_cases hEq : id = k
              · subst id; simp [h'k]
              · rw [State.set_ne _ _ hEq]
                exact hdone id (by simp [List.mem_cons, hEq, hnotMem])
          exact .trans hr₁ hr₂
  refine hmain ks Ω_mid rfl (fun _ => Or.inl rfl) (fun id hnotMem => ?_)
  cases hm : Ω_mid id with
  | none => exact ((hc.none_iff id).mp hm).symm
  | some vm =>
    have hmem_pair : (id, vm) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω_mid.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mpr hm
    exact False.elim (hnotMem (List.mem_map_of_mem (f := Prod.fst) hmem_pair))

theorem list_getElem?_append_middle {α : Type _} (xs : List α) (y : α) (ys : List α) :
    (xs ++ y :: ys)[xs.length]? = some y := by
  simp

theorem list_find?_eq_none_of_countP_zero {α : Type _} (p : α → Bool) {xs : List α}
    (hz : xs.countP p = 0) :
    xs.find? p = none := by
  rw [List.countP_eq_zero] at hz
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.find?_cons]
    have hhd : p hd = Bool.false := Bool.not_eq_true _ |>.mp (hz hd List.mem_cons_self)
    rw [hhd]
    exact ih (fun x hx => hz x (List.mem_cons_of_mem _ hx))

theorem list_map_ite_eq_self_of_countP_zero {xs : List RegionAbs} {absId : AbsId}
    (hz : xs.countP (fun B => B.absId == absId) = 0) (vals' : List Val) :
    xs.map (fun B => if B.absId == absId then { B with vals := vals' } else B) = xs := by
  rw [List.countP_eq_zero] at hz
  calc
    xs.map (fun B => if B.absId == absId then { B with vals := vals' } else B)
      = xs.map id := by
        apply List.map_congr_left
        intro B hB
        have hne : (B.absId == absId) = Bool.false := Bool.not_eq_true _ |>.mp (hz B hB)
        simp [hne]
    _ = xs := List.map_id xs

theorem State.allUniqueAbs_of_map_absId_eq {Ω₁ Ω₂ : State}
    (hu₂ : Ω₂.AllUniqueAbs)
    (heq : Ω₁.abs.map RegionAbs.absId = Ω₂.abs.map RegionAbs.absId) :
    Ω₁.AllUniqueAbs := by
  unfold State.AllUniqueAbs at hu₂ ⊢
  rwa [heq]

theorem forall₂_valCoarsen_left_sum_zero {vs_m vs' : List Val}
    (h : List.Forall₂ ValCoarsen vs_m vs') (σ : SymId) :
    (vs_m.map (Val.countSym σ)).sum = 0 := by
  induction h with
  | nil => rfl
  | cons hr _ ih =>
    simp [Val.totalSymCount_eq_zero_of_isSymFree hr.isSymFree_left σ, ih]

theorem forall₂_absCoarsen_left_sum_zero {as_m as' : List RegionAbs}
    (h : List.Forall₂ AbsCoarsen as_m as') (σ : SymId) :
    (as_m.map (RegionAbs.countSym σ)).sum = 0 := by
  induction h with
  | nil => rfl
  | @cons B_m B_a _ _ hB _ ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.add_zero, RegionAbs.countSym]
    exact forall₂_valCoarsen_left_sum_zero hB.vals_rel σ
theorem StateRel.of_stateCoarsen_abs_vals
    (env' : Env) (pre' rest_m rest' : List RegionAbs)
    (absId : AbsId) (regions : List RegionVar)
    (hrest : List.Forall₂ AbsCoarsen rest_m rest')
    (hu' : State.AllUniqueAbs { env := env', abs := pre' ++ { absId := absId, regions := regions, vals := [] } :: rest' })
    {vals_todo_m vals_todo' : List Val}
    (hvals : List.Forall₂ ValCoarsen vals_todo_m vals_todo') :
    ∀ (vals_done' : List Val),
      GlobalSymUnique { env := env', abs := pre' ++ { absId := absId, regions := regions, vals := vals_done' ++ vals_todo' } :: rest' } →
      StateRel
        { env := env', abs := pre' ++ { absId := absId, regions := regions, vals := vals_done' ++ vals_todo_m } :: rest_m }
        { env := env', abs := pre' ++ { absId := absId, regions := regions, vals := vals_done' ++ vals_todo' } :: rest_m } := by
  induction hvals with
  | nil =>
    intro vals_done' _
    exact .refl _
  | @cons v_m v' vtl_m vtl' hvc hvtl ih =>
    intro vals_done' hg_full
    let A_before : RegionAbs := { absId := absId, regions := regions, vals := vals_done' ++ v_m :: vtl_m }
    let A_after  : RegionAbs := { absId := absId, regions := regions, vals := vals_done' ++ v' :: vtl_m }
    let Ω_before : State := { env := env', abs := pre' ++ A_before :: rest_m }
    let Ω_after  : State := { env := env', abs := pre' ++ A_after :: rest_m }
    have hmap_rest : rest_m.map RegionAbs.absId = rest'.map RegionAbs.absId := by
      clear ih hg_full hu'
      induction hrest with
      | nil => rfl
      | cons hB _ ihr => simp [hB.absId_eq, ihr]
    have hu_before : Ω_before.AllUniqueAbs := by
      refine State.allUniqueAbs_of_map_absId_eq hu' ?_
      simp [Ω_before, A_before, List.map_append, hmap_rest]
    have huniq_abs : Ω_before.UniqueAbsAt absId := hu_before.uniqueAbsAt absId
    simp only [State.UniqueAbsAt, Ω_before, A_before, List.countP_append, List.countP_cons,
      beq_self_eq_true, ↓reduceIte] at huniq_abs
    have hpre_z : pre'.countP (fun B => B.absId == absId) = 0 := by omega
    have hrest_z : rest_m.countP (fun B => B.absId == absId) = 0 := by omega
    have hfind_before : Ω_before.findAbs? absId = some A_before := by
      simp only [State.findAbs?, Ω_before, List.find?_append,
        list_find?_eq_none_of_countP_zero _ hpre_z, Option.none_or, List.find?_cons]
      simp [A_before]
    let idx := vals_done'.length
    have hget_idx : A_before.vals[idx]? = some v_m :=
      list_getElem?_append_middle vals_done' v_m vtl_m
    have hlt_idx : idx < A_before.vals.length := (List.getElem?_eq_some_iff.mp hget_idx).1
    have hlook_before : Ω_before.lookup (.abs absId idx) = some v_m := by
      simp [State.lookup, hfind_before, hget_idx]
    have hupd_before : Ω_before.update (.abs absId idx) v' = some Ω_after := by
      simp only [State.update, hfind_before, hlt_idx, ↓reduceIte, Option.some.injEq]
      simp only [State.updateAbsVals, Ω_before, Ω_after, State.mk.injEq, true_and,
        List.map_append, List.map_cons, list_map_ite_eq_self_of_countP_zero hpre_z,
        list_map_ite_eq_self_of_countP_zero hrest_z]
      simp [A_before, A_after, idx]
    have hvtl_m_z : ∀ σ, (vtl_m.map (Val.countSym σ)).sum = 0 :=
      forall₂_valCoarsen_left_sum_zero hvtl
    have hrest_m_z : ∀ σ, (rest_m.map (RegionAbs.countSym σ)).sum = 0 :=
      forall₂_absCoarsen_left_sum_zero hrest
    have hr₁ : StateRel Ω_before Ω_after := by
      refine StateRel.of_valCoarsen_at_hole hvc hu_before hlook_before hupd_before
        (fun σ => ?_) (fun σ hpos => ?_)
      · have habs_le := (hg_full σ).2.2.1
        simp only [State.absCountSym, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, RegionAbs.countSym] at habs_le
        omega
      · obtain ⟨_, _, habs_le, hid_or_abs⟩ := hg_full σ
        simp only [State.absCountSym, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, RegionAbs.countSym] at habs_le hid_or_abs
        rw [State.freshSym_iff_total_counts_zero]
        refine ⟨fun id => ?_, ?_⟩
        · rcases hid_or_abs id with hz | hz
          · exact hz
          · omega
        · simp only [State.absCountSym, Ω_before, A_before, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons, RegionAbs.countSym,
            Val.totalSymCount_eq_zero_of_isSymFree hvc.isSymFree_left σ,
            hvtl_m_z σ, hrest_m_z σ]
          omega
    have hg_next : GlobalSymUnique
        { env := env', abs := pre' ++ { absId := absId, regions := regions, vals := (vals_done' ++ [v']) ++ vtl' } :: rest' } := by
      simpa [List.append_assoc] using hg_full
    have hr₂ := ih (vals_done' ++ [v']) hg_next
    have hr₂' : StateRel Ω_after
        { env := env', abs := pre' ++ { absId := absId, regions := regions, vals := vals_done' ++ v' :: vtl' } :: rest_m } := by
      simpa [Ω_after, A_after, List.append_assoc] using hr₂
    exact .trans hr₁ hr₂'

theorem StateRel.of_stateCoarsen_abs
    (env' : Env) {todo_m todo' : List RegionAbs}
    (habs : List.Forall₂ AbsCoarsen todo_m todo') :
    ∀ (pre' : List RegionAbs),
      State.AllUniqueAbs { env := env', abs := pre' ++ todo' } →
      GlobalSymUnique { env := env', abs := pre' ++ todo' } →
      StateRel { env := env', abs := pre' ++ todo_m } { env := env', abs := pre' ++ todo' } := by
  induction habs with
  | nil =>
    intro pre' _ _
    exact .refl _
  | @cons A_m A' rest_m rest' hA hrest ih =>
    intro pre' hu' hg'
    rcases A_m with ⟨absId_m, regions_m, vals_m⟩
    rcases A' with ⟨absId', regions', vals'⟩
    have hid_eq : absId_m = absId' := hA.absId_eq
    have hreg_eq : regions_m = regions' := hA.regions_eq
    have hvals_rel : List.Forall₂ ValCoarsen vals_m vals' := hA.vals_rel
    subst hid_eq hreg_eq
    have hu_empty : State.AllUniqueAbs
        { env := env', abs := pre' ++ { absId := absId_m, regions := regions_m, vals := [] } :: rest' } := by
      refine State.allUniqueAbs_of_map_absId_eq hu' ?_
      simp [List.map_append]
    have hr₁ : StateRel
        { env := env', abs := pre' ++ { absId := absId_m, regions := regions_m, vals := vals_m } :: rest_m }
        { env := env', abs := pre' ++ { absId := absId_m, regions := regions_m, vals := vals' } :: rest_m } :=
      StateRel.of_stateCoarsen_abs_vals env' pre' rest_m rest' absId_m regions_m hrest hu_empty hvals_rel [] hg'
    have hu_next : State.AllUniqueAbs
        { env := env', abs := (pre' ++ [{ absId := absId_m, regions := regions_m, vals := vals' }]) ++ rest' } := by
      simpa [List.append_assoc] using hu'
    have hg_next : GlobalSymUnique
        { env := env', abs := (pre' ++ [{ absId := absId_m, regions := regions_m, vals := vals' }]) ++ rest' } := by
      simpa [List.append_assoc] using hg'
    have hr₂ := ih (pre' ++ [{ absId := absId_m, regions := regions_m, vals := vals' }]) hu_next hg_next
    have hr₂' : StateRel
        { env := env', abs := pre' ++ { absId := absId_m, regions := regions_m, vals := vals' } :: rest_m }
        { env := env', abs := pre' ++ { absId := absId_m, regions := regions_m, vals := vals' } :: rest' } := by
      simpa [List.append_assoc] using hr₂
    exact .trans hr₁ hr₂'

theorem StateRel.of_stateCoarsen {Ω_mid Ω' : State}
    (hc : StateCoarsen Ω_mid Ω')
    (hu_mid : Ω_mid.AllUniqueAbs)
    (hg' : GlobalSymUnique Ω') :
    StateRel Ω_mid Ω' := by
  have hr_env : StateRel Ω_mid { env := Ω'.env, abs := Ω_mid.abs } :=
    StateRel.of_stateCoarsen_env hc hu_mid hg'
  have hu' : Ω'.AllUniqueAbs :=
    State.allUniqueAbs_of_map_absId_eq hu_mid hc.map_absId_eq.symm
  rcases Ω' with ⟨env', abs'⟩
  have hr_abs : StateRel { env := env', abs := Ω_mid.abs } { env := env', abs := abs' } :=
    StateRel.of_stateCoarsen_abs env' hc.abs_rel [] hu' hg'
  exact .trans hr_env hr_abs

theorem ResolvePlace.lift_stateCoarsen {Ω_m Ω_a : State}
    (hc : StateCoarsen Ω_m Ω_a)
    {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω_a k p h) :
    ResolvePlace Ω_m k p h := by
  refine @ResolvePlace.rec Ω_a
    (fun k p h _ => ResolvePlace Ω_m k p h)
    (fun k p h _ => ResolvePlaceIn Ω_m k p h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro k x τ hdom
    have hdom_m : Ω_m.inDom x := by
      simp only [State.inDom, Option.isSome_iff_ne_none, Ne, hc.none_iff (.var x)] at hdom ⊢
      exact hdom
    exact .base hdom_m
  · intro k p h₀ v₀ v₁ _ hlook ih
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | pair _ _ => exact .projPairFst ih hlook_m
  · intro k p h₀ v₀ v₁ _ hlook hfst ih
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | pair ha _ => exact .projPairSnd ih hlook_m (ha.sizeof_eq.trans hfst)
  · intro k p h₀ v₀ τ₁ _ hlook ih
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | left _ _ => exact .projSumLeft ih hlook_m
  · intro k p h₀ v₀ τ₀ _ hlook ih
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | right _ _ => exact .projSumRight ih hlook_m
  · intro k p h₀ ℓ v₀ hk _ hlook ih
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | borrowMut _ _ => exact .derefMutBorrow hk ih hlook_m
  · intro p h₀ h_loan ℓ τ_b v₀ _ hlook hloan ih
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | borrowShr _ _ =>
      obtain ⟨ul_m, hloan_m, hulvc⟩ := hc.lookup_of_right hloan
      cases hulvc with
      | loanShr _ _ => exact .derefSharedBorrow ih hlook_m hloan_m
  · intro k p h₀ _ ih
    exact .sub ih
  · intro p h₀ ℓ v₀ _ hlook ih
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.lookup_of_right hlook
    cases huvc with
    | loanShr _ _ => exact .sharedLoan ih hlook_m

theorem Val.stripLoans_eq_self_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.stripLoans = v := by
  cases v <;> simp_all [Val.isPlainVal, Val.stripLoans]

theorem ValCoarsen.stripLoans_hole_of_sym {Ω_mid Ω_r : State}
    {h : Hole} {u_mid u_r : Val} {σ : SymId} {τ : Ty}
    (hlook_mid : Ω_mid.lookup h = some u_mid)
    (hlook_r : Ω_r.lookup h = some u_r)
    (hvc : ValCoarsen u_mid u_r)
    (hsym : u_r.stripLoans = .sym σ τ) :
    ∃ h_sym : Hole,
      Ω_mid.lookup h_sym = some u_mid.stripLoans ∧
      Ω_r.lookup h_sym = some (.sym σ τ) ∧
      u_mid.stripLoans.isPlainVal = Bool.true ∧
      u_mid.stripLoans.isSymFree = Bool.true ∧
      u_mid.stripLoans.ty = τ := by
  induction u_r generalizing h u_mid with
  | loanShr ℓ u'_r ih =>
    simp only [Val.stripLoans] at hsym
    cases hvc with
    | @loanShr _ u'_mid _ hvc' =>
      simp only [Val.stripLoans]
      exact ih (h := .step h .loanShr)
        (by simp [State.lookup, hlook_mid])
        (by simp [State.lookup, hlook_r])
        hvc' hsym
  | sym σ' τ' =>
    simp only [Val.stripLoans, Val.sym.injEq] at hsym
    rcases hsym with ⟨rfl, rfl⟩
    cases hvc with
    | toSym hplain hsf _ hty =>
      have hstrip := Val.stripLoans_eq_self_of_isPlainVal hplain
      rw [hstrip]
      exact ⟨h, hlook_mid, hlook_r, hplain, hsf, hty⟩
  | lit _ | left _ _ | right _ _ | pair _ _ | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.stripLoans] at hsym

theorem Val.sum_inv_of_plain_symFree {u : Val} {τ₀ τ₁ : Ty}
    (hplain : u.isPlainVal = Bool.true)
    (hsf : u.isSymFree = Bool.true)
    (hty : u.ty = .sum τ₀ τ₁) :
    (∃ u₀, u = .left u₀ τ₁ ∧ u₀.isPlainVal = Bool.true ∧ u₀.isSymFree = Bool.true ∧
      u₀.sizeof = τ₀.sizeof ∧ u₀.ty = τ₀) ∨
    (∃ u₁, u = .right u₁ τ₀ ∧ u₁.isPlainVal = Bool.true ∧ u₁.isSymFree = Bool.true ∧
      u₁.sizeof = τ₁.sizeof ∧ u₁.ty = τ₁) := by
  cases u with
  | lit l => cases l <;> simp [Val.ty] at hty
  | left u₀ τ₁' =>
    simp only [Val.ty, Ty.sum.injEq] at hty
    rcases hty with ⟨hu₀_ty, rfl⟩
    exact Or.inl ⟨u₀, rfl, hplain, hsf, by rw [← u₀.sizeof_ty, hu₀_ty], hu₀_ty⟩
  | right u₁ τ₀' =>
    simp only [Val.ty, Ty.sum.injEq] at hty
    rcases hty with ⟨rfl, hu₁_ty⟩
    exact Or.inr ⟨u₁, rfl, hplain, hsf, by rw [← u₁.sizeof_ty, hu₁_ty], hu₁_ty⟩
  | pair _ _ => simp [Val.ty] at hty
  | sym _ _ => simp [Val.isSymFree] at hsf
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

theorem StateCoarsen.stateRel_substSym_at_hole
    {Ω_mid Ω_r : State} {h_sym : Hole} {σ σ_new : SymId} {τ : Ty} {w_mid w_sym : Val}
    (hc : StateCoarsen Ω_mid Ω_r)
    (hu_mid : Ω_mid.AllUniqueAbs)
    (hu_r : Ω_r.AllUniqueAbs)
    (hg_r : GlobalSymUnique Ω_r)
    (hlook_mid : Ω_mid.lookup h_sym = some w_mid)
    (hlook_r : Ω_r.lookup h_sym = some (.sym σ τ))
    (hfresh_new : Ω_r.FreshSym σ_new)
    (hw_vc : ValCoarsen w_mid w_sym)
    (hw_size : w_sym.sizeof = τ.sizeof)
    (hw_cnt₀ : w_sym.countSym σ_new ≤ 1)
    (hw_cnt_ne : ∀ σ', σ' ≠ σ_new → w_sym.countSym σ' = 0) :
    StateRel Ω_mid (Ω_r.substSym σ w_sym) := by
  obtain ⟨Ω_clean, hupd_clean, _⟩ := State.update_lookup_self hlook_r (.lit .unit)
  have hclean_fresh : Ω_clean.FreshSym σ := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hg_r σ
    rw [State.freshSym_iff_total_counts_zero]
    rcases hroot : h_sym.root with id₀ | ⟨absId₀, idx₀⟩
    · obtain ⟨habs_eq, hne_id, htot_id, _⟩ := State.update_id_symCounts hroot hlook_r hupd_clean σ
      simp only [Val.countSym, beq_self_eq_true, ↓reduceIte] at htot_id
      have hid₀_le₁ := h₁ id₀
      have hid₀_eq₁ : Ω_r.idTotalSymCount id₀ σ = 1 := by omega
      have hclean_id₀ : Ω_clean.idTotalSymCount id₀ σ = 0 := by omega
      refine ⟨fun id => ?_, ?_⟩
      · by_cases hEq : id = id₀
        · subst id; exact hclean_id₀
        · rcases h₂ id id₀ hEq with hz | hz
          · simpa [State.idTotalSymCount, hne_id id hEq] using hz
          · omega
      · rcases h₄ id₀ with hz | hz
        · omega
        · simpa [State.absCountSym, habs_eq] using hz
    · obtain ⟨henv, habs_tot⟩ := State.update_abs_symCounts hroot (hu_r.uniqueAbsIn h_sym) hlook_r hupd_clean σ
      simp only [Val.countSym, beq_self_eq_true, ↓reduceIte] at habs_tot
      have habs_eq₁ : Ω_r.absCountSym σ = 1 := by omega
      refine ⟨fun id => ?_, by omega⟩
      rcases h₄ id with hz | hz
      · simpa [State.idTotalSymCount, henv id] using hz
      · omega
  have hclean_to_r : Ω_clean.update h_sym (.sym σ τ) = some Ω_r := by
    rw [State.update_idem hupd_clean (.sym σ τ)]
    exact State.update_self_of_lookup_uniqueAbsIn (hu_r.uniqueAbsIn h_sym) hlook_r
  have hupd_subst : Ω_r.update h_sym w_sym = some (Ω_r.substSym σ w_sym) := by
    rw [← State.update_idem hupd_clean w_sym]
    exact State.substSym_of_update_sym hclean_fresh hclean_to_r hw_size
  have hupd_mid : Ω_mid.update h_sym w_mid = some Ω_mid :=
    State.update_self_of_lookup_uniqueAbsIn (hu_mid.uniqueAbsIn h_sym) hlook_mid
  have hc_subst : StateCoarsen Ω_mid (Ω_r.substSym σ w_sym) :=
    hc.update hupd_mid hupd_subst hw_vc
  have hg_subst : GlobalSymUnique (Ω_r.substSym σ w_sym) :=
    GlobalSymUnique.of_single_update_freshSym hg_r (hu_r.uniqueAbsIn h_sym)
      hlook_r hupd_subst hfresh_new hw_cnt₀
      (fun σ' hne => by rw [hw_cnt_ne σ' hne]; omega)
  exact StateRel.of_stateCoarsen hc_subst hu_mid hg_subst

theorem matchSymbolic_preserves
    {Ω_l Ω_r : State} {p : Place} {v_r : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt}
    (hΩ_l : Ω_l.isConcrete)
    (hΩ_wf : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hread : ReadPlace Ω_r .imm p v_r)
    (hsym : v_r.stripLoans = .sym σ (.sum τ₀ τ₁))
    (hfresh₀ : Ω_r.FreshSym σ₀)
    (hfresh₁ : Ω_r.FreshSym σ₁) :
    ∃ Ω₁_l v_l,
      ReorgStar .llbcPlus Ω_l Ω₁_l ∧
      ReadPlace Ω₁_l .imm p v_l ∧
      ((MatchBranch v_l s₀ s₁ s₀ ∧ StateRel Ω₁_l (Ω_r.substSym σ (.left (.sym σ₀ τ₀) τ₁))) ∨
       (MatchBranch v_l s₀ s₁ s₁ ∧ StateRel Ω₁_l (Ω_r.substSym σ (.right (.sym σ₁ τ₁) τ₀)))) := by
  have hu_l : Ω_l.AllUniqueAbs := State.AllUniqueAbs.of_isConcrete hΩ_l
  have hg_l : GlobalSymUnique Ω_l := GlobalSymUnique.of_isConcrete hΩ_l
  have hu_r : Ω_r.AllUniqueAbs := hu_l.of_stateRel hrel
  have hg_r : GlobalSymUnique Ω_r := GlobalSymUnique.of_stateRel hrel hu_l hg_l
  obtain ⟨Ω_mid, hrel_mid, hc_mid⟩ :=
    hrel.factor_stateCoarsen (StateCoarsen.refl_of_isConcrete hΩ_l)
  have hu_mid : Ω_mid.AllUniqueAbs := hu_l.of_stateRel hrel_mid
  cases hread with
  | @mk h_read hres_r hlook_r hsize_r =>
    have hres_mid : ResolvePlace Ω_mid .imm p h_read :=
      ResolvePlace.lift_stateCoarsen hc_mid hres_r
    obtain ⟨v_mid, hlook_mid, hvc_read⟩ := hc_mid.lookup_of_right hlook_r
    have hread_mid : ReadPlace Ω_mid .imm p v_mid :=
      .mk hres_mid hlook_mid (hvc_read.sizeof_eq.trans hsize_r)
    obtain ⟨h_sym, hlook_sym_mid, hlook_sym_r, hplain_s, hsf_s, hty_s⟩ :=
      ValCoarsen.stripLoans_hole_of_sym hlook_mid hlook_r hvc_read hsym
    rcases Val.sum_inv_of_plain_symFree hplain_s hsf_s hty_s with
      ⟨u₀, hstrip_eq, hu₀_plain, hu₀_sf, hu₀_size, hu₀_ty⟩ |
      ⟨u₁, hstrip_eq, hu₁_plain, hu₁_sf, hu₁_size, hu₁_ty⟩
    · rw [hstrip_eq] at hlook_sym_mid
      have hbranch_mid : MatchBranch v_mid s₀ s₁ s₀ := Or.inl ⟨u₀, τ₁, hstrip_eq, rfl⟩
      obtain ⟨v_l, hread_l, hbranch_l⟩ :=
        ReadPlace.matchBranch_preserves_rel hΩ_wf hrel_mid hread_mid hbranch_mid
      have hrel_subst : StateRel Ω_mid (Ω_r.substSym σ (.left (.sym σ₀ τ₀) τ₁)) :=
        hc_mid.stateRel_substSym_at_hole hu_mid hu_r hg_r hlook_sym_mid hlook_sym_r hfresh₀
          (.left τ₁ (.toSym hu₀_plain hu₀_sf hu₀_size hu₀_ty))
          (by simp [Val.sizeof, Ty.sizeof])
          (by simp [Val.countSym])
          (fun σ' hne => by simp [Val.countSym, beq_false_of_ne hne])
      exact ⟨Ω_l, v_l, .refl Ω_l, hread_l, Or.inl ⟨hbranch_l, .trans hrel_mid hrel_subst⟩⟩
    · rw [hstrip_eq] at hlook_sym_mid
      have hbranch_mid : MatchBranch v_mid s₀ s₁ s₁ := Or.inr ⟨u₁, τ₀, hstrip_eq, rfl⟩
      obtain ⟨v_l, hread_l, hbranch_l⟩ :=
        ReadPlace.matchBranch_preserves_rel hΩ_wf hrel_mid hread_mid hbranch_mid
      have hrel_subst : StateRel Ω_mid (Ω_r.substSym σ (.right (.sym σ₁ τ₁) τ₀)) :=
        hc_mid.stateRel_substSym_at_hole hu_mid hu_r hg_r hlook_sym_mid hlook_sym_r hfresh₁
          (.right τ₀ (.toSym hu₁_plain hu₁_sf hu₁_size hu₁_ty))
          (by simp [Val.sizeof, Ty.sizeof])
          (by simp [Val.countSym])
          (fun σ' hne => by simp [Val.countSym, beq_false_of_ne hne])
      exact ⟨Ω_l, v_l, .refl Ω_l, hread_l, Or.inr ⟨hbranch_l, .trans hrel_mid hrel_subst⟩⟩

/-! ### 5C. Proof of `callSymbolic_preserves` -/

theorem ValCoarsen.canTakeMutBor_eq {v_m v_a : Val} (hc : ValCoarsen v_m v_a) :
    v_m.canTakeMutBor = v_a.canTakeMutBor := by
  induction hc with
  | toSym hplain _ _ _ => exact Val.canTakeMutBor_of_isPlainVal hplain
  | lit _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [Val.canTakeMutBor, ih]
  | pair _ _ iha ihb =>
    simp [Val.canTakeMutBor, iha, ihb]

theorem ValCoarsen.canOverwriteInAssign_eq {v_m v_a : Val} (hc : ValCoarsen v_m v_a) :
    v_m.canOverwriteInAssign = v_a.canOverwriteInAssign := by
  simp [Val.canOverwriteInAssign, hc.invariants.1]

theorem Val.copy_self_of_plain_symFree {v : Val}
    (hplain : v.isPlainVal = Bool.true)
    (hsf : v.isSymFree = Bool.true) :
    v.copy = some v := by
  induction v with
  | lit _ => rfl
  | left _ _ ih => simp [Val.copy, ih hplain hsf]
  | right _ _ ih => simp [Val.copy, ih hplain hsf]
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Val.isSymFree, Bool.and_eq_true] at hplain hsf
    simp [Val.copy, ih₀ hplain.1 hsf.1, ih₁ hplain.2 hsf.2]
  | sym _ _ => simp [Val.isSymFree] at hsf
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

theorem CopyVal.lift_stateCoarsen {m : SymMode} (Ω_m : State) {Ω_a : State}
    {v_m v_a v'_a : Val}
    (hvc : ValCoarsen v_m v_a)
    (hcopy : CopyVal m Ω_a v_a v'_a) :
    ∃ v'_m, CopyVal .llbc Ω_m v_m v'_m ∧ ValCoarsen v'_m v'_a := by
  induction hcopy generalizing v_m with
  | scalar l =>
    cases hvc with
    | lit _ => exact ⟨.lit l, .scalar l, .lit l⟩
  | sharedBorrow ℓ τ =>
    cases hvc with
    | borrowShr _ _ => exact ⟨.borrowShr ℓ τ, .sharedBorrow ℓ τ, .borrowShr ℓ τ⟩
  | sharedLoan _ ih =>
    cases hvc with
    | loanShr _ hvc₀ =>
      obtain ⟨v'_m, hc_m, hvc'⟩ := ih hvc₀
      exact ⟨v'_m, .sharedLoan hc_m, hvc'⟩
  | @sumLeft _ _ τ₁ _ ih =>
    cases hvc with
    | left _ hvc₀ =>
      obtain ⟨v'_m, hc_m, hvc'⟩ := ih hvc₀
      exact ⟨.left v'_m τ₁, .sumLeft hc_m, .left τ₁ hvc'⟩
  | @sumRight _ _ τ₀ _ ih =>
    cases hvc with
    | right _ hvc₀ =>
      obtain ⟨v'_m, hc_m, hvc'⟩ := ih hvc₀
      exact ⟨.right v'_m τ₀, .sumRight hc_m, .right τ₀ hvc'⟩
  | pair _ _ _ ih₀ ih₁ =>
    cases hvc with
    | pair hvc₀ hvc₁ =>
      obtain ⟨v'₀_m, hc₀_m, hvc'₀⟩ := ih₀ hvc₀
      obtain ⟨v'₁_m, hc₁_m, hvc'₁⟩ := ih₁ hvc₁
      exact ⟨.pair v'₀_m v'₁_m,
        .pair hc₀_m hc₁_m (fun σ _ => Val.containsSym_eq_false_of_isSymFree hvc'₁.isSymFree_left σ),
        .pair hvc'₀ hvc'₁⟩
  | sym _ _ =>
    cases hvc with
    | toSym hplain hsf hsize hty =>
      exact ⟨v_m, CopyVal.llbc_iff_copy.mpr (Val.copy_self_of_plain_symFree hplain hsf),
        .toSym hplain hsf hsize hty⟩

theorem ReadPlace.lift_stateCoarsen {Ω_m Ω_a : State}
    (hc : StateCoarsen Ω_m Ω_a)
    {k : Cap} {p : Place} {v_a : Val}
    (hread : ReadPlace Ω_a k p v_a) :
    ∃ v_m, ReadPlace Ω_m k p v_m ∧ ValCoarsen v_m v_a := by
  cases hread with
  | mk hres hlook hsize =>
    obtain ⟨v_m, hlook_m, hvc⟩ := hc.lookup_of_right hlook
    exact ⟨v_m, .mk (ResolvePlace.lift_stateCoarsen hc hres) hlook_m (hvc.sizeof_eq.trans hsize), hvc⟩

theorem EvalOp.preserves_unique_and_symUnique {m : SymMode} {Ω₀ Ω₁ : State}
    {op : Operand} {v : Val}
    (heval : EvalOp m Ω₀ op v Ω₁)
    (hu₀ : Ω₀.AllUniqueAbs)
    (hg₀ : GlobalSymUnique Ω₀) :
    Ω₁.AllUniqueAbs ∧ GlobalSymUnique Ω₁ := by
  induction heval with
  | move _ hlook _ hupd _ =>
    exact ⟨hu₀.of_update hupd,
      GlobalSymUnique.of_single_update_le hg₀ (hu₀.uniqueAbsIn _) hlook hupd
        (fun _ => by simp [Val.countSym])⟩
  | copy _ _ | const _ => exact ⟨hu₀, hg₀⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hu₀ hg₀
  | pair _ _ _ ih₀ ih₁ =>
    obtain ⟨hu₁, hg₁⟩ := ih₀ hu₀ hg₀
    exact ih₁ hu₁ hg₁

theorem EvalArgs.preserves_unique_and_symUnique {m : SymMode} {Ω₀ Ω_n : State}
    {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω₀ ops vs Ω_n)
    (hu₀ : Ω₀.AllUniqueAbs)
    (hg₀ : GlobalSymUnique Ω₀) :
    Ω_n.AllUniqueAbs ∧ GlobalSymUnique Ω_n := by
  induction hargs with
  | nil _ => exact ⟨hu₀, hg₀⟩
  | cons hhead _ ih =>
    obtain ⟨hu₁, hg₁⟩ := hhead.preserves_unique_and_symUnique hu₀ hg₀
    exact ih hu₁ hg₁

theorem EvalOp.lift_stateCoarsen {m : SymMode} {Ω_m Ω_a Ω'_a : State}
    {op : Operand} {v_a : Val}
    (hc : StateCoarsen Ω_m Ω_a)
    (heval : EvalOp m Ω_a op v_a Ω'_a) :
    ∃ v_m Ω'_m, EvalOp .llbc Ω_m op v_m Ω'_m ∧ ValCoarsen v_m v_a ∧ StateCoarsen Ω'_m Ω'_a := by
  induction heval generalizing Ω_m with
  | @move _ _ p h _ hres hlook hvalid hupd hsize =>
    obtain ⟨v_m, hlook_m, hvc⟩ := hc.lookup_of_right hlook
    obtain ⟨Ω'_m, hupd_m, hc'⟩ := hc.update_of_right hupd (.bot p.ty)
    exact ⟨v_m, Ω'_m,
      .move (ResolvePlace.lift_stateCoarsen hc hres) hlook_m
        (hvc.canTakeMutBor_eq.trans hvalid) hupd_m (hvc.sizeof_eq.trans hsize),
      hvc, hc'⟩
  | copy hread hcopy =>
    obtain ⟨v₀_m, hread_m, hvc₀⟩ := ReadPlace.lift_stateCoarsen hc hread
    obtain ⟨v'_m, hcopy_m, hvc'⟩ := CopyVal.lift_stateCoarsen Ω_m hvc₀ hcopy
    exact ⟨v'_m, Ω_m, .copy hread_m hcopy_m, hvc', hc⟩
  | const l =>
    exact ⟨.lit l, Ω_m, .const l, .lit l, hc⟩
  | sumLeft _ ih =>
    obtain ⟨v_m, Ω'_m, heval_m, hvc, hc'⟩ := ih hc
    exact ⟨.left v_m _, Ω'_m, .sumLeft heval_m, .left _ hvc, hc'⟩
  | sumRight _ ih =>
    obtain ⟨v_m, Ω'_m, heval_m, hvc, hc'⟩ := ih hc
    exact ⟨.right v_m _, Ω'_m, .sumRight heval_m, .right _ hvc, hc'⟩
  | pair _ _ _ ih₀ ih₁ =>
    obtain ⟨v₀_m, Ω₁_m, heval₀_m, hvc₀, hc₁⟩ := ih₀ hc
    obtain ⟨v₁_m, Ω₂_m, heval₁_m, hvc₁, hc₂⟩ := ih₁ hc₁
    exact ⟨.pair v₀_m v₁_m, Ω₂_m,
      .pair heval₀_m heval₁_m
        (fun σ _ _ => Val.containsSym_eq_false_of_isSymFree hvc₁.isSymFree_left σ),
      .pair hvc₀ hvc₁, hc₂⟩

theorem EvalArgs.lift_stateCoarsen {m : SymMode} {Ω_m Ω_a Ω'_a : State}
    {ops : List Operand} {vs_a : List Val}
    (hc : StateCoarsen Ω_m Ω_a)
    (hargs : EvalArgs m Ω_a ops vs_a Ω'_a) :
    ∃ vs_m Ω'_m,
      EvalArgs .llbc Ω_m ops vs_m Ω'_m ∧
      List.Forall₂ ValCoarsen vs_m vs_a ∧
      StateCoarsen Ω'_m Ω'_a := by
  induction hargs generalizing Ω_m with
  | nil _ => exact ⟨[], Ω_m, .nil Ω_m, .nil, hc⟩
  | cons hhead _ ih =>
    obtain ⟨v_m, Ω₁_m, hhead_m, hvc, hc₁⟩ := EvalOp.lift_stateCoarsen hc hhead
    obtain ⟨vs_m, Ω₂_m, htail_m, hvcs, hc₂⟩ := ih hc₁
    exact ⟨v_m :: vs_m, Ω₂_m, .cons hhead_m htail_m, .cons hvc hvcs, hc₂⟩

theorem WellTypedArg.lift_stateCoarsen {Ω_m Ω_a : State} {regions : List RegionVar}
    {v_m v_a : Val} {τ : Ty}
    (hc : StateCoarsen Ω_m Ω_a)
    (hvc : ValCoarsen v_m v_a)
    (htyped : WellTypedArg Ω_a regions v_a τ) :
    WellTypedArg Ω_m regions v_m τ := by
  induction htyped generalizing v_m with
  | symbolic hnoBor hplain hsize hty =>
    exact .symbolic hnoBor (hvc.isPlainVal_eq.trans hplain)
      (hvc.sizeof_eq.trans hsize) (hvc.ty_eq.trans hty)
  | pair _ _ ih₀ ih₁ =>
    cases hvc with
    | pair hvc₀ hvc₁ => exact .pair (ih₀ hvc₀) (ih₁ hvc₁)
  | shared hmem hnoBor hloan hplain hsize hty =>
    cases hvc with
    | borrowShr _ _ =>
      obtain ⟨u_m, hloan_m, huvc⟩ := hc.lookup_of_right hloan
      cases huvc with
      | loanShr _ hv_shr =>
        exact .shared hmem hnoBor hloan_m (hv_shr.isPlainVal_eq.trans hplain)
          (hv_shr.sizeof_eq.trans hsize) (hv_shr.ty_eq.trans hty)
  | «mut» hmem hnoBor hplain hsize hty =>
    cases hvc with
    | borrowMut _ hvc₀ =>
      exact .mut hmem hnoBor (hvc₀.isPlainVal_eq.trans hplain)
        (hvc₀.sizeof_eq.trans hsize) (hvc₀.ty_eq.trans hty)

theorem WellTypedArg.forall₂_lift_stateCoarsen {Ω_m Ω_a : State} {regions : List RegionVar}
    {vs_m vs_a : List Val} {paramTys : List Ty}
    (hc : StateCoarsen Ω_m Ω_a)
    (hvcs : List.Forall₂ ValCoarsen vs_m vs_a)
    (htyped : List.Forall₂ (WellTypedArg Ω_a regions) vs_a paramTys) :
    List.Forall₂ (WellTypedArg Ω_m regions) vs_m paramTys := by
  induction hvcs generalizing paramTys with
  | nil =>
    cases htyped
    exact .nil
  | cons hvc _ ih =>
    cases htyped with
    | cons hhd htl => exact .cons (WellTypedArg.lift_stateCoarsen hc hvc hhd) (ih htl)

theorem projInputBorrows_eq_of_valCoarsen {Ω_a : State} {regions : List RegionVar}
    {v_m v_a : Val} {τ : Ty} (ρ : RegionVar)
    (hvc : ValCoarsen v_m v_a)
    (htyped : WellTypedArg Ω_a regions v_a τ) :
    projInputBorrows ρ v_m τ = projInputBorrows ρ v_a τ := by
  induction htyped generalizing v_m with
  | symbolic hnoBor _ _ _ =>
    have hnoReg := Ty.containsRegion_false_of_hasBorrows_false hnoBor ρ
    rw [projInputBorrows_eq_nil_of_containsRegion_false hnoReg,
        projInputBorrows_eq_nil_of_containsRegion_false hnoReg]
  | pair _ _ ih₀ ih₁ =>
    cases hvc with
    | pair hvc₀ hvc₁ => simp [projInputBorrows, ih₀ hvc₀, ih₁ hvc₁]
  | shared _ _ _ _ _ _ =>
    cases hvc with
    | borrowShr _ _ => rfl
  | «mut» _ _ _ _ _ =>
    cases hvc with
    | borrowMut _ _ => rfl

theorem projInputsBorrows_eq_of_forall₂_valCoarsen {Ω_a : State} {regions : List RegionVar}
    {vs_m vs_a : List Val} {paramTys : List Ty} (ρ : RegionVar)
    (hvcs : List.Forall₂ ValCoarsen vs_m vs_a)
    (htyped : List.Forall₂ (WellTypedArg Ω_a regions) vs_a paramTys) :
    projInputsBorrows ρ vs_m paramTys = projInputsBorrows ρ vs_a paramTys := by
  induction hvcs generalizing paramTys with
  | nil =>
    cases htyped
    rfl
  | cons hvc _ ih =>
    cases htyped with
    | cons hhd htl =>
      simp [projInputsBorrows, projInputBorrows_eq_of_valCoarsen ρ hvc hhd, ih htl]

theorem State.set_eq_union_singleton (Ω : State) (id : Ident) (v : Val) :
    Ω.set id v = Ω.union (State.empty.set id v) := by
  apply State.ext
  · intro i
    simp only [State.set_apply, State.union_apply, State.empty_apply]
    by_cases hEq : i == id
    · simp [hEq]
    · simp [hEq]
  · simp [State.empty]

theorem EvalOp.set_var_of_none {Ω₀ Ω₁ : State} {op : Operand} {w : Val}
    (heval : EvalOp .llbc Ω₀ op w Ω₁)
    (hsf : w.isSymFree = Bool.true)
    {x : Var} (hnone : Ω₀ (.var x) = none) (v : Val) :
    EvalOp .llbc (Ω₀.set (.var x) v) op w (Ω₁.set (.var x) v) := by
  have hdisj : (State.empty.set (.var x) v).Disjoint Ω₀ := by
    refine ⟨fun id => ?_, fun a => Or.inl (State.FreshAbsId.of_abs_nil rfl a)⟩
    by_cases hEq : id = .var x
    · subst id; exact Or.inr hnone
    · left; simp [State.set_ne _ _ hEq]
  rw [State.set_eq_union_singleton Ω₀ (.var x) v, State.set_eq_union_singleton Ω₁ (.var x) v]
  exact heval.frame hdisj (fun σ hcon =>
    by rw [Val.containsSym_eq_false_of_isSymFree hsf σ] at hcon; cases hcon)

theorem EvalArgs.set_var_of_none {Ω₀ Ω_n : State} {ops : List Operand} {ws : List Val}
    (hargs : EvalArgs .llbc Ω₀ ops ws Ω_n)
    (hsf : ∀ w ∈ ws, w.isSymFree = Bool.true)
    {x : Var} (hnone : Ω₀ (.var x) = none) (v : Val) :
    EvalArgs .llbc (Ω₀.set (.var x) v) ops ws (Ω_n.set (.var x) v) := by
  induction hargs with
  | nil _ => exact .nil _
  | @cons _ Ω₁ _ _ _ _ _ hhead _ ih =>
    have hnone₁ : Ω₁ (.var x) = none := (hhead.var_none_iff x).mpr hnone
    exact .cons
      (hhead.set_var_of_none (hsf _ List.mem_cons_self) hnone v)
      (ih (fun w hw => hsf w (List.mem_cons_of_mem _ hw)) hnone₁)

theorem ResolvePlace.inDom_rootVar {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hp : ResolvePlace Ω k p h) : Ω.inDom p.rootVar := by
  refine @ResolvePlace.rec Ω
    (fun _ p _ _ => Ω.inDom p.rootVar)
    (fun _ p _ _ => Ω.inDom p.rootVar)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ hp
  · intro k x τ hdom; exact hdom
  · intro k p h v₀ v₁ hp hlook ih; exact ih
  · intro k p h v₀ v₁ hp hlook hfst ih; exact ih
  · intro k p h v τ₁ hp hlook ih; exact ih
  · intro k p h v τ₀ hp hlook ih; exact ih
  · intro k p h ℓ v hk hp hlook ih; exact ih
  · intro p h h_loan ℓ τ_b v hp hlook hloan ih; exact ih
  · intro k p h hp ih; exact ih
  · intro p h ℓ v hp hlook ih; exact ih

theorem ResolvePlace.rootVar_ne_of_var_none {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hp : ResolvePlace Ω k p h) {x : Var} (hnone : Ω (.var x) = none) :
    p.rootVar ≠ x := by
  intro heq
  have hdom := hp.inDom_rootVar
  simp only [State.inDom, heq, hnone] at hdom
  cases hdom

theorem ReadPlace.rootVar_ne_of_var_none {Ω : State} {k : Cap} {p : Place} {v : Val}
    (hread : ReadPlace Ω k p v) {x : Var} (hnone : Ω (.var x) = none) :
    p.rootVar ≠ x := by
  cases hread with
  | mk hres _ _ => exact hres.rootVar_ne_of_var_none hnone

theorem EvalOp.mentionsVar_false_of_var_none {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') :
    ∀ {x : Var} (_hnone : Ω (.var x) = none), op.mentionsVar x = Bool.false := by
  induction heval with
  | move hres _ _ _ _ =>
    intro x hnone
    simp only [Operand.mentionsVar]
    exact beq_false_of_ne (hres.rootVar_ne_of_var_none hnone)
  | copy hread _ =>
    intro x hnone
    simp only [Operand.mentionsVar]
    exact beq_false_of_ne (hread.rootVar_ne_of_var_none hnone)
  | const _ => intro _ _; rfl
  | sumLeft _ ih | sumRight _ ih =>
    intro x hnone
    simp only [Operand.mentionsVar]
    exact ih hnone
  | pair hop₀ _ _ ih₀ ih₁ =>
    intro x hnone
    simp only [Operand.mentionsVar, Bool.or_eq_false_iff]
    exact ⟨ih₀ hnone, ih₁ ((hop₀.var_none_iff x).mpr hnone)⟩

theorem EvalArgs.mentionsVar_false_of_var_none {m : SymMode} {Ω Ω_n : State}
    {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω ops vs Ω_n) {x : Var} (hnone : Ω (.var x) = none) :
    ∀ op' ∈ ops, op'.mentionsVar x = Bool.false := by
  induction hargs with
  | nil _ => intro op' hop'; cases hop'
  | @cons _ Ω₁ _ op ops' _ _ hhead htail ih =>
    intro op' hop'
    rcases List.mem_cons.mp hop' with rfl | hop'
    · exact hhead.mentionsVar_false_of_var_none hnone
    · exact ih ((hhead.var_none_iff x).mpr hnone) op' hop'

theorem EvalArgs.to_passArgs_bindVars {Ω₀ Ω_n : State}
    {params : List (Var × Ty)} {args : List Operand} {vs : List Val}
    (hargs : EvalArgs .llbc Ω₀ args vs Ω_n)
    (hsf : ∀ w ∈ vs, w.isSymFree = Bool.true)
    (hsize : List.Forall₂ (fun v τ => v.sizeof = τ.sizeof) vs (params.map Prod.snd))
    (hfresh : ∀ x ∈ params.map Prod.fst, Ω₀ (.var x) = none)
    (hnodup : (params.map Prod.fst).Nodup) :
    PassArgs .llbcPlus Ω₀ params args (Ω_n.bindVars ((params.map Prod.fst).zip vs)) := by
  induction params generalizing Ω₀ Ω_n args vs with
  | nil =>
    cases hsize
    cases hargs
    exact .nil _
  | cons p params' ih =>
    rcases p with ⟨x, τ⟩
    simp only [List.map_cons, List.nodup_cons] at hsize hfresh hnodup
    cases hsize with
    | @cons v _ vs' _ hsize_hd hsize_tl =>
      cases hargs with
      | @cons _ Ω₁ _ op ops' _ _ hop htail =>
        have hnone₁ : Ω₁ (.var x) = none :=
          (hop.var_none_iff x).mpr (hfresh x List.mem_cons_self)
        have htail_set : EvalArgs .llbc (Ω₁.set (.var x) v) ops' vs' (Ω_n.set (.var x) v) :=
          htail.set_var_of_none (fun w hw => hsf w (List.mem_cons_of_mem _ hw)) hnone₁ v
        have hfresh' : ∀ y ∈ params'.map Prod.fst, (Ω₁.set (.var x) v) (.var y) = none := by
          intro y hy
          have hne : Ident.var y ≠ .var x := fun hEq => by
            injection hEq with hxy; exact hnodup.1 (hxy ▸ hy)
          rw [State.set_ne _ _ hne]
          exact (hop.var_none_iff y).mpr (hfresh y (List.mem_cons_of_mem _ hy))
        have hpass_tl := ih htail_set (fun w hw => hsf w (List.mem_cons_of_mem _ hw))
          hsize_tl hfresh' hnodup.2
        exact .cons hop.of_llbc_mode hnone₁ hpass_tl hsize_hd (htail.mentionsVar_false_of_var_none hnone₁)

theorem State.bindVars_var_none_of_not_mem {Ω : State} {binds : List (Var × Val)} {y : Var}
    (hnotMem : y ∉ binds.map Prod.fst) (hnone : Ω (.var y) = none) :
    (Ω.bindVars binds) (.var y) = none := by
  induction binds generalizing Ω with
  | nil => exact hnone
  | cons b tl ih =>
    rcases b with ⟨x, v⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnotMem
    have hne : Ident.var y ≠ .var x := fun hEq => by injection hEq with hxy; exact hnotMem.1 hxy
    exact ih hnotMem.2 (by rw [State.set_ne _ _ hne]; exact hnone)

theorem State.set_comm_ne (Ω : State) {id₁ id₂ : Ident} (hne : id₁ ≠ id₂) (v₁ v₂ : Val) :
    (Ω.set id₁ v₁).set id₂ v₂ = (Ω.set id₂ v₂).set id₁ v₁ := by
  apply State.ext
  · intro i
    by_cases h₁ : i = id₁
    · subst i; simp [State.set_apply, beq_false_of_ne hne]
    · by_cases h₂ : i = id₂
      · subst i; simp [State.set_apply, beq_false_of_ne hne.symm]
      · simp [State.set_apply, beq_false_of_ne h₁, beq_false_of_ne h₂]
  · rfl

theorem State.bindBotVars_set_var_comm {Ω : State} {locals : List (Var × Ty)}
    {x : Var} (hnotMem : x ∉ locals.map Prod.fst) (v : Val) :
    (Ω.set (.var x) v).bindBotVars locals = (Ω.bindBotVars locals).set (.var x) v := by
  induction locals generalizing Ω with
  | nil => rfl
  | cons l tl ih =>
    rcases l with ⟨y, τ⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnotMem
    have hne : Ident.var x ≠ .var y := fun hEq => by injection hEq with hxy; exact hnotMem.1 hxy
    simp only [State.bindBotVars, State.set_comm_ne Ω hne v (.bot τ)]
    exact ih hnotMem.2

theorem InitVars.of_bindBotVars {Ω : State} {vars : List (Var × Ty)}
    (hfresh : ∀ x ∈ vars.map Prod.fst, Ω (.var x) = none)
    (hnodup : (vars.map Prod.fst).Nodup) :
    InitVars Ω vars (Ω.bindBotVars vars) := by
  induction vars generalizing Ω with
  | nil => exact .nil Ω
  | cons v tl ih =>
    rcases v with ⟨x, τ⟩
    simp only [List.map_cons, List.nodup_cons] at hfresh hnodup
    refine .cons (hfresh x List.mem_cons_self) (ih ?_ hnodup.2)
    intro y hy
    have hne : Ident.var y ≠ .var x := fun hEq => by
      injection hEq with hxy; exact hnodup.1 (hxy ▸ hy)
    rw [State.set_ne _ _ hne]
    exact hfresh y (List.mem_cons_of_mem _ hy)

end LeanDev.LLBCSharp
