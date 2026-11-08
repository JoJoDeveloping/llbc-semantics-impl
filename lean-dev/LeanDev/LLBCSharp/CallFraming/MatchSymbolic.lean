/-
  Global Symbolic Uniqueness (`GlobalSymUnique`), Value/State Coarsening (`ValCoarsen`, `StateCoarsen`),
  and `matchSymbolic_preserves` (Section 4 & Appendix D of arXiv:2404.02680).
-/
import LeanDev.LLBCSharp.CallFraming.IfSymbolic
import LeanDev.LLBCSharp.LLBCPlus.MatchBranch
import LeanDev.LLBCSharp.SubstAndFrame.Frame

namespace LeanDev.LLBCSharp

/-! ### 5B. Proof of `matchSymbolic_preserves` -/

theorem State.AllUniqueAbs.of_update {Ω₁ Ω₂ : State} {h : Hole} {w : Val}
    (hu : Ω₁.AllUniqueAbs) (hupd : Ω₁.update h w = some Ω₂) :
    Ω₂.AllUniqueAbs := by
  have heq : Ω₂.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId := by
    induction h generalizing w Ω₂ with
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
  unfold State.AllUniqueAbs at hu ⊢
  rwa [heq]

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

theorem State.AllUniqueAbs.of_stateRel {S_l S_r : EnvState}
    (hrel : StateRelEnv S_l S_r) (hu : S_l.Ω.AllUniqueAbs) :
    S_r.Ω.AllUniqueAbs :=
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

theorem GlobalSymUnique.of_stateRel {S_l S_r : EnvState}
    (hrel : StateRelEnv S_l S_r) (hu : S_l.Ω.AllUniqueAbs) (hg : GlobalSymUnique S_l.Ω) :
    GlobalSymUnique S_r.Ω := by
  induction hrel with
  | refl => exact hg
  | envEquiv => exact hg
  | trans h₁ _ ih₁ ih₂ =>
    exact ih₂ (hu.of_stateRel h₁) (ih₁ hu hg)
  | toSymbolic hlook _ hfresh hupd _ _ _ huniq =>
    refine GlobalSymUnique.of_single_update_freshSym hg huniq hlook hupd hfresh
      (by simp [Val.countSym]) (fun σ hne => ?_)
    simp [Val.countSym, beq_false_of_ne hne]
  | moveValue hlook _ _ hnotInAbs hupd hfresh _ _ _ _ _ =>
    exact GlobalSymUnique.of_moveLike hg hnotInAbs hlook hupd hfresh (fun _ => rfl) (fun _ => rfl)
  | @toAbs S_a u v As _ _ hlook _ htoAbs _ _ =>
    intro σ
    dsimp only [EnvState.stepTo]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hg σ
    have hv_eq : S_a.Ω.idTotalSymCount (.unnamed u) σ = v.countSym σ := by
      change (match S_a (.unnamed u) with | some w => w.countSym σ | none => 0) = v.countSym σ
      rw [hlook]
    have hAs_le := htoAbs.toToAbs.totalSymCount_le σ
    have hid_er : ∀ id, ((S_a.Ω.erase (.unnamed u)).pushAbsList As).idTotalSymCount id σ =
        if id = .unnamed u then 0 else S_a.Ω.idTotalSymCount id σ := by
      intro id
      by_cases hEq : id = .unnamed u
      · subst hEq; simp [State.idTotalSymCount, State.pushAbsList_apply, State.erase_apply]
      · simp [State.idTotalSymCount, State.pushAbsList_apply, State.erase_apply, hEq]
    have habs_push : ((S_a.Ω.erase (.unnamed u)).pushAbsList As).absCountSym σ =
        S_a.Ω.absCountSym σ + (As.map (RegionAbs.countSym σ)).sum := by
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
  | @mergeAbs S_a A₀ A₁ A _ hA₀ hA₁ hne hmerge _ _ _ _ _ =>
    refine GlobalSymUnique.of_counts_le hg (fun _ _ => Nat.le_refl _) (fun σ => ?_)
    have hmem₀ : A₀ ∈ S_a.Ω.abs := List.mem_of_find?_eq_some hA₀
    have hmem₁ : A₁ ∈ (S_a.Ω.removeAbs A₀.absId).abs := by
      simp only [State.removeAbs, List.mem_filter]
      exact ⟨List.mem_of_find?_eq_some hA₁, bne_iff_ne.mpr hne.symm⟩
    have hle₀ := list_removeAbs_sum_add_le S_a.Ω.abs hmem₀ σ
    have hle₁ := list_removeAbs_sum_add_le (S_a.Ω.removeAbs A₀.absId).abs hmem₁ σ
    have hmer := hmerge.toMergeAbs.totalSymCount_eq σ
    simp only [EnvState.stepTo, State.absCountSym, State.pushAbs, State.removeAbs, List.map_append,
      List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hle₁ ⊢
    omega
  | @clearAbs S_a A _ _ _ =>
    refine GlobalSymUnique.of_counts_le hg (fun _ _ => Nat.le_refl _) (fun σ => ?_)
    simp only [EnvState.stepTo, State.absCountSym, State.removeAbs]
    induction S_a.Ω.abs with
    | nil => simp
    | cons hd tl ih => cases h : (hd.absId != A.absId) <;> simp [h] <;> omega
  | freshMutLoan hlook _ hupd hfreshAnon _ _ _ _ hnotInAbs _ =>
    exact GlobalSymUnique.of_moveLike hg hnotInAbs hlook hupd hfreshAnon (fun _ => rfl) (fun _ => rfl)
  | freshSharedLoan hlook _ hupd _ huniq _ _ =>
    exact GlobalSymUnique.of_single_update_le hg huniq hlook hupd (fun _ => Nat.le_refl _)
  | @reborrowMutBorrow _ _ _ _ _ _ _ u _ hlook _ hupd _ _ _ huniq _ =>
    have hg₁ := GlobalSymUnique.of_single_update_le hg huniq hlook hupd (fun _ => Nat.le_refl _)
    refine GlobalSymUnique.of_counts_le hg₁ (fun σ id => ?_) (fun _ => Nat.le_refl _)
    by_cases hEq : id = .unnamed u
    · subst id; simp [EnvState.stepTo, State.idTotalSymCount, Val.countSym]
    · simp [EnvState.stepTo, State.idTotalSymCount, State.set_ne _ _ hEq]
  | @freshSharedBorrow _ _ _ _ u _ _ _ _ _ =>
    refine GlobalSymUnique.of_counts_le hg (fun σ id => ?_) (fun _ => Nat.le_refl _)
    by_cases hEq : id = .unnamed u
    · subst id; simp [EnvState.stepTo, State.idTotalSymCount, Val.countSym]
    · simp [EnvState.stepTo, State.idTotalSymCount, State.set_ne _ _ hEq]
  | @reborrowSharedLoan S_a Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh _ _ _ _ hlook hpart _ _ hupd _ hrew _ _ _ _ _ _ _ _ hrewSplits =>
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
  | @absEndDupSharedBorrow S_a A ℓ τ₁ τ₂ pre suf hA hvals _ huniq =>
    refine GlobalSymUnique.of_counts_le hg (fun _ _ => Nat.le_refl _) (fun σ => ?_)
    have habs := State.absTotalSymCount_updateAbsVals_add huniq hA (pre ++ [.borrowShr ℓ τ₁] ++ suf) σ
    simp only [EnvState.stepTo, RegionAbs.countSym, hvals, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Val.countSym] at habs ⊢
    omega
  | @reborrowSharedBorrow S_a Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh _ _ _ _ hloan hpart _ _ hupd hrew _ _ _ _ _ _ _ hrewSplits =>
    have hu₁ := hu.of_update hupd
    have hu₂ := hrew.preserves_allUniqueAbs hu₁
    refine GlobalSymUnique.of_sharedReborrow_step hg hu hloan hupd
      (fun σ => ⟨fun id => ((hrewSplits.totalSymCounts_eq hu₂ σ).1 id).trans ((hrew.totalSymCounts_eq hu₁ σ).1 id),
        (hrewSplits.totalSymCounts_eq hu₂ σ).2.trans (hrew.totalSymCounts_eq hu₁ σ).2⟩) (fun σ => ?_)
    obtain ⟨hc₁, hc₂⟩ := hpart.totalSymCount_cases σ
    exact ⟨fun hf hvz => by obtain ⟨hk, hfr⟩ := hc₁ hf hvz; omega,
      fun hnf => by have := hc₂ hnf; omega⟩
  | @absClearValue S_a A v pre suf hA _ hvals huniq =>
    refine GlobalSymUnique.of_counts_le hg (fun _ _ => Nat.le_refl _) (fun σ => ?_)
    have habs := State.absTotalSymCount_updateAbsVals_add huniq hA (pre ++ suf) σ
    simp only [EnvState.stepTo, RegionAbs.countSym, hvals, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at habs ⊢
    omega
  | @absDeconstructPair S_a A v₀ v₁ pre suf hA hvals _ _ huniq =>
    refine GlobalSymUnique.of_counts_le hg (fun _ _ => Nat.le_refl _) (fun σ => ?_)
    have habs := State.absTotalSymCount_updateAbsVals_add huniq hA (pre ++ [v₀, v₁] ++ suf) σ
    simp only [EnvState.stepTo, RegionAbs.countSym, hvals, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Val.countSym] at habs ⊢
    omega
  | @absDeconstructSum S_a A w v τ pre suf hA hw hvals _ huniq =>
    refine GlobalSymUnique.of_counts_le hg (fun _ _ => Nat.le_refl _) (fun σ => ?_)
    have habs := State.absTotalSymCount_updateAbsVals_add huniq hA (pre ++ [v] ++ suf) σ
    have hw_eq : w.countSym σ = v.countSym σ := by
      rcases hw with rfl | rfl <;> rfl
    simp only [EnvState.stepTo, RegionAbs.countSym, hvals, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hw_eq] at habs ⊢
    omega
  | @anonValue _ u _ _ _ hclear _ =>
    refine GlobalSymUnique.of_counts_le hg (fun σ id => ?_) (fun _ => Nat.le_refl _)
    by_cases hEq : id = .unnamed u
    · subst id; simp [EnvState.stepTo, State.idTotalSymCount, Val.totalSymCount_eq_zero_of_isAnonClearable hclear]
    · simp [EnvState.stepTo, State.idTotalSymCount, State.set_ne _ _ hEq]
  | @absPerm S_a A vals' hA hperm huniq =>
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
    simpa [EnvState.permAbsVals, EnvState.stepTo] using (by omega :
      (S_a.Ω.updateAbsVals A.absId vals').absCountSym σ ≤ S_a.Ω.absCountSym σ)
  | @substLoan S_a ℓ_new ℓ_old _ _ =>
    apply GlobalSymUnique.of_counts_le hg
    · intro σ id
      simp only [EnvState.stepTo, State.idTotalSymCount, State.substLoan_apply]
      cases S_a.Ω id <;> simp [Val.totalSymCount_substLoan]
    · intro σ
      have hfn : (RegionAbs.countSym σ ∘ RegionAbs.substLoan ℓ_new ℓ_old) = RegionAbs.countSym σ := by
        funext B
        simp [RegionAbs.countSym, RegionAbs.substLoan, List.map_map, Function.comp_def,
          Val.totalSymCount_substLoan]
      simp [EnvState.stepTo, State.absCountSym, State.substLoan, List.map_map, hfn]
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

/-- Pure HLLC value of a plain, symbol-free `Val` (`isPlainVal = true` and `isSymFree = true`). -/
def Val.evalPlainSymFree : Val → HLLC.Val
  | .lit l => .lit (evalLit l)
  | .left u _ => .inl u.evalPlainSymFree
  | .right u _ => .inr u.evalPlainSymFree
  | .pair a b => .pair a.evalPlainSymFree b.evalPlainSymFree
  | v => defaultHLLCVal v.ty

theorem Val.evalVal_of_plain_symFree {v : Val} (Ω : State) (ρ : HLLCEnv)
    (hp : v.isPlainVal = Bool.true) (hsf : v.isSymFree = Bool.true) :
    EvalVal Ω ρ v (some v.evalPlainSymFree) := by
  induction v with
  | lit l => exact .lit l
  | left u τ ih => exact .left τ (ih hp hsf)
  | right u τ ih => exact .right τ (ih hp hsf)
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Val.isSymFree, Bool.and_eq_true] at hp hsf
    exact .pair (iha hp.1 hsf.1) (ihb hp.2 hsf.2)
  | sym _ _ => simp [Val.isSymFree] at hsf
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

theorem Val.evalValWithPrev_of_plain_symFree {v : Val} (Ω : State) (ρ : HLLCEnv)
    (prev? : Option HLLC.Val) (hp : v.isPlainVal = Bool.true) (hsf : v.isSymFree = Bool.true) :
    EvalValWithPrev Ω ρ v prev? (some v.evalPlainSymFree) := by
  induction v generalizing prev? with
  | lit l => exact .lit l prev?
  | left u τ ih => exact .left τ (ih _ hp hsf)
  | right u τ ih => exact .right τ (ih _ hp hsf)
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Val.isSymFree, Bool.and_eq_true] at hp hsf
    exact .pair (iha _ hp.1 hsf.1) (ihb _ hp.2 hsf.2)
  | sym _ _ => simp [Val.isSymFree] at hsf
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

/-- `ρ`-coherence between a sym-free value `v_m` and a coarsened value `v_a`:
every `.sym σ _` leaf of `v_a` is bound in `ρ` to `v_m.evalPlainSymFree`. -/
def ValSymRho (ρ : HLLCEnv) : Val → Val → Prop
  | v_m, .sym σ _ => ρ.lookup? (symVar σ) = some v_m.evalPlainSymFree
  | .pair a_m b_m, .pair a_a b_a => ValSymRho ρ a_m a_a ∧ ValSymRho ρ b_m b_a
  | .left v_m _, .left v_a _ => ValSymRho ρ v_m v_a
  | .right v_m _, .right v_a _ => ValSymRho ρ v_m v_a
  | .borrowMut _ v_m, .borrowMut _ v_a => ValSymRho ρ v_m v_a
  | .loanShr _ v_m, .loanShr _ v_a => ValSymRho ρ v_m v_a
  | _, _ => True

def AbsSymRho (ρ : HLLCEnv) (A_m A_a : RegionAbs) : Prop :=
  List.Forall₂ (ValSymRho ρ) A_m.vals A_a.vals

structure StateSymRho (ρ : HLLCEnv) (Ω_m Ω_a : State) : Prop where
  env_rel : ∀ id v_m v_a, Ω_m id = some v_m → Ω_a id = some v_a → ValSymRho ρ v_m v_a
  abs_rel : List.Forall₂ (AbsSymRho ρ) Ω_m.abs Ω_a.abs

theorem ValSymRho.of_isSymFree (ρ : HLLCEnv) {v_m v_a : Val} (hsf : v_a.isSymFree = Bool.true) :
    ValSymRho ρ v_m v_a := by
  induction v_a generalizing v_m with
  | sym _ _ => simp [Val.isSymFree] at hsf
  | pair a_a b_a iha ihb =>
    simp only [Val.isSymFree, Bool.and_eq_true] at hsf
    cases v_m with
    | pair a_m b_m => exact ⟨iha hsf.1, ihb hsf.2⟩
    | _ => trivial
  | left v_a _ ih => cases v_m with | left v_m _ => exact ih hsf | _ => trivial
  | right v_a _ ih => cases v_m with | right v_m _ => exact ih hsf | _ => trivial
  | borrowMut _ v_a ih => cases v_m with | borrowMut _ v_m => exact ih hsf | _ => trivial
  | loanShr _ v_a ih => cases v_m with | loanShr _ v_m => exact ih hsf | _ => trivial
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    cases v_m <;> trivial

theorem ValSymRho.mono_lookup {ρ ρ' : HLLCEnv} {v_m v_a : Val}
    (hs : ValSymRho ρ v_m v_a)
    (hlk : ∀ σ, v_a.containsSym σ = Bool.true → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) :
    ValSymRho ρ' v_m v_a := by
  induction v_a generalizing v_m with
  | sym σ _ => cases v_m <;> exact (hlk σ (by simp [Val.containsSym])).trans hs
  | pair a_a b_a iha ihb =>
    cases v_m with
    | pair a_m b_m =>
      exact ⟨iha hs.1 (fun σ h => hlk σ (by simp [Val.containsSym, h])),
             ihb hs.2 (fun σ h => hlk σ (by simp [Val.containsSym, h]))⟩
    | _ => trivial
  | left _ _ ih => cases v_m with | left _ _ => exact ih hs hlk | _ => trivial
  | right _ _ ih => cases v_m with | right _ _ => exact ih hs hlk | _ => trivial
  | borrowMut _ _ ih => cases v_m with | borrowMut _ _ => exact ih hs hlk | _ => trivial
  | loanShr _ _ ih => cases v_m with | loanShr _ _ => exact ih hs hlk | _ => trivial
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    cases v_m <;> trivial

private theorem forall₂_mem_imp {α β : Type _} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (himp : ∀ x y, x ∈ xs → y ∈ ys → R x y → S x y) :
    List.Forall₂ S xs ys := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih =>
    exact .cons (himp _ _ List.mem_cons_self List.mem_cons_self hr)
      (ih fun x y hx hy => himp x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy))

theorem StateSymRho.mono_lookup {ρ ρ' : HLLCEnv} {Ω_m Ω_a : State}
    (hs : StateSymRho ρ Ω_m Ω_a)
    (hlk : ∀ σ, ¬ Ω_a.FreshSym σ → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ)) :
    StateSymRho ρ' Ω_m Ω_a where
  env_rel id v_m v_a hgm hga :=
    (hs.env_rel id v_m v_a hgm hga).mono_lookup fun σ hc =>
      hlk σ fun hf => hf (.inl ⟨id, v_a, hga, hc⟩)
  abs_rel := forall₂_mem_imp hs.abs_rel fun _ A_a _ hAa hAr =>
    forall₂_mem_imp hAr fun _ w_a _ hwa hwr =>
      hwr.mono_lookup fun σ hc =>
        hlk σ fun hf => hf (.inr ⟨A_a, hAa, List.any_eq_true.mpr ⟨w_a, hwa, hc⟩⟩)

theorem StateSymRho.refl_of_isConcrete (ρ : HLLCEnv) {Ω : State} (hc : Ω.isConcrete) :
    StateSymRho ρ Ω Ω where
  env_rel id _ v_a _ hga := ValSymRho.of_isSymFree ρ (Val.isSymFree_of_isConcrete (hc.2 id v_a hga))
  abs_rel := by rw [hc.1]; exact .nil

theorem StateSymRho.findAbs?_of_both {ρ : HLLCEnv} {Ω_m Ω_a : State}
    (hc : StateCoarsen Ω_m Ω_a) (hs : StateSymRho ρ Ω_m Ω_a) {absId : AbsId} {A_m A_a : RegionAbs}
    (hfm : Ω_m.findAbs? absId = some A_m) (hfa : Ω_a.findAbs? absId = some A_a) :
    AbsSymRho ρ A_m A_a := by
  rcases Ω_m with ⟨_, abs_m⟩; rcases Ω_a with ⟨_, abs_a⟩
  have hc_abs : List.Forall₂ AbsCoarsen abs_m abs_a := hc.abs_rel
  have hs_abs : List.Forall₂ (AbsSymRho ρ) abs_m abs_a := hs.abs_rel
  clear hc hs; unfold State.findAbs? at hfm hfa; dsimp only at hfm hfa
  induction hc_abs generalizing A_m A_a with
  | nil => simp at hfm
  | @cons B_m B_a _ _ hBc _ ih =>
    cases hs_abs with
    | cons hBs hs_tl =>
      simp only [List.find?_cons, hBc.absId_eq] at hfm hfa
      cases hEq : B_a.absId == absId <;> simp only [hEq] at hfm hfa
      · exact ih hfm hfa hs_tl
      · injection hfm with hm; injection hfa with ha; subst hm ha; exact hBs

private theorem forall₂_getElem?_of_both {α β : Type _} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {idx : Nat} {x : α} {y : β}
    (hx : xs[idx]? = some x) (hy : ys[idx]? = some y) : R x y := by
  induction h generalizing idx with
  | nil => simp at hx
  | cons hr _ ih =>
    cases idx with
    | zero => injection hx with hx'; injection hy with hy'; subst hx' hy'; exact hr
    | succ i => exact ih hx hy

theorem StateSymRho.lookup_of_both {ρ : HLLCEnv} {Ω_m Ω_a : State}
    (hc : StateCoarsen Ω_m Ω_a) (hs : StateSymRho ρ Ω_m Ω_a) {h : Hole} {v_m v_a : Val}
    (hlm : Ω_m.lookup h = some v_m) (hla : Ω_a.lookup h = some v_a) :
    ValSymRho ρ v_m v_a := by
  induction h generalizing v_m v_a with
  | id id => exact hs.env_rel id v_m v_a hlm hla
  | abs absId idx =>
    simp only [State.lookup] at hlm hla
    cases hfm : Ω_m.findAbs? absId <;> simp only [hfm, reduceCtorEq] at hlm
    cases hfa : Ω_a.findAbs? absId <;> simp only [hfa, reduceCtorEq] at hla
    exact forall₂_getElem?_of_both (hs.findAbs?_of_both hc hfm hfa) hlm hla
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlm hla
    · split at hlm <;> try contradiction
      rename_i _ _ hm_eq; split at hla <;> try contradiction
      rename_i _ _ ha_eq; have h0 := ih hm_eq ha_eq; cases hlm; cases hla; exact h0.1
    · split at hlm <;> try contradiction
      rename_i _ _ hm_eq; split at hla <;> try contradiction
      rename_i _ _ ha_eq; have h0 := ih hm_eq ha_eq; cases hlm; cases hla; exact h0.2
    · split at hlm <;> try contradiction
      rename_i _ _ hm_eq; split at hla <;> try contradiction
      rename_i _ _ ha_eq; have h0 := ih hm_eq ha_eq; cases hlm; cases hla; exact h0
    · split at hlm <;> try contradiction
      rename_i _ _ hm_eq; split at hla <;> try contradiction
      rename_i _ _ ha_eq; have h0 := ih hm_eq ha_eq; cases hlm; cases hla; exact h0
    · split at hlm <;> try contradiction
      rename_i _ _ hm_eq; split at hla <;> try contradiction
      rename_i _ _ ha_eq; have h0 := ih hm_eq ha_eq; cases hlm; cases hla; exact h0
    · split at hlm <;> try contradiction
      rename_i _ _ hm_eq; split at hla <;> try contradiction
      rename_i _ _ ha_eq; have h0 := ih hm_eq ha_eq; cases hlm; cases hla; exact h0

theorem StateSymRho.set {ρ : HLLCEnv} {Ω_m Ω_a : State} (hs : StateSymRho ρ Ω_m Ω_a)
    (id : Ident) {w_m w_a : Val} (hw : ValSymRho ρ w_m w_a) :
    StateSymRho ρ (Ω_m.set id w_m) (Ω_a.set id w_a) where
  env_rel id' v_m v_a hgm hga := by
    by_cases h : id' = id
    · subst h; rw [State.set_self] at hgm hga; cases hgm; cases hga; exact hw
    · rw [State.set_ne _ _ h] at hgm hga; exact hs.env_rel id' v_m v_a hgm hga
  abs_rel := hs.abs_rel

theorem StateSymRho.erase {ρ : HLLCEnv} {Ω_m Ω_a : State} (hs : StateSymRho ρ Ω_m Ω_a) (id : Ident) :
    StateSymRho ρ (Ω_m.erase id) (Ω_a.erase id) where
  env_rel id' v_m v_a hgm hga := by
    by_cases h : id' = id
    · subst h; simp [State.erase_apply] at hgm
    · simp only [State.erase_apply, beq_false_of_ne h] at hgm hga; exact hs.env_rel id' v_m v_a hgm hga
  abs_rel := hs.abs_rel

theorem StateSymRho.pushAbs {ρ : HLLCEnv} {Ω_m Ω_a : State} (hs : StateSymRho ρ Ω_m Ω_a)
    {A_m A_a : RegionAbs} (hA : AbsSymRho ρ A_m A_a) :
    StateSymRho ρ (Ω_m.pushAbs A_m) (Ω_a.pushAbs A_a) :=
  ⟨hs.env_rel, hs.abs_rel.append (.cons hA .nil)⟩

theorem StateSymRho.pushAbsList {ρ : HLLCEnv} {Ω_m Ω_a : State} (hs : StateSymRho ρ Ω_m Ω_a)
    {As_m As_a : List RegionAbs} (hAs : List.Forall₂ (AbsSymRho ρ) As_m As_a) :
    StateSymRho ρ (Ω_m.pushAbsList As_m) (Ω_a.pushAbsList As_a) :=
  ⟨hs.env_rel, hs.abs_rel.append hAs⟩

theorem StateSymRho.removeAbs {ρ : HLLCEnv} {Ω_m Ω_a : State}
    (hc : StateCoarsen Ω_m Ω_a) (hs : StateSymRho ρ Ω_m Ω_a) (absId : AbsId) :
    StateSymRho ρ (Ω_m.removeAbs absId) (Ω_a.removeAbs absId) where
  env_rel := hs.env_rel
  abs_rel := by
    rcases Ω_m with ⟨_, abs_m⟩; rcases Ω_a with ⟨_, abs_a⟩
    have hc_abs : List.Forall₂ AbsCoarsen abs_m abs_a := hc.abs_rel
    have hs_abs : List.Forall₂ (AbsSymRho ρ) abs_m abs_a := hs.abs_rel
    clear hc hs; simp only [State.removeAbs]
    induction hc_abs with
    | nil => cases hs_abs; exact .nil
    | cons hBc _ ih =>
      cases hs_abs with
      | cons hBs hs_tl =>
        rw [List.filter_cons, List.filter_cons, hBc.absId_eq]
        cases _ : _ != absId
        · exact ih hs_tl
        · exact .cons hBs (ih hs_tl)

theorem StateSymRho.updateAbsVals {ρ : HLLCEnv} {Ω_m Ω_a : State}
    (hc : StateCoarsen Ω_m Ω_a) (hs : StateSymRho ρ Ω_m Ω_a)
    (absId : AbsId) {vals_m vals_a : List Val} (hvals : List.Forall₂ (ValSymRho ρ) vals_m vals_a) :
    StateSymRho ρ (Ω_m.updateAbsVals absId vals_m) (Ω_a.updateAbsVals absId vals_a) where
  env_rel := hs.env_rel
  abs_rel := by
    rcases Ω_m with ⟨_, abs_m⟩; rcases Ω_a with ⟨_, abs_a⟩
    have hc_abs : List.Forall₂ AbsCoarsen abs_m abs_a := hc.abs_rel
    have hs_abs : List.Forall₂ (AbsSymRho ρ) abs_m abs_a := hs.abs_rel
    clear hc hs; simp only [State.updateAbsVals]
    induction hc_abs with
    | nil => cases hs_abs; exact .nil
    | cons hBc _ ih =>
      cases hs_abs with
      | cons hBs hs_tl =>
        simp only [List.map_cons, hBc.absId_eq]
        cases _ : _ == absId
        · exact .cons hBs (ih hs_tl)
        · exact .cons hvals (ih hs_tl)

private theorem forall₂_set {α β : Type _} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (idx : Nat) {x : α} {y : β} (hr : R x y) :
    List.Forall₂ R (xs.set idx x) (ys.set idx y) := by
  induction h generalizing idx with
  | nil => exact .nil
  | cons hd tl ih =>
    cases idx with
    | zero => exact .cons hr tl
    | succ i => exact .cons hd (ih i)

theorem StateSymRho.update {ρ : HLLCEnv} {Ω_m Ω_a Ω'_m Ω'_a : State} {h : Hole} {w_m w_a : Val}
    (hc : StateCoarsen Ω_m Ω_a) (hs : StateSymRho ρ Ω_m Ω_a)
    (hupd_m : Ω_m.update h w_m = some Ω'_m) (hupd_a : Ω_a.update h w_a = some Ω'_a)
    (hw : ValSymRho ρ w_m w_a) :
    StateSymRho ρ Ω'_m Ω'_a := by
  induction h generalizing w_m w_a Ω'_m Ω'_a with
  | id id =>
    simp only [State.update, Option.some.injEq] at hupd_m hupd_a
    subst hupd_m hupd_a; exact hs.set id hw
  | abs absId idx =>
    simp only [State.update] at hupd_m hupd_a
    cases hfm : Ω_m.findAbs? absId <;> simp only [hfm, reduceCtorEq] at hupd_m
    cases hfa : Ω_a.findAbs? absId <;> simp only [hfa, reduceCtorEq] at hupd_a
    split at hupd_m <;> try contradiction
    split at hupd_a <;> try contradiction
    injection hupd_m with hm; injection hupd_a with ha; subst hm ha
    exact hs.updateAbsVals hc absId (forall₂_set (hs.findAbs?_of_both hc hfm hfa) idx hw)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd_m hupd_a
    · split at hupd_m <;> try contradiction
      rename_i _ _ hm_eq
      split at hupd_a <;> try contradiction
      rename_i _ _ ha_eq; exact ih hupd_m hupd_a ⟨hw, (hs.lookup_of_both hc hm_eq ha_eq).2⟩
    · split at hupd_m <;> try contradiction
      rename_i _ _ hm_eq
      split at hupd_a <;> try contradiction
      rename_i _ _ ha_eq; exact ih hupd_m hupd_a ⟨(hs.lookup_of_both hc hm_eq ha_eq).1, hw⟩
    · (split at hupd_m <;> try contradiction); (split at hupd_a <;> try contradiction)
      exact ih hupd_m hupd_a hw
    · (split at hupd_m <;> try contradiction); (split at hupd_a <;> try contradiction)
      exact ih hupd_m hupd_a hw
    · (split at hupd_m <;> try contradiction); (split at hupd_a <;> try contradiction)
      exact ih hupd_m hupd_a hw
    · (split at hupd_m <;> try contradiction); (split at hupd_a <;> try contradiction)
      exact ih hupd_m hupd_a hw

private theorem evalPlainSymFree_substLoan {v : Val} (ℓ₁ ℓ₀ : Loan) :
    (v.substLoan ℓ₁ ℓ₀).evalPlainSymFree = v.evalPlainSymFree := by
  induction v <;> simp_all [Val.substLoan, Val.evalPlainSymFree, Val.ty]

theorem ValSymRho.substLoan {ρ : HLLCEnv} {v_m v_a : Val} (hs : ValSymRho ρ v_m v_a) (ℓ₁ ℓ₀ : Loan) :
    ValSymRho ρ (v_m.substLoan ℓ₁ ℓ₀) (v_a.substLoan ℓ₁ ℓ₀) := by
  induction v_a generalizing v_m with
  | sym σ τ =>
    have heq := evalPlainSymFree_substLoan (v := v_m) ℓ₁ ℓ₀
    have hs_eq : ρ.lookup? (symVar σ) = some v_m.evalPlainSymFree := by cases v_m <;> exact hs
    rw [← heq] at hs_eq
    generalize v_m.substLoan ℓ₁ ℓ₀ = w_m at hs_eq ⊢
    cases w_m <;> exact hs_eq
  | pair _ _ iha ihb =>
    cases v_m <;> first | exact ⟨iha hs.1, ihb hs.2⟩ | (dsimp [Val.substLoan]; split <;> trivial) | trivial
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    cases v_m <;> first | exact ih hs | (dsimp [Val.substLoan]; split <;> trivial) | trivial
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    cases v_m <;> (dsimp [Val.substLoan]; try split) <;> trivial

theorem StateSymRho.substLoan {ρ : HLLCEnv} {Ω_m Ω_a : State}
    (hs : StateSymRho ρ Ω_m Ω_a) (ℓ₁ ℓ₀ : Loan) :
    StateSymRho ρ (Ω_m.substLoan ℓ₁ ℓ₀) (Ω_a.substLoan ℓ₁ ℓ₀) where
  env_rel id v_m v_a hgm hga := by
    simp only [State.substLoan_apply, Option.map_eq_some_iff] at hgm hga
    obtain ⟨u_m, hum, rfl⟩ := hgm; obtain ⟨u_a, hua, rfl⟩ := hga
    exact (hs.env_rel id u_m u_a hum hua).substLoan ℓ₁ ℓ₀
  abs_rel := by
    rcases Ω_m with ⟨_, abs_m⟩; rcases Ω_a with ⟨_, abs_a⟩
    have hs_abs : List.Forall₂ (AbsSymRho ρ) abs_m abs_a := hs.abs_rel
    clear hs; simp only [State.substLoan]
    induction hs_abs with
    | nil => exact .nil
    | @cons A_m A_a _ _ hBs _ ih =>
      refine .cons ?_ ih
      rcases A_m with ⟨_, _, vm⟩; rcases A_a with ⟨_, _, va⟩
      change List.Forall₂ (ValSymRho ρ) vm va at hBs
      change List.Forall₂ (ValSymRho ρ) (vm.map (Val.substLoan ℓ₁ ℓ₀)) (va.map (Val.substLoan ℓ₁ ℓ₀))
      induction hBs with
      | nil => exact .nil
      | cons hw _ ihw => exact .cons (hw.substLoan ℓ₁ ℓ₀) ihw

theorem RewriteBorrowShr.lift_coarsen_symRho {ρ : HLLCEnv} {ℓ₀ ℓ₁ : Loan} {Ω₁_m Ω₁_a Ω₂_a : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁_a Ω₂_a) (hc₁ : StateCoarsen Ω₁_m Ω₁_a) (hs₁ : StateSymRho ρ Ω₁_m Ω₁_a) :
    ∃ Ω₂_m, RewriteBorrowShr ℓ₀ ℓ₁ Ω₁_m Ω₂_m ∧ StateCoarsen Ω₂_m Ω₂_a ∧ StateSymRho ρ Ω₂_m Ω₂_a := by
  induction hrew with
  | refl => exact ⟨Ω₁_m, .refl Ω₁_m, hc₁, hs₁⟩
  | step _ hlook hupd huniq ih =>
    obtain ⟨Ω_mm, hrew_m, hc_m, hs_m⟩ := ih
    obtain ⟨_, hlook_m, huvc⟩ := hc_m.lookup_of_right hlook
    cases huvc with
    | borrowShr _ _ =>
      obtain ⟨Ω'_m, hupd_m, hc'_m⟩ := hc_m.update_of_right hupd (.borrowShr ℓ₁ _)
      exact ⟨Ω'_m, .step hrew_m hlook_m hupd_m ((hc_m.uniqueAbsIn_iff _).mpr huniq),
        hc'_m, hs_m.update hc_m hupd_m hupd trivial⟩

theorem RewriteBorrowShrRes.lift_coarsen_symRho {ρ : HLLCEnv} {ℓ₀ ℓ₁ : Loan} {Ω₁_m Ω₁_a Ω₂_a : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁_a Ω₂_a) (hc₁ : StateCoarsen Ω₁_m Ω₁_a) (hs₁ : StateSymRho ρ Ω₁_m Ω₁_a) :
    ∃ Ω₂_m, RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁_m Ω₂_m ∧ StateCoarsen Ω₂_m Ω₂_a ∧ StateSymRho ρ Ω₂_m Ω₂_a := by
  induction hrew with
  | refl => exact ⟨Ω₁_m, .refl Ω₁_m, hc₁, hs₁⟩
  | stepShr _ hlook hupd huniq ih =>
    obtain ⟨Ω_mm, hrew_m, hc_m, hs_m⟩ := ih
    obtain ⟨_, hlook_m, huvc⟩ := hc_m.lookup_of_right hlook
    cases huvc with
    | borrowShr _ _ =>
      obtain ⟨Ω'_m, hupd_m, hc'_m⟩ := hc_m.update_of_right hupd (.borrowShr ℓ₁ _)
      exact ⟨Ω'_m, .stepShr hrew_m hlook_m hupd_m ((hc_m.uniqueAbsIn_iff _).mpr huniq),
        hc'_m, hs_m.update hc_m hupd_m hupd trivial⟩
  | stepRes _ hlook hupd huniq ih =>
    obtain ⟨Ω_mm, hrew_m, hc_m, hs_m⟩ := ih
    obtain ⟨_, hlook_m, huvc⟩ := hc_m.lookup_of_right hlook
    cases huvc with
    | borrowRes _ _ =>
      obtain ⟨Ω'_m, hupd_m, hc'_m⟩ := hc_m.update_of_right hupd (.borrowRes ℓ₁ _)
      exact ⟨Ω'_m, .stepRes hrew_m hlook_m hupd_m ((hc_m.uniqueAbsIn_iff _).mpr huniq),
        hc'_m, hs_m.update hc_m hupd_m hupd trivial⟩

theorem RewriteBorrowShrList.lift_coarsen_symRho {ρ : HLLCEnv} {splits : List (Loan × Loan)} {Ω₁_m Ω₁_a Ω₂_a : State}
    (hrew : RewriteBorrowShrList splits Ω₁_a Ω₂_a) (hc₁ : StateCoarsen Ω₁_m Ω₁_a) (hs₁ : StateSymRho ρ Ω₁_m Ω₁_a) :
    ∃ Ω₂_m, RewriteBorrowShrList splits Ω₁_m Ω₂_m ∧ StateCoarsen Ω₂_m Ω₂_a ∧ StateSymRho ρ Ω₂_m Ω₂_a := by
  induction hrew generalizing Ω₁_m with
  | nil => exact ⟨Ω₁_m, .nil Ω₁_m, hc₁, hs₁⟩
  | cons hhead _ ih =>
    obtain ⟨Ω_mid_m, hhead_m, hc_mid, hs_mid⟩ := hhead.lift_coarsen_symRho hc₁ hs₁
    obtain ⟨Ω₂_m, htail_m, hc₂, hs₂⟩ := ih hc_mid hs_mid
    exact ⟨Ω₂_m, .cons hhead_m htail_m, hc₂, hs₂⟩

structure EnvStateCoarsen (S_m S_a : EnvState) : Prop where
  wf_m : S_m.WF
  wf_a : S_a.WF
  coarsen : StateCoarsen S_m.Ω S_a.Ω
  sym_ρ : StateSymRho S_a.ρ S_m.Ω S_a.Ω
  abs_ρ : ∀ A ∈ S_a.Ω.abs, ∃ x₀ b₀ x₁ b₁,
    S_m.ρ.lookup? (backVar A.absId) = some (.lam x₀ b₀) ∧
    S_a.ρ.lookup? (backVar A.absId) = some (.lam x₁ b₁) ∧
    ClosureEquiv (.lam x₀ b₀) (.lam x₁ b₁)

@[simp]
theorem ValSymRho.sym_iff {ρ : HLLCEnv} {v_m : Val} {σ : SymId} {τ : Ty} :
    ValSymRho ρ v_m (.sym σ τ) ↔ ρ.lookup? (symVar σ) = some v_m.evalPlainSymFree := by
  cases v_m <;> rfl

theorem EnvStateCoarsen.refl_of_isConcrete {S : EnvState}
    (hconc : S.isConcrete) (hwf : S.WF) : EnvStateCoarsen S S where
  wf_m := hwf
  wf_a := hwf
  coarsen := StateCoarsen.refl_of_isConcrete hconc
  sym_ρ := StateSymRho.refl_of_isConcrete S.ρ hconc
  abs_ρ A hA := by rw [hconc.1] at hA; simp at hA

private theorem findSharedLoan?_eq_none_of_isPlainVal {v : Val} (hp : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.findSharedLoan? ℓ = none := by
  induction v with
  | lit _ | sym _ _ => rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    simp [Val.findSharedLoan?, ih₀ hp.1, ih₁ hp.2]
  | left v _ ih | right v _ ih => exact ih hp
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

private theorem ValCoarsen.findSharedLoan?_none_iff {z_m z_a : Val}
    (hzc : ValCoarsen z_m z_a) (ℓ : Loan) :
    z_m.findSharedLoan? ℓ = none ↔ z_a.findSharedLoan? ℓ = none := by
  induction hzc with
  | toSym hp _ _ _ => simp [findSharedLoan?_eq_none_of_isPlainVal hp ℓ, Val.findSharedLoan?]
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.findSharedLoan?]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih
  | loanShr ℓ' _ ih =>
    simp only [Val.findSharedLoan?]
    split <;> simp [ih]
  | @pair a_m a_a b_m b_a _ _ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?]
    cases hma : a_m.findSharedLoan? ℓ <;> cases haa : a_a.findSharedLoan? ℓ
    · exact ih₁
    · cases (ih₀.mp hma).symm.trans haa
    · cases (ih₀.mpr haa).symm.trans hma
    · simp

theorem findSharedLoan?_lift_coarsen_symRho {ρ : HLLCEnv} {z_m z_a w_a : Val} {ℓ : Loan}
    (hzc : ValCoarsen z_m z_a) (hzs : ValSymRho ρ z_m z_a)
    (hf : z_a.findSharedLoan? ℓ = some w_a) :
    ∃ w_m, z_m.findSharedLoan? ℓ = some w_m ∧ ValCoarsen w_m w_a ∧ ValSymRho ρ w_m w_a := by
  induction hzc generalizing w_a with
  | toSym _ _ _ _ => simp [Val.findSharedLoan?] at hf
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih hzs hf
  | loanShr ℓ' hvc ih =>
    simp only [Val.findSharedLoan?] at hf ⊢
    by_cases hℓ : ℓ' == ℓ
    · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hf ⊢
      subst hf; exact ⟨_, rfl, hvc, hzs⟩
    · simp only [hℓ, Bool.false_eq_true, ↓reduceIte] at hf ⊢
      exact ih hzs hf
  | @pair a_m a_a b_m b_a h₀ _ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?] at hf ⊢
    cases hfa : a_a.findSharedLoan? ℓ with
    | some w₀ =>
      rw [hfa] at hf; injection hf with hEq; subst hEq
      obtain ⟨w₀_m, hfm, hc₀, hs₀⟩ := ih₀ hzs.1 hfa
      rw [hfm]; exact ⟨w₀_m, rfl, hc₀, hs₀⟩
    | none =>
      rw [hfa] at hf
      rw [(h₀.findSharedLoan?_none_iff ℓ).mpr hfa]
      exact ih₁ hzs.2 hf

private theorem list_forall₂_mem_of_right₂ {α β : Type _} {R₁ R₂ : α → β → Prop}
    {xs : List α} {ys : List β}
    (h₁ : List.Forall₂ R₁ xs ys) (h₂ : List.Forall₂ R₂ xs ys) {y : β} (hy : y ∈ ys) :
    ∃ x ∈ xs, R₁ x y ∧ R₂ x y := by
  induction h₁ with
  | nil => cases hy
  | cons hr₁ _ ih =>
    cases h₂ with
    | cons hr₂ htl₂ =>
      cases hy with
      | head _ => exact ⟨_, .head _, hr₁, hr₂⟩
      | tail _ hmem =>
        obtain ⟨x, hx, g₁, g₂⟩ := ih htl₂ hmem
        exact ⟨x, .tail _ hx, g₁, g₂⟩

theorem EnvStateCoarsen.findSharedLoanVal?_of_right {S_m S_a : EnvState}
    (hc : EnvStateCoarsen S_m S_a) {ℓ : Loan} {w_a : Val}
    (hf : S_a.Ω.findSharedLoanVal? ℓ = some w_a) :
    ∃ w_m, S_m.Ω.findSharedLoanVal? ℓ = some w_m ∧ ValCoarsen w_m w_a ∧ ValSymRho S_a.ρ w_m w_a := by
  rcases (State.findSharedLoanVal?_eq_some_iff (hc.wf_a.uniqueLoanShr ℓ)).mp hf with
    ⟨id, z_a, hid_a, hz_a⟩ | ⟨A_a, hA_a, z_a, hz_mem, hz_a⟩
  · obtain ⟨z_m, hid_m, hzc⟩ := hc.coarsen.get_of_right hid_a
    have hzs := hc.sym_ρ.env_rel id z_m z_a hid_m hid_a
    obtain ⟨w_m, hz_m, hwc, hws⟩ := findSharedLoan?_lift_coarsen_symRho hzc hzs hz_a
    exact ⟨w_m, (State.findSharedLoanVal?_eq_some_iff (hc.wf_m.uniqueLoanShr ℓ)).mpr
      (.inl ⟨id, z_m, hid_m, hz_m⟩), hwc, hws⟩
  · obtain ⟨A_m, hA_m, hAc, hAs⟩ :=
      list_forall₂_mem_of_right₂ hc.coarsen.abs_rel hc.sym_ρ.abs_rel hA_a
    obtain ⟨z_m, hz_m_mem, hzc, hzs⟩ :=
      list_forall₂_mem_of_right₂ hAc.vals_rel hAs hz_mem
    obtain ⟨w_m, hz_m, hwc, hws⟩ := findSharedLoan?_lift_coarsen_symRho hzc hzs hz_a
    exact ⟨w_m, (State.findSharedLoanVal?_eq_some_iff (hc.wf_m.uniqueLoanShr ℓ)).mpr
      (.inr ⟨A_m, hA_m, z_m, hz_m_mem, hz_m⟩), hwc, hws⟩

theorem EnvStateCoarsen.evalVal_of_right {S_m S_a : EnvState}
    (hc : EnvStateCoarsen S_m S_a) {v_m v_a : Val} {hv : HLLC.Val}
    (hvc : ValCoarsen v_m v_a) (hvs : ValSymRho S_a.ρ v_m v_a)
    (heval : EvalVal S_a.Ω S_a.ρ v_a (some hv)) :
    EvalVal S_m.Ω S_m.ρ v_m (some hv) := by
  generalize hout : (some hv : Option HLLC.Val) = out at heval
  induction heval generalizing v_m hv with
  | lit l =>
    simp only [Option.some.injEq] at hout; subst hout
    cases hvc; exact .lit l
  | sym σ τ =>
    cases hvc with
    | toSym hp hsf _ _ =>
      have hl := ValSymRho.sym_iff.mp hvs
      rw [hl] at hout ⊢
      simp only [Option.some.injEq] at hout; subst hout
      exact Val.evalVal_of_plain_symFree S_m.Ω S_m.ρ hp hsf
  | @pair _ _ hv₀? hv₁? _ _ ih₀ ih₁ =>
    cases hv₀? with
    | none => simp [pairHLLCOpt] at hout
    | some a =>
      cases hv₁? with
      | none => simp [pairHLLCOpt] at hout
      | some b =>
        simp only [pairHLLCOpt_some_some, Option.some.injEq] at hout; subst hout
        cases hvc with
        | pair g₀ g₁ => exact .pair (ih₀ g₀ hvs.1 rfl) (ih₁ g₁ hvs.2 rfl)
  | @left _ τ hv? _ ih =>
    cases hv? with
    | none => simp at hout
    | some a =>
      simp only [Option.map_some, Option.some.injEq] at hout; subst hout
      cases hvc with | left _ g => exact .left τ (ih g hvs rfl)
  | @right _ τ hv? _ ih =>
    cases hv? with
    | none => simp at hout
    | some a =>
      simp only [Option.map_some, Option.some.injEq] at hout; subst hout
      cases hvc with | right _ g => exact .right τ (ih g hvs rfl)
  | borrowMut ℓ _ ih =>
    cases hvc with | borrowMut _ g => exact .borrowMut ℓ (ih g hvs hout)
  | loanShr ℓ _ ih =>
    cases hvc with | loanShr _ g => exact .loanShr ℓ (ih g hvs hout)
  | borrowShr τ hfind _ ih =>
    cases hvc with
    | borrowShr _ _ =>
      obtain ⟨w_m, hfind_m, hwc, hws⟩ := hc.findSharedLoanVal?_of_right hfind
      exact .borrowShr τ hfind_m (ih hwc hws hout)
  | borrowRes τ hfind _ ih =>
    cases hvc with
    | borrowRes _ _ =>
      obtain ⟨w_m, hfind_m, hwc, hws⟩ := hc.findSharedLoanVal?_of_right hfind
      exact .borrowRes τ hfind_m (ih hwc hws hout)
  | bot _ | loanMut _ _ | ignored _ => cases hout

theorem EnvStateCoarsen.valLiveAgree_of_evalValWithPrev {S_m S_a : EnvState}
    (hc : EnvStateCoarsen S_m S_a) {v_m v_a : Val} {hv_m hv_a : HLLC.Val}
    (hvc : ValCoarsen v_m v_a) (hvs : ValSymRho S_a.ρ v_m v_a)
    (hm : EvalValWithPrev S_m.Ω S_m.ρ v_m (some hv_m) (some hv_m))
    (ha : EvalValWithPrev S_a.Ω S_a.ρ v_a (some hv_a) (some hv_a)) :
    ValLiveAgree v_a hv_m hv_a := by
  induction hvc generalizing hv_m hv_a with
  | @toSym _ σ τ hp hsf _ _ =>
    have hm' := Val.evalValWithPrev_of_plain_symFree S_m.Ω S_m.ρ (some hv_m) hp hsf
    have hEq_m : hv_m = _ := Option.some.inj (hm.det hm')
    generalize hout : (some hv_a : Option HLLC.Val) = out at ha
    cases ha with
    | sym _ _ _ =>
      have hl := ValSymRho.sym_iff.mp hvs
      rw [hl, Option.some.injEq] at hout
      rw [hEq_m, hout]; exact .sym σ τ _
  | lit l =>
    generalize hout_m : (some hv_m : Option HLLC.Val) = out_m at hm
    generalize hout_a : (some hv_a : Option HLLC.Val) = out_a at ha
    cases hm; cases ha
    simp only [Option.some.injEq] at hout_m hout_a
    subst hout_m hout_a; exact .lit l _
  | bot τ => exact .bot τ hv_m hv_a
  | loanMut ℓ τ => exact .loanMut ℓ τ hv_m hv_a
  | ignored _ =>
    generalize hout_a : (some hv_a : Option HLLC.Val) = out_a at ha
    cases ha; cases hout_a
  | borrowShr ℓ τ =>
    generalize hout_m : (some hv_m : Option HLLC.Val) = out_m at hm
    generalize hout_a : (some hv_a : Option HLLC.Val) = out_a at ha
    cases hm with
    | borrowShr _ _ hfind_m hev_m =>
      cases ha with
      | borrowShr _ _ hfind_a hev_a =>
        subst hout_m hout_a
        obtain ⟨w_m, hfind_m', hwc, hws⟩ := hc.findSharedLoanVal?_of_right hfind_a
        rw [hfind_m] at hfind_m'; cases hfind_m'
        have hev_m' := hc.evalVal_of_right hwc hws hev_a
        cases hev_m.det hev_m'
        exact .borrowShr ℓ τ hv_m
  | borrowRes ℓ τ =>
    generalize hout_m : (some hv_m : Option HLLC.Val) = out_m at hm
    generalize hout_a : (some hv_a : Option HLLC.Val) = out_a at ha
    cases hm with
    | borrowRes _ _ hfind_m hev_m =>
      cases ha with
      | borrowRes _ _ hfind_a hev_a =>
        subst hout_m hout_a
        obtain ⟨w_m, hfind_m', hwc, hws⟩ := hc.findSharedLoanVal?_of_right hfind_a
        rw [hfind_m] at hfind_m'; cases hfind_m'
        have hev_m' := hc.evalVal_of_right hwc hws hev_a
        cases hev_m.det hev_m'
        exact .borrowRes ℓ τ hv_m
  | pair _ _ ih₀ ih₁ =>
    generalize hout_m : (some hv_m : Option HLLC.Val) = out_m at hm
    generalize hout_a : (some hv_a : Option HLLC.Val) = out_a at ha
    cases hm with
    | @pair _ _ _ m₀? m₁? hm₀ hm₁ =>
      cases ha with
      | @pair _ _ _ a₀? a₁? ha₀ ha₁ =>
        cases m₀? <;> cases m₁? <;> simp [pairHLLCOpt] at hout_m
        cases a₀? <;> cases a₁? <;> simp [pairHLLCOpt] at hout_a
        subst hout_m hout_a
        exact .pair (ih₀ hvs.1 hm₀ ha₀) (ih₁ hvs.2 hm₁ ha₁)
  | left τ _ ih =>
    generalize hout_m : (some hv_m : Option HLLC.Val) = out_m at hm
    generalize hout_a : (some hv_a : Option HLLC.Val) = out_a at ha
    cases hm with
    | @left _ _ _ m? hm₀ =>
      cases ha with
      | @left _ _ _ a? ha₀ =>
        cases m? <;> simp at hout_m
        cases a? <;> simp at hout_a
        subst hout_m hout_a
        exact .left τ (ih hvs hm₀ ha₀)
  | right τ _ ih =>
    generalize hout_m : (some hv_m : Option HLLC.Val) = out_m at hm
    generalize hout_a : (some hv_a : Option HLLC.Val) = out_a at ha
    cases hm with
    | @right _ _ _ m? hm₀ =>
      cases ha with
      | @right _ _ _ a? ha₀ =>
        cases m? <;> simp at hout_m
        cases a? <;> simp at hout_a
        subst hout_m hout_a
        exact .right τ (ih hvs hm₀ ha₀)
  | borrowMut ℓ _ ih =>
    cases hm with | borrowMut _ hm₀ => cases ha with | borrowMut _ ha₀ => exact .borrowMut ℓ (ih hvs hm₀ ha₀)
  | loanShr ℓ _ ih =>
    cases hm with | loanShr _ hm₀ => cases ha with | loanShr _ ha₀ => exact .loanShr ℓ (ih hvs hm₀ ha₀)

private theorem activeLoansMut_eq_nil_of_isPlainVal {v : Val} (hp : v.isPlainVal = Bool.true) :
    v.activeLoansMut = [] ∧ v.activeBorrowsMut = [] := by
  induction v <;> simp_all [Val.isPlainVal, Val.activeLoansMut, Val.activeBorrowsMut]

private theorem ValCoarsen.activeLoansBorrows_eq {v_m v_a : Val} (hvc : ValCoarsen v_m v_a) :
    v_m.activeLoansMut = v_a.activeLoansMut ∧
    v_m.activeLoansMutTyped = v_a.activeLoansMutTyped ∧
    v_m.activeBorrowsMutTyped = v_a.activeBorrowsMutTyped ∧
    v_m.activeBorrowsMut.length = v_a.activeBorrowsMut.length := by
  induction hvc with
  | toSym hp _ _ _ =>
    obtain ⟨hl, hb⟩ := activeLoansMut_eq_nil_of_isPlainVal hp
    obtain ⟨hlt, hbt⟩ := activeLoansBorrows_eq_nil_of_isPlainVal hp
    simp [hl, hb, hlt, hbt, Val.activeLoansMut, Val.activeLoansMutTyped, Val.activeBorrowsMutTyped, Val.activeBorrowsMut]
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.activeLoansMut, Val.activeLoansMutTyped, Val.activeBorrowsMutTyped, Val.activeBorrowsMut]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih
  | borrowMut ℓ hc ih =>
    exact ⟨ih.1, ih.2.1, by simp [Val.activeBorrowsMutTyped, hc.ty_eq], rfl⟩
  | pair _ _ ih₀ ih₁ =>
    simp [Val.activeLoansMut, Val.activeLoansMutTyped, Val.activeBorrowsMutTyped, Val.activeBorrowsMut,
      ih₀.1, ih₁.1, ih₀.2.1, ih₁.2.1, ih₀.2.2.1, ih₁.2.2.1, ih₀.2.2.2, ih₁.2.2.2]

private theorem forall₂_flatMap_activeLoansBorrows_eq {vs_m vs_a : List Val}
    (h : List.Forall₂ ValCoarsen vs_m vs_a) :
    vs_m.flatMap Val.activeLoansMut = vs_a.flatMap Val.activeLoansMut ∧
    vs_m.flatMap Val.activeLoansMutTyped = vs_a.flatMap Val.activeLoansMutTyped ∧
    vs_m.flatMap Val.activeBorrowsMutTyped = vs_a.flatMap Val.activeBorrowsMutTyped ∧
    (vs_m.flatMap Val.activeBorrowsMut).length = (vs_a.flatMap Val.activeBorrowsMut).length := by
  induction h with
  | nil => simp
  | cons hc _ ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hc.activeLoansBorrows_eq
    simp [h₁, h₂, h₃, h₄, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]

private theorem AbsCoarsen.loansBorrows_eq {A_m A_a : RegionAbs} (hc : AbsCoarsen A_m A_a) :
    A_m.loansMutTyped = A_a.loansMutTyped ∧ A_m.borrowsMutTyped = A_a.borrowsMutTyped ∧
    A_m.numLoansMut = A_a.numLoansMut ∧ A_m.numBorrowsMut = A_a.numBorrowsMut := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := forall₂_flatMap_activeLoansBorrows_eq hc.vals_rel
  exact ⟨h₂, h₃, by simp [RegionAbs.numLoansMut, RegionAbs.loansMut, h₁],
    by simp [RegionAbs.numBorrowsMut, RegionAbs.borrowsMut, h₄]⟩

private theorem applyAbsPermHLLC_closureEquiv {A_m A_a : RegionAbs} {vals'_m vals'_a : List Val}
    {ρ_m ρ_a : HLLCEnv} {f_m f_a : HLLC.Val}
    (hcA : AbsCoarsen A_m A_a) (hvals' : List.Forall₂ ValCoarsen vals'_m vals'_a)
    (hno_m : ρ_m.NoTmpVars) (hno_a : ρ_a.NoTmpVars)
    (hlk_m : ρ_m.lookup? (backVar A_a.absId) = some f_m)
    (hlk_a : ρ_a.lookup? (backVar A_a.absId) = some f_a)
    (hcl : ClosureEquiv f_m f_a) :
    ∃ x₀ b₀ x₁ b₁,
      (applyAbsPermHLLC A_m vals'_m ρ_m).lookup? (backVar A_a.absId) = some (.lam x₀ b₀) ∧
      (applyAbsPermHLLC A_a vals'_a ρ_a).lookup? (backVar A_a.absId) = some (.lam x₁ b₁) ∧
      ClosureEquiv (.lam x₀ b₀) (.lam x₁ b₁) := by
  have hcA' : AbsCoarsen { A_m with vals := vals'_m } { A_a with vals := vals'_a } :=
    ⟨hcA.absId_eq, hcA.regions_eq, hvals'⟩
  obtain ⟨hlA, hbA, _, _⟩ := hcA.loansBorrows_eq
  obtain ⟨hlA', hbA', _, _⟩ := hcA'.loansBorrows_eq
  unfold applyAbsPermHLLC
  dsimp only
  rw [hlA, hbA, hlA', hbA', hcA.absId_eq]
  refine ⟨_, _, _, _, by rw [HLLCEnv.lookup?_set]; simp only [↓reduceIte]; rfl,
    by rw [HLLCEnv.lookup?_set]; simp only [↓reduceIte]; rfl, ?_⟩
  let A' : RegionAbs := { A_a with vals := vals'_a }
  let m' := A'.loansMutTyped.length; let n := A_a.borrowsMutTyped.length
  let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
  let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
  let inTable' := A'.loansMutTyped.zip inVars'; let outTable := A_a.borrowsMutTyped.zip outVars
  let argsForA := A_a.loansMutTyped.map (lookupLoanVarExpr inTable')
  let outExprs' := A'.borrowsMutTyped.map (lookupLoanVarExpr outTable)
  let tmpScratch := 1 + m' + n + 1
  have hin_tmp : ∀ x ∈ inVars', ∃ k, x = tmpVar k := fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + i, rfl⟩
  have hout_tmp : ∀ x ∈ outVars, ∃ k, x = tmpVar k := fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + m' + i, rfl⟩
  have hsub (ρ : HLLCEnv) (f : HLLC.Val) (hno : ρ.NoTmpVars) (hlk : ρ.lookup? (backVar A_a.absId) = some f) :
      (letTuple inVars' (.var (tmpVar 0)) (letTuple outVars (.app (.var (backVar A_a.absId)) (mkTupleExpr argsForA))
        (mkTupleExpr outExprs') (tmpScratch + inVars'.length)) tmpScratch).substMany ρ =
      letTuple inVars' (.var (tmpVar 0)) (letTuple outVars (.app (.val f) (mkTupleExpr argsForA))
        (mkTupleExpr outExprs') (tmpScratch + inVars'.length)) tmpScratch := by
    have hargs : (mkTupleExpr argsForA).substMany ρ = mkTupleExpr argsForA := by
      rw [substMany_mkTupleExpr, List.map_map]; congr 1
      exact List.map_congr_left (fun p _ => substMany_lookupLoanVarExpr_of_noTmpVars hno (fun _ x hxz => hin_tmp x (List.of_mem_zip hxz).2) p)
    have hout : (mkTupleExpr outExprs').substMany ρ = mkTupleExpr outExprs' := by
      rw [substMany_mkTupleExpr, List.map_map]; congr 1
      exact List.map_congr_left (fun p _ => substMany_lookupLoanVarExpr_of_noTmpVars hno (fun _ x hxz => hout_tmp x (List.of_mem_zip hxz).2) p)
    rw [substMany_letTuple_of_noTmpVars hno inVars' _ _ tmpScratch hin_tmp, Expr.substMany_var, hno 0,
        substMany_letTuple_of_noTmpVars hno outVars _ _ _ hout_tmp, Expr.substMany_app, Expr.substMany_var, hlk, hargs, hout]
  change ClosureEquiv (.lam (tmpVar 0) ((letTuple inVars' _ _ tmpScratch).substMany ρ_m))
    (.lam (tmpVar 0) ((letTuple inVars' _ _ tmpScratch).substMany ρ_a))
  rw [hsub ρ_m f_m hno_m hlk_m, hsub ρ_a f_a hno_a hlk_a]
  exact AppOnlySim.closureEquiv_lam (tmpVar 0)
    (AppOnlySim.letTuple inVars' tmpScratch (.refl _)
      (AppOnlySim.letTuple outVars _ (.appClosure hcl (.refl _)) (.refl _)))

private theorem applyMergeAbsHLLC_closureEquiv {A₀_m A₀_a A₁_m A₁_a A_m A_a : RegionAbs}
    {ρ_m ρ_a : HLLCEnv} {f₀_m f₀_a f₁_m f₁_a : HLLC.Val}
    (hc₀ : AbsCoarsen A₀_m A₀_a) (hc₁ : AbsCoarsen A₁_m A₁_a) (hcA : AbsCoarsen A_m A_a)
    (hno_m : ρ_m.NoTmpVars) (hno_a : ρ_a.NoTmpVars)
    (hlk₀_m : ρ_m.lookup? (backVar A₀_a.absId) = some f₀_m)
    (hlk₀_a : ρ_a.lookup? (backVar A₀_a.absId) = some f₀_a)
    (hlk₁_m : ρ_m.lookup? (backVar A₁_a.absId) = some f₁_m)
    (hlk₁_a : ρ_a.lookup? (backVar A₁_a.absId) = some f₁_a)
    (hcl₀ : ClosureEquiv f₀_m f₀_a) (hcl₁ : ClosureEquiv f₁_m f₁_a) :
    ∃ x₀ b₀ x₁ b₁,
      (applyMergeAbsHLLC A₀_m A₁_m A_m ρ_m).lookup? (backVar A_a.absId) = some (.lam x₀ b₀) ∧
      (applyMergeAbsHLLC A₀_a A₁_a A_a ρ_a).lookup? (backVar A_a.absId) = some (.lam x₁ b₁) ∧
      ClosureEquiv (.lam x₀ b₀) (.lam x₁ b₁) := by
  obtain ⟨hl₀, hb₀, hnℓ₀, hnb₀⟩ := hc₀.loansBorrows_eq
  obtain ⟨hl₁, hb₁, hnℓ₁, hnb₁⟩ := hc₁.loansBorrows_eq
  obtain ⟨hlA, hbA, hnℓA, _⟩ := hcA.loansBorrows_eq
  unfold applyMergeAbsHLLC
  simp only [hc₀.absId_eq, hc₁.absId_eq, hcA.absId_eq, hl₀, hb₀, hnb₀, hl₁, hb₁, hnℓ₁, hnb₁, hlA, hbA, hnℓA]
  refine ⟨_, _, _, _, by rw [HLLCEnv.lookup?_set]; simp only [↓reduceIte]; rfl,
    by rw [HLLCEnv.lookup?_set]; simp only [↓reduceIte]; rfl, ?_⟩
  let m := A_a.numLoansMut; let m₁ := A₁_a.numLoansMut
  let n₀ := A₀_a.numBorrowsMut; let n₁ := A₁_a.numBorrowsMut
  let inVars := (List.range m).map (fun i => tmpVar (1 + i))
  let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
  let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
  let inTable := A_a.loansMutTyped.zip inVars
  let outTable₁ := A₁_a.borrowsMutTyped.zip outVars₁
  let outTable₀ := A₀_a.borrowsMutTyped.zip outVars₀
  let argsFor₁ := A₁_a.loansMutTyped.map (lookupLoanVarExpr inTable)
  let argsFor₀ := A₀_a.loansMutTyped.map (lookupLoanVarExpr (outTable₁ ++ inTable))
  let mergedOutExprs := A_a.borrowsMutTyped.map (lookupLoanVarExpr (outTable₀ ++ outTable₁))
  let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
  have hin_tmp : ∀ x ∈ inVars, ∃ k, x = tmpVar k := fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + i, rfl⟩
  have ho₁_tmp : ∀ x ∈ outVars₁, ∃ k, x = tmpVar k := fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + m + i, rfl⟩
  have ho₀_tmp : ∀ x ∈ outVars₀, ∃ k, x = tmpVar k := fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + m + n₁ + i, rfl⟩
  have hsub (ρ : HLLCEnv) (f₀ f₁ : HLLC.Val) (hno : ρ.NoTmpVars)
      (hk₀ : ρ.lookup? (backVar A₀_a.absId) = some f₀) (hk₁ : ρ.lookup? (backVar A₁_a.absId) = some f₁) :
      (letTuple inVars (.var (tmpVar 0))
        (letTuple outVars₁ (.app (.var (backVar A₁_a.absId)) (mkTupleExpr argsFor₁))
          (letTuple outVars₀ (.app (.var (backVar A₀_a.absId)) (mkTupleExpr argsFor₀))
            (mkTupleExpr mergedOutExprs) (tmpScratch + inVars.length + outVars₁.length))
          (tmpScratch + inVars.length)) tmpScratch).substMany ρ =
      letTuple inVars (.var (tmpVar 0))
        (letTuple outVars₁ (.app (.val f₁) (mkTupleExpr argsFor₁))
          (letTuple outVars₀ (.app (.val f₀) (mkTupleExpr argsFor₀))
            (mkTupleExpr mergedOutExprs) (tmpScratch + inVars.length + outVars₁.length))
          (tmpScratch + inVars.length)) tmpScratch := by
    have ha₁ : (mkTupleExpr argsFor₁).substMany ρ = mkTupleExpr argsFor₁ := by
      rw [substMany_mkTupleExpr, List.map_map]; congr 1
      exact List.map_congr_left (fun p _ => substMany_lookupLoanVarExpr_of_noTmpVars hno (fun _ x h => hin_tmp x (List.of_mem_zip h).2) p)
    have ha₀ : (mkTupleExpr argsFor₀).substMany ρ = mkTupleExpr argsFor₀ := by
      rw [substMany_mkTupleExpr, List.map_map]; congr 1
      exact List.map_congr_left (fun p _ => substMany_lookupLoanVarExpr_of_noTmpVars hno (fun _ x h => by
        rcases List.mem_append.mp h with h₁ | hi
        · exact ho₁_tmp x (List.of_mem_zip h₁).2
        · exact hin_tmp x (List.of_mem_zip hi).2) p)
    have hm : (mkTupleExpr mergedOutExprs).substMany ρ = mkTupleExpr mergedOutExprs := by
      rw [substMany_mkTupleExpr, List.map_map]; congr 1
      exact List.map_congr_left (fun p _ => substMany_lookupLoanVarExpr_of_noTmpVars hno (fun _ x h => by
        rcases List.mem_append.mp h with h₀ | h₁
        · exact ho₀_tmp x (List.of_mem_zip h₀).2
        · exact ho₁_tmp x (List.of_mem_zip h₁).2) p)
    rw [substMany_letTuple_of_noTmpVars hno inVars _ _ _ hin_tmp, Expr.substMany_var, hno 0,
        substMany_letTuple_of_noTmpVars hno outVars₁ _ _ _ ho₁_tmp, Expr.substMany_app, Expr.substMany_var, hk₁, ha₁,
        substMany_letTuple_of_noTmpVars hno outVars₀ _ _ _ ho₀_tmp, Expr.substMany_app, Expr.substMany_var, hk₀, ha₀, hm]
  change ClosureEquiv (.lam (tmpVar 0) ((letTuple inVars _ _ tmpScratch).substMany ρ_m))
    (.lam (tmpVar 0) ((letTuple inVars _ _ tmpScratch).substMany ρ_a))
  rw [hsub ρ_m f₀_m f₁_m hno_m hlk₀_m hlk₁_m, hsub ρ_a f₀_a f₁_a hno_a hlk₀_a hlk₁_a]
  exact AppOnlySim.closureEquiv_lam (tmpVar 0)
    (AppOnlySim.letTuple inVars tmpScratch (.refl _)
      (AppOnlySim.letTuple outVars₁ _ (.appClosure hcl₁ (.refl _))
        (AppOnlySim.letTuple outVars₀ _ (.appClosure hcl₀ (.refl _)) (.refl _))))

private theorem reconstructBorrowedVal_of_activeLoansMut_isEmpty {v : Val} {e_u : HLLC.Expr}
    {table : List ((Loan × HLLC.Ty) × Var)} (he : v.activeLoansMut.isEmpty = Bool.true) :
    reconstructBorrowedVal v e_u table = e_u := by
  induction v generalizing e_u with
  | loanMut _ _ => simp [Val.activeLoansMut] at he
  | pair v₀ v₁ _ _ =>
    change (v₀.activeLoansMut ++ v₁.activeLoansMut).isEmpty = Bool.true at he
    simp [reconstructBorrowedVal, he]
  | left v _ _ | right v _ _ =>
    change v.activeLoansMut.isEmpty = Bool.true at he
    simp [reconstructBorrowedVal, he]
  | borrowMut _ v ih | loanShr _ v ih => exact ih he
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl

private theorem extractBorrowsMutExprs_eq_nil_of_isPlainVal {v : Val} {e_u : HLLC.Expr}
    {table : List ((Loan × HLLC.Ty) × Var)} (hp : v.isPlainVal = Bool.true) :
    extractBorrowsMutExprs v e_u table = [] := by
  induction v generalizing e_u with
  | lit _ | sym _ _ => rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    simp [extractBorrowsMutExprs, ih₀ hp.1, ih₁ hp.2]
  | left _ _ ih | right _ _ ih => exact ih hp
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

private theorem evalPure_matchSum_l {e : HLLC.Expr} {a : HLLC.Val}
    (hc : ∀ x, e.hasVar x = Bool.false) (hev : EvalPureHLLC e (some (.inl a))) :
    (∀ x, (HLLC.Expr.matchSum e (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic).hasVar x = Bool.false) ∧
    EvalPureHLLC (.matchSum e (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic) (some a) := by
  refine ⟨fun x => by
    simp only [HLLC.Expr.hasVar, hc x, Bool.false_or, Bool.and_false, Bool.or_false]
    by_cases hz : (tmpVar 0 == x) = Bool.true <;> simp [bne, hz], ?_⟩
  cases hev with
  | @val n _ h =>
    cases n with | zero => cases h | succ n' => exact .val (.matchInl h (by simp [HLLC.Expr.subst]; exact .val n' _))

private theorem evalPure_matchSum_r {e : HLLC.Expr} {a : HLLC.Val}
    (hc : ∀ x, e.hasVar x = Bool.false) (hev : EvalPureHLLC e (some (.inr a))) :
    (∀ x, (HLLC.Expr.matchSum e (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))).hasVar x = Bool.false) ∧
    EvalPureHLLC (.matchSum e (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))) (some a) := by
  refine ⟨fun x => by
    simp only [HLLC.Expr.hasVar, hc x, Bool.false_or, Bool.and_false]
    by_cases hz : (tmpVar 0 == x) = Bool.true <;> simp [bne, hz], ?_⟩
  cases hev with
  | @val n _ h =>
    cases n with | zero => cases h | succ n' => exact .val (.matchInr h (by simp [HLLC.Expr.subst]; exact .val n' _))

private theorem evalPure_fst {e : HLLC.Expr} {a b : HLLC.Val} (hev : EvalPureHLLC e (some (.pair a b))) :
    EvalPureHLLC (.fst e) (some a) := by
  cases hev with | @val n _ h => cases n with | zero => cases h | succ _ => exact .val (.fstVal h)

private theorem evalPure_snd {e : HLLC.Expr} {a b : HLLC.Val} (hev : EvalPureHLLC e (some (.pair a b))) :
    EvalPureHLLC (.snd e) (some b) := by
  cases hev with | @val n _ h => cases n with | zero => cases h | succ _ => exact .val (.sndVal h)

private theorem reconstructBorrowedVal_appOnlySim {w_m w_a : Val} {e_m e_a : HLLC.Expr}
    {hv_m hv_a : HLLC.Val} (table : List ((Loan × HLLC.Ty) × Var))
    (hwc : ValCoarsen w_m w_a) (ho : w_a.hasOnlyLoanMutHoles = Bool.true)
    (hagree : ValLiveAgree w_a hv_m hv_a)
    (hc_m : ∀ x, e_m.hasVar x = Bool.false) (hc_a : ∀ x, e_a.hasVar x = Bool.false)
    (hev_m : EvalPureHLLC e_m (some hv_m)) (hev_a : EvalPureHLLC e_a (some hv_a)) :
    AppOnlySim (reconstructBorrowedVal w_m e_m table) (reconstructBorrowedVal w_a e_a table) := by
  induction hwc generalizing e_m e_a hv_m hv_a with
  | @toSym v_m _ _ hp _ _ _ =>
    have hem : v_m.activeLoansMut.isEmpty = Bool.true := by
      simp [(activeLoansMut_eq_nil_of_isPlainVal hp).1]
    rw [reconstructBorrowedVal_of_activeLoansMut_isEmpty hem]; dsimp [reconstructBorrowedVal]
    exact .pureClosed hc_m hc_a hev_m ((hagree.eq_of_hasNoDeadLeaves rfl) ▸ hev_a)
  | lit _ | borrowShr _ _ | borrowRes _ _ =>
    dsimp [reconstructBorrowedVal]
    exact .pureClosed hc_m hc_a hev_m ((hagree.eq_of_hasNoDeadLeaves rfl) ▸ hev_a)
  | bot _ | ignored _ => simp [Val.hasOnlyLoanMutHoles] at ho
  | loanMut _ _ => exact .refl _
  | borrowMut _ _ ih =>
    cases hagree with | borrowMut _ ha => exact ih ho ha hc_m hc_a hev_m hev_a
  | loanShr _ _ ih =>
    cases hagree with | loanShr _ ha => exact ih ho ha hc_m hc_a hev_m hev_a
  | @left v_m v_a _ g ih =>
    by_cases hem : v_a.activeLoansMut.isEmpty = Bool.true
    · have hem_m : v_m.activeLoansMut.isEmpty = Bool.true := by rwa [g.activeLoansBorrows_eq.1]
      simp only [reconstructBorrowedVal, hem_m, hem, ↓reduceIte]
      have hEq := hagree.eq_of_hasNoDeadLeaves (Val.hasNoDeadLeaves_of_hasOnlyLoanMutHoles_empty ho hem)
      exact .pureClosed hc_m hc_a hev_m (hEq ▸ hev_a)
    · simp only [Bool.not_eq_true] at hem
      have hem_m : v_m.activeLoansMut.isEmpty = Bool.false := by rwa [g.activeLoansBorrows_eq.1]
      simp only [reconstructBorrowedVal, hem_m, hem, Bool.false_eq_true, ↓reduceIte]
      cases hagree with
      | left _ ha =>
        obtain ⟨hcm', hevm'⟩ := evalPure_matchSum_l hc_m hev_m
        obtain ⟨hca', heva'⟩ := evalPure_matchSum_l hc_a hev_a
        exact .inl (ih ho ha hcm' hca' hevm' heva')
  | @right v_m v_a _ g ih =>
    by_cases hem : v_a.activeLoansMut.isEmpty = Bool.true
    · have hem_m : v_m.activeLoansMut.isEmpty = Bool.true := by rwa [g.activeLoansBorrows_eq.1]
      simp only [reconstructBorrowedVal, hem_m, hem, ↓reduceIte]
      have hEq := hagree.eq_of_hasNoDeadLeaves (Val.hasNoDeadLeaves_of_hasOnlyLoanMutHoles_empty ho hem)
      exact .pureClosed hc_m hc_a hev_m (hEq ▸ hev_a)
    · simp only [Bool.not_eq_true] at hem
      have hem_m : v_m.activeLoansMut.isEmpty = Bool.false := by rwa [g.activeLoansBorrows_eq.1]
      simp only [reconstructBorrowedVal, hem_m, hem, Bool.false_eq_true, ↓reduceIte]
      cases hagree with
      | right _ ha =>
        obtain ⟨hcm', hevm'⟩ := evalPure_matchSum_r hc_m hev_m
        obtain ⟨hca', heva'⟩ := evalPure_matchSum_r hc_a hev_a
        exact .inr (ih ho ha hcm' hca' hevm' heva')
  | @pair a_m a_a b_m b_a g₀ g₁ ih₀ ih₁ =>
    by_cases hem : (a_a.activeLoansMut ++ b_a.activeLoansMut).isEmpty = Bool.true
    · have hem_m : (a_m.activeLoansMut ++ b_m.activeLoansMut).isEmpty = Bool.true := by
        rwa [g₀.activeLoansBorrows_eq.1, g₁.activeLoansBorrows_eq.1]
      simp only [reconstructBorrowedVal, hem_m, hem, ↓reduceIte]
      have hEq := hagree.eq_of_hasNoDeadLeaves (Val.hasNoDeadLeaves_of_hasOnlyLoanMutHoles_empty ho hem)
      exact .pureClosed hc_m hc_a hev_m (hEq ▸ hev_a)
    · simp only [Bool.not_eq_true] at hem
      have hem_m : (a_m.activeLoansMut ++ b_m.activeLoansMut).isEmpty = Bool.false := by
        rwa [g₀.activeLoansBorrows_eq.1, g₁.activeLoansBorrows_eq.1]
      simp only [reconstructBorrowedVal, hem_m, hem, Bool.false_eq_true, ↓reduceIte]
      simp only [Val.hasOnlyLoanMutHoles, Bool.and_eq_true] at ho
      cases hagree with
      | pair ha₀ ha₁ =>
        exact .pair
          (ih₀ ho.1 ha₀ hc_m hc_a (evalPure_fst hev_m) (evalPure_fst hev_a))
          (ih₁ ho.2 ha₁ hc_m hc_a (evalPure_snd hev_m) (evalPure_snd hev_a))

private theorem extractBorrowsMutExprs_appOnlySim {w_m w_a : Val} {e_m e_a : HLLC.Expr}
    {hv_m hv_a : HLLC.Val} (table : List ((Loan × HLLC.Ty) × Var))
    (hwc : ValCoarsen w_m w_a) (ho : w_a.hasOnlyLoanMutHoles = Bool.true)
    (hagree : ValLiveAgree w_a hv_m hv_a)
    (hc_m : ∀ x, e_m.hasVar x = Bool.false) (hc_a : ∀ x, e_a.hasVar x = Bool.false)
    (hev_m : EvalPureHLLC e_m (some hv_m)) (hev_a : EvalPureHLLC e_a (some hv_a)) :
    List.Forall₂ AppOnlySim (extractBorrowsMutExprs w_m e_m table) (extractBorrowsMutExprs w_a e_a table) := by
  induction hwc generalizing e_m e_a hv_m hv_a with
  | toSym hp _ _ _ =>
    rw [extractBorrowsMutExprs_eq_nil_of_isPlainVal hp]; exact .nil
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact .nil
  | borrowMut _ g _ =>
    cases hagree with
    | borrowMut _ ha =>
      exact .cons (reconstructBorrowedVal_appOnlySim table g ho ha hc_m hc_a hev_m hev_a) .nil
  | loanShr _ _ ih =>
    cases hagree with | loanShr _ ha => exact ih ho ha hc_m hc_a hev_m hev_a
  | left _ _ ih =>
    cases hagree with
    | left _ ha =>
      obtain ⟨hcm', hevm'⟩ := evalPure_matchSum_l hc_m hev_m
      obtain ⟨hca', heva'⟩ := evalPure_matchSum_l hc_a hev_a
      exact ih ho ha hcm' hca' hevm' heva'
  | right _ _ ih =>
    cases hagree with
    | right _ ha =>
      obtain ⟨hcm', hevm'⟩ := evalPure_matchSum_r hc_m hev_m
      obtain ⟨hca', heva'⟩ := evalPure_matchSum_r hc_a hev_a
      exact ih ho ha hcm' hca' hevm' heva'
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasOnlyLoanMutHoles, Bool.and_eq_true] at ho
    cases hagree with
    | pair ha₀ ha₁ =>
      exact List.Forall₂.append
        (ih₀ ho.1 ha₀ hc_m hc_a (evalPure_fst hev_m) (evalPure_fst hev_a))
        (ih₁ ho.2 ha₁ hc_m hc_a (evalPure_snd hev_m) (evalPure_snd hev_a))

private theorem list_forall₂_flatMap_vals_symRho {ρ : HLLCEnv} {As_m As_a : List RegionAbs}
    (hrel : List.Forall₂ (AbsSymRho ρ) As_m As_a) :
    List.Forall₂ (ValSymRho ρ) (As_m.flatMap RegionAbs.vals) (As_a.flatMap RegionAbs.vals) := by
  induction hrel with
  | nil => exact .nil
  | cons hA _ ih => exact hA.append ih

private theorem ToAbs.lift_coarsen_symRho {ρ₀ : HLLCEnv} {v_m v_a : Val} {As_a : List RegionAbs}
    (hto : ToAbs v_a As_a) (hvc : ValCoarsen v_m v_a) (hvs : ValSymRho ρ₀ v_m v_a) :
    ∃ As_m, ToAbs v_m As_m ∧ List.Forall₂ AbsCoarsen As_m As_a ∧ List.Forall₂ (AbsSymRho ρ₀) As_m As_a := by
  induction hto generalizing v_m with
  | empty hp => exact ⟨[], .empty (hvc.invariants.2.1.trans hp), .nil, .nil⟩
  | plain absId regions hp =>
    exact ⟨[{ absId := absId, regions := regions, vals := [v_m] }],
      .plain absId regions (hvc.isPlainVal_eq.trans hp),
      .cons ⟨rfl, rfl, .cons hvc .nil⟩ .nil, .cons (.cons hvs .nil) .nil⟩
  | sumLeft _ ih =>
    cases hvc with | left _ g => obtain ⟨As_m, ht, hc, hs⟩ := ih g hvs; exact ⟨As_m, .sumLeft ht, hc, hs⟩
  | sumRight _ ih =>
    cases hvc with | right _ g => obtain ⟨As_m, ht, hc, hs⟩ := ih g hvs; exact ⟨As_m, .sumRight ht, hc, hs⟩
  | pair _ _ hdisj ihl ihr =>
    cases hvc with
    | pair gl gr =>
      obtain ⟨As_lm, htl, hcl, hsl⟩ := ihl gl hvs.1
      obtain ⟨As_rm, htr, hcr, hsr⟩ := ihr gr hvs.2
      have hdisj_m : ∀ id ∈ As_lm.map RegionAbs.absId, id ∉ As_rm.map RegionAbs.absId := by
        rw [list_forall₂_map_absId hcl, list_forall₂_map_absId hcr]; exact hdisj
      exact ⟨As_lm ++ As_rm, .pair htl htr hdisj_m, hcl.append hcr, hsl.append hsr⟩
  | sharedBorrow absId regions ℓ τ =>
    cases hvc with
    | borrowShr _ _ =>
      exact ⟨[{ absId := absId, regions := regions, vals := [.borrowShr ℓ τ] }],
        .sharedBorrow absId regions ℓ τ, .cons ⟨rfl, rfl, .cons (.borrowShr ℓ τ) .nil⟩ .nil, .cons (.cons trivial .nil) .nil⟩
  | sharedLoan absId regions ℓ _ =>
    cases hvc with
    | loanShr _ g =>
      exact ⟨[{ absId := absId, regions := regions, vals := [.loanShr ℓ _] }],
        .sharedLoan absId regions ℓ _, .cons ⟨rfl, rfl, .cons (.loanShr ℓ g) .nil⟩ .nil, .cons (.cons hvs .nil) .nil⟩
  | mutLoan absId regions ℓ τ =>
    cases hvc with
    | loanMut _ _ =>
      exact ⟨[{ absId := absId, regions := regions, vals := [.loanMut ℓ τ] }],
        .mutLoan absId regions ℓ τ, .cons ⟨rfl, rfl, .cons (.loanMut ℓ τ) .nil⟩ .nil, .cons (.cons trivial .nil) .nil⟩
  | @mutBorrow ℓ _ As absId regions τ hnoBorBot _ hnotMem hsize hty ih =>
    cases hvc with
    | borrowMut _ g =>
      obtain ⟨As_m, ht, hc, hs⟩ := ih g hvs
      have hnotMem_m : absId ∉ As_m.map RegionAbs.absId := by rw [list_forall₂_map_absId hc]; exact hnotMem
      exact ⟨[{ absId := absId, regions := regions, vals := .borrowMut ℓ (.ignored τ) :: As_m.flatMap RegionAbs.vals }],
        .mutBorrow absId regions (g.invariants.2.2.2.1.trans hnoBorBot) ht hnotMem_m (g.sizeof_eq.trans hsize) (g.ty_eq.trans hty),
        .cons ⟨rfl, rfl, .cons (.borrowMut ℓ (.ignored τ)) (list_forall₂_flatMap_vals hc)⟩ .nil,
        .cons (.cons trivial (list_forall₂_flatMap_vals_symRho hs)) .nil⟩

private theorem ToAbsEnv.lift_coarsen {ρ₀ : HLLCEnv} {e_a : HLLC.Expr} {v_m v_a : Val}
    {As_a : List RegionAbs} {ρ_a ρ_out_a : HLLCEnv} {idx : Nat} {hv_m hv_a : HLLC.Val}
    (hto : ToAbsEnv e_a v_a As_a ρ_a idx ρ_out_a) (he_a : e_a = .val hv_a)
    (hvc : ValCoarsen v_m v_a) (hvs : ValSymRho ρ₀ v_m v_a)
    (hagree : ValLiveAgree v_a hv_m hv_a) (hclean : v_a.badLoanShrClean = 0) (ρ_m : HLLCEnv) :
    ∃ As_m ρ_out_m,
      ToAbsEnv (.val hv_m) v_m As_m ρ_m idx ρ_out_m ∧
      List.Forall₂ AbsCoarsen As_m As_a ∧
      List.Forall₂ (AbsSymRho ρ₀) As_m As_a ∧
      (∀ x, (∀ a ∈ As_a.map RegionAbs.absId, x ≠ backVar a) →
        ρ_out_m.lookup? x = ρ_m.lookup? x ∧ ρ_out_a.lookup? x = ρ_a.lookup? x) ∧
      (∀ A ∈ As_a, ∃ x₀ b₀ x₁ b₁,
        ρ_out_m.lookup? (backVar A.absId) = some (.lam x₀ b₀) ∧
        ρ_out_a.lookup? (backVar A.absId) = some (.lam x₁ b₁) ∧
        ClosureEquiv (.lam x₀ b₀) (.lam x₁ b₁)) := by
  induction hto generalizing v_m hv_m hv_a ρ_m with
  | empty hp =>
    exact ⟨[], ρ_m, .empty (hvc.invariants.2.1.trans hp), .nil, .nil,
      fun _ _ => ⟨rfl, rfl⟩, fun _ h => by cases h⟩
  | plain absId regions hp =>
    refine ⟨[{ absId := absId, regions := regions, vals := [v_m] }], _,
      .plain absId regions (hvc.isPlainVal_eq.trans hp),
      .cons ⟨rfl, rfl, .cons hvc .nil⟩ .nil, .cons (.cons hvs .nil) .nil,
      fun x hx => ⟨by simp [HLLCEnv.lookup?_set, hx absId (.head _)],
                   by simp [HLLCEnv.lookup?_set, hx absId (.head _)]⟩, fun A hA => ?_⟩
    simp only [List.mem_singleton] at hA; subst hA
    exact ⟨_, _, _, _, by rw [HLLCEnv.lookup?_set, ite_eq_left rfl],
      by rw [HLLCEnv.lookup?_set, ite_eq_left rfl], .refl _⟩
  | sharedBorrow absId regions ℓ τ =>
    cases hvc with
    | borrowShr _ _ =>
      refine ⟨[{ absId := absId, regions := regions, vals := [.borrowShr ℓ τ] }], _,
        .sharedBorrow absId regions ℓ τ,
        .cons ⟨rfl, rfl, .cons (.borrowShr ℓ τ) .nil⟩ .nil, .cons (.cons trivial .nil) .nil,
        fun x hx => ⟨by simp [HLLCEnv.lookup?_set, hx absId (.head _)],
                     by simp [HLLCEnv.lookup?_set, hx absId (.head _)]⟩, fun A hA => ?_⟩
      simp only [List.mem_singleton] at hA; subst hA
      exact ⟨_, _, _, _, by rw [HLLCEnv.lookup?_set, ite_eq_left rfl],
        by rw [HLLCEnv.lookup?_set, ite_eq_left rfl], .refl _⟩
  | mutLoan absId regions ℓ τ =>
    cases hvc with
    | loanMut _ _ =>
      refine ⟨[{ absId := absId, regions := regions, vals := [.loanMut ℓ τ] }], _,
        .mutLoan absId regions ℓ τ,
        .cons ⟨rfl, rfl, .cons (.loanMut ℓ τ) .nil⟩ .nil, .cons (.cons trivial .nil) .nil,
        fun x hx => ⟨by simp [HLLCEnv.lookup?_set, hx absId (.head _)],
                     by simp [HLLCEnv.lookup?_set, hx absId (.head _)]⟩, fun A hA => ?_⟩
      simp only [List.mem_singleton] at hA; subst hA
      exact ⟨_, _, _, _, by rw [HLLCEnv.lookup?_set, ite_eq_left rfl],
        by rw [HLLCEnv.lookup?_set, ite_eq_left rfl], .refl _⟩
  | sumLeft _ ih =>
    subst he_a; cases hvc with | left _ g => cases hagree with | left _ ha =>
    obtain ⟨As_m, ρ_out_m, ht, hc, hs, hfr, hcl⟩ := ih rfl g hvs ha hclean ρ_m
    exact ⟨As_m, ρ_out_m, .sumLeft ht, hc, hs, hfr, hcl⟩
  | sumRight _ ih =>
    subst he_a; cases hvc with | right _ g => cases hagree with | right _ ha =>
    obtain ⟨As_m, ρ_out_m, ht, hc, hs, hfr, hcl⟩ := ih rfl g hvs ha hclean ρ_m
    exact ⟨As_m, ρ_out_m, .sumRight ht, hc, hs, hfr, hcl⟩
  | pair _ _ hdisj ihl ihr =>
    subst he_a; cases hvc with | pair gl gr => cases hagree with | pair hal har =>
    simp only [Val.badLoanShrClean, Nat.add_eq_zero_iff] at hclean
    obtain ⟨As_lm, ρ₁_m, htl, hcl, hsl, hfrl, hcll⟩ := ihl rfl gl hvs.1 hal hclean.1 ρ_m
    obtain ⟨As_rm, ρ_out_m, htr, hcr, hsr, hfrr, hclr⟩ := ihr rfl gr hvs.2 har hclean.2 ρ₁_m
    have hdisj_m : ∀ id ∈ As_lm.map RegionAbs.absId, id ∉ As_rm.map RegionAbs.absId := by
      rw [list_forall₂_map_absId hcl, list_forall₂_map_absId hcr]; exact hdisj
    refine ⟨As_lm ++ As_rm, ρ_out_m, .pair htl htr hdisj_m, hcl.append hcr, hsl.append hsr,
      fun x hx => ?_, fun A hA => ?_⟩
    · rw [List.map_append] at hx
      obtain ⟨mr, ar⟩ := hfrr x fun a ha => hx a (List.mem_append_right _ ha)
      obtain ⟨ml, al⟩ := hfrl x fun a ha => hx a (List.mem_append_left _ ha)
      exact ⟨mr.trans ml, ar.trans al⟩
    · rcases List.mem_append.mp hA with hl | hr
      · obtain ⟨x₀, b₀, x₁, b₁, lm, la, ceq⟩ := hcll A hl
        obtain ⟨mr, ar⟩ := hfrr (backVar A.absId) fun a ha hEq =>
          hdisj A.absId (List.mem_map.mpr ⟨A, hl, rfl⟩) (by simpa [backVar_inj.mp hEq] using ha)
        exact ⟨x₀, b₀, x₁, b₁, mr.trans lm, ar.trans la, ceq⟩
      · exact hclr A hr
  | @sharedLoan _ absId regions ℓ w _ idx =>
    subst he_a; cases hvc with | @loanShr _ w_m _ g => cases hagree with | loanShr _ ha =>
    simp only [Val.badLoanShrClean, Nat.add_eq_zero_iff] at hclean
    have ho := Val.hasOnlyLoanMutHoles_of_canTakeImmBor (Val.badInShared_eq_zero_iff_canTakeImmBor.mp hclean.1)
    refine ⟨[{ absId := absId, regions := regions, vals := [.loanShr ℓ w_m] }],
      applyToAbsSharedLoanEnv (.val hv_m) w_m absId ρ_m idx,
      .sharedLoan absId regions ℓ w_m,
      .cons ⟨rfl, rfl, .cons (.loanShr ℓ g) .nil⟩ .nil, .cons (.cons hvs .nil) .nil,
      fun x hx => ⟨by unfold applyToAbsSharedLoanEnv; simp [HLLCEnv.lookup?_set, hx absId (.head _)],
                   by unfold applyToAbsSharedLoanEnv; simp [HLLCEnv.lookup?_set, hx absId (.head _)]⟩,
      fun A hA => ?_⟩
    simp only [List.mem_singleton] at hA; subst hA
    unfold applyToAbsSharedLoanEnv; dsimp only
    rw [g.activeLoansBorrows_eq.2.1, Expr.substMany_val, Expr.substMany_val]
    refine ⟨_, _, _, _, by rw [HLLCEnv.lookup?_set]; simp only [↓reduceIte]; rfl,
      by rw [HLLCEnv.lookup?_set]; simp only [↓reduceIte]; rfl, ?_⟩
    exact AppOnlySim.closureEquiv_lam (tmpVar idx)
      (AppOnlySim.letTuple _ _ (.refl _)
        (AppOnlySim.mkTupleExpr
          (extractBorrowsMutExprs_appOnlySim _ g ho ha (fun _ => rfl) (fun _ => rfl) (.val (.val 0 _)) (.val (.val 0 _)))))
  | @mutBorrow _ ℓ w As_in absId regions τ _ idx hnoBorBot hinner hnotMem hsize hty =>
    subst he_a; cases hvc with | @borrowMut w_m _ _ g => cases hagree with | borrowMut _ ha =>
    obtain ⟨As_m, ht_in, hc_in, hs_in⟩ := hinner.lift_coarsen_symRho g hvs
    have hnotMem_m : absId ∉ As_m.map RegionAbs.absId := by rw [list_forall₂_map_absId hc_in]; exact hnotMem
    have ho := Val.hasOnlyLoanMutHoles_of_hasNoBorrowsOrBot hnoBorBot
    have hl_eq := (forall₂_flatMap_activeLoansBorrows_eq (list_forall₂_flatMap_vals hc_in)).2.1
    refine ⟨[{ absId := absId, regions := regions, vals := .borrowMut ℓ (.ignored τ) :: As_m.flatMap RegionAbs.vals }], _,
      .mutBorrow absId regions (g.invariants.2.2.2.1.trans hnoBorBot) ht_in hnotMem_m (g.sizeof_eq.trans hsize) (g.ty_eq.trans hty),
      .cons ⟨rfl, rfl, .cons (.borrowMut ℓ (.ignored τ)) (list_forall₂_flatMap_vals hc_in)⟩ .nil,
      .cons (.cons trivial (list_forall₂_flatMap_vals_symRho hs_in)) .nil,
      fun x hx => ⟨by unfold applyToAbsMutBorrowEnv; simp [HLLCEnv.lookup?_set, hx absId (.head _)],
                   by unfold applyToAbsMutBorrowEnv; simp [HLLCEnv.lookup?_set, hx absId (.head _)]⟩,
      fun A hA => ?_⟩
    simp only [List.mem_singleton] at hA; subst hA
    unfold applyToAbsMutBorrowEnv; dsimp only
    rw [hl_eq, Expr.substMany_val, Expr.substMany_val]
    refine ⟨_, _, _, _, by rw [HLLCEnv.lookup?_set]; simp only [↓reduceIte]; rfl,
      by rw [HLLCEnv.lookup?_set]; simp only [↓reduceIte]; rfl, ?_⟩
    exact AppOnlySim.closureEquiv_lam (tmpVar idx)
      (AppOnlySim.letTuple _ _ (.refl _)
        (reconstructBorrowedVal_appOnlySim _ g ho ha (fun _ => rfl) (fun _ => rfl) (.val (.val 0 _)) (.val (.val 0 _))))

private theorem lookup?_bindValSymsEnv_of_containsSym_false {v : Val} (hv : HLLC.Val) (ρ : HLLCEnv)
    {σ : SymId} (hc : v.containsSym σ = Bool.false) :
    (bindValSymsEnv v hv ρ).lookup? (symVar σ) = ρ.lookup? (symVar σ) := by
  induction v generalizing hv ρ with
  | sym σ' _ =>
    have hne : symVar σ ≠ symVar σ' := fun hE => by
      have := symVar_inj.mp hE; subst this; simp [Val.containsSym] at hc
    simp [bindValSymsEnv, hne]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hc
    cases hv with
    | pair a b => exact (ih₁ b _ hc.2).trans (ih₀ a ρ hc.1)
    | _ => exact (ih₁ _ _ hc.2).trans (ih₀ _ ρ hc.1)
  | left _ _ ih => cases hv with | inl a => exact ih a ρ hc | _ => exact ih _ ρ hc
  | right _ _ ih => cases hv with | inr a => exact ih a ρ hc | _ => exact ih _ ρ hc
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih hv ρ hc
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

private theorem bindValSymsEnv_of_isSymFree {v : Val} (hv : HLLC.Val) (ρ : HLLCEnv)
    (hsf : v.isSymFree = Bool.true) : bindValSymsEnv v hv ρ = ρ := by
  induction v generalizing hv ρ with
  | sym _ _ => simp [Val.isSymFree] at hsf
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isSymFree, Bool.and_eq_true] at hsf
    cases hv with
    | pair a b => dsimp [bindValSymsEnv]; rw [ih₀ a ρ hsf.1, ih₁ b ρ hsf.2]
    | _ => dsimp [bindValSymsEnv]; rw [ih₀ _ ρ hsf.1, ih₁ _ ρ hsf.2]
  | left _ _ ih => cases hv with | inl a => exact ih a ρ hsf | _ => exact ih _ ρ hsf
  | right _ _ ih => cases hv with | inr a => exact ih a ρ hsf | _ => exact ih _ ρ hsf
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih hv ρ hsf
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

private theorem SharedReborrowVal.lift_coarsen_symRho {S_m S_a : EnvState}
    (hc : EnvStateCoarsen S_m S_a) {v_m v_a v_k_a v_f_a : Val} {splits : List (Loan × Loan)} {hv_v : HLLC.Val}
    (hpart : SharedReborrowVal S_a.Ω v_a v_k_a v_f_a splits)
    (hvc : ValCoarsen v_m v_a) (hvs : ValSymRho S_a.ρ v_m v_a)
    (heval_v : EvalVal S_a.Ω S_a.ρ v_a (some hv_v)) :
    ∃ v_k_m v_f_m,
      SharedReborrowVal S_m.Ω v_m v_k_m v_f_m splits ∧
      ValCoarsen v_k_m v_k_a ∧ ValCoarsen v_f_m v_f_a ∧
      (∀ σ, v_f_a.containsSym σ = Bool.true → S_a.Ω.FreshSym σ) ∧
      ValSymRho S_a.ρ v_k_m v_k_a ∧
      (∀ ρ, ValSymRho (bindValSymsEnv v_f_a hv_v ρ) v_f_m v_f_a) := by
  induction hpart generalizing v_m hv_v with
  | lit l =>
    cases hvc with
    | lit _ => exact ⟨.lit l, .lit l, .lit l, .lit l, .lit l, (fun _ h => by cases h), trivial, fun _ => trivial⟩
  | borrowShr ℓ τ =>
    cases hvc with
    | borrowShr _ _ =>
      exact ⟨.borrowShr ℓ τ, .borrowShr ℓ τ, .borrowShr ℓ τ, .borrowShr ℓ τ, .borrowShr ℓ τ,
        (fun _ h => by cases h), trivial, fun _ => trivial⟩
  | @sym _ σ τ hp hf_sym hsize hty =>
    have hp_m := hvc.isPlainVal_eq.trans hp
    have hsf_m := hvc.isSymFree_left
    have hev_m := hc.evalVal_of_right hvc hvs heval_v
    have hEq_hv := Option.some.inj (hev_m.det (Val.evalVal_of_plain_symFree S_m.Ω S_m.ρ hp_m hsf_m))
    refine ⟨v_m, v_m, SharedReborrowVal.refl_of_plain_symFree S_m.Ω hp_m hsf_m,
      hvc, .toSym hp_m hsf_m (hvc.sizeof_eq.trans hsize) (hvc.ty_eq.trans hty),
      fun σ' h => by simp only [Val.containsSym, beq_iff_eq] at h; subst h; exact hf_sym,
      hvs, fun ρ => ?_⟩
    rw [ValSymRho.sym_iff, bindValSymsEnv, HLLCEnv.lookup?_set, ite_eq_left rfl, hEq_hv]
  | left τ _ ih =>
    cases hvc with | left _ g =>
    generalize hout : (some hv_v : Option HLLC.Val) = out at heval_v
    cases heval_v with | @left _ _ hv? gv =>
    cases hv? <;> simp at hout; subst hout
    obtain ⟨vk, vf, hp, hck, hcf, hfs, hsk, hsf⟩ := ih g hvs gv
    exact ⟨.left vk τ, .left vf τ, .left τ hp, .left τ hck, .left τ hcf, hfs, hsk, fun ρ => hsf ρ⟩
  | right τ _ ih =>
    cases hvc with | right _ g =>
    generalize hout : (some hv_v : Option HLLC.Val) = out at heval_v
    cases heval_v with | @right _ _ hv? gv =>
    cases hv? <;> simp at hout; subst hout
    obtain ⟨vk, vf, hp, hck, hcf, hfs, hsk, hsf⟩ := ih g hvs gv
    exact ⟨.right vk τ, .right vf τ, .right τ hp, .right τ hck, .right τ hcf, hfs, hsk, fun ρ => hsf ρ⟩
  | pair _ _ hdisj iha ihb =>
    cases hvc with | pair ga gb =>
    generalize hout : (some hv_v : Option HLLC.Val) = out at heval_v
    cases heval_v with | @pair _ _ a? b? eva evb =>
    cases a? <;> cases b? <;> simp [pairHLLCOpt] at hout; subst hout
    obtain ⟨ak, af, hpa, hcak, hcaf, hfsa, hska, hsfa⟩ := iha ga hvs.1 eva
    obtain ⟨bk, bf, hpb, hcbk, hcbf, hfsb, hskb, hsfb⟩ := ihb gb hvs.2 evb
    refine ⟨.pair ak bk, .pair af bf,
      .pair hpa hpb (fun σ => Or.inl (Val.containsSym_eq_false_of_isSymFree hcaf.isSymFree_left σ)),
      .pair hcak hcbk, .pair hcaf hcbf,
      fun σ h => by
        simp only [Val.containsSym, Bool.or_eq_true] at h
        rcases h with ha | hb; exact hfsa σ ha; exact hfsb σ hb,
      ⟨hska, hskb⟩, fun ρ => ⟨?_, hsfb _⟩⟩
    exact (hsfa ρ).mono_lookup fun σ hc_af =>
      lookup?_bindValSymsEnv_of_containsSym_false _ _
        (by rcases hdisj σ with hf | hf; rw [hc_af] at hf; cases hf; exact hf)
  | @loanShr_keep ℓ _ _ _ _ _ ih =>
    cases hvc with | loanShr _ g => cases heval_v with | loanShr _ gv =>
    obtain ⟨vk, vf, hp, hck, hcf, hfs, hsk, hsf⟩ := ih g hvs gv
    exact ⟨.loanShr ℓ vk, vf, .loanShr_keep hp, .loanShr ℓ hck, hcf, hfs, hsk, hsf⟩
  | @loanShr_fresh ℓ _ _ _ _ _ ih =>
    cases hvc with | loanShr _ g => cases heval_v with | loanShr _ gv =>
    obtain ⟨vk, vf, hp, hck, hcf, hfs, hsk, hsf⟩ := ih g hvs gv
    exact ⟨vk, .loanShr ℓ vf, .loanShr_fresh hp, hck, .loanShr ℓ hcf, hfs, hsk, fun ρ => hsf ρ⟩
  | @loanShr_split_keep ℓ_a ℓ_r _ _ _ _ _ ih =>
    cases hvc with | loanShr _ g => cases heval_v with | loanShr _ gv =>
    obtain ⟨vk, vf, hp, hck, hcf, hfs, hsk, hsf⟩ := ih g hvs gv
    exact ⟨.loanShr ℓ_a vk, .loanShr ℓ_r vf, .loanShr_split_keep hp, .loanShr ℓ_a hck, .loanShr ℓ_r hcf, hfs, hsk, fun ρ => hsf ρ⟩
  | @loanShr_split_fresh ℓ_a ℓ_r _ _ _ _ _ ih =>
    cases hvc with | loanShr _ g => cases heval_v with | loanShr _ gv =>
    obtain ⟨vk, vf, hp, hck, hcf, hfs, hsk, hsf⟩ := ih g hvs gv
    exact ⟨.loanShr ℓ_r vk, .loanShr ℓ_a vf, .loanShr_split_fresh hp, .loanShr ℓ_r hck, .loanShr ℓ_a hcf, hfs, hsk, fun ρ => hsf ρ⟩

private theorem abs_mem_absId_of_updateAbsVals {Ω : State} {absId : AbsId} {vals' : List Val}
    {A' : RegionAbs} (hA' : A' ∈ (Ω.updateAbsVals absId vals').abs) :
    ∃ A ∈ Ω.abs, A.absId = A'.absId := by
  rcases Ω with ⟨_, abs⟩
  simp only [State.updateAbsVals, List.mem_map] at hA'
  obtain ⟨A, hA, hEq⟩ := hA'
  refine ⟨A, hA, ?_⟩
  split at hEq <;> subst hEq <;> rfl

private theorem abs_mem_absId_of_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') {A' : RegionAbs} (hA' : A' ∈ Ω'.abs) :
    ∃ A ∈ Ω.abs, A.absId = A'.absId := by
  induction h generalizing w Ω' with
  | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; exact ⟨A', hA', rfl⟩
  | abs absId idx =>
    simp only [State.update] at hupd
    cases hf : Ω.findAbs? absId with
    | none => simp [hf] at hupd
    | some B =>
      simp only [hf] at hupd; split at hupd <;> simp only [Option.some.injEq, reduceCtorEq] at hupd
      subst hupd; exact abs_mem_absId_of_updateAbsVals hA'
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;>
      (split at hupd <;> try contradiction) <;> exact ih hupd hA'

private theorem insideSharedValue_false_of_not_insideBorrowed' {h : Hole}
    (hb : h.insideBorrowedValue = Bool.false) : h.insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h₀ δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hb
    cases δ <;> simp [Hole.insideSharedValue, ValStep.isShared, ValStep.isBorrowed, ih hb.2] at hb ⊢

private theorem evalVal_of_findSharedLoanVal?_eq' {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv}
    (hfind : ∀ ℓ, Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ)
    (hsym : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ))
    {z : Val} {out : Option HLLC.Val} (hev : EvalVal Ω₁ ρ₁ z out) :
    EvalVal Ω₂ ρ₂ z out := by
  induction hev with
  | lit l => exact .lit l
  | sym σ τ => rw [← hsym σ]; exact .sym σ τ
  | pair _ _ iha ihb => exact .pair iha ihb
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hf _ ih => exact .borrowShr τ ((hfind _).trans hf) ih
  | borrowRes τ hf _ ih => exact .borrowRes τ ((hfind _).trans hf) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

private theorem refreshHoleRootEnv_exists_relocate' {S_m : EnvState} {Ω₁_m Ω₂_a : State}
    {h : Hole} {v_m w_h v_new : Val} {u : Unnamed}
    (hwf_m : S_m.WF) (hwf₂_a : Ω₂_a.WF) (hc₂ : StateCoarsen (Ω₁_m.set (.unnamed u) v_new) Ω₂_a)
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook : S_m.Ω.lookup h = some v_m) (hupd : S_m.Ω.update h w_h = some Ω₁_m)
    (hnone₁ : Ω₁_m (.unnamed u) = none) (hw_cnt : ∀ ℓ, w_h.countLoanShr ℓ = 0)
    (hv_cnt : ∀ ℓ, v_new.countLoanShr ℓ ≤ v_m.countLoanShr ℓ)
    (hv_find : ∀ ℓ, v_new.findSharedLoan? ℓ = v_m.findSharedLoan? ℓ)
    (ρ_in : HLLCEnv) (hsym : ∀ σ, ρ_in.lookup? (symVar σ) = S_m.ρ.lookup? (symVar σ)) :
    ∃ ρ', RefreshHoleRootEnv (Ω₁_m.set (.unnamed u) v_new) h ρ_in ρ' := by
  let Ω₂_m := Ω₁_m.set (.unnamed u) v_new
  have hfind : ∀ ℓ, Ω₂_m.findSharedLoanVal? ℓ = S_m.Ω.findSharedLoanVal? ℓ := fun ℓ =>
    findSharedLoanVal?_hole_relocate hwf_m.wf_Ω.allUniqueAbs hwf_m.uniqueLoanShr hnotShr
      hlook hupd hnone₁ (hw_cnt ℓ) (hv_cnt ℓ) (hv_find ℓ)
  cases hr : h.rootIdent? with
  | none => exact ⟨ρ_in, .noneRoot hr⟩
  | some id_r =>
    obtain ⟨ρ', href⟩ := RefreshIdentEnv.exists Ω₂_m id_r ρ_in fun w hw _ =>
      EvalValWithPrev.exists ρ_in w _ fun ℓ hc => by
        have hbor_m := containsBorrowShrRes_of_lookup (h := .id id_r) hw hc
        have hls₂_a := hwf₂_a.borrowShrResHasLoan ℓ ((hc₂.loan_invariants ℓ).2.2.2.2.2.1.mp hbor_m)
        have hls₂_m := (hc₂.loan_invariants ℓ).2.2.1.mpr hls₂_a
        have hamo₂_m := (hwf_m.uniqueLoanShr ℓ).of_hole_move_to_set (valHoleAdditive_countLoanShr ℓ)
          hlook hupd (hwf_m.wf_Ω.allUniqueAbs.uniqueAbsIn h) (hw_cnt ℓ) hnone₁ (hv_cnt ℓ)
        obtain ⟨z, hf₂_m⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr hamo₂_m hls₂_m
        have hf_m := (hfind ℓ).symm.trans hf₂_m
        obtain ⟨hv_z, hev_m⟩ := hwf_m.evalVal_of_findSharedLoanVal? hf_m
        exact ⟨z, some hv_z, hf₂_m, evalVal_of_findSharedLoanVal?_eq' hfind hsym hev_m⟩
    exact ⟨ρ', .someRoot hr href⟩

private theorem forall₂_and_iff {α β : Type _} {P Q : α → β → Prop} {xs : List α} {ys : List β} :
    List.Forall₂ (fun x y => P x y ∧ Q x y) xs ys ↔ List.Forall₂ P xs ys ∧ List.Forall₂ Q xs ys := by
  constructor
  · intro h; induction h with
    | nil => exact ⟨.nil, .nil⟩
    | cons hr _ ih => exact ⟨.cons hr.1 ih.1, .cons hr.2 ih.2⟩
  · rintro ⟨hp, hq⟩; induction hp with
    | nil => exact .nil
    | cons hp₀ _ ih => cases hq with | cons hq₀ hq_tl => exact .cons ⟨hp₀, hq₀⟩ (ih hq_tl)

private theorem isAnonClearable_symFree_noBor {v : Val} (hc : v.isAnonClearable = Bool.true) :
    v.isSymFree = Bool.true ∧ ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | ignored _ | loanMut _ _ => simp [Val.isSymFree, Val.containsBorrowShrRes]
  | left _ _ ih | right _ _ ih => exact ih hc
  | pair a b iha ihb =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at hc
    exact ⟨by simp [Val.isSymFree, (iha hc.1).1, (ihb hc.2).1],
      fun ℓ => by simp [Val.containsBorrowShrRes, (iha hc.1).2 ℓ, (ihb hc.2).2 ℓ]⟩
  | sym _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | loanShr _ _ =>
    simp [Val.isAnonClearable] at hc

private theorem MergeAbs.lift_coarsen_symRho {ρ : HLLCEnv} {A₀_m A₀ A₁_m A₁ A : RegionAbs}
    (hmerge : MergeAbs A₀ A₁ A)
    (hc₀ : AbsCoarsen A₀_m A₀) (hc₁ : AbsCoarsen A₁_m A₁)
    (hs₀ : AbsSymRho ρ A₀_m A₀) (hs₁ : AbsSymRho ρ A₁_m A₁) :
    ∃ A_m, MergeAbs A₀_m A₁_m A_m ∧ AbsCoarsen A_m A ∧ AbsSymRho ρ A_m A := by
  induction hmerge generalizing A₀_m A₁_m with
  | union _ _ absId =>
    exact ⟨{ absId := absId, regions := A₀_m.regions ++ A₁_m.regions, vals := A₀_m.vals ++ A₁_m.vals },
      .union A₀_m A₁_m absId,
      ⟨rfl, by simp [hc₀.regions_eq, hc₁.regions_eq], hc₀.vals_rel.append hc₁.vals_rel⟩,
      hs₀.append hs₁⟩
  | @mutCancel _ _ _ ℓ τ _ _ _ _ hvals₀ hvals₁ _ ih =>
    have hb₀ := forall₂_and_iff.mpr ⟨hc₀.vals_rel, hs₀⟩
    rw [hvals₀, List.append_assoc] at hb₀
    obtain ⟨pre₀_m, _, hA₀_eq, hpre₀, hms₀⟩ := list_forall₂_append_inv_right hb₀
    cases hms₀ with
    | @cons _ _ suf₀_m _ hlm hsuf₀ =>
      cases hlm.1 with
      | loanMut _ _ =>
        have hb₁ := forall₂_and_iff.mpr ⟨hc₁.vals_rel, hs₁⟩
        rw [hvals₁, List.append_assoc] at hb₁
        obtain ⟨pre₁_m, _, hA₁_eq, hpre₁, hms₁⟩ := list_forall₂_append_inv_right hb₁
        cases hms₁ with
        | @cons _ _ suf₁_m _ hbm hsuf₁ =>
          cases hbm.1 with
          | borrowMut _ hign =>
            cases hign with
            | ignored _ =>
              obtain ⟨hp₀_c, hp₀_s⟩ := forall₂_and_iff.mp (hpre₀.append hsuf₀)
              obtain ⟨hp₁_c, hp₁_s⟩ := forall₂_and_iff.mp (hpre₁.append hsuf₁)
              obtain ⟨A_m, hm_m, hcA, hsA⟩ := @ih { A₀_m with vals := pre₀_m ++ suf₀_m }
                { A₁_m with vals := pre₁_m ++ suf₁_m } ⟨hc₀.absId_eq, hc₀.regions_eq, hp₀_c⟩
                ⟨hc₁.absId_eq, hc₁.regions_eq, hp₁_c⟩ hp₀_s hp₁_s
              exact ⟨A_m, .mutCancel (by simpa [List.append_assoc] using hA₀_eq)
                (by simpa [List.append_assoc] using hA₁_eq) hm_m, hcA, hsA⟩
  | @sharedCancel _ _ _ ℓ τ _ _ _ hloan hvals₁ _ ih =>
    obtain ⟨u_loan, hu_mem, hul_vc⟩ := list_forall₂_mem_of_right hc₀.vals_rel hloan
    cases hul_vc with
    | loanShr ℓ _ =>
      have hb₁ := forall₂_and_iff.mpr ⟨hc₁.vals_rel, hs₁⟩
      rw [hvals₁, List.append_assoc] at hb₁
      obtain ⟨pre₁_m, _, hA₁_eq, hpre₁, hms₁⟩ := list_forall₂_append_inv_right hb₁
      cases hms₁ with
      | @cons _ _ suf₁_m _ hbs hsuf₁ =>
        cases hbs.1 with
        | borrowShr _ _ =>
          obtain ⟨hp₁_c, hp₁_s⟩ := forall₂_and_iff.mp (hpre₁.append hsuf₁)
          obtain ⟨A_m, hm_m, hcA, hsA⟩ := @ih A₀_m { A₁_m with vals := pre₁_m ++ suf₁_m }
            hc₀ ⟨hc₁.absId_eq, hc₁.regions_eq, hp₁_c⟩ hs₀ hp₁_s
          exact ⟨A_m, .sharedCancel (τ := τ) hu_mem (by simpa [List.append_assoc] using hA₁_eq) hm_m, hcA, hsA⟩

private theorem exists_update_of_lookup {Ω : State} {h : Hole} {u : Val}
    (hlook : Ω.lookup h = some u) (w : Val) : ∃ Ω', Ω.update h w = some Ω' := by
  induction h generalizing u w with
  | id id => exact ⟨Ω.set id w, rfl⟩
  | abs absId idx =>
    simp only [State.lookup, State.update] at hlook ⊢
    cases hf : Ω.findAbs? absId with
    | none => simp [hf] at hlook
    | some A => simp [(List.getElem?_eq_some_iff.mp (hf ▸ hlook)).1]
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup, State.update] at hlook ⊢ <;>
      (split at hlook <;> try contradiction) <;> exact ih ‹_› _

private theorem sharedReborrowVal_containsSym_keep {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) {σ : SymId} (hk : v_k.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true := by
  induction h with
  | lit _ | borrowShr _ _ => cases hk
  | sym _ _ _ _ => exact hk
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => exact ih hk
  | pair _ _ _ iha ihb =>
    simp only [Val.containsSym, Bool.or_eq_true] at hk ⊢; exact hk.imp iha ihb

private theorem abs_mem_absId_of_rewriteBorrowShr {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) {A' : RegionAbs} (hA' : A' ∈ Ω₂.abs) :
    ∃ A ∈ Ω₁.abs, A.absId = A'.absId := by
  induction hrew generalizing A' with
  | refl => exact ⟨A', hA', rfl⟩
  | step _ _ hupd _ ih => obtain ⟨B, hB, hId⟩ := abs_mem_absId_of_update hupd hA'; obtain ⟨A, hA, hId₀⟩ := ih hB; exact ⟨A, hA, hId₀.trans hId⟩

private theorem abs_mem_absId_of_rewriteBorrowShrRes {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) {A' : RegionAbs} (hA' : A' ∈ Ω₂.abs) :
    ∃ A ∈ Ω₁.abs, A.absId = A'.absId := by
  induction hrew generalizing A' with
  | refl => exact ⟨A', hA', rfl⟩
  | stepShr _ _ hupd _ ih | stepRes _ _ hupd _ ih =>
    obtain ⟨B, hB, hId⟩ := abs_mem_absId_of_update hupd hA'; obtain ⟨A, hA, hId₀⟩ := ih hB; exact ⟨A, hA, hId₀.trans hId⟩

private theorem abs_mem_absId_of_rewriteBorrowShrList {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) {A' : RegionAbs} (hA' : A' ∈ Ω₂.abs) :
    ∃ A ∈ Ω₁.abs, A.absId = A'.absId := by
  induction hrew generalizing A' with
  | nil => exact ⟨A', hA', rfl⟩
  | cons hh _ ih => obtain ⟨B, hB, hId⟩ := ih hA'; obtain ⟨A, hA, hId₀⟩ := abs_mem_absId_of_rewriteBorrowShr hh hB; exact ⟨A, hA, hId₀.trans hId⟩

theorem StateRelEnv.factor_envStateCoarsen {S_a S_b : EnvState}
    (hrel : StateRelEnv S_a S_b) :
    ∀ {S_m : EnvState}, EnvStateCoarsen S_m S_a →
      ∃ S'_m, StateRelEnv S_m S'_m ∧ EnvStateCoarsen S'_m S_b := by
  induction hrel with
  | refl =>
    intro S_m hc; exact ⟨S_m, .refl S_m, hc⟩
  | envEquiv hsym habs hlive htmp =>
    intro S_m hc
    refine ⟨S_m, .refl S_m, hc.wf_m, (StateRelEnv.envEquiv hsym habs hlive htmp).preserves_wf hc.wf_a,
      hc.coarsen, hc.sym_ρ.mono_lookup (fun σ hnf => let ⟨_, h₀, h₁⟩ := hsym σ hnf; h₁.trans h₀.symm), fun A hA => ?_⟩
    obtain ⟨x₀, b₀, x₁, b₁, hm, h₀, hcl₀⟩ := hc.abs_ρ A hA
    obtain ⟨x₀', b₀', x₂, b₂, h₀', h₁, hcl₁⟩ := habs A hA
    rw [h₀] at h₀'; injection h₀' with hE; cases hE
    exact ⟨x₀, b₀, x₂, b₂, hm, h₁, hcl₀.trans hcl₁⟩
  | trans _ _ ih₁ ih₂ =>
    intro S_m hc
    obtain ⟨S₁_m, hr₁, hc₁⟩ := ih₁ hc
    obtain ⟨S₂_m, hr₂, hc₂⟩ := ih₂ hc₁
    exact ⟨S₂_m, .trans hr₁ hr₂, hc₂⟩
  | @toSymbolic S_l Ω_r h v σ τ hv hlook hplain hfresh hupd heval hsize hty huniq =>
    intro S_m hc
    obtain ⟨v_m, hlook_m, hvc⟩ := hc.coarsen.lookup_of_right hlook
    have hvs := hc.sym_ρ.lookup_of_both hc.coarsen hlook_m hlook
    have huniq_m : h.UniqueAbsIn S_m.Ω := (hc.coarsen.uniqueAbsIn_iff h).mpr huniq
    have hupd_m : S_m.Ω.update h v_m = some S_m.Ω := State.update_self_of_lookup_uniqueAbsIn huniq_m hlook_m
    have hp_m := hvc.isPlainVal_eq.trans hplain
    have hsf_m := hvc.isSymFree_left
    have hvc_sym : ValCoarsen v_m (.sym σ τ) :=
      .toSym hp_m hsf_m (hvc.sizeof_eq.trans hsize) (hvc.ty_eq.trans hty)
    have hev_m := hc.evalVal_of_right hvc hvs heval
    have hEq_hv := Option.some.inj (hev_m.det (Val.evalVal_of_plain_symFree S_m.Ω S_m.ρ hp_m hsf_m))
    have hs_mono : StateSymRho (S_l.ρ.set (symVar σ) hv) S_m.Ω S_l.Ω :=
      hc.sym_ρ.mono_lookup fun σ' hnf => by
        have hne : symVar σ' ≠ symVar σ := fun hE => hnf (symVar_inj.mp hE ▸ hfresh)
        simp [hne]
    refine ⟨S_m, .refl S_m, hc.wf_m,
      (StateRelEnv.toSymbolic hlook hplain hfresh hupd heval hsize hty huniq).preserves_wf hc.wf_a,
      hc.coarsen.update hupd_m hupd hvc_sym,
      hs_mono.update hc.coarsen hupd_m hupd (by simp [EnvState.stepTo, ValSymRho.sym_iff, HLLCEnv.lookup?_set, hEq_hv]),
      fun A' hA' => ?_⟩
    obtain ⟨A, hA, hId⟩ := abs_mem_absId_of_update hupd hA'
    obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ A hA
    exact ⟨x₀, b₀, x₁, b₁, hId ▸ hm, by simpa [← hId, (symVar_ne_backVar σ A.absId).symm] using ha, hcl⟩
  | @moveValue S_l Ω₁ h v u τ hv? ρ' hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty =>
    intro S_m hc
    obtain ⟨v_m, hlook_m, hvc⟩ := hc.coarsen.lookup_of_right hlook
    have hvs := hc.sym_ρ.lookup_of_both hc.coarsen hlook_m hlook
    obtain ⟨Ω₁_m, hupd_m, hc₁⟩ := hc.coarsen.update_of_right hupd (.bot τ)
    have hfresh_m : Ω₁_m (.unnamed u) = none := (hc₁.none_iff _).mpr hfresh
    have hwf₂_a := (StateRelEnv.moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty).preserves_wf hc.wf_a
    have hnotShr : h.insideSharedValue = Bool.false := by
      clear hlook hlook_m hnotInAbs hupd hupd_m heval href
      induction h with
      | id _ | abs _ _ => rfl
      | step _ δ ih => cases δ <;> simp_all [Hole.insideBorrowedValue, Hole.insideSharedValue, ValStep.isBorrowed, ValStep.isShared]
    obtain ⟨hv_m?, heval_m⟩ := hc.wf_m.exists_evalHoleOrVal h (v := v_m) fun ℓ hc_b =>
      containsBorrowShrRes_of_lookup hlook_m hc_b
    obtain ⟨ρ'_m, href_m⟩ := refreshHoleRootEnv_exists_relocate' hc.wf_m hwf₂_a.wf_Ω (hc₁.set (.unnamed u) hvc)
      hnotShr hlook_m hupd_m hfresh_m (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ => rfl)
      (S_m.ρ.setOpt (anonVar u) hv_m?)
      (fun σ => HLLCEnv.lookup?_setOpt_of_ne S_m.ρ (identToHLLC_ne_symVar (.unnamed u) σ).symm hv_m?)
    have hr_m : StateRelEnv S_m (S_m.stepTo (Ω₁_m.set (.unnamed u) v_m) ρ'_m) :=
      .moveValue hlook_m (hvc.invariants.1.trans hnoOuterLoan) hnotInBor hnotInAbs hupd_m hfresh_m heval_m href_m
        (hvc.sizeof_eq.trans hsize) (by cases v_m <;> cases hvc <;> simp_all [Val.isBot, Val.isPlainVal])
        (by simpa [stateValTy_eq, hvc.ty_eq] using hty)
    refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m, hwf₂_a, hc₁.set (.unnamed u) hvc,
      ((hc.sym_ρ.update hc.coarsen hupd_m hupd (ValSymRho.of_isSymFree S_l.ρ rfl)).set (.unnamed u) hvs).mono_lookup
        (fun σ _ => (href.lookup?_symVar σ).trans (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (identToHLLC_ne_symVar (.unnamed u) σ).symm hv?)),
      fun A' hA' => ?_⟩
    obtain ⟨A, hA, hId⟩ := abs_mem_absId_of_update hupd hA'
    obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ A hA
    exact ⟨x₀, b₀, x₁, b₁,
      (href_m.lookup?_backVar A'.absId).trans ((HLLCEnv.lookup?_setOpt_of_ne S_m.ρ (identToHLLC_ne_backVar (.unnamed u) A'.absId).symm hv_m?).trans (hId ▸ hm)),
      (href.lookup?_backVar A'.absId).trans ((HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (identToHLLC_ne_backVar (.unnamed u) A'.absId).symm hv?).trans (hId ▸ ha)),
      hcl⟩
  | @toAbs S_l u v As e_src ρ_out hlook hsrc htoAbs hnodup hfresh =>
    intro S_m hc
    obtain ⟨v_m, hlook_m, hvc⟩ := hc.coarsen.get_of_right hlook
    have hvs : ValSymRho S_l.ρ v_m v := hc.sym_ρ.env_rel (.unnamed u) v_m v hlook_m hlook
    cases hb : v.isBot with
    | true =>
      cases v <;> simp only [Val.isBot, Bool.false_eq_true] at hb; rename_i τ₀
      cases hvc with
      | bot _ =>
        cases htoAbs with
        | plain _ _ hp => simp [Val.isPlainVal] at hp
        | empty hp =>
          obtain ⟨e_m, hsm⟩ : ∃ e_m, ToAbsSourceExpr S_m.Ω S_m.ρ u (.bot τ₀) e_m := by
            cases hlk : S_m.ρ.lookup? (anonVar u) with
            | some hv => exact ⟨_, .bound hlk⟩
            | none => exact ⟨_, .unbound rfl hlk⟩
          have hr_m : StateRelEnv S_m (S_m.stepTo ((S_m.Ω.erase (.unnamed u)).pushAbsList []) (S_m.ρ.erase (anonVar u))) :=
            .toAbs hlook_m hsm (.empty hp) hnodup (fun _ h => nomatch h)
          refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m,
            (StateRelEnv.toAbs hlook hsrc (.empty hp) hnodup hfresh).preserves_wf hc.wf_a,
            (hc.coarsen.erase (.unnamed u)).pushAbsList .nil,
            ((hc.sym_ρ.erase (.unnamed u)).pushAbsList .nil).mono_lookup
              (fun σ _ => by simp [HLLCEnv.lookup?_erase, (anonVar_ne_symVar u σ).symm]),
            fun B hB => ?_⟩
          simp only [EnvState.stepTo, State.pushAbsList, State.erase, List.append_nil] at hB
          obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ B hB
          exact ⟨x₀, b₀, x₁, b₁, by simpa [HLLCEnv.lookup?_erase, (anonVar_ne_backVar u B.absId).symm] using hm,
            by simpa [HLLCEnv.lookup?_erase, (anonVar_ne_backVar u B.absId).symm] using ha, hcl⟩
    | false =>
      obtain ⟨hv_a, hlk_a, hevp_a⟩ := hc.wf_a.val_coherent (.unnamed u) v hlook hb
      have he_src : e_src = .val hv_a := hsrc.det (.bound hlk_a)
      have hb_m : v_m.isBot = Bool.false := by cases v_m <;> cases hvc <;> simp_all [Val.isBot, Val.isPlainVal]
      obtain ⟨hv_m, hlk_m, hevp_m⟩ := hc.wf_m.val_coherent (.unnamed u) v_m hlook_m hb_m
      have hagree := hc.valLiveAgree_of_evalValWithPrev hvc hvs hevp_m hevp_a
      have hclean := hc.wf_a.loanShrClean.1 (.unnamed u) v hlook
      obtain ⟨As_m, ρ_out_m, hto_m, hc_As, hs_As, hfr_ρ, hcl_As⟩ :=
        htoAbs.lift_coarsen he_src hvc hvs hagree hclean (S_m.ρ.erase (anonVar u))
      have hnodup_m : (As_m.map RegionAbs.absId).Nodup := by rw [list_forall₂_map_absId hc_As]; exact hnodup
      have hfresh_m : ∀ A_m ∈ As_m, S_m.FreshAbsId A_m.absId := fun A_m hAm => by
        have hmem : A_m.absId ∈ As.map RegionAbs.absId :=
          list_forall₂_map_absId hc_As ▸ List.mem_map_of_mem hAm
        obtain ⟨A, hA, hId⟩ := List.mem_map.mp hmem
        exact hId ▸ (hc.coarsen.freshAbsId_iff _).mpr (hfresh A hA)
      have hr_m : StateRelEnv S_m (S_m.stepTo ((S_m.Ω.erase (.unnamed u)).pushAbsList As_m) ρ_out_m) :=
        .toAbs hlook_m (.bound hlk_m) hto_m hnodup_m hfresh_m
      refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m,
        (StateRelEnv.toAbs hlook hsrc htoAbs hnodup hfresh).preserves_wf hc.wf_a,
        (hc.coarsen.erase (.unnamed u)).pushAbsList hc_As,
        ((hc.sym_ρ.erase (.unnamed u)).pushAbsList hs_As).mono_lookup
          (fun σ _ => (hfr_ρ (symVar σ) (fun a _ => symVar_ne_backVar σ a)).2.trans
            (by simp [HLLCEnv.lookup?_erase, (anonVar_ne_symVar u σ).symm])),
        fun B hB => ?_⟩
      simp only [EnvState.stepTo, State.pushAbsList, State.erase] at hB
      rcases List.mem_append.mp hB with hB_old | hB_new
      · obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ B hB_old
        obtain ⟨mr, ar⟩ := hfr_ρ (backVar B.absId) fun a ha_mem hEq => by
          obtain ⟨A, hA, rfl⟩ := List.mem_map.mp ha_mem
          exact hfresh A hA ⟨B, hB_old, backVar_inj.mp hEq⟩
        exact ⟨x₀, b₀, x₁, b₁,
          mr.trans (by simpa [HLLCEnv.lookup?_erase, (anonVar_ne_backVar u B.absId).symm] using hm),
          ar.trans (by simpa [HLLCEnv.lookup?_erase, (anonVar_ne_backVar u B.absId).symm] using ha), hcl⟩
      · exact hcl_As B hB_new
  | @mergeAbs S_l A₀ A₁ A ρ_out hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    intro S_m hc
    cases hmerge with
    | mk hm =>
      obtain ⟨A₀_m, hA₀_m, hc₀⟩ := hc.coarsen.findAbs?_of_right hA₀
      obtain ⟨A₁_m, hA₁_m, hc₁⟩ := hc.coarsen.findAbs?_of_right hA₁
      have hs₀ : AbsSymRho S_l.ρ A₀_m A₀ := hc.sym_ρ.findAbs?_of_both hc.coarsen hA₀_m hA₀
      have hs₁ : AbsSymRho S_l.ρ A₁_m A₁ := hc.sym_ρ.findAbs?_of_both hc.coarsen hA₁_m hA₁
      obtain ⟨A_m, hm_m, hcA, hsA⟩ := hm.lift_coarsen_symRho hc₀ hc₁ hs₀ hs₁
      have hc_rem : StateCoarsen ((S_m.Ω.removeAbs A₀_m.absId).removeAbs A₁_m.absId)
          ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId) := by
        rw [hc₀.absId_eq, hc₁.absId_eq]; exact (hc.coarsen.removeAbs A₀.absId).removeAbs A₁.absId
      have hr_m : StateRelEnv S_m
          (S_m.stepTo (((S_m.Ω.removeAbs A₀_m.absId).removeAbs A₁_m.absId).pushAbs A_m)
            (applyMergeAbsHLLC A₀_m A₁_m A_m S_m.ρ)) :=
        .mergeAbs (by simpa [EnvState.findAbs?, hc₀.absId_eq] using hA₀_m)
          (by simpa [EnvState.findAbs?, hc₁.absId_eq] using hA₁_m)
          (by rwa [hc₀.absId_eq, hc₁.absId_eq]) (.mk hm_m)
          (by simpa [EnvState.UniqueAbsAt, hc₀.absId_eq] using (hc.coarsen.uniqueAbsAt_iff _).mpr huniq₀)
          (by simpa [EnvState.UniqueAbsAt, hc₁.absId_eq] using (hc.coarsen.uniqueAbsAt_iff _).mpr huniq₁)
          (by rw [hcA.absId_eq]; exact (hc_rem.freshAbsId_iff _).mpr hfreshAbs)
          (fun ℓ h₁ h₂ hls => by
            rw [(hc₁.invariants ℓ).2.2.2.2.1] at h₁; rw [(hcA.invariants ℓ).2.2.2.2.1] at h₂
            exact hnoDupShr ℓ h₁ h₂ ((hc_rem.loan_invariants ℓ).2.2.1.mp hls))
          (fun ℓ h₁ h₂ => by
            rw [(hc₀.invariants ℓ).2.2.1] at h₁; rw [(hcA.invariants ℓ).2.2.1] at h₂
            obtain ⟨hf, hcl⟩ := hnoDupMut ℓ h₁ h₂
            exact ⟨(hc_rem.loan_invariants ℓ).2.1.mpr hf, (hcA.invariants ℓ).1.trans hcl⟩)
      refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m,
        (StateRelEnv.mergeAbs hA₀ hA₁ hne (.mk hm) huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut).preserves_wf hc.wf_a,
        hc_rem.pushAbs hcA,
        by dsimp [EnvState.stepTo]; rw [hc₀.absId_eq, hc₁.absId_eq]
           exact (((hc.sym_ρ.removeAbs hc.coarsen A₀.absId).removeAbs (hc.coarsen.removeAbs A₀.absId) A₁.absId).pushAbs hsA).mono_lookup
             fun σ _ => by unfold applyMergeAbsHLLC; dsimp only; simp [HLLCEnv.lookup?_erase, symVar_ne_backVar σ],
        fun B hB => ?_⟩
      simp only [EnvState.stepTo, State.pushAbs] at hB ⊢
      rcases List.mem_append.mp hB with hB_rem | hBA
      · have hneA : backVar B.absId ≠ backVar A.absId := fun hE => hfreshAbs ⟨B, hB_rem, backVar_inj.mp hE⟩
        have hneA_m : backVar B.absId ≠ backVar A_m.absId := by rwa [hcA.absId_eq]
        simp only [State.removeAbs, List.mem_filter, bne_iff_ne] at hB_rem
        have hne₀ : backVar B.absId ≠ backVar A₀.absId := mt backVar_inj.mp hB_rem.1.2
        have hne₁ : backVar B.absId ≠ backVar A₁.absId := mt backVar_inj.mp hB_rem.2
        have hne₀_m : backVar B.absId ≠ backVar A₀_m.absId := by rwa [hc₀.absId_eq]
        have hne₁_m : backVar B.absId ≠ backVar A₁_m.absId := by rwa [hc₁.absId_eq]
        obtain ⟨x₀, b₀, x₁, b₁, hm_b, ha_b, hcl⟩ := hc.abs_ρ B hB_rem.1.1
        exact ⟨x₀, b₀, x₁, b₁,
          by unfold applyMergeAbsHLLC; dsimp only; simpa [HLLCEnv.lookup?_erase, hneA_m, hne₁_m, hne₀_m] using hm_b,
          by unfold applyMergeAbsHLLC; dsimp only; simpa [HLLCEnv.lookup?_erase, hneA, hne₁, hne₀] using ha_b, hcl⟩
      · simp only [List.mem_singleton] at hBA; subst hBA
        obtain ⟨_, _, _, _, hm₀, ha₀, hcl₀⟩ := hc.abs_ρ A₀ (List.mem_of_find?_eq_some hA₀)
        obtain ⟨_, _, _, _, hm₁, ha₁, hcl₁⟩ := hc.abs_ρ A₁ (List.mem_of_find?_eq_some hA₁)
        exact applyMergeAbsHLLC_closureEquiv hc₀ hc₁ hcA hc.wf_m.no_tmp hc.wf_a.no_tmp hm₀ ha₀ hm₁ ha₁ hcl₀ hcl₁
  | @clearAbs S_l A hA hempty huniq =>
    intro S_m hc
    obtain ⟨A_m, hA_m, hcA⟩ := hc.coarsen.findAbs?_of_right hA
    have hempty_m : A_m.vals = [] :=
      List.eq_nil_of_length_eq_zero (hcA.vals_rel.length_eq.trans (by simp [hempty]))
    have huniq_m : S_m.UniqueAbsAt A_m.absId := by
      simpa [EnvState.UniqueAbsAt, hcA.absId_eq] using (hc.coarsen.uniqueAbsAt_iff _).mpr huniq
    have hr_m : StateRelEnv S_m (S_m.stepTo (S_m.Ω.removeAbs A_m.absId) (S_m.ρ.erase (backVar A_m.absId))) :=
      .clearAbs (by simpa [EnvState.findAbs?, hcA.absId_eq] using hA_m) hempty_m huniq_m
    refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m,
      (StateRelEnv.clearAbs hA hempty huniq).preserves_wf hc.wf_a,
      by dsimp [EnvState.stepTo]; rw [hcA.absId_eq]; exact hc.coarsen.removeAbs A.absId,
      by dsimp [EnvState.stepTo]; rw [hcA.absId_eq]
         exact (hc.sym_ρ.mono_lookup fun σ _ => by simp [HLLCEnv.lookup?_erase, symVar_ne_backVar σ A.absId]).removeAbs hc.coarsen A.absId,
      fun B hB => ?_⟩
    dsimp only [EnvState.stepTo] at hB ⊢
    simp only [State.removeAbs, List.mem_filter, bne_iff_ne] at hB
    have hne_b : backVar B.absId ≠ backVar A.absId := fun hE => hB.2 (backVar_inj.mp hE)
    obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ B hB.1
    exact ⟨x₀, b₀, x₁, b₁, by simpa [hcA.absId_eq, HLLCEnv.lookup?_erase, hne_b] using hm,
      by simpa [HLLCEnv.lookup?_erase, hne_b] using ha, hcl⟩
  | @freshMutLoan S_l Ω₁ h v ℓ τ u hv? ρ' hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty =>
    intro S_m hc
    obtain ⟨v_m, hlook_m, hvc⟩ := hc.coarsen.lookup_of_right hlook
    have hvs := hc.sym_ρ.lookup_of_both hc.coarsen hlook_m hlook
    obtain ⟨Ω₁_m, hupd_m, hc₁⟩ := hc.coarsen.update_of_right hupd (.loanMut ℓ τ)
    have hfreshAnon_m : Ω₁_m (.unnamed u) = none := (hc₁.none_iff _).mpr hfreshAnon
    have hwf₂_a := (StateRelEnv.freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty).preserves_wf hc.wf_a
    obtain ⟨hv_m?, heval_m⟩ := hc.wf_m.exists_evalHoleOrVal h (v := v_m) fun ℓ' hc_b =>
      containsBorrowShrRes_of_lookup hlook_m hc_b
    obtain ⟨ρ'_m, href_m⟩ := refreshHoleRootEnv_exists_relocate' hc.wf_m hwf₂_a.wf_Ω (hc₁.set (.unnamed u) (.borrowMut ℓ hvc))
      hnotInShr hlook_m hupd_m hfreshAnon_m (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ => rfl)
      (initFreshMutLoanRootEnv h v_m τ (S_m.ρ.setOpt (anonVar u) hv_m?))
      (fun σ => (initFreshMutLoanRootEnv_lookup?_symVar h v_m τ _ σ).trans
        (HLLCEnv.lookup?_setOpt_of_ne S_m.ρ (identToHLLC_ne_symVar (.unnamed u) σ).symm hv_m?))
    have hr_m : StateRelEnv S_m (S_m.stepTo (Ω₁_m.set (.unnamed u) (.borrowMut ℓ v_m)) ρ'_m) :=
      .freshMutLoan hlook_m ((hc.coarsen.loan_invariants ℓ).2.1.mpr hfreshLoan) hupd_m hfreshAnon_m heval_m href_m
        (hvc.sizeof_eq.trans hsize) hnotInShr hnotInAbs (by simpa [stateValTy_eq, hvc.ty_eq] using hty)
    have hvs_bm : ValSymRho S_l.ρ (.borrowMut ℓ v_m) (.borrowMut ℓ v) := hvs
    refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m, hwf₂_a, hc₁.set (.unnamed u) (.borrowMut ℓ hvc),
      ((hc.sym_ρ.update hc.coarsen hupd_m hupd (ValSymRho.of_isSymFree S_l.ρ rfl)).set (.unnamed u) hvs_bm).mono_lookup
        (fun σ _ => (href.lookup?_symVar σ).trans ((initFreshMutLoanRootEnv_lookup?_symVar h v τ _ σ).trans
          (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (identToHLLC_ne_symVar (.unnamed u) σ).symm hv?))),
      fun A' hA' => ?_⟩
    obtain ⟨A, hA, hId⟩ := abs_mem_absId_of_update hupd hA'
    obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ A hA
    exact ⟨x₀, b₀, x₁, b₁,
      (href_m.lookup?_backVar A'.absId).trans ((initFreshMutLoanRootEnv_lookup?_backVar h v_m τ _ A'.absId).trans
        ((HLLCEnv.lookup?_setOpt_of_ne S_m.ρ (identToHLLC_ne_backVar (.unnamed u) A'.absId).symm hv_m?).trans (hId ▸ hm))),
      (href.lookup?_backVar A'.absId).trans ((initFreshMutLoanRootEnv_lookup?_backVar h v τ _ A'.absId).trans
        ((HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (identToHLLC_ne_backVar (.unnamed u) A'.absId).symm hv?).trans (hId ▸ ha))),
      hcl⟩
  | @freshSharedLoan S_l Ω_r h v ℓ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    intro S_m hc
    obtain ⟨v_m, hlook_m, hvc⟩ := hc.coarsen.lookup_of_right hlook
    obtain ⟨Ω'_m, hupd_m, hc'⟩ := hc.coarsen.update_of_right hupd (.loanShr ℓ hvc)
    have hnotLoanShr_m : ∀ ℓ₀ w, v_m ≠ .loanShr ℓ₀ w := by
      rintro ℓ₀ w rfl
      cases hvc with
      | toSym hplain _ _ _ => simp [Val.isPlainVal] at hplain
      | loanShr _ _ => exact hnotLoanShr ℓ₀ _ rfl
    have hr_m : StateRelEnv S_m (S_m.stepTo Ω'_m S_m.ρ) :=
      .freshSharedLoan hlook_m ((hc.coarsen.loan_invariants ℓ).2.1.mpr hfreshLoan) hupd_m hnotLoanShr_m
        ((hc.coarsen.uniqueAbsIn_iff h).mpr huniq) hnotStepShr (by rwa [hvc.canTakeImmBor_eq])
    have hvs := hc.sym_ρ.lookup_of_both hc.coarsen hlook_m hlook
    refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m,
      (StateRelEnv.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan).preserves_wf hc.wf_a,
      hc', hc.sym_ρ.update hc.coarsen hupd_m hupd (hvs : ValSymRho S_l.ρ (.loanShr ℓ v_m) (.loanShr ℓ v)),
      fun A' hA' => ?_⟩
    obtain ⟨A, hA, hId⟩ := abs_mem_absId_of_update hupd hA'
    obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ A hA
    exact ⟨x₀, b₀, x₁, b₁, hId ▸ hm, hId ▸ ha, hcl⟩
  | @reborrowMutBorrow S_l Ω₁ h ℓ₀ ℓ₁ v τ u hv? hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    intro S_m hc
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.coarsen.lookup_of_right hlook
    have hvs_b := hc.sym_ρ.lookup_of_both hc.coarsen hlook_m hlook
    cases huvc with
    | @borrowMut _ v_m _ hvc =>
      obtain ⟨Ω₁_m, hupd_m, hc₁⟩ := hc.coarsen.update_of_right hupd (.borrowMut ℓ₁ hvc)
      obtain ⟨hv_m?, heval_m⟩ := hc.wf_m.exists_evalHoleOrVal h (v := v_m) fun ℓ' hc_bor =>
        containsBorrowShrRes_of_lookup (h := .step h .borrowMut) (by simp [State.lookup, hlook_m]) hc_bor
      have hr_m : StateRelEnv S_m (S_m.stepTo (Ω₁_m.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (S_m.ρ.setOpt (anonVar u) hv_m?)) :=
        .reborrowMutBorrow hlook_m ((hc.coarsen.loan_invariants ℓ₁).2.1.mpr hfreshLoan) hupd_m
          ((hc₁.none_iff _).mpr hfreshAnon) heval_m (hvc.sizeof_eq.trans hsize)
          ((hc.coarsen.uniqueAbsIn_iff h).mpr huniq) (by simpa [stateValTy_eq, hvc.ty_eq] using hty)
      have hvs_b' : ValSymRho S_l.ρ (.borrowMut ℓ₁ v_m) (.borrowMut ℓ₁ v) := hvs_b
      refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m,
        (StateRelEnv.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty).preserves_wf hc.wf_a,
        hc₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)),
        ((hc.sym_ρ.update hc.coarsen hupd_m hupd hvs_b').set (.unnamed u) (ValSymRho.of_isSymFree S_l.ρ rfl)).mono_lookup
          (fun σ _ => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (identToHLLC_ne_symVar (.unnamed u) σ).symm hv?),
        fun A' hA' => ?_⟩
      obtain ⟨A, hA, hId⟩ := abs_mem_absId_of_update hupd hA'
      obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ A hA
      exact ⟨x₀, b₀, x₁, b₁,
        (HLLCEnv.lookup?_setOpt_of_ne S_m.ρ (identToHLLC_ne_backVar (.unnamed u) A'.absId).symm hv_m?).trans (hId ▸ hm),
        (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (identToHLLC_ne_backVar (.unnamed u) A'.absId).symm hv?).trans (hId ▸ ha), hcl⟩
  | @freshSharedBorrow S_l h ℓ v u τ hv? hlook hfreshAnon heval hty =>
    intro S_m hc
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.coarsen.lookup_of_right hlook
    cases huvc with
    | @loanShr _ v_m _ hvc =>
      obtain ⟨hv_m?, heval_m⟩ := hc.wf_m.exists_evalHoleOrVal h (v := v_m) fun ℓ' hc_bor =>
        containsBorrowShrRes_of_lookup (h := .step h .loanShr) (by simp [State.lookup, hlook_m]) hc_bor
      have hr_m : StateRelEnv S_m (S_m.stepTo (S_m.Ω.set (.unnamed u) (.borrowShr ℓ τ)) (S_m.ρ.setOpt (anonVar u) hv_m?)) :=
        .freshSharedBorrow hlook_m ((hc.coarsen.none_iff _).mpr hfreshAnon) heval_m (by rwa [hvc.ty_eq])
      refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m,
        (StateRelEnv.freshSharedBorrow hlook hfreshAnon heval hty).preserves_wf hc.wf_a,
        hc.coarsen.set (.unnamed u) (.borrowShr ℓ τ),
        (hc.sym_ρ.set (.unnamed u) (ValSymRho.of_isSymFree S_l.ρ rfl)).mono_lookup
          (fun σ _ => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (identToHLLC_ne_symVar (.unnamed u) σ).symm hv?),
        fun A hA => ?_⟩
      obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ A hA
      exact ⟨x₀, b₀, x₁, b₁,
        (HLLCEnv.lookup?_setOpt_of_ne S_m.ρ (identToHLLC_ne_backVar (.unnamed u) A.absId).symm hv_m?).trans hm,
        (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (identToHLLC_ne_backVar (.unnamed u) A.absId).symm hv?).trans ha, hcl⟩
  | @reborrowSharedLoan S_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv?
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    intro S_m hc
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.coarsen.lookup_of_right hlook
    have hvs_l := hc.sym_ρ.lookup_of_both hc.coarsen hlook_m hlook
    cases huvc with
    | @loanShr _ v_m _ hvc =>
      have hvs : ValSymRho S_l.ρ v_m v := hvs_l
      have huniq_m : h_loan.UniqueAbsIn S_m.Ω := (hc.coarsen.uniqueAbsIn_iff h_loan).mpr huniq
      have hf₀ := State.findSharedLoanVal?_of_lookup_loanShr (hc.wf_a.uniqueLoanShr ℓ₀) hlook huniq
      obtain ⟨hv_v, hev_v⟩ := hc.wf_a.evalVal_of_findSharedLoanVal? hf₀
      cases EvalHoleOrVal.of_evalVal_some hev_v heval
      obtain ⟨hv_m?, heval_m⟩ := hc.wf_m.exists_evalHoleOrVal h_loan (v := v_m) fun ℓ' hc_bor =>
        containsBorrowShrRes_of_lookup (h := .step h_loan .loanShr) (by simp [State.lookup, hlook_m]) hc_bor
      cases EvalHoleOrVal.of_evalVal_some (hc.evalVal_of_right hvc hvs hev_v) heval_m
      obtain ⟨v_k_m, v_f_m, hpart_m, hck, hcf, hfs_f, hsk, hsf_bind⟩ :=
        SharedReborrowVal.lift_coarsen_symRho hc hpart hvc hvs hev_v
      let lamU : HLLC.Val := .lam (tmpVar 0) (.val (.lit .unit))
      let ρ'_a := (bindValSymsOptEnv v_fresh (some hv_v) S_l.ρ).set (backVar absId) lamU
      have hlk_old : ∀ σ, ¬ S_l.Ω.FreshSym σ → ρ'_a.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ) := fun σ hnf => by
        have hcf_f : v_fresh.containsSym σ = Bool.false := by
          cases h : v_fresh.containsSym σ
          · rfl
          · exact False.elim (hnf (hfs_f σ h))
        dsimp [ρ'_a, bindValSymsOptEnv]; rw [HLLCEnv.lookup?_set]; simp only [symVar_ne_backVar σ absId, ↓reduceIte]
        exact lookup?_bindValSymsEnv_of_containsSym_false hv_v S_l.ρ hcf_f
      have hs_mono : StateSymRho ρ'_a S_m.Ω S_l.Ω := hc.sym_ρ.mono_lookup hlk_old
      have hsk' : ValSymRho ρ'_a v_k_m v_keep := hsk.mono_lookup fun σ hk =>
        hlk_old σ fun hf => hf (State.containsSym_of_lookup hlook (by simpa [Val.containsSym] using sharedReborrowVal_containsSym_keep hpart hk))
      have hsf' : ValSymRho ρ'_a v_f_m v_fresh := (hsf_bind S_l.ρ).mono_lookup fun σ _ => by
        dsimp [ρ'_a, bindValSymsOptEnv]; rw [HLLCEnv.lookup?_set]; simp [symVar_ne_backVar σ absId]
      obtain ⟨Ω₁_m, hupd_m, hc₁⟩ := hc.coarsen.update_of_right hupd (.loanShr ℓ₁ hcf)
      have hs₁ : StateSymRho ρ'_a Ω₁_m Ω₁ := hs_mono.update hc.coarsen hupd_m hupd hsf'
      obtain ⟨Ω₂_m, hrew_m, hc₂, hs₂, hnoMut_m⟩ :
          ∃ Ω₂_m, RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁_m Ω₂_m ∧ StateCoarsen Ω₂_m Ω₂ ∧
            StateSymRho ρ'_a Ω₂_m Ω₂ ∧ (Ω₁_m = Ω₂_m ∨ (¬ Ω₂_m.containsBorrowShrRes ℓ₀ → Ω₂_m.FreshLoan ℓ₀)) := by
        rcases hnoMut with rfl | hnoMut_r
        · exact ⟨Ω₁_m, .refl Ω₁_m, hc₁, hs₁, .inl rfl⟩
        · obtain ⟨Ω₂_m, hrew_m, hc₂, hs₂⟩ := hrew.lift_coarsen_symRho hc₁ hs₁
          exact ⟨Ω₂_m, hrew_m, hc₂, hs₂, .inr fun hnb => (hc₂.loan_invariants ℓ₀).2.1.mpr
            (hnoMut_r fun hb => hnb ((hc₂.loan_invariants ℓ₀).2.2.2.2.2.1.mpr hb))⟩
      obtain ⟨Ω₃_m, hrewSplits_m, hc₃, hs₃⟩ := hrewSplits.lift_coarsen_symRho hc₂ hs₂
      have huniqInner_m : ∀ Ω_cm, S_m.Ω.update h_loan (.lit .unit) = some Ω_cm →
          ∀ ℓ' ∈ v_m.allLoansShr, ¬ Ω_cm.containsLoanShr ℓ' ∧ ¬ Ω_cm.containsLoanMut ℓ' ∧ ¬ Ω_cm.containsBorrowMut ℓ' :=
        fun Ω_cm hupd_cm ℓ' hℓ' => by
          obtain ⟨Ω_c, hupd_c⟩ := exists_update_of_lookup hlook (.lit .unit)
          have hc_c := hc.coarsen.update hupd_cm hupd_c (.lit .unit)
          obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' (hvc.invariants.2.2.2.2.1 ▸ hℓ')
          exact ⟨fun c => h₁ ((hc_c.loan_invariants ℓ').2.2.1.mp c),
                 fun c => h₂ ((hc_c.loan_invariants ℓ').2.2.2.1.mp c),
                 fun c => h₃ ((hc_c.loan_invariants ℓ').2.2.2.2.1.mp c)⟩
      have hr_m := StateRelEnv.reborrowSharedLoan (regions := regions) hlook_m hpart_m
        ((hc.coarsen.loan_invariants ℓ₁).2.1.mpr hfreshLoan) ((hc.coarsen.freshAbsId_iff absId).mpr hfreshAbs)
        hupd_m (fun c => hnoLoanShr ((hc₁.loan_invariants ℓ₀).2.2.1.mp c)) hrew_m heval_m hnoMut_m
        (hvc.invariants.2.2.2.2.1 ▸ hnodupInner) huniqInner_m huniq_m
        (fun p hp => (hc.coarsen.loan_invariants p.2).2.1.mpr (hfreshSplits p hp))
        hneSplits hnodupSplits hrewSplits_m
      refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m,
        (StateRelEnv.reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
          hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits).preserves_wf hc.wf_a,
        hc₃.pushAbs ⟨rfl, rfl, .cons (hcf.ty_eq ▸ .borrowShr ℓ₁ v_fresh.ty) (.cons (.loanShr ℓ₀ hck) .nil)⟩,
        hs₃.pushAbs (.cons trivial (.cons hsk' .nil)),
        fun A' hA' => ?_⟩
      rcases List.mem_append.mp hA' with hA₃ | hA_new
      · obtain ⟨A₂, hA₂, hId₂⟩ := abs_mem_absId_of_rewriteBorrowShrList hrewSplits hA₃
        obtain ⟨A₁, hA₁, hId₁⟩ := abs_mem_absId_of_rewriteBorrowShrRes hrew hA₂
        obtain ⟨A₀, hA₀, hId₀⟩ := abs_mem_absId_of_update hupd hA₁
        have hId : A₀.absId = A'.absId := hId₀.trans (hId₁.trans hId₂)
        have hne : backVar A'.absId ≠ backVar absId := fun hE => hfreshAbs ⟨A₀, hA₀, hId.trans (backVar_inj.mp hE)⟩
        obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ A₀ hA₀
        refine ⟨x₀, b₀, x₁, b₁, ?_, ?_, hcl⟩
        · dsimp [EnvState.stepTo, bindValSymsOptEnv]
          rw [bindValSymsEnv_of_isSymFree hv_v S_m.ρ hcf.isSymFree_left, HLLCEnv.lookup?_set]
          simp only [hne, ↓reduceIte]; exact hId ▸ hm
        · dsimp [EnvState.stepTo, bindValSymsOptEnv]
          rw [HLLCEnv.lookup?_set]; simp only [hne, ↓reduceIte]
          rw [HLLCEnv.lookup?_bindValSymsEnv_backVar]; exact hId ▸ ha
      · simp only [List.mem_singleton] at hA_new; subst hA_new
        exact ⟨_, _, _, _,
          by dsimp [EnvState.stepTo]; rw [HLLCEnv.lookup?_set, ite_eq_left rfl],
          by dsimp [EnvState.stepTo]; rw [HLLCEnv.lookup?_set, ite_eq_left rfl], .refl _⟩
  | @absEndSharedLoan S_l Ω_r h ℓ v hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    intro S_m hc
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.coarsen.lookup_of_right hlook
    have hvs_l := hc.sym_ρ.lookup_of_both hc.coarsen hlook_m hlook
    cases huvc with
    | loanShr _ hvc =>
      obtain ⟨Ω'_m, hupd_m, hc'⟩ := hc.coarsen.update_of_right hupd hvc
      have hr_m : StateRelEnv S_m (S_m.stepTo Ω'_m S_m.ρ) :=
        .absEndSharedLoan hinAbs hlook_m
          (fun hb => hnoBor ((hc.coarsen.loan_invariants ℓ).2.2.2.2.2.1.mp hb))
          hupd_m ((hc'.loan_invariants ℓ).2.1.mpr hfreshLoan)
          ((hc.coarsen.uniqueAbsIn_iff h).mpr huniq)
      refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m,
        (StateRelEnv.absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq).preserves_wf hc.wf_a,
        hc', hc.sym_ρ.update hc.coarsen hupd_m hupd hvs_l, fun A' hA' => ?_⟩
      obtain ⟨A, hA, hId⟩ := abs_mem_absId_of_update hupd hA'
      obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ A hA
      exact ⟨x₀, b₀, x₁, b₁, hId ▸ hm, hId ▸ ha, hcl⟩
  | @absEndDupSharedBorrow S_l A ℓ τ₁ τ₂ pre suf hA hvals hloan huniq =>
    intro S_m hc
    obtain ⟨A_m, hA_m, hcA⟩ := hc.coarsen.findAbs?_of_right hA
    have hr := hcA.vals_rel
    have hs : List.Forall₂ (ValSymRho S_l.ρ) A_m.vals A.vals := hc.sym_ρ.findAbs?_of_both hc.coarsen hA_m hA
    rw [hvals, List.append_assoc] at hr hs
    obtain ⟨pre_m, mid_suf_m, hAm_eq, hpre, hms⟩ := list_forall₂_append_inv_right hr
    obtain ⟨pre_s, ms_s, hAm_s, hpre_s, hms_s⟩ := list_forall₂_append_inv_right hs
    obtain ⟨rfl, rfl⟩ := List.append_inj (hAm_eq.symm.trans hAm_s) (hpre.length_eq.trans hpre_s.length_eq.symm)
    cases hms with
    | cons hbs₁ hms' =>
      cases hbs₁ with
      | borrowShr _ _ =>
        cases hms' with
        | @cons _ _ suf_m _ hbs₂ hsuf =>
          cases hbs₂ with
          | borrowShr _ _ =>
            cases hms_s with
            | cons hbs_s hms_s' =>
              cases hms_s' with
              | cons _ hsuf_s =>
                have ⟨h_l, v_l, hlook_l⟩ := hloan
                obtain ⟨u_lm, hlook_lm, hulvc⟩ := hc.coarsen.lookup_of_right hlook_l
                cases hulvc with
                | loanShr _ _ =>
                  have huniq_m : S_m.UniqueAbsAt A_m.absId := by
                    simpa [EnvState.UniqueAbsAt, hcA.absId_eq] using (hc.coarsen.uniqueAbsAt_iff _).mpr huniq
                  have hvals_m : A_m.vals = pre_m ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf_m := by
                    simpa [List.append_assoc] using hAm_eq
                  have hr_m : StateRelEnv S_m (S_m.stepTo (S_m.Ω.updateAbsVals A_m.absId (pre_m ++ [.borrowShr ℓ τ₁] ++ suf_m)) S_m.ρ) :=
                    .absEndDupSharedBorrow (by simpa [EnvState.findAbs?, hcA.absId_eq] using hA_m) hvals_m ⟨h_l, _, hlook_lm⟩ huniq_m
                  refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m,
                    (StateRelEnv.absEndDupSharedBorrow hA hvals hloan huniq).preserves_wf hc.wf_a,
                    by dsimp [EnvState.stepTo]; rw [hcA.absId_eq]; exact hc.coarsen.updateAbsVals A.absId ((hpre.append (.cons (.borrowShr ℓ τ₁) .nil)).append hsuf),
                    by dsimp [EnvState.stepTo]; rw [hcA.absId_eq]; exact hc.sym_ρ.updateAbsVals hc.coarsen A.absId ((hpre_s.append (.cons hbs_s .nil)).append hsuf_s),
                    fun A' hA' => ?_⟩
                  obtain ⟨B, hB, hId⟩ := abs_mem_absId_of_updateAbsVals hA'
                  obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ B hB
                  exact ⟨x₀, b₀, x₁, b₁, hId ▸ hm, hId ▸ ha, hcl⟩
  | @reborrowSharedBorrow S_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv?
      hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    intro S_m hc
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.coarsen.lookup_of_right hloan
    have hvs_l := hc.sym_ρ.lookup_of_both hc.coarsen hlook_m hloan
    cases huvc with
    | @loanShr _ v_m _ hvc =>
      have hvs : ValSymRho S_l.ρ v_m v := hvs_l
      have huniq_m : h_loan.UniqueAbsIn S_m.Ω := (hc.coarsen.uniqueAbsIn_iff h_loan).mpr huniq
      have hf₀ := State.findSharedLoanVal?_of_lookup_loanShr (hc.wf_a.uniqueLoanShr ℓ₀) hloan huniq
      obtain ⟨hv_v, hev_v⟩ := hc.wf_a.evalVal_of_findSharedLoanVal? hf₀
      cases EvalHoleOrVal.of_evalVal_some hev_v heval
      obtain ⟨hv_m?, heval_m⟩ := hc.wf_m.exists_evalHoleOrVal h_loan (v := v_m) fun ℓ' hc_bor =>
        containsBorrowShrRes_of_lookup (h := .step h_loan .loanShr) (by simp [State.lookup, hlook_m]) hc_bor
      cases EvalHoleOrVal.of_evalVal_some (hc.evalVal_of_right hvc hvs hev_v) heval_m
      obtain ⟨v_k_m, v_f_m, hpart_m, hck, hcf, hfs_f, hsk, hsf_bind⟩ :=
        SharedReborrowVal.lift_coarsen_symRho hc hpart hvc hvs hev_v
      let lamU : HLLC.Val := .lam (tmpVar 0) (.val (.lit .unit))
      let ρ'_a := (bindValSymsOptEnv v_fresh (some hv_v) S_l.ρ).set (backVar absId) lamU
      have hlk_old : ∀ σ, ¬ S_l.Ω.FreshSym σ → ρ'_a.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ) := fun σ hnf => by
        have hcf_f : v_fresh.containsSym σ = Bool.false := by
          cases h : v_fresh.containsSym σ
          · rfl
          · exact False.elim (hnf (hfs_f σ h))
        dsimp [ρ'_a, bindValSymsOptEnv]; rw [HLLCEnv.lookup?_set]; simp only [symVar_ne_backVar σ absId, ↓reduceIte]
        exact lookup?_bindValSymsEnv_of_containsSym_false hv_v S_l.ρ hcf_f
      have hs_mono : StateSymRho ρ'_a S_m.Ω S_l.Ω := hc.sym_ρ.mono_lookup hlk_old
      have hsk' : ValSymRho ρ'_a v_k_m v_keep := hsk.mono_lookup fun σ hk =>
        hlk_old σ fun hf => hf (State.containsSym_of_lookup hloan (by simpa [Val.containsSym] using sharedReborrowVal_containsSym_keep hpart hk))
      have hsf' : ValSymRho ρ'_a v_f_m v_fresh := (hsf_bind S_l.ρ).mono_lookup fun σ _ => by
        dsimp [ρ'_a, bindValSymsOptEnv]; rw [HLLCEnv.lookup?_set]; simp [symVar_ne_backVar σ absId]
      obtain ⟨Ω₁_m, hupd_m, hc₁⟩ := hc.coarsen.update_of_right hupd (.loanShr ℓ₀ hck)
      have hs₁ : StateSymRho ρ'_a Ω₁_m Ω₁ := hs_mono.update hc.coarsen hupd_m hupd hsk'
      obtain ⟨Ω₂_m, hrew_m, hc₂, hs₂⟩ := hrew.lift_coarsen_symRho hc₁ hs₁
      obtain ⟨Ω₃_m, hrewSplits_m, hc₃, hs₃⟩ := hrewSplits.lift_coarsen_symRho hc₂ hs₂
      have huniqInner_m : ∀ Ω_cm, S_m.Ω.update h_loan (.lit .unit) = some Ω_cm →
          ∀ ℓ' ∈ v_m.allLoansShr, ¬ Ω_cm.containsLoanShr ℓ' ∧ ¬ Ω_cm.containsLoanMut ℓ' ∧ ¬ Ω_cm.containsBorrowMut ℓ' :=
        fun Ω_cm hupd_cm ℓ' hℓ' => by
          obtain ⟨Ω_c, hupd_c⟩ := exists_update_of_lookup hloan (.lit .unit)
          have hc_c := hc.coarsen.update hupd_cm hupd_c (.lit .unit)
          obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' (hvc.invariants.2.2.2.2.1 ▸ hℓ')
          exact ⟨fun c => h₁ ((hc_c.loan_invariants ℓ').2.2.1.mp c),
                 fun c => h₂ ((hc_c.loan_invariants ℓ').2.2.2.1.mp c),
                 fun c => h₃ ((hc_c.loan_invariants ℓ').2.2.2.2.1.mp c)⟩
      have hr_m := StateRelEnv.reborrowSharedBorrow (regions := regions) hlook_m hpart_m
        ((hc.coarsen.loan_invariants ℓ₁).2.1.mpr hfreshLoan) ((hc.coarsen.freshAbsId_iff absId).mpr hfreshAbs)
        hupd_m hrew_m heval_m (hvc.invariants.2.2.2.2.1 ▸ hnodupInner) huniqInner_m huniq_m
        (fun p hp => (hc.coarsen.loan_invariants p.2).2.1.mpr (hfreshSplits p hp))
        hneSplits hnodupSplits hrewSplits_m
      refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m,
        (StateRelEnv.reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew heval
          hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits).preserves_wf hc.wf_a,
        hc₃.pushAbs ⟨rfl, rfl, .cons (hck.ty_eq ▸ .borrowShr ℓ₀ v_keep.ty) (.cons (.loanShr ℓ₁ hcf) .nil)⟩,
        hs₃.pushAbs (.cons trivial (.cons hsf' .nil)),
        fun A' hA' => ?_⟩
      rcases List.mem_append.mp hA' with hA₃ | hA_new
      · obtain ⟨A₂, hA₂, hId₂⟩ := abs_mem_absId_of_rewriteBorrowShrList hrewSplits hA₃
        obtain ⟨A₁, hA₁, hId₁⟩ := abs_mem_absId_of_rewriteBorrowShr hrew hA₂
        obtain ⟨A₀, hA₀, hId₀⟩ := abs_mem_absId_of_update hupd hA₁
        have hId : A₀.absId = A'.absId := hId₀.trans (hId₁.trans hId₂)
        have hne : backVar A'.absId ≠ backVar absId := fun hE => hfreshAbs ⟨A₀, hA₀, hId.trans (backVar_inj.mp hE)⟩
        obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ A₀ hA₀
        refine ⟨x₀, b₀, x₁, b₁, ?_, ?_, hcl⟩
        · dsimp [EnvState.stepTo, bindValSymsOptEnv]
          rw [bindValSymsEnv_of_isSymFree hv_v S_m.ρ hcf.isSymFree_left, HLLCEnv.lookup?_set]
          simp only [hne, ↓reduceIte]; exact hId ▸ hm
        · dsimp [EnvState.stepTo, bindValSymsOptEnv]
          rw [HLLCEnv.lookup?_set]; simp only [hne, ↓reduceIte]
          rw [HLLCEnv.lookup?_bindValSymsEnv_backVar]; exact hId ▸ ha
      · simp only [List.mem_singleton] at hA_new; subst hA_new
        exact ⟨_, _, _, _,
          by dsimp [EnvState.stepTo]; rw [HLLCEnv.lookup?_set, ite_eq_left rfl],
          by dsimp [EnvState.stepTo]; rw [HLLCEnv.lookup?_set, ite_eq_left rfl], .refl _⟩
  | @absClearValue S_l A v pre suf hA hplain hvals huniq =>
    intro S_m hc
    obtain ⟨A_m, hA_m, hcA⟩ := hc.coarsen.findAbs?_of_right hA
    have hr := hcA.vals_rel
    have hs : List.Forall₂ (ValSymRho S_l.ρ) A_m.vals A.vals := hc.sym_ρ.findAbs?_of_both hc.coarsen hA_m hA
    rw [hvals, List.append_assoc] at hr hs
    obtain ⟨pre_m, mid_suf_m, hAm_eq, hpre, hms⟩ := list_forall₂_append_inv_right hr
    obtain ⟨pre_s, ms_s, hAm_s, hpre_s, hms_s⟩ := list_forall₂_append_inv_right hs
    obtain ⟨rfl, rfl⟩ := List.append_inj (hAm_eq.symm.trans hAm_s) (hpre.length_eq.trans hpre_s.length_eq.symm)
    cases hms with
    | @cons v_m _ suf_m _ hvc hsuf =>
      cases hms_s with
      | cons _ hsuf_s =>
        have huniq_m : S_m.UniqueAbsAt A_m.absId := by
          simpa [EnvState.UniqueAbsAt, hcA.absId_eq] using (hc.coarsen.uniqueAbsAt_iff _).mpr huniq
        have hvals_m : A_m.vals = pre_m ++ [v_m] ++ suf_m := by simpa [List.append_assoc] using hAm_eq
        have hr_m : StateRelEnv S_m (S_m.stepTo (S_m.Ω.updateAbsVals A_m.absId (pre_m ++ suf_m)) S_m.ρ) :=
          .absClearValue (by simpa [EnvState.findAbs?, hcA.absId_eq] using hA_m) (hvc.invariants.2.1.trans hplain) hvals_m huniq_m
        refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m,
          (StateRelEnv.absClearValue hA hplain hvals huniq).preserves_wf hc.wf_a,
          by dsimp [EnvState.stepTo]; rw [hcA.absId_eq]; exact hc.coarsen.updateAbsVals A.absId (hpre.append hsuf),
          by dsimp [EnvState.stepTo]; rw [hcA.absId_eq]; exact hc.sym_ρ.updateAbsVals hc.coarsen A.absId (hpre_s.append hsuf_s),
          fun A' hA' => ?_⟩
        obtain ⟨B, hB, hId⟩ := abs_mem_absId_of_updateAbsVals hA'
        obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ B hB
        exact ⟨x₀, b₀, x₁, b₁, hId ▸ hm, hId ▸ ha, hcl⟩
  | @absDeconstructPair S_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    intro S_m hc
    obtain ⟨A_m, hA_m, hcA⟩ := hc.coarsen.findAbs?_of_right hA
    have hr := hcA.vals_rel
    have hs : List.Forall₂ (ValSymRho S_l.ρ) A_m.vals A.vals := hc.sym_ρ.findAbs?_of_both hc.coarsen hA_m hA
    rw [hvals, List.append_assoc] at hr hs
    obtain ⟨pre_m, mid_suf_m, hAm_eq, hpre, hms⟩ := list_forall₂_append_inv_right hr
    obtain ⟨pre_s, ms_s, hAm_s, hpre_s, hms_s⟩ := list_forall₂_append_inv_right hs
    obtain ⟨rfl, rfl⟩ := List.append_inj (hAm_eq.symm.trans hAm_s) (hpre.length_eq.trans hpre_s.length_eq.symm)
    cases hms with
    | @cons _ _ suf_m _ hpvc hsuf =>
      cases hpvc with
      | @pair v₀_m _ v₁_m _ hvc₀ hvc₁ =>
        cases hms_s with
        | cons hpvs hsuf_s =>
          obtain ⟨hvs₀, hvs₁⟩ := hpvs
          have huniq_m : S_m.UniqueAbsAt A_m.absId := by
            simpa [EnvState.UniqueAbsAt, hcA.absId_eq] using (hc.coarsen.uniqueAbsAt_iff _).mpr huniq
          have hvals_m : A_m.vals = pre_m ++ [.pair v₀_m v₁_m] ++ suf_m := by simpa [List.append_assoc] using hAm_eq
          have hr_m : StateRelEnv S_m (S_m.stepTo (S_m.Ω.updateAbsVals A_m.absId (pre_m ++ [v₀_m, v₁_m] ++ suf_m)) S_m.ρ) :=
            .absDeconstructPair (by simpa [EnvState.findAbs?, hcA.absId_eq] using hA_m) hvals_m
              (hvc₀.invariants.2.2.1.trans hplain₀) (hvc₁.invariants.2.2.1.trans hplain₁) huniq_m
          refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m,
            (StateRelEnv.absDeconstructPair hA hvals hplain₀ hplain₁ huniq).preserves_wf hc.wf_a,
            by dsimp [EnvState.stepTo]; rw [hcA.absId_eq]; exact hc.coarsen.updateAbsVals A.absId ((hpre.append (.cons hvc₀ (.cons hvc₁ .nil))).append hsuf),
            by dsimp [EnvState.stepTo]; rw [hcA.absId_eq]; exact hc.sym_ρ.updateAbsVals hc.coarsen A.absId ((hpre_s.append (.cons hvs₀ (.cons hvs₁ .nil))).append hsuf_s),
            fun A' hA' => ?_⟩
          obtain ⟨B, hB, hId⟩ := abs_mem_absId_of_updateAbsVals hA'
          obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ B hB
          exact ⟨x₀, b₀, x₁, b₁, hId ▸ hm, hId ▸ ha, hcl⟩
  | @absDeconstructSum S_l A w v τ pre suf hA hw hvals hplain huniq =>
    intro S_m hc
    obtain ⟨A_m, hA_m, hcA⟩ := hc.coarsen.findAbs?_of_right hA
    have hr := hcA.vals_rel
    have hs : List.Forall₂ (ValSymRho S_l.ρ) A_m.vals A.vals := hc.sym_ρ.findAbs?_of_both hc.coarsen hA_m hA
    rw [hvals, List.append_assoc] at hr hs
    obtain ⟨pre_m, mid_suf_m, hAm_eq, hpre, hms⟩ := list_forall₂_append_inv_right hr
    obtain ⟨pre_s, ms_s, hAm_s, hpre_s, hms_s⟩ := list_forall₂_append_inv_right hs
    obtain ⟨rfl, rfl⟩ := List.append_inj (hAm_eq.symm.trans hAm_s) (hpre.length_eq.trans hpre_s.length_eq.symm)
    cases hms with
    | @cons _ _ suf_m _ hwvc hsuf =>
      have huniq_m : S_m.UniqueAbsAt A_m.absId := by
        simpa [EnvState.UniqueAbsAt, hcA.absId_eq] using (hc.coarsen.uniqueAbsAt_iff _).mpr huniq
      rcases hw with rfl | rfl
      · cases hwvc with
        | @left v_m _ _ hvc =>
          cases hms_s with
          | cons hvs hsuf_s =>
            have hvs' : ValSymRho S_l.ρ v_m v := hvs
            have hvals_m : A_m.vals = pre_m ++ [.left v_m τ] ++ suf_m := by simpa [List.append_assoc] using hAm_eq
            have hr_m : StateRelEnv S_m (S_m.stepTo (S_m.Ω.updateAbsVals A_m.absId (pre_m ++ [v_m] ++ suf_m)) S_m.ρ) :=
              .absDeconstructSum (by simpa [EnvState.findAbs?, hcA.absId_eq] using hA_m) (Or.inl rfl) hvals_m (hvc.invariants.2.2.1.trans hplain) huniq_m
            refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m,
              (StateRelEnv.absDeconstructSum hA (Or.inl rfl) hvals hplain huniq).preserves_wf hc.wf_a,
              by dsimp [EnvState.stepTo]; rw [hcA.absId_eq]; exact hc.coarsen.updateAbsVals A.absId ((hpre.append (.cons hvc .nil)).append hsuf),
              by dsimp [EnvState.stepTo]; rw [hcA.absId_eq]; exact hc.sym_ρ.updateAbsVals hc.coarsen A.absId ((hpre_s.append (.cons hvs' .nil)).append hsuf_s),
              fun A' hA' => ?_⟩
            obtain ⟨B, hB, hId⟩ := abs_mem_absId_of_updateAbsVals hA'
            obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ B hB
            exact ⟨x₀, b₀, x₁, b₁, hId ▸ hm, hId ▸ ha, hcl⟩
      · cases hwvc with
        | @right v_m _ _ hvc =>
          cases hms_s with
          | cons hvs hsuf_s =>
            have hvs' : ValSymRho S_l.ρ v_m v := hvs
            have hvals_m : A_m.vals = pre_m ++ [.right v_m τ] ++ suf_m := by simpa [List.append_assoc] using hAm_eq
            have hr_m : StateRelEnv S_m (S_m.stepTo (S_m.Ω.updateAbsVals A_m.absId (pre_m ++ [v_m] ++ suf_m)) S_m.ρ) :=
              .absDeconstructSum (by simpa [EnvState.findAbs?, hcA.absId_eq] using hA_m) (Or.inr rfl) hvals_m (hvc.invariants.2.2.1.trans hplain) huniq_m
            refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m,
              (StateRelEnv.absDeconstructSum hA (Or.inr rfl) hvals hplain huniq).preserves_wf hc.wf_a,
              by dsimp [EnvState.stepTo]; rw [hcA.absId_eq]; exact hc.coarsen.updateAbsVals A.absId ((hpre.append (.cons hvc .nil)).append hsuf),
              by dsimp [EnvState.stepTo]; rw [hcA.absId_eq]; exact hc.sym_ρ.updateAbsVals hc.coarsen A.absId ((hpre_s.append (.cons hvs' .nil)).append hsuf_s),
              fun A' hA' => ?_⟩
            obtain ⟨B, hB, hId⟩ := abs_mem_absId_of_updateAbsVals hA'
            obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ B hB
            exact ⟨x₀, b₀, x₁, b₁, hId ▸ hm, hId ▸ ha, hcl⟩
  | @anonValue S_l u v hv? hfreshAnon hclear heval =>
    intro S_m hc
    obtain ⟨hsf, hnb⟩ := isAnonClearable_symFree_noBor hclear
    obtain ⟨hv_m?, heval_m⟩ := EvalValDefault.exists S_m.ρ v fun ℓ hc_b => by rw [hnb ℓ] at hc_b; cases hc_b
    have hr_m : StateRelEnv S_m (S_m.stepTo (S_m.Ω.set (.unnamed u) v) (S_m.ρ.setOpt (anonVar u) hv_m?)) :=
      .anonValue ((hc.coarsen.none_iff _).mpr hfreshAnon) hclear heval_m
    refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m,
      (StateRelEnv.anonValue hfreshAnon hclear heval).preserves_wf hc.wf_a,
      hc.coarsen.set (.unnamed u) (ValCoarsen.refl_of_isSymFree hsf),
      (hc.sym_ρ.set (.unnamed u) (ValSymRho.of_isSymFree S_l.ρ hsf)).mono_lookup
        (fun σ _ => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (identToHLLC_ne_symVar (.unnamed u) σ).symm hv?),
      fun A hA => ?_⟩
    obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ A hA
    exact ⟨x₀, b₀, x₁, b₁,
      (HLLCEnv.lookup?_setOpt_of_ne S_m.ρ (identToHLLC_ne_backVar (.unnamed u) A.absId).symm hv_m?).trans hm,
      (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (identToHLLC_ne_backVar (.unnamed u) A.absId).symm hv?).trans ha, hcl⟩
  | @absPerm S_l A vals' hA hperm huniq =>
    intro S_m hc
    obtain ⟨A_m, hA_m, hcA⟩ := hc.coarsen.findAbs?_of_right hA
    have hsA : List.Forall₂ (ValSymRho S_l.ρ) A_m.vals A.vals := hc.sym_ρ.findAbs?_of_both hc.coarsen hA_m hA
    obtain ⟨vals'_m, hperm_m, hboth'⟩ := list_forall₂_perm_of_right (forall₂_and_iff.mpr ⟨hcA.vals_rel, hsA⟩) hperm
    obtain ⟨hvc', hvs'⟩ := forall₂_and_iff.mp hboth'
    have huniq_m : S_m.UniqueAbsAt A_m.absId := by
      simpa [EnvState.UniqueAbsAt, hcA.absId_eq] using (hc.coarsen.uniqueAbsAt_iff _).mpr huniq
    have hr_m : StateRelEnv S_m (S_m.permAbsVals A_m vals'_m) :=
      .absPerm (by simpa [EnvState.findAbs?, hcA.absId_eq] using hA_m) hperm_m huniq_m
    refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m,
      (StateRelEnv.absPerm hA hperm huniq).preserves_wf hc.wf_a,
      by dsimp [EnvState.permAbsVals, EnvState.stepTo]; rw [hcA.absId_eq]; exact hc.coarsen.updateAbsVals A.absId hvc',
      by dsimp [EnvState.permAbsVals, EnvState.stepTo]; rw [hcA.absId_eq]
         exact (hc.sym_ρ.updateAbsVals hc.coarsen A.absId hvs').mono_lookup fun σ _ => by
           simp [applyAbsPermHLLC, symVar_ne_backVar σ A.absId],
      fun B' hB' => ?_⟩
    dsimp only [EnvState.permAbsVals, EnvState.stepTo] at hB' ⊢
    obtain ⟨B, hB, hId⟩ := abs_mem_absId_of_updateAbsVals hB'
    obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ B hB
    by_cases hEq : B.absId = A.absId
    · have hBA : B = A := eq_of_findAbs?_of_uniqueAbsAt hA huniq hB hEq
      subst hBA; rw [← hId]
      exact applyAbsPermHLLC_closureEquiv hcA hvc' hc.wf_m.no_tmp hc.wf_a.no_tmp hm ha hcl
    · have hne_m : backVar B'.absId ≠ backVar A_m.absId := fun hE => hEq (hId ▸ hcA.absId_eq ▸ backVar_inj.mp hE)
      have hne_a : backVar B'.absId ≠ backVar A.absId := fun hE => hEq (hId ▸ backVar_inj.mp hE)
      exact ⟨x₀, b₀, x₁, b₁, by simpa [applyAbsPermHLLC, hne_m] using hId ▸ hm,
        by simpa [applyAbsPermHLLC, hne_a] using hId ▸ ha, hcl⟩
  | @substLoan S_l ℓ_new ℓ_old hfresh hvalid =>
    intro S_m hc
    have hr_m : StateRelEnv S_m (S_m.stepTo (S_m.Ω.substLoan ℓ_new ℓ_old) S_m.ρ) :=
      .substLoan ((hc.coarsen.loan_invariants ℓ_new).2.1.mpr hfresh)
        ((hc.coarsen.loan_invariants ℓ_old).2.2.2.2.2.2.2.mpr hvalid)
    refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m,
      (StateRelEnv.substLoan hfresh hvalid).preserves_wf hc.wf_a,
      hc.coarsen.substLoan ℓ_new ℓ_old, hc.sym_ρ.substLoan ℓ_new ℓ_old, fun A' hA' => ?_⟩
    simp only [EnvState.stepTo, State.substLoan, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    exact hc.abs_ρ A hA
  | @botCongr S_l Ω_r h τ₁ τ₂ hlook hupd hty huniq =>
    intro S_m hc
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.coarsen.lookup_of_right hlook
    cases huvc with
    | bot _ =>
      obtain ⟨Ω'_m, hupd_m, hc'⟩ := hc.coarsen.update_of_right hupd (.bot τ₂)
      have hr_m : StateRelEnv S_m (S_m.stepTo Ω'_m S_m.ρ) :=
        .botCongr hlook_m hupd_m hty ((hc.coarsen.uniqueAbsIn_iff h).mpr huniq)
      refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m,
        (StateRelEnv.botCongr hlook hupd hty huniq).preserves_wf hc.wf_a,
        hc', hc.sym_ρ.update hc.coarsen hupd_m hupd trivial, fun A' hA' => ?_⟩
      obtain ⟨A, hA, hId⟩ := abs_mem_absId_of_update hupd hA'
      obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ A hA
      exact ⟨x₀, b₀, x₁, b₁, hId ▸ hm, hId ▸ ha, hcl⟩
  | @borrowCongr S_l Ω_r h ℓ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    intro S_m hc
    obtain ⟨u_m, hlook_m, huvc⟩ := hc.coarsen.lookup_of_right hlook
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases huvc with
      | borrowShr _ _ =>
        obtain ⟨Ω'_m, hupd_m, hc'⟩ := hc.coarsen.update_of_right hupd (.borrowShr ℓ τ₂)
        have hr_m : StateRelEnv S_m (S_m.stepTo Ω'_m S_m.ρ) :=
          .borrowCongr (Or.inl ⟨rfl, rfl⟩) hlook_m hupd_m hty ((hc.coarsen.uniqueAbsIn_iff h).mpr huniq)
        refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m,
          (StateRelEnv.borrowCongr (Or.inl ⟨rfl, rfl⟩) hlook hupd hty huniq).preserves_wf hc.wf_a,
          hc', hc.sym_ρ.update hc.coarsen hupd_m hupd trivial, fun A' hA' => ?_⟩
        obtain ⟨A, hA, hId⟩ := abs_mem_absId_of_update hupd hA'
        obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ A hA
        exact ⟨x₀, b₀, x₁, b₁, hId ▸ hm, hId ▸ ha, hcl⟩
    · cases huvc with
      | borrowRes _ _ =>
        obtain ⟨Ω'_m, hupd_m, hc'⟩ := hc.coarsen.update_of_right hupd (.borrowRes ℓ τ₂)
        have hr_m : StateRelEnv S_m (S_m.stepTo Ω'_m S_m.ρ) :=
          .borrowCongr (Or.inr ⟨rfl, rfl⟩) hlook_m hupd_m hty ((hc.coarsen.uniqueAbsIn_iff h).mpr huniq)
        refine ⟨_, hr_m, hr_m.preserves_wf hc.wf_m,
          (StateRelEnv.borrowCongr (Or.inr ⟨rfl, rfl⟩) hlook hupd hty huniq).preserves_wf hc.wf_a,
          hc', hc.sym_ρ.update hc.coarsen hupd_m hupd trivial, fun A' hA' => ?_⟩
        obtain ⟨A, hA, hId⟩ := abs_mem_absId_of_update hupd hA'
        obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ A hA
        exact ⟨x₀, b₀, x₁, b₁, hId ▸ hm, hId ▸ ha, hcl⟩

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

private structure CoarsenEnvStep (P : Prop) (ρ_t : HLLCEnv) (S₀ S₁ : EnvState) : Prop where
  rel : StateRelEnv S₀ S₁
  fresh_back : ∀ σ, S₁.Ω.FreshSym σ → S₀.Ω.FreshSym σ
  frame_ρ : ∀ x, (∀ σ, S₀.Ω.FreshSym σ → ¬ S₁.Ω.FreshSym σ → x ≠ symVar σ) → S₁.ρ.lookup? x = S₀.ρ.lookup? x
  sym_ρ : P → ∀ σ, S₀.Ω.FreshSym σ → ¬ S₁.Ω.FreshSym σ → S₁.ρ.lookup? (symVar σ) = ρ_t.lookup? (symVar σ)

private theorem CoarsenEnvStep.refl (P : Prop) (ρ_t : HLLCEnv) (S : EnvState) : CoarsenEnvStep P ρ_t S S where
  rel := .refl S
  fresh_back _ h := h
  frame_ρ _ _ := rfl
  sym_ρ _ _ hf hnf := False.elim (hnf hf)

private theorem CoarsenEnvStep.trans {P : Prop} {ρ_t : HLLCEnv} {S₀ S₁ S₂ : EnvState}
    (h₁ : CoarsenEnvStep P ρ_t S₀ S₁) (h₂ : CoarsenEnvStep P ρ_t S₁ S₂) : CoarsenEnvStep P ρ_t S₀ S₂ where
  rel := .trans h₁.rel h₂.rel
  fresh_back σ hf₂ := h₁.fresh_back σ (h₂.fresh_back σ hf₂)
  frame_ρ x hx :=
    (h₂.frame_ρ x fun σ hf₁ hnf₂ => hx σ (h₁.fresh_back σ hf₁) hnf₂).trans
    (h₁.frame_ρ x fun σ hf₀ hnf₁ => hx σ hf₀ fun hf₂ => hnf₁ (h₂.fresh_back σ hf₂))
  sym_ρ hp σ hf₀ hnf₂ := by
    by_cases hf₁ : S₁.Ω.FreshSym σ
    · exact h₂.sym_ρ hp σ hf₁ hnf₂
    · rw [h₂.frame_ρ (symVar σ) fun σ' hf₁' _ hE => hf₁ (symVar_inj.mp hE ▸ hf₁')]
      exact h₁.sym_ρ hp σ hf₀ hf₁

theorem StateRelEnv.of_valCoarsen_at_hole {v_m v' : Val}
    (hvc : ValCoarsen v_m v') :
    ∀ {P : Prop} {ρ_t : HLLCEnv} {S : EnvState} {Ω' : State} {h : Hole},
      (P → ValSymRho ρ_t v_m v') →
      S.Ω.AllUniqueAbs →
      S.Ω.lookup h = some v_m →
      S.Ω.update h v' = some Ω' →
      (∀ σ, v'.countSym σ ≤ 1) →
      (∀ σ, 1 ≤ v'.countSym σ → S.Ω.FreshSym σ) →
      ∃ ρ', CoarsenEnvStep P ρ_t S { Ω := Ω', ρ := ρ' } := by
  induction hvc with
  | @toSym v_m σ₀ τ hplain hsf hsize hty =>
    intro P ρ_t S Ω' h hP hu hlook hupd _ hf
    have hfs : S.Ω.FreshSym σ₀ := hf σ₀ (by simp [Val.countSym])
    have hev := Val.evalVal_of_plain_symFree S.Ω S.ρ hplain hsf
    obtain ⟨Ω'', hupd'', hlook''⟩ := State.update_lookup_self hlook (.sym σ₀ τ)
    rw [hupd] at hupd''; cases hupd''
    have hnf₀ : ¬ Ω'.FreshSym σ₀ := fun c => c (State.containsSym_of_lookup hlook'' (by simp [Val.containsSym]))
    refine ⟨S.ρ.set (symVar σ₀) v_m.evalPlainSymFree,
      .toSymbolic hlook hplain hfs hupd hev hsize hty (hu.uniqueAbsIn h),
      fun σ hf' => ?_, fun x hx => ?_, fun hp σ hf₀ hnf' => ?_⟩
    · obtain ⟨hid_z, habs_z⟩ := (State.freshSym_iff_total_counts_zero Ω' σ).mp hf'
      rw [State.freshSym_iff_total_counts_zero]
      have hvm_z := Val.totalSymCount_eq_zero_of_isSymFree hsf σ
      rcases hroot : h.root with id₀ | ⟨absId₀, idx₀⟩
      · obtain ⟨habs_eq, hne_id, htot_id, _⟩ := State.update_id_symCounts hroot hlook hupd σ
        refine ⟨fun id => ?_, by simpa [State.absCountSym, ← habs_eq] using habs_z⟩
        by_cases hEq : id = id₀
        · subst id; have := hid_z id₀; omega
        · simpa [State.idTotalSymCount, ← hne_id id hEq] using hid_z id
      · obtain ⟨henv, habs_tot⟩ := State.update_abs_symCounts hroot (hu.uniqueAbsIn h) hlook hupd σ
        exact ⟨fun id => by simpa [State.idTotalSymCount, ← henv id] using hid_z id, by omega⟩
    · rw [HLLCEnv.lookup?_set]; simp [hx σ₀ hfs hnf₀]
    · by_cases hEq : σ = σ₀
      · subst hEq; rw [HLLCEnv.lookup?_set, ite_eq_left rfl, ValSymRho.sym_iff.mp (hP hp)]
      · exact False.elim (hnf' (State.freshSym_of_update_zero hu hlook hupd hf₀ (by simp [Val.countSym, hEq])))
  | lit _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    intro P ρ_t S Ω' h _ hu hlook hupd _ _
    have hself := State.update_self_of_lookup_uniqueAbsIn (hu.uniqueAbsIn h) hlook
    rw [hself] at hupd; injection hupd with hEq; subst hEq
    exact ⟨S.ρ, CoarsenEnvStep.refl P ρ_t S⟩
  | left τ₁ _ ih =>
    intro P ρ_t S Ω' h hP hu hlook hupd hcnt hf
    exact ih hP hu (h := .step h .left) (by simp [State.lookup, hlook]) (by simp [State.update, hlook, hupd])
      (fun σ => by simpa [Val.countSym] using hcnt σ) (fun σ hp => hf σ (by simpa [Val.countSym] using hp))
  | right τ₀ _ ih =>
    intro P ρ_t S Ω' h hP hu hlook hupd hcnt hf
    exact ih hP hu (h := .step h .right) (by simp [State.lookup, hlook]) (by simp [State.update, hlook, hupd])
      (fun σ => by simpa [Val.countSym] using hcnt σ) (fun σ hp => hf σ (by simpa [Val.countSym] using hp))
  | borrowMut ℓ _ ih =>
    intro P ρ_t S Ω' h hP hu hlook hupd hcnt hf
    exact ih hP hu (h := .step h .borrowMut) (by simp [State.lookup, hlook]) (by simp [State.update, hlook, hupd])
      (fun σ => by simpa [Val.countSym] using hcnt σ) (fun σ hp => hf σ (by simpa [Val.countSym] using hp))
  | loanShr ℓ _ ih =>
    intro P ρ_t S Ω' h hP hu hlook hupd hcnt hf
    exact ih hP hu (h := .step h .loanShr) (by simp [State.lookup, hlook]) (by simp [State.update, hlook, hupd])
      (fun σ => by simpa [Val.countSym] using hcnt σ) (fun σ hp => hf σ (by simpa [Val.countSym] using hp))
  | @pair a_m a' b_m b' _ hb iha ihb =>
    intro P ρ_t S Ω' h hP hu hlook hupd hcnt hf
    obtain ⟨Ω₁, hupd₁, hlook₁⟩ := State.update_lookup_self hlook (.pair a' b_m)
    obtain ⟨ρ₁, hr₁⟩ := iha (fun p => (hP p).1) hu (h := .step h .fst) (Ω' := Ω₁)
      (by simp [State.lookup, hlook]) (by simp [State.update, hlook, hupd₁])
      (fun σ => by have := hcnt σ; simp only [Val.countSym] at this; omega)
      (fun σ hp => hf σ (by simp only [Val.countSym]; omega))
    have hu₁ : Ω₁.AllUniqueAbs := hu.of_update hupd₁
    have hupd₂ : Ω₁.update (.step h .snd) b' = some Ω' := by
      simp only [State.update, hlook₁]; rw [State.update_idem hupd₁ (.pair a' b')]; exact hupd
    obtain ⟨ρ₂, hr₂⟩ := ihb (S := { Ω := Ω₁, ρ := ρ₁ }) (fun p => (hP p).2) hu₁ (h := .step h .snd)
      (by simp [State.lookup, hlook₁]) hupd₂
      (fun σ => by have := hcnt σ; simp only [Val.countSym] at this; omega)
      (fun σ hp => by
        have hle := hcnt σ; simp only [Val.countSym] at hle
        have haz : a'.countSym σ = 0 := by omega
        have hbz : b_m.countSym σ = 0 := Val.totalSymCount_eq_zero_of_isSymFree hb.isSymFree_left σ
        exact State.freshSym_of_update_zero hu hlook hupd₁ (hf σ (by simp only [Val.countSym]; omega))
          (by simp [Val.countSym, haz, hbz]))
    exact ⟨ρ₂, hr₁.trans hr₂⟩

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

theorem StateRelEnv.of_stateCoarsen_env {P : Prop} {ρ_t : HLLCEnv} {S_mid : EnvState} {Ω' : State}
    (hc : StateCoarsen S_mid.Ω Ω')
    (hP : P → ∀ id v_m v', S_mid.Ω id = some v_m → Ω' id = some v' → ValSymRho ρ_t v_m v')
    (hu_mid : S_mid.Ω.AllUniqueAbs)
    (hg' : GlobalSymUnique Ω') :
    ∃ ρ_env, CoarsenEnvStep P ρ_t S_mid { Ω := { env := Ω'.env, abs := S_mid.Ω.abs }, ρ := ρ_env } := by
  let Ω_mid := S_mid.Ω
  let Ω_env : State := { env := Ω'.env, abs := Ω_mid.abs }
  let ks : List Ident := (Iris.Std.FiniteMap.toList (M := StateF) Ω_mid.env).map Prod.fst
  have hmain : ∀ (l : List Ident) (S : EnvState),
      S.Ω.abs = Ω_mid.abs →
      (∀ id, S.Ω id = Ω_mid id ∨ S.Ω id = Ω' id) →
      (∀ id, id ∉ l → S.Ω id = Ω' id) →
      ∃ ρ_env, CoarsenEnvStep P ρ_t S { Ω := Ω_env, ρ := ρ_env } := by
    intro l
    induction l with
    | nil =>
      intro S habs _ hdone
      have heq : S.Ω = Ω_env := State.ext (fun id => hdone id (by simp)) habs
      rcases S with ⟨Ω, ρ⟩; dsimp only at heq; subst heq
      exact ⟨ρ, CoarsenEnvStep.refl P ρ_t _⟩
    | cons k tl ih =>
      intro S habs hchoice hdone
      by_cases hk : S.Ω k = Ω' k
      · refine ih S habs hchoice (fun id hnotMem => ?_)
        by_cases hEq : id = k
        · subst id; exact hk
        · exact hdone id (by simp [List.mem_cons, hEq, hnotMem])
      · have hΩk_mid : S.Ω k = Ω_mid k := by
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
          have hΩk : S.Ω k = some v_m := hΩk_mid.trans hmid_k
          have hu_Ω : S.Ω.AllUniqueAbs := by unfold State.AllUniqueAbs at hu_mid ⊢; rwa [habs]
          obtain ⟨ρ₁, hr₁⟩ :=
            StateRelEnv.of_valCoarsen_at_hole hvc (S := S) (h := .id k)
              (fun p => hP p k v_m v' hmid_k h'k) hu_Ω hΩk rfl
              (fun σ => by have hle := (hg' σ).1 k; simpa [State.idTotalSymCount, h'k] using hle)
              (fun σ hpos => by
                rw [State.freshSym_iff_total_counts_zero]
                have habs_z : S.Ω.absCountSym σ = 0 := by
                  simpa [State.absCountSym, habs] using hc.absTotalSymCount_left_zero σ
                refine ⟨fun id => ?_, habs_z⟩
                by_cases hEq : id = k
                · subst id; simp [State.idTotalSymCount, hΩk,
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
          obtain ⟨ρ₂, hr₂⟩ := ih { Ω := S.Ω.set k v', ρ := ρ₁ } habs
            (fun id => by
              by_cases hEq : id = k
              · subst id; right; simp [h'k]
              · rw [State.set_ne _ _ hEq]; exact hchoice id)
            (fun id hnotMem => by
              by_cases hEq : id = k
              · subst id; simp [h'k]
              · rw [State.set_ne _ _ hEq]; exact hdone id (by simp [List.mem_cons, hEq, hnotMem]))
          exact ⟨ρ₂, hr₁.trans hr₂⟩
  refine hmain ks S_mid rfl (fun _ => Or.inl rfl) (fun id hnotMem => ?_)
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
private theorem forall₂_cons_inv {α β : Type _} {R : α → β → Prop} {x : α} {xs : List α} {y : β} {ys : List β}
    (h : List.Forall₂ R (x :: xs) (y :: ys)) : R x y ∧ List.Forall₂ R xs ys := by
  cases h with | cons h₀ h₁ => exact ⟨h₀, h₁⟩

theorem StateRelEnv.of_stateCoarsen_abs_vals {P : Prop} {ρ_t : HLLCEnv}
    (env' : Env) (pre' rest_m rest' : List RegionAbs)
    (absId : AbsId) (regions : List RegionVar)
    (hrest : List.Forall₂ AbsCoarsen rest_m rest')
    (hu' : State.AllUniqueAbs { env := env', abs := pre' ++ { absId := absId, regions := regions, vals := [] } :: rest' })
    {vals_todo_m vals_todo' : List Val}
    (hvals : List.Forall₂ ValCoarsen vals_todo_m vals_todo') :
    ∀ (ρ₀ : HLLCEnv) (vals_done' : List Val),
      (P → List.Forall₂ (ValSymRho ρ_t) vals_todo_m vals_todo') →
      GlobalSymUnique { env := env', abs := pre' ++ { absId := absId, regions := regions, vals := vals_done' ++ vals_todo' } :: rest' } →
      ∃ ρ', CoarsenEnvStep P ρ_t
        { Ω := { env := env', abs := pre' ++ { absId := absId, regions := regions, vals := vals_done' ++ vals_todo_m } :: rest_m }, ρ := ρ₀ }
        { Ω := { env := env', abs := pre' ++ { absId := absId, regions := regions, vals := vals_done' ++ vals_todo' } :: rest_m }, ρ := ρ' } := by
  induction hvals with
  | nil =>
    intro ρ₀ vals_done' _ _
    exact ⟨ρ₀, CoarsenEnvStep.refl P ρ_t _⟩
  | @cons v_m v' vtl_m vtl' hvc hvtl ih =>
    intro ρ₀ vals_done' hP hg_full
    let A_before : RegionAbs := { absId := absId, regions := regions, vals := vals_done' ++ v_m :: vtl_m }
    let A_after  : RegionAbs := { absId := absId, regions := regions, vals := vals_done' ++ v' :: vtl_m }
    let Ω_before : State := { env := env', abs := pre' ++ A_before :: rest_m }
    let Ω_after  : State := { env := env', abs := pre' ++ A_after :: rest_m }
    have hmap_rest : rest_m.map RegionAbs.absId = rest'.map RegionAbs.absId := by
      clear ih hg_full hu'; induction hrest with | nil => rfl | cons hB _ ihr => simp [hB.absId_eq, ihr]
    have hu_before : Ω_before.AllUniqueAbs :=
      State.allUniqueAbs_of_map_absId_eq hu' (by simp [Ω_before, A_before, List.map_append, hmap_rest])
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
    have hget_idx : A_before.vals[idx]? = some v_m := list_getElem?_append_middle vals_done' v_m vtl_m
    have hlt_idx : idx < A_before.vals.length := (List.getElem?_eq_some_iff.mp hget_idx).1
    have hlook_before : Ω_before.lookup (.abs absId idx) = some v_m := by simp [State.lookup, hfind_before, hget_idx]
    have hupd_before : Ω_before.update (.abs absId idx) v' = some Ω_after := by
      simp only [State.update, hfind_before, hlt_idx, ↓reduceIte, Option.some.injEq]
      simp only [State.updateAbsVals, Ω_before, Ω_after, State.mk.injEq, true_and,
        List.map_append, List.map_cons, list_map_ite_eq_self_of_countP_zero hpre_z,
        list_map_ite_eq_self_of_countP_zero hrest_z]
      simp [A_before, A_after, idx]
    have hvtl_m_z := forall₂_valCoarsen_left_sum_zero hvtl
    have hrest_m_z := forall₂_absCoarsen_left_sum_zero hrest
    obtain ⟨ρ₁, hr₁⟩ := StateRelEnv.of_valCoarsen_at_hole hvc (S := { Ω := Ω_before, ρ := ρ₀ })
      (fun p => (forall₂_cons_inv (hP p)).1) hu_before hlook_before hupd_before
      (fun σ => by
        have habs_le := (hg_full σ).2.2.1
        simp only [State.absCountSym, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, RegionAbs.countSym] at habs_le; omega)
      (fun σ hpos => by
        obtain ⟨_, _, habs_le, hid_or_abs⟩ := hg_full σ
        simp only [State.absCountSym, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, RegionAbs.countSym] at habs_le hid_or_abs
        rw [State.freshSym_iff_total_counts_zero]
        refine ⟨fun id => ?_, ?_⟩
        · rcases hid_or_abs id with hz | hz
          · exact hz
          · omega
        · simp only [State.absCountSym, Ω_before, A_before, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons, RegionAbs.countSym,
            Val.totalSymCount_eq_zero_of_isSymFree hvc.isSymFree_left σ, hvtl_m_z σ, hrest_m_z σ]; omega)
    have hg_next : GlobalSymUnique
        { env := env', abs := pre' ++ { absId := absId, regions := regions, vals := (vals_done' ++ [v']) ++ vtl' } :: rest' } := by
      simpa [List.append_assoc] using hg_full
    obtain ⟨ρ₂, hr₂⟩ := ih ρ₁ (vals_done' ++ [v']) (fun p => (forall₂_cons_inv (hP p)).2) hg_next
    have hr₂' : CoarsenEnvStep P ρ_t { Ω := Ω_after, ρ := ρ₁ }
        { Ω := { env := env', abs := pre' ++ { absId := absId, regions := regions, vals := vals_done' ++ v' :: vtl' } :: rest_m }, ρ := ρ₂ } := by
      simpa [Ω_after, A_after, List.append_assoc] using hr₂
    exact ⟨ρ₂, hr₁.trans hr₂'⟩

theorem StateRelEnv.of_stateCoarsen_abs {P : Prop} {ρ_t : HLLCEnv}
    (env' : Env) {todo_m todo' : List RegionAbs}
    (habs : List.Forall₂ AbsCoarsen todo_m todo') :
    ∀ (ρ₀ : HLLCEnv) (pre' : List RegionAbs),
      (P → List.Forall₂ (AbsSymRho ρ_t) todo_m todo') →
      State.AllUniqueAbs { env := env', abs := pre' ++ todo' } →
      GlobalSymUnique { env := env', abs := pre' ++ todo' } →
      ∃ ρ', CoarsenEnvStep P ρ_t
        { Ω := { env := env', abs := pre' ++ todo_m }, ρ := ρ₀ }
        { Ω := { env := env', abs := pre' ++ todo' }, ρ := ρ' } := by
  induction habs with
  | nil =>
    intro ρ₀ _ _ _ _
    exact ⟨ρ₀, CoarsenEnvStep.refl P ρ_t _⟩
  | @cons A_m A' rest_m rest' hA hrest ih =>
    intro ρ₀ pre' hP hu' hg'
    rcases A_m with ⟨absId_m, regions_m, vals_m⟩
    rcases A' with ⟨absId', regions', vals'⟩
    have hid_eq : absId_m = absId' := hA.absId_eq
    have hreg_eq : regions_m = regions' := hA.regions_eq
    have hvals_rel : List.Forall₂ ValCoarsen vals_m vals' := hA.vals_rel
    subst hid_eq hreg_eq
    have hu_empty : State.AllUniqueAbs
        { env := env', abs := pre' ++ { absId := absId_m, regions := regions_m, vals := [] } :: rest' } :=
      State.allUniqueAbs_of_map_absId_eq hu' (by simp [List.map_append])
    obtain ⟨ρ₁, hr₁⟩ := StateRelEnv.of_stateCoarsen_abs_vals env' pre' rest_m rest' absId_m regions_m
      hrest hu_empty hvals_rel ρ₀ [] (fun p => (forall₂_cons_inv (hP p)).1) hg'
    have hu_next : State.AllUniqueAbs
        { env := env', abs := (pre' ++ [{ absId := absId_m, regions := regions_m, vals := vals' }]) ++ rest' } := by
      simpa [List.append_assoc] using hu'
    have hg_next : GlobalSymUnique
        { env := env', abs := (pre' ++ [{ absId := absId_m, regions := regions_m, vals := vals' }]) ++ rest' } := by
      simpa [List.append_assoc] using hg'
    obtain ⟨ρ₂, hr₂⟩ := ih ρ₁ (pre' ++ [{ absId := absId_m, regions := regions_m, vals := vals' }])
      (fun p => (forall₂_cons_inv (hP p)).2) hu_next hg_next
    have hr₂' : CoarsenEnvStep P ρ_t
        { Ω := { env := env', abs := pre' ++ { absId := absId_m, regions := regions_m, vals := vals' } :: rest_m }, ρ := ρ₁ }
        { Ω := { env := env', abs := pre' ++ { absId := absId_m, regions := regions_m, vals := vals' } :: rest' }, ρ := ρ₂ } := by
      simpa [List.append_assoc] using hr₂
    exact ⟨ρ₂, hr₁.trans hr₂'⟩

private theorem StateRelEnv.of_stateCoarsen_step {P : Prop} {ρ_t : HLLCEnv} {S_mid : EnvState} {Ω' : State}
    (hc : StateCoarsen S_mid.Ω Ω') (hP : P → StateSymRho ρ_t S_mid.Ω Ω')
    (hu_mid : S_mid.Ω.AllUniqueAbs) (hg' : GlobalSymUnique Ω') :
    ∃ ρ', CoarsenEnvStep P ρ_t S_mid (S_mid.stepTo Ω' ρ') := by
  obtain ⟨ρ_env, hr_env⟩ := StateRelEnv.of_stateCoarsen_env hc (fun p => (hP p).env_rel) hu_mid hg'
  have hu' : Ω'.AllUniqueAbs := State.allUniqueAbs_of_map_absId_eq hu_mid hc.map_absId_eq.symm
  rcases Ω' with ⟨env', abs'⟩
  obtain ⟨ρ', hr_abs⟩ := StateRelEnv.of_stateCoarsen_abs env' hc.abs_rel ρ_env []
    (fun p => (hP p).abs_rel) hu' hg'
  exact ⟨ρ', hr_env.trans hr_abs⟩

theorem StateRelEnv.of_stateCoarsen {S_mid : EnvState} {Ω' : State}
    (hc : StateCoarsen S_mid.Ω Ω') (hu_mid : S_mid.Ω.AllUniqueAbs) (hg' : GlobalSymUnique Ω') :
    ∃ ρ', StateRelEnv S_mid (S_mid.stepTo Ω' ρ') := by
  obtain ⟨ρ', hr⟩ := StateRelEnv.of_stateCoarsen_step (P := False) (ρ_t := []) hc False.elim hu_mid hg'
  exact ⟨ρ', hr.rel⟩

private theorem evalVal_congr_sym_on_state {Ω : State} {ρ₁ ρ₂ : HLLCEnv}
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ₁.lookup? (symVar σ) = ρ₂.lookup? (symVar σ))
    {w : Val} {out? : Option HLLC.Val}
    (hw_sym : ∀ σ, w.containsSym σ = Bool.true → ¬ Ω.FreshSym σ)
    (hev : EvalVal Ω ρ₁ w out?) : EvalVal Ω ρ₂ w out? := by
  induction hev with
  | lit l => exact .lit l
  | sym σ τ => rw [hsym σ (hw_sym σ (by simp [Val.containsSym]))]; exact .sym σ τ
  | pair _ _ iha ihb =>
    exact .pair (iha fun σ h => hw_sym σ (by simp [Val.containsSym, h]))
      (ihb fun σ h => hw_sym σ (by simp [Val.containsSym, h]))
  | left τ _ ih => exact .left τ (ih hw_sym)
  | right τ _ ih => exact .right τ (ih hw_sym)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih hw_sym)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih hw_sym)
  | borrowShr τ hf _ ih => exact .borrowShr τ hf (ih fun σ h c => c (EnvState.containsSym_of_findSharedLoanVal? hf h))
  | borrowRes τ hf _ ih => exact .borrowRes τ hf (ih fun σ h c => c (EnvState.containsSym_of_findSharedLoanVal? hf h))
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

private theorem evalValWithPrev_congr_sym_on_state {Ω : State} {ρ₁ ρ₂ : HLLCEnv}
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ₁.lookup? (symVar σ) = ρ₂.lookup? (symVar σ))
    {w : Val} {prev? out? : Option HLLC.Val}
    (hw_sym : ∀ σ, w.containsSym σ = Bool.true → ¬ Ω.FreshSym σ)
    (hev : EvalValWithPrev Ω ρ₁ w prev? out?) : EvalValWithPrev Ω ρ₂ w prev? out? := by
  induction hev with
  | lit l p => exact .lit l p
  | sym σ τ p => rw [hsym σ (hw_sym σ (by simp [Val.containsSym]))]; exact .sym σ τ p
  | pair _ _ iha ihb =>
    exact .pair (iha fun σ h => hw_sym σ (by simp [Val.containsSym, h]))
      (ihb fun σ h => hw_sym σ (by simp [Val.containsSym, h]))
  | left τ _ ih => exact .left τ (ih hw_sym)
  | right τ _ ih => exact .right τ (ih hw_sym)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih hw_sym)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih hw_sym)
  | borrowShr τ p hf hw =>
    exact .borrowShr τ p hf (evalVal_congr_sym_on_state hsym (fun σ h c => c (EnvState.containsSym_of_findSharedLoanVal? hf h)) hw)
  | borrowRes τ p hf hw =>
    exact .borrowRes τ p hf (evalVal_congr_sym_on_state hsym (fun σ h c => c (EnvState.containsSym_of_findSharedLoanVal? hf h)) hw)
  | bot τ p => exact .bot τ p
  | loanMut ℓ τ p => exact .loanMut ℓ τ p
  | ignored τ p => exact .ignored τ p

theorem StateRelEnv.of_envStateCoarsen {S_mid S' : EnvState}
    (hc : EnvStateCoarsen S_mid S') (hg' : GlobalSymUnique S'.Ω) :
    StateRelEnv S_mid S' := by
  obtain ⟨ρ', hstep⟩ := StateRelEnv.of_stateCoarsen_step (P := True) (ρ_t := S'.ρ)
    hc.coarsen (fun _ => hc.sym_ρ) hc.wf_m.wf_Ω.allUniqueAbs hg'
  have hfs_mid : ∀ σ, S_mid.Ω.FreshSym σ := fun σ => by
    rw [State.freshSym_iff_total_counts_zero]
    refine ⟨fun id => ?_, hc.coarsen.absTotalSymCount_left_zero σ⟩
    cases hm : S_mid.Ω id with
    | none => simp [State.idTotalSymCount, hm]
    | some v_m =>
      obtain ⟨_, _, hvc⟩ := hc.coarsen.get_of_left hm
      simp [State.idTotalSymCount, hm, Val.totalSymCount_eq_zero_of_isSymFree hvc.isSymFree_left σ]
  have hsym_eq : ∀ σ, ¬ S'.Ω.FreshSym σ → ρ'.lookup? (symVar σ) = S'.ρ.lookup? (symVar σ) :=
    fun σ hnf => hstep.sym_ρ trivial σ (hfs_mid σ) hnf
  have hwf' : (S_mid.stepTo S'.Ω ρ').WF := hstep.rel.preserves_wf hc.wf_m
  rcases S' with ⟨Ω', ρ_a⟩
  refine hstep.rel.trans (.envEquiv (fun σ hnf => ?_) (fun A hA => ?_) (fun id w hg hnb => ?_) (fun idx => ?_))
  · obtain ⟨hv, hlk⟩ := hc.wf_a.sym_bound σ hnf
    exact ⟨hv, (hsym_eq σ hnf).trans hlk, hlk⟩
  · obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ A hA
    exact ⟨x₀, b₀, x₁, b₁, (hstep.frame_ρ (backVar A.absId) fun σ _ _ => (symVar_ne_backVar σ A.absId).symm).trans hm, ha, hcl⟩
  · obtain ⟨hv₀, hlk₀, hev₀⟩ := hwf'.val_coherent id w hg hnb
    obtain ⟨hv₁, hlk₁, hev₁⟩ := hc.wf_a.val_coherent id w hg hnb
    exact ⟨hv₀, hv₁, hlk₀, hlk₁, ValLiveAgree.of_evalValWithPrev_both
      (evalValWithPrev_congr_sym_on_state hsym_eq (fun σ hs c => c (.inl ⟨id, w, hg, hs⟩)) hev₀) hev₁⟩
  · exact (hwf'.no_tmp idx).trans (hc.wf_a.no_tmp idx).symm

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

/-- **Bundled Instantiation Lemma at a Hole**: if `EnvStateCoarsen S_mid S_r`, `S_r.Ω` holds the
    (globally unique) symbolic value `.sym σ τ` at hole `h_sym` where `S_mid.Ω` holds the concrete
    `w_mid`, and `w_sym` is an instantiation of `.sym σ τ` coarsening `w_mid` whose only symbolic
    identifier is the fresh `σ_new` (bound to `hv_new` in HLLC, so that `w_sym` evaluates to the
    HLLC value `w_mid.evalPlainSymFree` of `σ`), then
    `StateRelEnv S_mid (S_r.substSymBindEnv σ w_sym σ_new hv_new)`. -/
theorem EnvStateCoarsen.stateRelEnv_substSymBind_at_hole
    {S_mid S_r : EnvState} {h_sym : Hole} {σ σ_new : SymId} {τ : Ty} {w_mid w_sym : Val}
    {hv_new : HLLC.Val}
    (hc : EnvStateCoarsen S_mid S_r)
    (hg_r : GlobalSymUnique S_r.Ω)
    (hlook_mid : S_mid.Ω.lookup h_sym = some w_mid)
    (hlook_r : S_r.Ω.lookup h_sym = some (.sym σ τ))
    (hfresh_new : S_r.FreshSym σ_new)
    (hw_vc : ValCoarsen w_mid w_sym)
    (hw_size : w_sym.sizeof = τ.sizeof)
    (hw_cnt₀ : w_sym.countSym σ_new ≤ 1)
    (hw_cnt_ne : ∀ σ', σ' ≠ σ_new → w_sym.countSym σ' = 0)
    (hw_sym : ValSymRho (S_r.ρ.set (symVar σ_new) hv_new) w_mid w_sym)
    (hw_ev : ∀ Ω, EvalVal Ω (S_r.ρ.set (symVar σ_new) hv_new) w_sym (some w_mid.evalPlainSymFree))
    (hw_evp : ∀ Ω, EvalValWithPrev Ω (S_r.ρ.set (symVar σ_new) hv_new) w_sym
      (some w_mid.evalPlainSymFree) (some w_mid.evalPlainSymFree)) :
    StateRelEnv S_mid (S_r.substSymBindEnv σ w_sym σ_new hv_new) := by
  have hwf_mid : S_mid.WF := hc.wf_m
  have hwf_r : S_r.WF := hc.wf_a
  have hu_mid : S_mid.Ω.AllUniqueAbs := hwf_mid.wf_Ω.allUniqueAbs
  have hu_r : S_r.Ω.AllUniqueAbs := hwf_r.wf_Ω.allUniqueAbs
  have hρσ : S_r.ρ.lookup? (symVar σ) = some w_mid.evalPlainSymFree :=
    ValSymRho.sym_iff.mp (hc.sym_ρ.lookup_of_both hc.coarsen hlook_mid hlook_r)
  have hne_new : σ_new ≠ σ := fun hE =>
    hfresh_new (hE ▸ State.containsSym_of_lookup hlook_r (by simp [Val.containsSym]))
  -- Clearing the hole makes `σ` fresh: it occurs exactly once in `S_r.Ω` (at `h_sym`).
  obtain ⟨Ω_clean, hupd_clean, hlook_clean⟩ := State.update_lookup_self hlook_r (.lit .unit)
  have hclean_fresh : Ω_clean.FreshSym σ := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hg_r σ
    rw [State.freshSym_iff_total_counts_zero]
    rcases hroot : h_sym.root with id₀ | ⟨absId₀, idx₀⟩
    · obtain ⟨habs_eq, hne_id, htot_id, _⟩ := State.update_id_symCounts hroot hlook_r hupd_clean σ
      simp only [Val.countSym, beq_self_eq_true, ↓reduceIte] at htot_id
      have hid₀_le₁ := h₁ id₀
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
      refine ⟨fun id => ?_, by omega⟩
      rcases h₄ id with hz | hz
      · simpa [State.idTotalSymCount, henv id] using hz
      · omega
  have hclean_to_r : Ω_clean.update h_sym (.sym σ τ) = some S_r.Ω := by
    rw [State.update_idem hupd_clean (.sym σ τ)]
    exact State.update_self_of_lookup_uniqueAbsIn (hu_r.uniqueAbsIn h_sym) hlook_r
  have hupd_subst : S_r.Ω.update h_sym w_sym = some (S_r.Ω.substSym σ w_sym) := by
    rw [← State.update_idem hupd_clean w_sym]
    exact State.substSym_of_update_sym hclean_fresh hclean_to_r hw_size
  have hupd_mid : S_mid.Ω.update h_sym w_mid = some S_mid.Ω :=
    State.update_self_of_lookup_uniqueAbsIn (hu_mid.uniqueAbsIn h_sym) hlook_mid
  have hc_subst : StateCoarsen S_mid.Ω (S_r.Ω.substSym σ w_sym) :=
    hc.coarsen.update hupd_mid hupd_subst hw_vc
  have hg_subst : GlobalSymUnique (S_r.Ω.substSym σ w_sym) :=
    GlobalSymUnique.of_single_update_freshSym hg_r (hu_r.uniqueAbsIn h_sym)
      hlook_r hupd_subst hfresh_new hw_cnt₀
      (fun σ' hne => by rw [hw_cnt_ne σ' hne]; omega)
  have hfresh_σ : (S_r.Ω.substSym σ w_sym).FreshSym σ :=
    State.freshSym_of_update_zero (hu_r.of_update hupd_clean) hlook_clean
      ((State.update_idem hupd_clean w_sym).trans hupd_subst) hclean_fresh (hw_cnt_ne σ hne_new.symm)
  -- The `Ω`-only well-formedness components of the instantiated state come from the coarsening step.
  obtain ⟨ρ_x, hrel_x⟩ := StateRelEnv.of_stateCoarsen hc_subst hu_mid hg_subst
  have hwf_x : (S_mid.stepTo (S_r.Ω.substSym σ w_sym) ρ_x).WF := hrel_x.preserves_wf hwf_mid
  -- The intermediate HLLC environment binding `σ_new` on top of `S_r.ρ`.
  let ρ₂ : HLLCEnv := S_r.ρ.set (symVar σ_new) hv_new
  have hsym₂ : ∀ σ', ¬ S_r.Ω.FreshSym σ' → ρ₂.lookup? (symVar σ') = S_r.ρ.lookup? (symVar σ') :=
    fun σ' hnf => by
      have hne : symVar σ' ≠ symVar σ_new := fun hE => hnf (symVar_inj.mp hE ▸ hfresh_new)
      simp [ρ₂, hne]
  have hnf_r : ∀ σ', σ' ≠ σ_new → ¬ (S_r.Ω.substSym σ w_sym).FreshSym σ' → ¬ S_r.Ω.FreshSym σ' :=
    fun σ' hE hnf hf => hnf fun hcon => by
      rcases State.containsSym_of_update hupd_subst hcon with h | h
      · exact hf h
      · rw [(Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ' w_sym).mpr (hw_cnt_ne σ' hE)] at h
        cases h
  have hρ_fin : ∀ σ', ¬ (S_r.Ω.substSym σ w_sym).FreshSym σ' →
      (S_r.substSymBindEnv σ w_sym σ_new hv_new).ρ.lookup? (symVar σ') = ρ₂.lookup? (symVar σ') :=
    fun σ' hnf => by
      have hne : σ' ≠ σ := fun hE => hnf (hE ▸ hfresh_σ)
      simp [EnvState.substSymBindEnv_ρ, ρ₂, symVar_inj, hne]
  have hev_inv : ∀ {hv_u : HLLC.Val}, EvalVal S_r.Ω S_r.ρ (.sym σ τ) (some hv_u) →
      hv_u = w_mid.evalPlainSymFree := fun {hv_u} hev => by
    have h := hev.det (EvalVal.sym σ τ)
    rw [hρσ] at h
    exact Option.some.inj h
  have hvc₂ : EnvState.ValCoherent { Ω := S_r.Ω.substSym σ w_sym, ρ := ρ₂ } := by
    refine valCoherent_of_hole_update_same hwf_r.val_coherent hlook_r hupd_subst
      (SharedLoansEvalPreserved.of_hole_update_sub hwf_r hwf_x.uniqueLoanShr hlook_r hupd_subst
        (hu_r.uniqueAbsIn h_sym) hsym₂
        (fun _ _ _ hfu => by simp [Val.findSharedLoan?] at hfu)
        (.inr fun hv_u hev_u _ => by rw [hev_inv hev_u]; exact hw_ev _))
      hsym₂ (fun id => by simp [ρ₂, identToHLLC_ne_symVar id σ_new])
      (fun _ _ _ => rfl) (fun hv_u _ _ hevp => ?_)
    have h := hevp.det (EvalValWithPrev.sym σ τ (some hv_u))
    rw [hρσ] at h
    rw [Option.some.inj h]
    exact hw_evp _
  have hwf' : (S_r.substSymBindEnv σ w_sym σ_new hv_new).WF := by
    refine ⟨⟨fun σ' hnf => ?_, fun A hA => ?_, ?_⟩, hwf_x.wf_Ω, hwf_x.uniqueLoanShr,
      hwf_x.loanShrClean, fun id w hg hnb => ?_⟩
    · by_cases hE : σ' = σ_new
      · subst hE; exact ⟨hv_new, by simp [EnvState.substSymBindEnv_ρ]⟩
      · obtain ⟨hv, hlk⟩ := hwf_r.sym_bound σ' (hnf_r σ' hE hnf)
        refine ⟨hv, (hρ_fin σ' hnf).trans ?_⟩
        simpa [ρ₂, symVar_inj, hE] using hlk
    · obtain ⟨A₀, hA₀, hId⟩ := abs_mem_absId_of_update hupd_subst hA
      obtain ⟨x, body, hlk⟩ := hwf_r.abs_bound A₀ hA₀
      exact ⟨x, body, by
        simp [EnvState.substSymBindEnv_ρ, (symVar_ne_backVar σ_new A₀.absId).symm,
          (symVar_ne_backVar σ A₀.absId).symm, ← hId, hlk]⟩
    · exact HLLCEnv.noTmpVars_set (HLLCEnv.noTmpVars_erase hwf_r.no_tmp _) (symVar_ne_tmpVar σ_new) hv_new
    · obtain ⟨hv, hlk, hev⟩ := hvc₂ id w hg hnb
      refine ⟨hv, ?_, evalValWithPrev_congr_sym_on_state (fun σ' hnf => (hρ_fin σ' hnf).symm)
        (fun σ' hs c => c (.inl ⟨id, w, hg, hs⟩)) hev⟩
      simpa [EnvState.substSymBindEnv_ρ, ρ₂, identToHLLC_ne_symVar] using hlk
  have hc' : EnvStateCoarsen S_mid (S_r.substSymBindEnv σ w_sym σ_new hv_new) :=
    { wf_m := hwf_mid
      wf_a := hwf'
      coarsen := hc_subst
      sym_ρ := ((hc.sym_ρ.mono_lookup hsym₂).update hc.coarsen hupd_mid hupd_subst hw_sym).mono_lookup hρ_fin
      abs_ρ := fun A hA => by
        obtain ⟨A₀, hA₀, hId⟩ := abs_mem_absId_of_update hupd_subst hA
        obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc.abs_ρ A₀ hA₀
        refine ⟨x₀, b₀, x₁, b₁, hId ▸ hm, ?_, hcl⟩
        simp [EnvState.substSymBindEnv_ρ, (symVar_ne_backVar σ_new A₀.absId).symm,
          (symVar_ne_backVar σ A₀.absId).symm, ← hId, ha] }
  exact StateRelEnv.of_envStateCoarsen hc' hg_subst

/-- **Symbolic `match` Bridge (`matchSymbolic_preserves`) on bundled states**: from a concrete,
    well-formed `S_l ≤ S_r` (`StateRelEnv S_l S_r`) where reading place `p` in `S_r` yields a value
    whose stripped form is the symbolic sum `.sym σ (.sum τ₀ τ₁)`, the concrete side reads (without
    any reorganization) a concrete value `v_l` at `p` selecting the branch determined by the HLLC
    value bound to `σ` (`.inl hv₀` selects `s₀`, `.inr hv₁` selects `s₁`), and `S_l` refines the
    corresponding bundled instantiation `S_r.substSymBindEnv σ (.left (.sym σ₀ τ₀) τ₁) σ₀ hv₀`
    (resp. `S_r.substSymBindEnv σ (.right (.sym σ₁ τ₁) τ₀) σ₁ hv₁`). -/
theorem matchSymbolic_preserves
    {S_l S_r : EnvState} {p : Place} {v_r : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt}
    (hS_l : S_l.isConcrete)
    (hS_wf : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hread : ReadPlace S_r.Ω .imm p v_r)
    (hsym : v_r.stripLoans = .sym σ (.sum τ₀ τ₁))
    (hfresh₀ : S_r.FreshSym σ₀)
    (hfresh₁ : S_r.FreshSym σ₁) :
    ∃ S₁_l v_l,
      ReorgStarEnv .llbcPlus S_l S₁_l ∧
      ReadPlace S₁_l.Ω .imm p v_l ∧
      ((∃ hv₀, S_r.ρ.lookup? (symVar σ) = some (.inl hv₀) ∧
          MatchBranch v_l s₀ s₁ s₀ ∧
          StateRelEnv S₁_l (S_r.substSymBindEnv σ (.left (.sym σ₀ τ₀) τ₁) σ₀ hv₀)) ∨
       (∃ hv₁, S_r.ρ.lookup? (symVar σ) = some (.inr hv₁) ∧
          MatchBranch v_l s₀ s₁ s₁ ∧
          StateRelEnv S₁_l (S_r.substSymBindEnv σ (.right (.sym σ₁ τ₁) τ₀) σ₁ hv₁))) := by
  have hu_l : S_l.Ω.AllUniqueAbs := State.AllUniqueAbs.of_isConcrete hS_l
  have hg_l : GlobalSymUnique S_l.Ω := GlobalSymUnique.of_isConcrete hS_l
  have hg_r : GlobalSymUnique S_r.Ω := GlobalSymUnique.of_stateRel hrel hu_l hg_l
  obtain ⟨S_mid, hrel_mid, hc_mid⟩ :=
    hrel.factor_envStateCoarsen (EnvStateCoarsen.refl_of_isConcrete hS_l hS_wf)
  cases hread with
  | @mk h_read hres_r hlook_r hsize_r =>
    have hres_mid : ResolvePlace S_mid.Ω .imm p h_read :=
      ResolvePlace.lift_stateCoarsen hc_mid.coarsen hres_r
    obtain ⟨v_mid, hlook_mid, hvc_read⟩ := hc_mid.coarsen.lookup_of_right hlook_r
    have hread_mid : ReadPlace S_mid.Ω .imm p v_mid :=
      .mk hres_mid hlook_mid (hvc_read.sizeof_eq.trans hsize_r)
    obtain ⟨h_sym, hlook_sym_mid, hlook_sym_r, hplain_s, hsf_s, hty_s⟩ :=
      ValCoarsen.stripLoans_hole_of_sym hlook_mid hlook_r hvc_read hsym
    have hρσ : S_r.ρ.lookup? (symVar σ) = some v_mid.stripLoans.evalPlainSymFree :=
      ValSymRho.sym_iff.mp (hc_mid.sym_ρ.lookup_of_both hc_mid.coarsen hlook_sym_mid hlook_sym_r)
    rcases Val.sum_inv_of_plain_symFree hplain_s hsf_s hty_s with
      ⟨u₀, hstrip_eq, hu₀_plain, hu₀_sf, hu₀_size, hu₀_ty⟩ |
      ⟨u₁, hstrip_eq, hu₁_plain, hu₁_sf, hu₁_size, hu₁_ty⟩
    · rw [hstrip_eq] at hlook_sym_mid hρσ
      have hbranch_mid : MatchBranch v_mid s₀ s₁ s₀ := Or.inl ⟨u₀, τ₁, hstrip_eq, rfl⟩
      obtain ⟨v_l, hread_l, hbranch_l⟩ := matchBranch_preserves_holds hrel_mid hread_mid hbranch_mid
      let ρ₂ : HLLCEnv := S_r.ρ.set (symVar σ₀) u₀.evalPlainSymFree
      have hρ₀ : ρ₂.lookup? (symVar σ₀) = some u₀.evalPlainSymFree := by simp [ρ₂]
      have hrel_subst : StateRelEnv S_mid
          (S_r.substSymBindEnv σ (.left (.sym σ₀ τ₀) τ₁) σ₀ u₀.evalPlainSymFree) :=
        hc_mid.stateRelEnv_substSymBind_at_hole hg_r hlook_sym_mid hlook_sym_r hfresh₀
          (.left τ₁ (.toSym hu₀_plain hu₀_sf hu₀_size hu₀_ty))
          (by simp [Val.sizeof, Ty.sizeof])
          (by simp [Val.countSym])
          (fun σ' hne => by simp [Val.countSym, beq_false_of_ne hne])
          (by simp [ValSymRho])
          (fun Ω => by
            simpa [Val.evalPlainSymFree, hρ₀] using
              EvalVal.left (Ω := Ω) (ρ := ρ₂) τ₁ (EvalVal.sym σ₀ τ₀))
          (fun Ω => by
            simpa [Val.evalPlainSymFree, hρ₀] using
              EvalValWithPrev.left (Ω := Ω) (ρ := ρ₂) (prev? := some (.inl u₀.evalPlainSymFree)) τ₁
                (EvalValWithPrev.sym σ₀ τ₀ _))
      exact ⟨S_l, v_l, .refl _, hread_l, Or.inl ⟨u₀.evalPlainSymFree,
        by simpa [Val.evalPlainSymFree] using hρσ, hbranch_l, hrel_mid.trans hrel_subst⟩⟩
    · rw [hstrip_eq] at hlook_sym_mid hρσ
      have hbranch_mid : MatchBranch v_mid s₀ s₁ s₁ := Or.inr ⟨u₁, τ₀, hstrip_eq, rfl⟩
      obtain ⟨v_l, hread_l, hbranch_l⟩ := matchBranch_preserves_holds hrel_mid hread_mid hbranch_mid
      let ρ₂ : HLLCEnv := S_r.ρ.set (symVar σ₁) u₁.evalPlainSymFree
      have hρ₁ : ρ₂.lookup? (symVar σ₁) = some u₁.evalPlainSymFree := by simp [ρ₂]
      have hrel_subst : StateRelEnv S_mid
          (S_r.substSymBindEnv σ (.right (.sym σ₁ τ₁) τ₀) σ₁ u₁.evalPlainSymFree) :=
        hc_mid.stateRelEnv_substSymBind_at_hole hg_r hlook_sym_mid hlook_sym_r hfresh₁
          (.right τ₀ (.toSym hu₁_plain hu₁_sf hu₁_size hu₁_ty))
          (by simp [Val.sizeof, Ty.sizeof])
          (by simp [Val.countSym])
          (fun σ' hne => by simp [Val.countSym, beq_false_of_ne hne])
          (by simp [ValSymRho])
          (fun Ω => by
            simpa [Val.evalPlainSymFree, hρ₁] using
              EvalVal.right (Ω := Ω) (ρ := ρ₂) τ₀ (EvalVal.sym σ₁ τ₁))
          (fun Ω => by
            simpa [Val.evalPlainSymFree, hρ₁] using
              EvalValWithPrev.right (Ω := Ω) (ρ := ρ₂) (prev? := some (.inr u₁.evalPlainSymFree)) τ₀
                (EvalValWithPrev.sym σ₁ τ₁ _))
      exact ⟨S_l, v_l, .refl _, hread_l, Or.inr ⟨u₁.evalPlainSymFree,
        by simpa [Val.evalPlainSymFree] using hρσ, hbranch_l, hrel_mid.trans hrel_subst⟩⟩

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

theorem InitVarsEnv.of_bindBotVars {S : EnvState} {vars : List (Var × Ty)}
    (hfresh : ∀ x ∈ vars.map Prod.fst, S (.var x) = none)
    (hnodup : (vars.map Prod.fst).Nodup) :
    InitVarsEnv S vars (S.stepTo (S.Ω.bindBotVars vars) S.ρ) := by
  induction vars generalizing S with
  | nil => exact .nil S
  | cons v tl ih =>
    rcases v with ⟨x, τ⟩
    simp only [List.map_cons, List.nodup_cons] at hfresh hnodup
    refine .cons (hfresh x List.mem_cons_self) (ih ?_ hnodup.2)
    intro y hy
    have hne : Ident.var y ≠ .var x := fun hEq => by
      injection hEq with hxy; exact hnodup.1 (hxy ▸ hy)
    show (S.Ω.set (.var x) (.bot τ)) (.var y) = none
    rw [State.set_ne _ _ hne]
    exact hfresh y (List.mem_cons_of_mem _ hy)

end LeanDev.LLBCSharp
