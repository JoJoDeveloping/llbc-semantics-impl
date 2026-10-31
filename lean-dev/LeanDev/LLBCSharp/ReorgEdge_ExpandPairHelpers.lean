import LeanDev.LLBCSharp.ReorgPreservation
import LeanDev.LLBCSharp.ReorgEdge_EndShrResBorrow

namespace LeanDev.LLBCSharp

/-! ## List indexing and update lemmas for abstraction value deconstruction -/

theorem List.getElem?_append_ne_mid {α : Type} (pre suf : List α) (w v : α) (idx : Nat)
    (hne : idx ≠ pre.length) :
    (pre ++ [v] ++ suf)[idx]? = (pre ++ [w] ++ suf)[idx]? := by
  by_cases hlt : idx < pre.length
  · have hlen₁ : idx < (pre ++ [v]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    have hlen₂ : idx < (pre ++ [w]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [List.getElem?_append_left hlen₁, List.getElem?_append_left hlen₂]
    rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · have hgt : pre.length < idx := by omega
    have hle₁ : (pre ++ [v]).length ≤ idx := by
      simp only [List.length_append, List.length_singleton]; omega
    have hle₂ : (pre ++ [w]).length ≤ idx := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [List.getElem?_append_right hle₁, List.getElem?_append_right hle₂]
    simp only [List.length_append, List.length_singleton]

theorem List.set_append_ne_mid {α : Type} (pre suf : List α) (w v u : α) (idx : Nat)
    (hne : idx ≠ pre.length) :
    ∃ pre' suf',
      (pre ++ [w] ++ suf).set idx u = pre' ++ [w] ++ suf' ∧
      (pre ++ [v] ++ suf).set idx u = pre' ++ [v] ++ suf' := by
  by_cases hlt : idx < pre.length
  · refine ⟨pre.set idx u, suf, ?_, ?_⟩
    · rw [List.append_assoc pre [w] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
    · rw [List.append_assoc pre [v] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
  · have hgt : pre.length < idx := by omega
    have hsub : idx - (pre.length + 1) = idx - pre.length - 1 := by omega
    refine ⟨pre, suf.set (idx - pre.length - 1) u, ?_, ?_⟩
    · have hle : (pre ++ [w]).length ≤ idx := by
        simp only [List.length_append, List.length_singleton]; omega
      have hrew := List.set_append_right idx u (s := pre ++ [w]) (t := suf) hle
      simp only [List.length_append, List.length_singleton] at hrew
      rw [hrew, hsub]
    · have hle : (pre ++ [v]).length ≤ idx := by
        simp only [List.length_append, List.length_singleton]; omega
      have hrew := List.set_append_right idx u (s := pre ++ [v]) (t := suf) hle
      simp only [List.length_append, List.length_singleton] at hrew
      rw [hrew, hsub]

theorem List.getElem?_append_pair_ne {α : Type} (pre suf : List α) (w v₀ v₁ : α) (idx : Nat)
    (hne₀ : idx ≠ pre.length) (hne₁ : idx ≠ pre.length + 1) :
    (pre ++ [v₀, v₁] ++ suf)[idx]? = (pre ++ [w] ++ suf)[if idx < pre.length then idx else idx - 1]? := by
  by_cases hlt : idx < pre.length
  · rw [if_pos hlt]
    have hlen₁ : idx < (pre ++ [v₀, v₁]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hlen₂ : idx < (pre ++ [w]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [List.getElem?_append_left hlen₁, List.getElem?_append_left hlen₂]
    rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · rw [if_neg hlt]
    have hgt : pre.length + 1 < idx := by omega
    have hle₁ : (pre ++ [v₀, v₁]).length ≤ idx := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hle₂ : (pre ++ [w]).length ≤ idx - 1 := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [List.getElem?_append_right hle₁, List.getElem?_append_right hle₂]
    have hlen_eq : idx - (pre ++ [v₀, v₁]).length = idx - 1 - (pre ++ [w]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_singleton]; omega
    rw [hlen_eq]

theorem List.set_append_pair_ne {α : Type} (pre suf : List α) (w v₀ v₁ u : α) (idx : Nat)
    (hne₀ : idx ≠ pre.length) (hne₁ : idx ≠ pre.length + 1) :
    let idx_l := if idx < pre.length then idx else idx - 1
    ∃ pre' suf',
      (pre ++ [w] ++ suf).set idx_l u = pre' ++ [w] ++ suf' ∧
      (pre ++ [v₀, v₁] ++ suf).set idx u = pre' ++ [v₀, v₁] ++ suf' := by
  dsimp only
  by_cases hlt : idx < pre.length
  · rw [if_pos hlt]
    refine ⟨pre.set idx u, suf, ?_, ?_⟩
    · rw [List.append_assoc pre [w] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
    · rw [List.append_assoc pre [v₀, v₁] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
  · rw [if_neg hlt]
    have hgt : pre.length + 1 < idx := by omega
    have hsub₁ : idx - 1 - (pre.length + 1) = idx - pre.length - 2 := by omega
    have hsub₂ : idx - (pre.length + 2) = idx - pre.length - 2 := by omega
    refine ⟨pre, suf.set (idx - pre.length - 2) u, ?_, ?_⟩
    · have hle : (pre ++ [w]).length ≤ idx - 1 := by
        simp only [List.length_append, List.length_singleton]; omega
      have hrew := List.set_append_right (idx - 1) u (s := pre ++ [w]) (t := suf) hle
      simp only [List.length_append, List.length_singleton] at hrew
      rw [hrew, hsub₁]
    · have hle : (pre ++ [v₀, v₁]).length ≤ idx := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hrew := List.set_append_right idx u (s := pre ++ [v₀, v₁]) (t := suf) hle
      simp only [List.length_append, List.length_cons, List.length_nil] at hrew
      rw [hrew, hsub₂]

theorem List.set_append_singleton_ne {α : Type} (pre suf : List α) (b u : α) (idx : Nat)
    (hne : idx ≠ pre.length) :
    let idx_l := if idx < pre.length then idx else idx + 1
    ∃ pre' suf',
      (pre ++ [b, b] ++ suf).set idx_l u = pre' ++ [b, b] ++ suf' ∧
      (pre ++ [b] ++ suf).set idx u = pre' ++ [b] ++ suf' := by
  dsimp only
  by_cases hlt : idx < pre.length
  · rw [if_pos hlt]
    refine ⟨pre.set idx u, suf, ?_, ?_⟩
    · rw [List.append_assoc pre [b, b] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
    · rw [List.append_assoc pre [b] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
  · rw [if_neg hlt]
    have hgt : pre.length < idx := by omega
    have hsub₁ : idx + 1 - (pre.length + 2) = idx - pre.length - 1 := by omega
    have hsub₂ : idx - (pre.length + 1) = idx - pre.length - 1 := by omega
    refine ⟨pre, suf.set (idx - pre.length - 1) u, ?_, ?_⟩
    · have hle : (pre ++ [b, b]).length ≤ idx + 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hrew := List.set_append_right (idx + 1) u (s := pre ++ [b, b]) (t := suf) hle
      simp only [List.length_append, List.length_cons, List.length_nil] at hrew
      rw [hrew, hsub₁]
    · have hle : (pre ++ [b]).length ≤ idx := by
        simp only [List.length_append, List.length_singleton]; omega
      have hrew := List.set_append_right idx u (s := pre ++ [b]) (t := suf) hle
      simp only [List.length_append, List.length_singleton] at hrew
      rw [hrew, hsub₂]

/-! ## State lookup and update helpers in region abstractions -/

theorem State.lookup_abs_append_self {Ω : State} {A : RegionAbs}
    (hA : Ω.findAbs? A.absId = some A) (L : List Val) (idx : Nat) (vh : ValHole) :
    (Ω.updateAbsVals A.absId L).lookup (Hole.append (.abs A.absId idx) vh) =
      match L[idx]? with | some u => u.lookup vh | none => none := by
  have hfind := State.findAbs?_updateAbsVals_self hA L
  cases hL : L[idx]? with
  | none =>
    have hlook : (Ω.updateAbsVals A.absId L).lookup (.abs A.absId idx) = none := by
      simp only [State.lookup, hfind, hL]
    rw [State.lookup_append_none hlook]
  | some u =>
    have hlook : (Ω.updateAbsVals A.absId L).lookup (.abs A.absId idx) = some u := by
      simp only [State.lookup, hfind, hL]
    rw [State.lookup_append hlook]

theorem State.update_abs_append_self {Ω : State} {A : RegionAbs}
    (hA : Ω.findAbs? A.absId = some A) (L : List Val) (idx : Nat) (vh : ValHole)
    {u u' w : Val} (hget : L[idx]? = some u) (hupd : u.update vh w = some u') :
    (Ω.updateAbsVals A.absId L).update (Hole.append (.abs A.absId idx) vh) w =
      some (Ω.updateAbsVals A.absId (L.set idx u')) := by
  have hfind := State.findAbs?_updateAbsVals_self hA L
  have hlook : (Ω.updateAbsVals A.absId L).lookup (.abs A.absId idx) = some u := by
    simp only [State.lookup, hfind, hget]
  rw [State.update_append hlook vh hupd]
  have hlen : idx < L.length := (List.getElem?_eq_some_iff.mp hget).1
  simp only [State.update, hfind, hlen, ↓reduceIte]
  rw [State.updateAbsVals_updateAbsVals]

theorem not_lookup_sym_of_borrowShr {ℓ : Loan} {σ : SymId} {τ : Ty} {vh : ValHole}
    (hl : (Val.borrowShr ℓ).lookup vh = some (.sym σ τ)) : False := by
  obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hl
  cases heq

end LeanDev.LLBCSharp
