import LeanDev.LLBCSharp.IrisWP.PureCallSpecFacts

/-!
# Pure `Hole` / `ValHole` / `ReorgITreeM` / `StateRelITree` / `SymEvalStmtITree` Facts (`PureReorgRelFacts`)

`StepEval`-free, `StateWF`-free, `OwnVal`-free pure structural lemmas for:
1. `Hole` ↔ `(HoleRoot, Hole.ValHole)` translation, `State.lookup`/`update` decomposition,
   `ResolvePlace`/`ReadPlace` hole invariants, and `Hole.Disjoint` criteria.
2. `SharedReborrowVal` and `RewriteBorrowShr` / `RewriteBorrowShrRes` / `RewriteBorrowShrList`
   pure value, loan, and abstraction preservation lemmas.
3. `ReleaseAbsValsI`, `ToAbs`, `MergeAbs`, and `StateRelITree` / `ReorgITreeM` pure invariants.
4. `SymEvalStmtITree`, `SymEvalContITree`, and `SymEvalLoopContITree` branch indexing and outcomes.
-/

namespace LeanDev.LLBCSharp.IrisWP

open LeanDev.LLBCSharp

/-! ## 1. `Hole` ↔ `(HoleRoot, Hole.ValHole)` Path Translation & `ResolvePlace` Facts -/

@[simp]
theorem ofRoot_append_holeToValHole (h : Hole) :
    (Hole.ofRoot h.root).append (holeToValHole h) = h := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih => simp [Hole.root, holeToValHole, ih]

@[simp]
theorem holeToValHole_insideSharedValue (h : Hole) :
    (holeToValHole h).insideSharedValue = h.insideSharedValue := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih => simp [holeToValHole, ValHole.insideSharedValue, Hole.insideSharedValue, ih]

theorem State.lookup_eq_root_valLookup (Ω : State) (h : Hole) :
    Ω.lookup h = (Ω.lookup (Hole.ofRoot h.root)).bind (fun v_r => v_r.lookup (holeToValHole h)) := by
  conv => lhs; rw [← ofRoot_append_holeToValHole h]
  cases hroot : Ω.lookup (Hole.ofRoot h.root) with
  | none =>
    simp only [Option.bind_none]
    exact State.lookup_append_none hroot (holeToValHole h)
  | some v_r =>
    simp only [Option.bind_some]
    exact State.lookup_append hroot (holeToValHole h)

theorem State.update_eq_root_valUpdate_of_lookup {Ω Ω' : State} {h : Hole} {v_r w : Val}
    (hlook : Ω.lookup (Hole.ofRoot h.root) = some v_r) :
    Ω.update h w = some Ω' ↔
      ∃ v_r', v_r.update (holeToValHole h) w = some v_r' ∧
        Ω.update (Hole.ofRoot h.root) v_r' = some Ω' := by
  conv => lhs; rw [← ofRoot_append_holeToValHole h]
  constructor
  · intro hupd
    exact State.update_append_inv hlook (holeToValHole h) hupd
  · rintro ⟨v_r', hvupd, hrupd⟩
    rw [State.update_append hlook (holeToValHole h) hvupd]
    exact hrupd

theorem State.update_eq_root_cases {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    (∃ i : Ident, h = .id i ∧ holeToValHole h = .here ∧ Ω' = Ω.set i w) ∨
    (∃ v_r v_r', Ω.lookup (Hole.ofRoot h.root) = some v_r ∧
      v_r.update (holeToValHole h) w = some v_r' ∧
      Ω.update (Hole.ofRoot h.root) v_r' = some Ω') := by
  have heq := (ofRoot_append_holeToValHole h).symm
  rcases State.lookup_root_isSome_of_update hupd heq with hhere | ⟨v_r, hlook⟩
  · cases h with
    | id i =>
      simp only [State.update, Option.some.injEq] at hupd
      exact Or.inl ⟨i, rfl, rfl, hupd.symm⟩
    | abs absId idx =>
      simp only [State.update] at hupd
      cases hfind : Ω.findAbs? absId with
      | none => simp [hfind] at hupd
      | some A =>
        simp only [hfind] at hupd
        split at hupd <;> try contradiction
        rename_i hlt
        simp only [Option.some.injEq] at hupd
        refine Or.inr ⟨A.vals[idx], w, ?_, rfl, ?_⟩
        · simp [Hole.root, Hole.ofRoot, State.lookup, hfind, List.getElem?_eq_getElem hlt]
        · simp [Hole.root, Hole.ofRoot, State.update, hfind, hlt, hupd]
    | step h₀ δ =>
      simp [holeToValHole] at hhere
  · exact Or.inr (let ⟨v_r', h1, h2⟩ := (State.update_eq_root_valUpdate_of_lookup hlook).mp hupd; ⟨v_r, v_r', hlook, h1, h2⟩)

theorem ResolvePlace.root_of_ne_imm {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) (hk : k ≠ .imm) :
    h.root = .id (.var p.rootVar) := by
  refine @ResolvePlace.rec Ω
    (fun k p h _ => k ≠ .imm → h.root = .id (.var p.rootVar))
    (fun k p h _ => k ≠ .imm → h.root = .id (.var p.rootVar))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres hk
  · intro _ _ _ _ _; rfl
  · intro _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)
  · intro _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)

theorem ResolvePlace.insideSharedValue_false_of_ne_imm {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) (hk : k ≠ .imm) :
    h.insideSharedValue = Bool.false := by
  refine @ResolvePlace.rec Ω
    (fun k _ h _ => k ≠ .imm → h.insideSharedValue = Bool.false)
    (fun k _ h _ => k ≠ .imm → h.insideSharedValue = Bool.false)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres hk
  · intro _ _ _ _ _; rfl
  · intro _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)
  · intro _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)

theorem ResolvePlace.lookup_isSome {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) :
    ∃ v, Ω.lookup h = some v := by
  refine @ResolvePlace.rec Ω
    (fun _ _ h _ => ∃ v, Ω.lookup h = some v)
    (fun _ _ h _ => ∃ v, Ω.lookup h = some v)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro _ x _ hdom; exact Option.isSome_iff_exists.mp hdom
  · intro _ _ h₀ v₀ _ _ hlook _; exact ⟨v₀, by simp [State.lookup, hlook]⟩
  · intro _ _ h₀ _ v₁ _ hlook _ _; exact ⟨v₁, by simp [State.lookup, hlook]⟩
  · intro _ _ h₀ v _ _ hlook _; exact ⟨v, by simp [State.lookup, hlook]⟩
  · intro _ _ h₀ v _ _ hlook _; exact ⟨v, by simp [State.lookup, hlook]⟩
  · intro _ _ h₀ _ v _ _ hlook _; exact ⟨v, by simp [State.lookup, hlook]⟩
  · intro _ _ h_loan ℓ _ v _ _ hloan _; exact ⟨.loanShr ℓ v, hloan⟩
  · intro _ _ _ _ ih; exact ih
  · intro _ h₀ _ v _ hlook _; exact ⟨v, by simp [State.lookup, hlook]⟩

/-! ## 2. `SharedReborrowVal` & `RewriteBorrowShr*` Pure Lemmas -/

/-! ## 3. `ReleaseAbsValsI`, `ToAbs`, `MergeAbs`, and `StateRelITree` / `ReorgITreeM` Pure Facts -/

theorem ReleaseAbsValsI.var_eq {projs : List AbsProj} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsI projs Ω vs Ω' pairs shrPairs kpPairs) (x : Var) :
    Ω' (.var x) = Ω (.var x) := by
  induction hrel with
  | nil => rfl
  | plain _ _ ih => exact ih
  | sharedBorrow _ _ ih => exact ih.trans (State.set_ne _ _ (by intro h; cases h))
  | mutBorrow _ _ _ _ _ _ _ _ ih => exact ih.trans (State.set_ne _ _ (by intro h; cases h))
  | mutBorrowKeyPres _ _ _ _ _ ih => exact ih.trans (State.set_ne _ _ (by intro h; cases h))

theorem ReleaseAbsValsI.unnamed_preserved {projs : List AbsProj} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsI projs Ω vs Ω' pairs shrPairs kpPairs) {u : Unnamed} {w : Val}
    (hlook : Ω (.unnamed u) = some w) :
    Ω' (.unnamed u) = some w := by
  induction hrel with
  | nil => exact hlook
  | plain _ _ ih => exact ih hlook
  | @sharedBorrow Ω₀ _ _ _ _ u₀ _ _ _ hfresh _ ih =>
    have hne : u₀ ≠ u := fun h => by subst h; rw [hfresh] at hlook; cases hlook
    exact ih (by simpa [State.set_apply, hne.symm] using hlook)
  | @mutBorrow Ω₀ _ _ _ _ u₀ _ _ _ _ _ hfresh _ _ _ _ _ _ _ ih =>
    have hne : u₀ ≠ u := fun h => by subst h; rw [hfresh] at hlook; cases hlook
    exact ih (by simpa [State.set_apply, hne.symm] using hlook)
  | @mutBorrowKeyPres Ω₀ _ _ u₀ _ _ _ _ _ _ _ _ hfresh _ _ _ ih =>
    have hne : u₀ ≠ u := fun h => by subst h; rw [hfresh] at hlook; cases hlook
    exact ih (by simpa [State.set_apply, hne.symm] using hlook)

theorem ReleaseAbsValsI.props {projs : List AbsProj} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsI projs Ω vs Ω' pairs shrPairs kpPairs) :
    (pairs.map Prod.fst ++ shrPairs.map Prod.fst).Nodup ∧
    (pairs.map (fun p => p.2.1)).Nodup ∧
    (∀ p ∈ pairs, Ω (.unnamed p.1) = none ∧ Ω.FreshSym p.2.1 ∧
      ∃ ℓ, Ω' (.unnamed p.1) = some (.borrowMut ℓ (.sym p.2.1 p.2.2)) ∨
           Ω' (.unnamed p.1) = some (.borrowMut ℓ (.symB p.2.1 p.2.2))) ∧
    (∀ q ∈ shrPairs, Ω (.unnamed q.1) = none ∧
      Ω' (.unnamed q.1) = some (.borrowShr q.2.1 q.2.2)) := by
  induction hrel with
  | nil => exact ⟨.nil, .nil, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | plain _ _ ih => exact ih
  | @sharedBorrow Ω₀ Ω₁ ℓ τ vs₀ u₀ p₀ s₀ k₀ hfresh hrest ih =>
    rcases ih with ⟨hnd_u, hnd_s, hp, hq⟩
    have hlook₁ : (Ω₀.set (.unnamed u₀) (.borrowShr ℓ τ)) (.unnamed u₀) = some (.borrowShr ℓ τ) := by
      simp [State.set_apply]
    have hlook' := ReleaseAbsValsI.unnamed_preserved hrest hlook₁
    refine ⟨?_, hnd_s, fun p hpm => ?_, fun q hqm => ?_⟩
    · simp only [List.map_cons, List.nodup_append] at hnd_u ⊢
      rcases hnd_u with ⟨hnd_p, hnd_s', hdisj⟩
      refine ⟨hnd_p, List.nodup_cons.mpr ⟨fun hm => ?_, hnd_s'⟩, fun a ha b hb => ?_⟩
      · rcases List.mem_map.mp hm with ⟨q, hqm, hqeq⟩
        have h1 := (hq q hqm).1; rw [hqeq, hlook₁] at h1; cases h1
      · rcases List.mem_cons.mp hb with rfl | hb'
        · intro heq; subst heq
          rcases List.mem_map.mp ha with ⟨p, hpm, hpeq⟩
          have h1 := (hp p hpm).1; rw [hpeq, hlook₁] at h1; cases h1
        · exact hdisj a ha b hb'
    · obtain ⟨hnone, hfs, hres⟩ := hp p hpm
      refine ⟨?_, fun hc => hfs ?_, hres⟩
      · by_cases heq : p.1 = u₀
        · subst heq; rw [hlook₁] at hnone; cases hnone
        · simpa [State.set_apply, heq] using hnone
      · rcases hc with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
        · cases id with
          | var x => exact Or.inl ⟨.var x, v, by simpa [State.set_apply] using hid, hvs⟩
          | unnamed u =>
            by_cases heq : u = u₀
            · subst heq; rw [hfresh] at hid; cases hid
            · exact Or.inl ⟨.unnamed u, v, by simpa [State.set_apply, heq] using hid, hvs⟩
        · exact Or.inr ⟨A, by simpa using hA, hAs⟩
    · rcases List.mem_cons.mp hqm with rfl | hqm'
      · exact ⟨hfresh, hlook'⟩
      · obtain ⟨hnone, hres⟩ := hq q hqm'
        refine ⟨?_, hres⟩
        by_cases heq : q.1 = u₀
        · subst heq; rw [hlook₁] at hnone; cases hnone
        · simpa [State.set_apply, heq] using hnone
  | @mutBorrow Ω₀ Ω₁ ℓ v' vs₀ u₀ σ₀ τ₀ p₀ s₀ k₀ hfreshA hfreshS hrest _ _ _ _ _ ih =>
    rcases ih with ⟨hnd_u, hnd_s, hp, hq⟩
    have hlook₁ : (Ω₀.set (.unnamed u₀) (.borrowMut ℓ (.sym σ₀ τ₀))) (.unnamed u₀) =
        some (.borrowMut ℓ (.sym σ₀ τ₀)) := by simp [State.set_apply]
    have hlook' := ReleaseAbsValsI.unnamed_preserved hrest hlook₁
    refine ⟨?_, ?_, fun p hpm => ?_, fun q hqm => ?_⟩
    · simp only [List.map_cons, List.nodup_append] at hnd_u ⊢
      rcases hnd_u with ⟨hnd_p, hnd_q, hdisj⟩
      refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hnd_p⟩, hnd_q, fun a ha b hb => ?_⟩
      · rcases List.mem_map.mp hm with ⟨p, hpm, hpeq⟩
        have h1 := (hp p hpm).1; rw [hpeq, hlook₁] at h1; cases h1
      · rcases List.mem_cons.mp ha with rfl | ha'
        · intro heq; subst heq
          rcases List.mem_map.mp hb with ⟨q, hqm, hqeq⟩
          have h1 := (hq q hqm).1; rw [hqeq, hlook₁] at h1; cases h1
        · exact hdisj a ha' b hb
    · refine List.nodup_cons.mpr ⟨fun hm => ?_, hnd_s⟩
      rcases List.mem_map.mp hm with ⟨p, hpm, heq⟩
      have hfs := (hp p hpm).2.1
      apply hfs
      refine Or.inl ⟨.unnamed u₀, .borrowMut ℓ (.sym σ₀ τ₀), hlook₁, ?_⟩
      simp [Val.containsSym, heq]
    · rcases List.mem_cons.mp hpm with rfl | hpm'
      · exact ⟨hfreshA, hfreshS, ℓ, Or.inl hlook'⟩
      · obtain ⟨hnone, hfs, hres⟩ := hp p hpm'
        refine ⟨?_, fun hc => hfs ?_, hres⟩
        · by_cases heq : p.1 = u₀
          · subst heq; rw [hlook₁] at hnone; cases hnone
          · simpa [State.set_apply, heq] using hnone
        · rcases hc with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
          · cases id with
            | var x => exact Or.inl ⟨.var x, v, by simpa [State.set_apply] using hid, hvs⟩
            | unnamed u =>
              by_cases heq : u = u₀
              · subst heq; rw [hfreshA] at hid; cases hid
              · exact Or.inl ⟨.unnamed u, v, by simpa [State.set_apply, heq] using hid, hvs⟩
          · exact Or.inr ⟨A, by simpa using hA, hAs⟩
    · obtain ⟨hnone, hres⟩ := hq q hqm
      refine ⟨?_, hres⟩
      by_cases heq : q.1 = u₀
      · subst heq; rw [hlook₁] at hnone; cases hnone
      · simpa [State.set_apply, heq] using hnone
  | @mutBorrowKeyPres Ω₀ Ω₁ ℓ u₀ σ_old σ_new τ₀ vs₀ p₀ s₀ k₀ _ hfreshA hfreshS hrest _ ih =>
    rcases ih with ⟨hnd_u, hnd_s, hp, hq⟩
    have hlook₁ : (Ω₀.set (.unnamed u₀) (.borrowMut ℓ (.symB σ_new τ₀))) (.unnamed u₀) =
        some (.borrowMut ℓ (.symB σ_new τ₀)) := by simp [State.set_apply]
    have hlook' := ReleaseAbsValsI.unnamed_preserved hrest hlook₁
    refine ⟨?_, ?_, fun p hpm => ?_, fun q hqm => ?_⟩
    · simp only [List.map_cons, List.nodup_append] at hnd_u ⊢
      rcases hnd_u with ⟨hnd_p, hnd_q, hdisj⟩
      refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hnd_p⟩, hnd_q, fun a ha b hb => ?_⟩
      · rcases List.mem_map.mp hm with ⟨p, hpm, hpeq⟩
        have h1 := (hp p hpm).1; rw [hpeq, hlook₁] at h1; cases h1
      · rcases List.mem_cons.mp ha with rfl | ha'
        · intro heq; subst heq
          rcases List.mem_map.mp hb with ⟨q, hqm, hqeq⟩
          have h1 := (hq q hqm).1; rw [hqeq, hlook₁] at h1; cases h1
        · exact hdisj a ha' b hb
    · refine List.nodup_cons.mpr ⟨fun hm => ?_, hnd_s⟩
      rcases List.mem_map.mp hm with ⟨p, hpm, heq⟩
      have hfs := (hp p hpm).2.1
      apply hfs
      refine Or.inl ⟨.unnamed u₀, .borrowMut ℓ (.symB σ_new τ₀), hlook₁, ?_⟩
      simp [Val.containsSym, heq]
    · rcases List.mem_cons.mp hpm with rfl | hpm'
      · exact ⟨hfreshA, hfreshS, ℓ, Or.inr hlook'⟩
      · obtain ⟨hnone, hfs, hres⟩ := hp p hpm'
        refine ⟨?_, fun hc => hfs ?_, hres⟩
        · by_cases heq : p.1 = u₀
          · subst heq; rw [hlook₁] at hnone; cases hnone
          · simpa [State.set_apply, heq] using hnone
        · rcases hc with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
          · cases id with
            | var x => exact Or.inl ⟨.var x, v, by simpa [State.set_apply] using hid, hvs⟩
            | unnamed u =>
              by_cases heq : u = u₀
              · subst heq; rw [hfreshA] at hid; cases hid
              · exact Or.inl ⟨.unnamed u, v, by simpa [State.set_apply, heq] using hid, hvs⟩
          · exact Or.inr ⟨A, by simpa using hA, hAs⟩
    · obtain ⟨hnone, hres⟩ := hq q hqm
      refine ⟨?_, hres⟩
      by_cases heq : q.1 = u₀
      · subst heq; rw [hlook₁] at hnone; cases hnone
      · simpa [State.set_apply, heq] using hnone

theorem ReleaseAbsValsI.keyPres_props {projs : List AbsProj} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsI projs Ω vs Ω' pairs shrPairs kpPairs) :
    (∀ kp ∈ kpPairs, ∃ ℓ u τ, AbsProj.keyPres ℓ kp.1 τ ∈ projs ∧
      (u, kp.2, τ) ∈ pairs ∧ Ω (.unnamed u) = none ∧ Ω.FreshSym kp.2 ∧
      Ω' (.unnamed u) = some (.borrowMut ℓ (.symB kp.2 τ))) ∧
    (∀ p ∈ pairs, (∀ kp ∈ kpPairs, kp.2 ≠ p.2.1) →
      Ω (.unnamed p.1) = none ∧ Ω.FreshSym p.2.1 ∧
      ∃ ℓ, Ω' (.unnamed p.1) = some (.borrowMut ℓ (.sym p.2.1 p.2.2))) := by
  induction hrel with
  | nil => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | plain _ _ ih => exact ih
  | @sharedBorrow Ω₀ _ ℓ τ _ u₀ _ _ _ hfresh _ ih =>
    rcases ih with ⟨hkp, hp⟩
    have hlook₁ : (Ω₀.set (.unnamed u₀) (.borrowShr ℓ τ)) (.unnamed u₀) = some (.borrowShr ℓ τ) := by
      simp [State.set_apply]
    refine ⟨fun k hk => ?_, fun p hpm hnot => ?_⟩
    · obtain ⟨ℓ', u, τ', hm, hmp, hnone, hfs, hres⟩ := hkp k hk
      refine ⟨ℓ', u, τ', hm, hmp, ?_, fun hc => hfs ?_, hres⟩
      · by_cases heq : u = u₀
        · subst heq; rw [hlook₁] at hnone; cases hnone
        · simpa [State.set_apply, heq] using hnone
      · rcases hc with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
        · cases id with
          | var x => exact Or.inl ⟨.var x, v, by simpa [State.set_apply] using hid, hvs⟩
          | unnamed u₁ =>
            by_cases heq : u₁ = u₀
            · subst heq; rw [hfresh] at hid; cases hid
            · exact Or.inl ⟨.unnamed u₁, v, by simpa [State.set_apply, heq] using hid, hvs⟩
        · exact Or.inr ⟨A, by simpa using hA, hAs⟩
    · obtain ⟨hnone, hfs, hres⟩ := hp p hpm hnot
      refine ⟨?_, fun hc => hfs ?_, hres⟩
      · by_cases heq : p.1 = u₀
        · subst heq; rw [hlook₁] at hnone; cases hnone
        · simpa [State.set_apply, heq] using hnone
      · rcases hc with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
        · cases id with
          | var x => exact Or.inl ⟨.var x, v, by simpa [State.set_apply] using hid, hvs⟩
          | unnamed u₁ =>
            by_cases heq : u₁ = u₀
            · subst heq; rw [hfresh] at hid; cases hid
            · exact Or.inl ⟨.unnamed u₁, v, by simpa [State.set_apply, heq] using hid, hvs⟩
        · exact Or.inr ⟨A, by simpa using hA, hAs⟩
  | @mutBorrow Ω₀ _ ℓ _ _ u₀ σ₀ τ₀ _ _ _ hfreshA hfreshS hrest _ _ _ _ _ ih =>
    rcases ih with ⟨hkp, hp⟩
    have hlook₁ : (Ω₀.set (.unnamed u₀) (.borrowMut ℓ (.sym σ₀ τ₀))) (.unnamed u₀) =
        some (.borrowMut ℓ (.sym σ₀ τ₀)) := by simp [State.set_apply]
    have hlook' := ReleaseAbsValsI.unnamed_preserved hrest hlook₁
    refine ⟨fun k hk => ?_, fun p hpm hnot => ?_⟩
    · obtain ⟨ℓ', u, τ', hm, hmp, hnone, hfs, hres⟩ := hkp k hk
      refine ⟨ℓ', u, τ', hm, List.mem_cons_of_mem _ hmp, ?_, fun hc => hfs ?_, hres⟩
      · by_cases heq : u = u₀
        · subst heq; rw [hlook₁] at hnone; cases hnone
        · simpa [State.set_apply, heq] using hnone
      · rcases hc with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
        · cases id with
          | var x => exact Or.inl ⟨.var x, v, by simpa [State.set_apply] using hid, hvs⟩
          | unnamed u₁ =>
            by_cases heq : u₁ = u₀
            · subst heq; rw [hfreshA] at hid; cases hid
            · exact Or.inl ⟨.unnamed u₁, v, by simpa [State.set_apply, heq] using hid, hvs⟩
        · exact Or.inr ⟨A, by simpa using hA, hAs⟩
    · rcases List.mem_cons.mp hpm with rfl | hpm'
      · exact ⟨hfreshA, hfreshS, ℓ, hlook'⟩
      · obtain ⟨hnone, hfs, hres⟩ := hp p hpm' hnot
        refine ⟨?_, fun hc => hfs ?_, hres⟩
        · by_cases heq : p.1 = u₀
          · subst heq; rw [hlook₁] at hnone; cases hnone
          · simpa [State.set_apply, heq] using hnone
        · rcases hc with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
          · cases id with
            | var x => exact Or.inl ⟨.var x, v, by simpa [State.set_apply] using hid, hvs⟩
            | unnamed u₁ =>
              by_cases heq : u₁ = u₀
              · subst heq; rw [hfreshA] at hid; cases hid
              · exact Or.inl ⟨.unnamed u₁, v, by simpa [State.set_apply, heq] using hid, hvs⟩
          · exact Or.inr ⟨A, by simpa using hA, hAs⟩
  | @mutBorrowKeyPres Ω₀ _ ℓ u₀ σ_old σ_new τ₀ _ _ _ _ hmem hfreshA hfreshS hrest _ ih =>
    rcases ih with ⟨hkp, hp⟩
    have hlook₁ : (Ω₀.set (.unnamed u₀) (.borrowMut ℓ (.symB σ_new τ₀))) (.unnamed u₀) =
        some (.borrowMut ℓ (.symB σ_new τ₀)) := by simp [State.set_apply]
    have hlook' := ReleaseAbsValsI.unnamed_preserved hrest hlook₁
    refine ⟨fun k hk => ?_, fun p hpm hnot => ?_⟩
    · rcases List.mem_cons.mp hk with rfl | hk'
      · exact ⟨ℓ, u₀, τ₀, AbsProj.findKeyPres?_mem hmem, List.mem_cons_self, hfreshA, hfreshS, hlook'⟩
      · obtain ⟨ℓ', u, τ', hm, hmp, hnone, hfs, hres⟩ := hkp k hk'
        refine ⟨ℓ', u, τ', hm, List.mem_cons_of_mem _ hmp, ?_, fun hc => hfs ?_, hres⟩
        · by_cases heq : u = u₀
          · subst heq; rw [hlook₁] at hnone; cases hnone
          · simpa [State.set_apply, heq] using hnone
        · rcases hc with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
          · cases id with
            | var x => exact Or.inl ⟨.var x, v, by simpa [State.set_apply] using hid, hvs⟩
            | unnamed u₁ =>
              by_cases heq : u₁ = u₀
              · subst heq; rw [hfreshA] at hid; cases hid
              · exact Or.inl ⟨.unnamed u₁, v, by simpa [State.set_apply, heq] using hid, hvs⟩
          · exact Or.inr ⟨A, by simpa using hA, hAs⟩
    · rcases List.mem_cons.mp hpm with rfl | hpm'
      · exact False.elim (hnot (σ_old, σ_new) List.mem_cons_self rfl)
      · obtain ⟨hnone, hfs, hres⟩ := hp p hpm' (fun kp hkp => hnot kp (List.mem_cons_of_mem _ hkp))
        refine ⟨?_, fun hc => hfs ?_, hres⟩
        · by_cases heq : p.1 = u₀
          · subst heq; rw [hlook₁] at hnone; cases hnone
          · simpa [State.set_apply, heq] using hnone
        · rcases hc with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
          · cases id with
            | var x => exact Or.inl ⟨.var x, v, by simpa [State.set_apply] using hid, hvs⟩
            | unnamed u₁ =>
              by_cases heq : u₁ = u₀
              · subst heq; rw [hfreshA] at hid; cases hid
              · exact Or.inl ⟨.unnamed u₁, v, by simpa [State.set_apply, heq] using hid, hvs⟩
          · exact Or.inr ⟨A, by simpa using hA, hAs⟩

theorem ReleaseAbsValsI.mutBorrow_sym_of_kpPairs_nil {projs : List AbsProj} {Ω Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsI projs Ω vs Ω' pairs shrPairs []) :
    ∀ p ∈ pairs, Ω (.unnamed p.1) = none ∧ Ω.FreshSym p.2.1 ∧
      ∃ ℓ, Ω' (.unnamed p.1) = some (.borrowMut ℓ (.sym p.2.1 p.2.2)) :=
  fun p hp => (ReleaseAbsValsI.keyPres_props hrel).2 p hp (fun _ h => nomatch h)

private theorem ReleaseAbsValsI.state_any_imp {projs : List AbsProj} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsI projs Ω vs Ω' pairs shrPairs kpPairs) {P : Val → Bool}
    (hShr : ∀ ℓ τ, P (.borrowShr ℓ τ) = false)
    (hMut : ∀ ℓ σ τ, P (.borrowMut ℓ (.sym σ τ)) = false)
    (hMutB : ∀ ℓ σ τ, P (.borrowMut ℓ (.symB σ τ)) = false)
    (h : (∃ id v, Ω' id = some v ∧ P v = true) ∨ (∃ A ∈ Ω'.abs, A.vals.any P = true)) :
    (∃ id v, Ω id = some v ∧ P v = true) ∨ (∃ A ∈ Ω.abs, A.vals.any P = true) := by
  induction hrel with
  | nil => exact h
  | plain _ _ ih => exact ih h
  | @sharedBorrow Ω₀ _ ℓ τ _ u₀ _ _ _ _ _ ih =>
    rcases ih h with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
    · by_cases heq : id = .unnamed u₀
      · subst heq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid
        subst hid; simp [hShr] at hvs
      · exact Or.inl ⟨id, v, by simpa [State.set_apply, heq] using hid, hvs⟩
    · exact Or.inr ⟨A, by simpa [State.set_abs] using hA, hAs⟩
  | @mutBorrow Ω₀ _ ℓ _ _ u₀ σ₀ τ₀ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rcases ih h with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
    · by_cases heq : id = .unnamed u₀
      · subst heq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid
        subst hid; simp [hMut] at hvs
      · exact Or.inl ⟨id, v, by simpa [State.set_apply, heq] using hid, hvs⟩
    · exact Or.inr ⟨A, by simpa [State.set_abs] using hA, hAs⟩
  | @mutBorrowKeyPres Ω₀ _ ℓ u₀ _ σ_new τ₀ _ _ _ _ _ _ _ _ _ ih =>
    rcases ih h with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
    · by_cases heq : id = .unnamed u₀
      · subst heq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid
        subst hid; simp [hMutB] at hvs
      · exact Or.inl ⟨id, v, by simpa [State.set_apply, heq] using hid, hvs⟩
    · exact Or.inr ⟨A, by simpa [State.set_abs] using hA, hAs⟩

theorem ReleaseAbsValsI.containsLoanMut_imp {projs : List AbsProj} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsI projs Ω vs Ω' pairs shrPairs kpPairs) {ℓ : Loan}
    (h : Ω'.containsLoanMut ℓ) : Ω.containsLoanMut ℓ :=
  ReleaseAbsValsI.state_any_imp hrel (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by
    simpa [State.containsLoanMut, RegionAbs.containsLoanMut] using h)

theorem ReleaseAbsValsI.containsLoanShr_imp {projs : List AbsProj} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsI projs Ω vs Ω' pairs shrPairs kpPairs) {ℓ : Loan}
    (h : Ω'.containsLoanShr ℓ) : Ω.containsLoanShr ℓ :=
  ReleaseAbsValsI.state_any_imp hrel (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by
    simpa [State.containsLoanShr, RegionAbs.containsLoanShr] using h)

theorem ReleaseAbsValsI.containsKeyPresLoan_iff {projs : List AbsProj} {Ω Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsI projs Ω vs Ω' pairs shrPairs kpPairs) (ℓ : Loan) :
    Ω'.containsKeyPresLoan ℓ ↔ Ω.containsKeyPresLoan ℓ := by
  simp [State.containsKeyPresLoan, hrel.abs_eq]

private theorem ToAbs.any_imp {v : Val} {As : List RegionAbs} (h : ToAbs v As) (P : Val → Bool)
    (hLeft : ∀ v' τ₁, P v' = true → P (.left v' τ₁) = true)
    (hRight : ∀ v' τ₀, P v' = true → P (.right v' τ₀) = true)
    (hPairL : ∀ v_l v_r, P v_l = true → P (.pair v_l v_r) = true)
    (hPairR : ∀ v_l v_r, P v_r = true → P (.pair v_l v_r) = true)
    (hMutIg : ∀ ℓ v τ, P (.borrowMut ℓ (.ignored τ)) = true → P (.borrowMut ℓ v) = true)
    (hMutIn : ∀ ℓ v, P v = true → P (.borrowMut ℓ v) = true) :
    ∀ A ∈ As, A.vals.any P = true → P v = true := by
  induction h with
  | empty => intro _ hA; cases hA
  | plain | sharedBorrow | sharedLoan | mutLoan =>
    intro A hA hP; simp only [List.mem_singleton] at hA; subst hA
    simpa using hP
  | symB =>
    intro A hA hP; simp only [List.mem_singleton] at hA; subst hA
    simp at hP
  | sumLeft _ ih => intro A hA hP; exact hLeft _ _ (ih A hA hP)
  | sumRight _ ih => intro A hA hP; exact hRight _ _ (ih A hA hP)
  | pair _ _ _ ih_l ih_r =>
    intro A hA hP
    rcases List.mem_append.mp hA with hA | hA
    · exact hPairL _ _ (ih_l A hA hP)
    · exact hPairR _ _ (ih_r A hA hP)
  | mutBorrow _ _ _ _ _ _ _ ih =>
    intro A hA hP; simp only [List.mem_singleton] at hA; subst hA
    obtain ⟨u, hu, hPu⟩ := List.any_eq_true.mp hP
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact hMutIg _ _ _ hPu
    · obtain ⟨B, hB, huB⟩ := List.mem_flatMap.mp hu'
      exact hMutIn _ _ (ih B hB (List.any_eq_true.mpr ⟨u, huB, hPu⟩))

theorem ToAbs.containsLoanMut_imp {v : Val} {As : List RegionAbs} (h : ToAbs v As) {ℓ : Loan} :
    ∀ A ∈ As, A.containsLoanMut ℓ → v.containsLoanMut ℓ = true := by
  intro A hA hAl
  exact ToAbs.any_imp h (Val.containsLoanMut ℓ)
    (by simp [Val.containsLoanMut]) (by simp [Val.containsLoanMut])
    (by intro _ _ h; simp [Val.containsLoanMut, h]) (by intro _ _ h; simp [Val.containsLoanMut, h])
    (by intro _ _ _ h; simp [Val.containsLoanMut] at h) (by simp [Val.containsLoanMut])
    A hA (by simpa [RegionAbs.containsLoanMut] using hAl)

theorem ToAbs.containsLoanShr_imp {v : Val} {As : List RegionAbs} (h : ToAbs v As) {ℓ : Loan} :
    ∀ A ∈ As, A.containsLoanShr ℓ → v.containsLoanShr ℓ = true := by
  intro A hA hAl
  exact ToAbs.any_imp h (Val.containsLoanShr ℓ)
    (by simp [Val.containsLoanShr]) (by simp [Val.containsLoanShr])
    (by intro _ _ h; simp [Val.containsLoanShr, h]) (by intro _ _ h; simp [Val.containsLoanShr, h])
    (by intro _ _ _ h; simp [Val.containsLoanShr] at h) (by simp [Val.containsLoanShr])
    A hA (by simpa [RegionAbs.containsLoanShr] using hAl)

theorem ToAbs.containsKeyPresLoan_false {v : Val} {As : List RegionAbs} (h : ToAbs v As)
    (ℓ : Loan) :
    ∀ A ∈ As, A.containsKeyPresLoan ℓ = Bool.false := by
  induction h with
  | empty => intro _ hA; cases hA
  | plain | sharedBorrow | sharedLoan | mutLoan =>
    intro A hA; simp only [List.mem_singleton] at hA; subst hA; rfl
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih_l ih_r =>
    intro A hA
    rcases List.mem_append.mp hA with hA | hA
    · exact ih_l A hA
    · exact ih_r A hA
  | mutBorrow _ _ _ _ _ _ _ ih =>
    intro A hA; simp only [List.mem_singleton] at hA; subst hA
    simp only [RegionAbs.containsKeyPresLoan, List.any_eq_false, List.mem_flatMap]
    rintro p ⟨B, hB, hpB⟩ hpc
    have hfalse := ih B hB
    simp only [RegionAbs.containsKeyPresLoan, List.any_eq_false] at hfalse
    exact hfalse p hpB hpc
  | symB _ _ σ τ _ _ =>
    intro A hA; simp only [List.mem_singleton] at hA; subst hA
    simp [RegionAbs.containsKeyPresLoan, AbsProj.containsLoan]

theorem ToAbs.containsLoan_imp {v : Val} {As : List RegionAbs} (h : ToAbs v As) {ℓ : Loan} :
    ∀ A ∈ As, A.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.true := by
  intro A hA hAl
  have hkp := ToAbs.containsKeyPresLoan_false h ℓ A hA
  simp only [RegionAbs.containsLoan, hkp, Bool.or_false, RegionAbs.containsValsLoan] at hAl
  exact ToAbs.any_imp h (Val.containsLoan ℓ)
    (by simp [Val.containsLoan]) (by simp [Val.containsLoan])
    (by intro _ _ h; simp [Val.containsLoan, h]) (by intro _ _ h; simp [Val.containsLoan, h])
    (by intro _ _ _ h; simp only [Val.containsLoan, Bool.or_false] at h; simp [Val.containsLoan, h])
    (by intro _ _ h; simp [Val.containsLoan, h])
    A hA hAl

theorem ToAbs.containsSym_imp {v : Val} {As : List RegionAbs} (h : ToAbs v As) {σ : SymId} :
    ∀ A ∈ As, A.containsSym σ = Bool.true → v.containsSym σ = Bool.true := by
  induction h with
  | empty => intro _ hA; cases hA
  | plain _ =>
    intro A hA hS; simp only [List.mem_singleton] at hA; subst hA
    simpa [RegionAbs.containsSym, RegionAbs.containsValsSym, RegionAbs.containsProjsSym] using hS
  | sumLeft _ ih =>
    intro A hA hS; simp only [Val.containsSym]; exact ih A hA hS
  | sumRight _ ih =>
    intro A hA hS; simp only [Val.containsSym]; exact ih A hA hS
  | pair _ _ _ ih_l ih_r =>
    intro A hA hS
    rcases List.mem_append.mp hA with hA | hA
    · simp [Val.containsSym, ih_l A hA hS]
    · simp [Val.containsSym, ih_r A hA hS]
  | sharedBorrow | sharedLoan | mutLoan =>
    intro A hA hS; simp only [List.mem_singleton] at hA; subst hA
    simpa [RegionAbs.containsSym, RegionAbs.containsValsSym, RegionAbs.containsProjsSym] using hS
  | mutBorrow _ _ _ _ _ _ _ ih =>
    intro A hA hS; simp only [List.mem_singleton] at hA; subst hA
    simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, RegionAbs.containsProjsSym,
      Bool.or_eq_true, List.any_cons, List.any_eq_true, List.mem_flatMap] at hS
    rcases hS with (hb | ⟨u, ⟨B, hB, huB⟩, huc⟩) | ⟨p, ⟨B, hB, hpB⟩, hpc⟩
    · simp [Val.containsSym] at hb
    · simp only [Val.containsSym]
      exact ih B hB (by
        simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true,
          List.any_eq_true]
        exact Or.inl ⟨u, huB, huc⟩)
    · simp only [Val.containsSym]
      exact ih B hB (by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true,
          List.any_eq_true]
        exact Or.inr ⟨p, hpB, hpc⟩)
  | symB _ _ σ' τ _ _ =>
    intro A hA hS; simp only [List.mem_singleton] at hA; subst hA
    simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, RegionAbs.containsProjsSym,
      List.any_nil, Bool.false_or, List.any_map, List.any_eq_true, Function.comp_def,
      AbsProj.containsSym] at hS
    obtain ⟨_, _, hσ⟩ := hS
    simpa [Val.containsSym] using hσ

private theorem MergeAbs.any_imp {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) (P : Val → Bool)
    (hP : A.vals.any P = true) : A₀.vals.any P = true ∨ A₁.vals.any P = true := by
  induction h with
  | union => simpa [List.any_append] using hP
  | mutCancel hvals₀ hvals₁ _ ih =>
    rcases ih hP with h | h <;> obtain ⟨v, hv, hPv⟩ := List.any_eq_true.mp h
    · exact Or.inl (List.any_eq_true.mpr ⟨v, by rcases List.mem_append.mp hv with hv | hv <;> simp [hvals₀, hv], hPv⟩)
    · exact Or.inr (List.any_eq_true.mpr ⟨v, by rcases List.mem_append.mp hv with hv | hv <;> simp [hvals₁, hv], hPv⟩)
  | sharedCancel _ hvals₁ _ ih =>
    rcases ih hP with h | h
    · exact Or.inl h
    · obtain ⟨v, hv, hPv⟩ := List.any_eq_true.mp h
      exact Or.inr (List.any_eq_true.mpr ⟨v, by rcases List.mem_append.mp hv with hv | hv <;> simp [hvals₁, hv], hPv⟩)
  | projCancel _ _ _ _ _ ih => exact ih hP

private theorem MergeAbs.projs_any_imp {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A)
    (P : AbsProj → Bool)
    (hP : A.projs.any P = true) : A₀.projs.any P = true ∨ A₁.projs.any P = true := by
  induction h with
  | union => simpa [List.any_append] using hP
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih => exact ih hP
  | projCancel hprojs₀ hprojs₁ _ _ _ ih =>
    rcases ih hP with h | h <;> obtain ⟨p, hp, hPp⟩ := List.any_eq_true.mp h
    · exact Or.inl (List.any_eq_true.mpr ⟨p, by rcases List.mem_append.mp hp with hp | hp <;> simp [hprojs₀, hp], hPp⟩)
    · exact Or.inr (List.any_eq_true.mpr ⟨p, by rcases List.mem_append.mp hp with hp | hp <;> simp [hprojs₁, hp], hPp⟩)

theorem MergeAbs.projs_mem {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) {p : AbsProj}
    (hp : p ∈ A.projs) : p ∈ A₀.projs ∨ p ∈ A₁.projs := by
  induction h with
  | union => exact List.mem_append.mp hp
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih => exact ih hp
  | projCancel hprojs₀ hprojs₁ _ _ _ ih =>
    rcases ih hp with hp₀ | hp₁
    · exact Or.inl (by rcases List.mem_append.mp hp₀ with hp₀ | hp₀ <;> simp [hprojs₀, hp₀])
    · exact Or.inr (by rcases List.mem_append.mp hp₁ with hp₁ | hp₁ <;> simp [hprojs₁, hp₁])

theorem MergeAbs.containsLoanMut_imp {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) {ℓ : Loan}
    (hA : A.containsLoanMut ℓ) : A₀.containsLoanMut ℓ ∨ A₁.containsLoanMut ℓ := by
  simpa [RegionAbs.containsLoanMut] using MergeAbs.any_imp h (Val.containsLoanMut ℓ) (by
    simpa [RegionAbs.containsLoanMut] using hA)

theorem MergeAbs.containsLoanShr_imp {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) {ℓ : Loan}
    (hA : A.containsLoanShr ℓ) : A₀.containsLoanShr ℓ ∨ A₁.containsLoanShr ℓ := by
  simpa [RegionAbs.containsLoanShr] using MergeAbs.any_imp h (Val.containsLoanShr ℓ) (by
    simpa [RegionAbs.containsLoanShr] using hA)

theorem MergeAbs.containsKeyPresLoan_imp {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) {ℓ : Loan}
    (hA : A.containsKeyPresLoan ℓ = Bool.true) :
    A₀.containsKeyPresLoan ℓ = Bool.true ∨ A₁.containsKeyPresLoan ℓ = Bool.true := by
  simpa [RegionAbs.containsKeyPresLoan] using MergeAbs.projs_any_imp h (AbsProj.containsLoan ℓ) (by
    simpa [RegionAbs.containsKeyPresLoan] using hA)

theorem MergeAbs.containsLoan_imp {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) {ℓ : Loan}
    (hA : A.containsLoan ℓ = Bool.true) :
    A₀.containsLoan ℓ = Bool.true ∨ A₁.containsLoan ℓ = Bool.true := by
  simp only [RegionAbs.containsLoan, Bool.or_eq_true, RegionAbs.containsValsLoan] at hA ⊢
  rcases hA with hv | hp
  · rcases MergeAbs.any_imp h (Val.containsLoan ℓ) hv with h₀ | h₁
    · exact Or.inl (Or.inl h₀)
    · exact Or.inr (Or.inl h₁)
  · rcases MergeAbs.containsKeyPresLoan_imp h hp with h₀ | h₁
    · exact Or.inl (Or.inr h₀)
    · exact Or.inr (Or.inr h₁)

theorem MergeAbs.containsSym_imp {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) {σ : SymId}
    (hA : A.containsSym σ = Bool.true) :
    A₀.containsSym σ = Bool.true ∨ A₁.containsSym σ = Bool.true := by
  simp only [RegionAbs.containsSym, Bool.or_eq_true, RegionAbs.containsValsSym,
    RegionAbs.containsProjsSym] at hA ⊢
  rcases hA with hv | hp
  · rcases MergeAbs.any_imp h (Val.containsSym σ) hv with h₀ | h₁
    · exact Or.inl (Or.inl h₀)
    · exact Or.inr (Or.inl h₁)
  · rcases MergeAbs.projs_any_imp h (AbsProj.containsSym σ) hp with h₀ | h₁
    · exact Or.inl (Or.inr h₀)
    · exact Or.inr (Or.inr h₁)

/-! ### 3b. `ReleaseAbsProjsI` Pure State & Link Invariants -/

theorem ReleaseAbsProjsI.env_eq {Ω Ω' : State} {ps : List AbsProj}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (h : ReleaseAbsProjsI Ω ps kpPairs Ω' links) (id : Ident) :
    Ω' id = Ω id := by
  induction h with
  | nil _ _ => rfl
  | keyPres _ _ _ _ _ _ _ _ ih | projBorrows _ _ _ _ _ _ _ _ _ _ ih | projBorrowsEmpty _ _ _ _ _ _ _ _ _ _ ih =>
    exact ih

theorem ReleaseAbsProjsI.abs_map_absId {Ω Ω' : State} {ps : List AbsProj}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (h : ReleaseAbsProjsI Ω ps kpPairs Ω' links) :
    Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  induction h with
  | nil _ _ => rfl
  | keyPres _ _ _ _ _ _ _ _ ih | projBorrows _ _ _ _ _ _ _ _ _ _ ih | projBorrowsEmpty _ _ _ _ _ _ _ _ _ _ ih =>
    exact ih.trans (State.abs_map_absId_updateAbsProjs _ _ _)

theorem ReleaseAbsProjsI.freshAbsId_iff {Ω Ω' : State} {ps : List AbsProj}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (h : ReleaseAbsProjsI Ω ps kpPairs Ω' links) (id : AbsId) :
    Ω'.FreshAbsId id ↔ Ω.FreshAbsId id := by
  simp only [State.FreshAbsId, State.containsAbsId]
  have hmap := ReleaseAbsProjsI.abs_map_absId h
  constructor <;> intro hne ⟨A, hA, hid⟩ <;> apply hne
  · have hmem : id ∈ Ω.abs.map RegionAbs.absId := hid ▸ List.mem_map_of_mem hA
    rw [← hmap] at hmem
    rcases List.mem_map.mp hmem with ⟨A', hA', hid'⟩
    exact ⟨A', hA', hid'⟩
  · have hmem : id ∈ Ω'.abs.map RegionAbs.absId := hid ▸ List.mem_map_of_mem hA
    rw [hmap] at hmem
    rcases List.mem_map.mp hmem with ⟨A', hA', hid'⟩
    exact ⟨A', hA', hid'⟩

private theorem countP_absId_updateAbsProjs (Ω : State) (ancId id : AbsId) (projs' : List AbsProj) :
    (Ω.updateAbsProjs ancId projs').abs.countP (fun B => B.absId == id) =
      Ω.abs.countP (fun B => B.absId == id) := by
  simp only [State.updateAbsProjs, List.countP_map]
  congr 1; funext A
  by_cases hanc : A.absId = ancId <;> simp [hanc]

theorem ReleaseAbsProjsI.uniqueAbsAt_iff {Ω Ω' : State} {ps : List AbsProj}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (h : ReleaseAbsProjsI Ω ps kpPairs Ω' links) (id : AbsId) :
    Ω'.UniqueAbsAt id ↔ Ω.UniqueAbsAt id := by
  induction h with
  | nil _ _ => rfl
  | keyPres _ _ _ _ _ _ _ _ ih | projBorrows _ _ _ _ _ _ _ _ _ _ ih | projBorrowsEmpty _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [State.UniqueAbsAt] at ih ⊢
    simpa [countP_absId_updateAbsProjs] using ih

private theorem abs_vals_mem_updateAbsProjs (Ω : State) (ancId : AbsId) (projs' : List AbsProj) :
    (∀ A' ∈ (Ω.updateAbsProjs ancId projs').abs,
      ∃ A ∈ Ω.abs, A.absId = A'.absId ∧ A.regions = A'.regions ∧ A'.vals = A.vals) ∧
    (∀ A ∈ Ω.abs,
      ∃ A' ∈ (Ω.updateAbsProjs ancId projs').abs,
        A.absId = A'.absId ∧ A.regions = A'.regions ∧ A'.vals = A.vals) := by
  constructor
  · intro A' hA'
    simp only [State.updateAbsProjs, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    by_cases heq : A.absId = ancId
    · exact ⟨A, hA, by simp [heq]⟩
    · exact ⟨A, hA, by simp [heq]⟩
  · intro A hA
    refine ⟨if A.absId == ancId then { A with projs := projs' } else A, ?_, ?_⟩
    · simp only [State.updateAbsProjs, List.mem_map]
      exact ⟨A, hA, rfl⟩
    · by_cases heq : A.absId = ancId <;> simp [heq]

theorem ReleaseAbsProjsI.abs_vals_mem {Ω Ω' : State} {ps : List AbsProj}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (h : ReleaseAbsProjsI Ω ps kpPairs Ω' links) :
    (∀ A' ∈ Ω'.abs, ∃ A ∈ Ω.abs, A.absId = A'.absId ∧ A.regions = A'.regions ∧ A'.vals = A.vals) ∧
    (∀ A ∈ Ω.abs, ∃ A' ∈ Ω'.abs, A.absId = A'.absId ∧ A.regions = A'.regions ∧ A'.vals = A.vals) := by
  induction h with
  | nil _ _ => exact ⟨fun A hA => ⟨A, hA, rfl, rfl, rfl⟩, fun A hA => ⟨A, hA, rfl, rfl, rfl⟩⟩
  | @keyPres Ω₀ _ _ _ _ _ _ _ ancId A_anc _ _ _ _ _ _ _ _ _ ih
  | @projBorrows Ω₀ _ _ _ _ _ _ _ _ ancId A_anc _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih
  | @projBorrowsEmpty Ω₀ _ _ _ _ _ _ _ _ ancId A_anc _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rcases ih with ⟨hfwd, hbwd⟩
    obtain ⟨hstep_f, hstep_b⟩ := abs_vals_mem_updateAbsProjs Ω₀ _ _
    constructor
    · intro A' hA'
      obtain ⟨B, hB, h1, h2, h3⟩ := hfwd A' hA'
      obtain ⟨A, hA, h4, h5, h6⟩ := hstep_f B hB
      exact ⟨A, hA, h4.trans h1, h5.trans h2, h3.trans h6⟩
    · intro A hA
      obtain ⟨B, hB, h1, h2, h3⟩ := hstep_b A hA
      obtain ⟨A', hA', h4, h5, h6⟩ := hbwd B hB
      exact ⟨A', hA', h1.trans h4, h2.trans h5, h6.trans h3⟩

private theorem ReleaseAbsProjsI.state_vals_any_iff {Ω Ω' : State} {ps : List AbsProj}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (h : ReleaseAbsProjsI Ω ps kpPairs Ω' links) (P : Val → Bool) :
    ((∃ id v, Ω' id = some v ∧ P v = true) ∨ (∃ A ∈ Ω'.abs, A.vals.any P = true)) ↔
    ((∃ id v, Ω id = some v ∧ P v = true) ∨ (∃ A ∈ Ω.abs, A.vals.any P = true)) := by
  obtain ⟨hfwd, hbwd⟩ := ReleaseAbsProjsI.abs_vals_mem h
  constructor
  · rintro (⟨id, v, hid, hv⟩ | ⟨A', hA', hP⟩)
    · exact Or.inl ⟨id, v, ReleaseAbsProjsI.env_eq h id ▸ hid, hv⟩
    · obtain ⟨A, hA, _, _, hvals⟩ := hfwd A' hA'
      exact Or.inr ⟨A, hA, hvals ▸ hP⟩
  · rintro (⟨id, v, hid, hv⟩ | ⟨A, hA, hP⟩)
    · exact Or.inl ⟨id, v, (ReleaseAbsProjsI.env_eq h id).symm ▸ hid, hv⟩
    · obtain ⟨A', hA', _, _, hvals⟩ := hbwd A hA
      exact Or.inr ⟨A', hA', hvals.symm ▸ hP⟩

theorem ReleaseAbsProjsI.containsLoanMut_iff {Ω Ω' : State} {ps : List AbsProj}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (h : ReleaseAbsProjsI Ω ps kpPairs Ω' links) (ℓ : Loan) :
    Ω'.containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ := by
  simpa [State.containsLoanMut, RegionAbs.containsLoanMut] using
    ReleaseAbsProjsI.state_vals_any_iff h (Val.containsLoanMut ℓ)

theorem ReleaseAbsProjsI.containsLoanShr_iff {Ω Ω' : State} {ps : List AbsProj}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (h : ReleaseAbsProjsI Ω ps kpPairs Ω' links) (ℓ : Loan) :
    Ω'.containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := by
  simpa [State.containsLoanShr, RegionAbs.containsLoanShr] using
    ReleaseAbsProjsI.state_vals_any_iff h (Val.containsLoanShr ℓ)

theorem ReleaseAbsProjsI.containsBorrowMut_iff {Ω Ω' : State} {ps : List AbsProj}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (h : ReleaseAbsProjsI Ω ps kpPairs Ω' links) (ℓ : Loan) :
    Ω'.containsBorrowMut ℓ ↔ Ω.containsBorrowMut ℓ := by
  simpa [State.containsBorrowMut, RegionAbs.containsBorrowMut] using
    ReleaseAbsProjsI.state_vals_any_iff h (Val.containsBorrowMut ℓ)

theorem ReleaseAbsProjsI.containsBorrowShrRes_iff {Ω Ω' : State} {ps : List AbsProj}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (h : ReleaseAbsProjsI Ω ps kpPairs Ω' links) (ℓ : Loan) :
    Ω'.containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ := by
  simpa [State.containsBorrowShrRes, RegionAbs.containsBorrowShrRes] using
    ReleaseAbsProjsI.state_vals_any_iff h (Val.containsBorrowShrRes ℓ)

private theorem mem_eq_findAbs?_of_unique {As : List RegionAbs} {id : AbsId} {A B : RegionAbs}
    (hfind : As.find? (fun X => X.absId == id) = some A)
    (huniq : As.countP (fun X => X.absId == id) ≤ 1)
    (hB : B ∈ As) (hBid : B.absId == id) : B = A := by
  induction As with
  | nil => cases hB
  | cons X Xs ih =>
    simp only [List.find?_cons] at hfind
    by_cases hX : X.absId == id
    · simp only [hX, Option.some.injEq] at hfind
      subst hfind
      simp only [List.countP_cons, hX, ↓reduceIte] at huniq
      rcases List.mem_cons.mp hB with rfl | hB'
      · rfl
      · exfalso
        have hpos : 1 ≤ Xs.countP (fun X => X.absId == id) :=
          List.countP_pos_iff.mpr ⟨B, hB', hBid⟩
        omega
    · simp only [hX] at hfind
      simp only [List.countP_cons, hX, Bool.false_eq_true, ↓reduceIte] at huniq
      rcases List.mem_cons.mp hB with rfl | hB'
      · simp [hX] at hBid
      · exact ih hfind huniq hB'

private theorem containsKeyPresLoan_updateAbsProjs_iff {Ω : State} {ancId : AbsId}
    {A_anc : RegionAbs} {projs' : List AbsProj} {ℓ : Loan}
    (hanc : Ω.findAbs? ancId = some A_anc) (huniq : Ω.UniqueAbsAt ancId)
    (hpres : projs'.any (AbsProj.containsLoan ℓ) = A_anc.projs.any (AbsProj.containsLoan ℓ)) :
    (Ω.updateAbsProjs ancId projs').containsKeyPresLoan ℓ ↔ Ω.containsKeyPresLoan ℓ := by
  simp only [State.containsKeyPresLoan, State.updateAbsProjs, List.mem_map]
  constructor
  · rintro ⟨A', ⟨A, hA, rfl⟩, hkp⟩
    by_cases heq : A.absId == ancId
    · have hAeq : A = A_anc := mem_eq_findAbs?_of_unique hanc huniq hA heq
      subst hAeq
      simp only [heq, ↓reduceIte, RegionAbs.containsKeyPresLoan] at hkp
      exact ⟨A, hA, by simpa [RegionAbs.containsKeyPresLoan, hpres] using hkp⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hkp
      exact ⟨A, hA, hkp⟩
  · rintro ⟨A, hA, hkp⟩
    refine ⟨if A.absId == ancId then { A with projs := projs' } else A, ⟨A, hA, rfl⟩, ?_⟩
    by_cases heq : A.absId == ancId
    · have hAeq : A = A_anc := mem_eq_findAbs?_of_unique hanc huniq hA heq
      subst hAeq
      simpa [heq, RegionAbs.containsKeyPresLoan, hpres] using hkp
    · simpa [heq] using hkp

theorem ReleaseAbsProjsI.containsKeyPresLoan_iff {Ω Ω' : State} {ps : List AbsProj}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (h : ReleaseAbsProjsI Ω ps kpPairs Ω' links) (ℓ : Loan) :
    Ω'.containsKeyPresLoan ℓ ↔ Ω.containsKeyPresLoan ℓ := by
  induction h with
  | nil _ _ => rfl
  | @keyPres _ _ _ σ_old σ_new _ _ _ _ A_anc _ _ hanc huniq _ _ _ _ _ ih =>
    refine ih.trans (containsKeyPresLoan_updateAbsProjs_iff hanc huniq ?_)
    simp only [List.any_map]
    congr 1; funext p
    cases p with
    | projLoans σ' _ _ => by_cases hs : σ' = σ_old <;> simp [hs, AbsProj.containsLoan]
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => rfl
  | projBorrows hanc huniq hprojs _ _ _ _ _ _ _ ih
  | projBorrowsEmpty hanc huniq hprojs _ _ _ _ _ _ _ ih =>
    refine ih.trans (containsKeyPresLoan_updateAbsProjs_iff hanc huniq ?_)
    rw [hprojs]
    simp [List.any_append, AbsProj.containsLoan]

theorem ReleaseAbsProjsI.containsLoan_iff {Ω Ω' : State} {ps : List AbsProj}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (h : ReleaseAbsProjsI Ω ps kpPairs Ω' links) (ℓ : Loan) :
    Ω'.containsLoan ℓ ↔ Ω.containsLoan ℓ := by
  have hmut := ReleaseAbsProjsI.containsLoanMut_iff h ℓ
  have hshr := ReleaseAbsProjsI.containsLoanShr_iff h ℓ
  have hbm := ReleaseAbsProjsI.containsBorrowMut_iff h ℓ
  have hbs := ReleaseAbsProjsI.containsBorrowShrRes_iff h ℓ
  have hkp := ReleaseAbsProjsI.containsKeyPresLoan_iff h ℓ
  simp only [State.containsLoan_iff_five]
  constructor
  · rintro (hc | hc | hc | hc | hc)
    · exact Or.inl (hshr.mp hc)
    · exact Or.inr (Or.inl (hbs.mp hc))
    · exact Or.inr (Or.inr (Or.inl (hmut.mp hc)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hbm.mp hc))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hkp.mp hc))))
  · rintro (hc | hc | hc | hc | hc)
    · exact Or.inl (hshr.mpr hc)
    · exact Or.inr (Or.inl (hbs.mpr hc))
    · exact Or.inr (Or.inr (Or.inl (hmut.mpr hc)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hbm.mpr hc))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hkp.mpr hc))))

theorem ReleaseAbsProjsI.freshLoan_iff {Ω Ω' : State} {ps : List AbsProj}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (h : ReleaseAbsProjsI Ω ps kpPairs Ω' links) (ℓ : Loan) :
    Ω'.FreshLoan ℓ ↔ Ω.FreshLoan ℓ := by
  simp only [State.FreshLoan, ReleaseAbsProjsI.containsLoan_iff h]

theorem ReleaseAbsProjsI.containsSym_imp {Ω Ω' : State} {ps : List AbsProj}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (h : ReleaseAbsProjsI Ω ps kpPairs Ω' links) {σ : SymId}
    (hsym : Ω'.containsSym σ) :
    Ω.containsSym σ ∨ (∃ σ_old, (σ_old, σ) ∈ kpPairs) := by
  induction h with
  | nil _ _ => exact Or.inl hsym
  | @keyPres Ω₀ _ _ σ_old σ_new _ kp _ ancId A_anc _ hkp hanc huniq _ _ _ _ hrest ih =>
    rcases ih hsym with h₁ | ⟨s, hs⟩
    · rcases h₁ with ⟨id, v, hid, hv⟩ | ⟨A', hA', hAs⟩
      · exact Or.inl (Or.inl ⟨id, v, hid, hv⟩)
      · simp only [State.updateAbsProjs, List.mem_map] at hA'
        obtain ⟨A, hA, rfl⟩ := hA'
        by_cases heq : A.absId == ancId
        · have hAeq : A = A_anc := mem_eq_findAbs?_of_unique hanc huniq hA heq
          subst hAeq
          simp only [heq, ↓reduceIte, RegionAbs.containsSym, RegionAbs.containsValsSym,
            RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_map, List.any_eq_true,
            Function.comp_def] at hAs
          rcases hAs with hv | ⟨p, hp, hpc⟩
          · exact Or.inl (Or.inr ⟨A, hA, by simp [RegionAbs.containsSym, RegionAbs.containsValsSym, List.any_eq_true, hv]⟩)
          · cases p with
            | projLoans σ' τ' R' =>
              by_cases hs : σ' == σ_old
              · simp only [hs, ↓reduceIte, AbsProj.containsSym, beq_iff_eq] at hpc
                subst hpc
                exact Or.inr ⟨σ_old, hkp⟩
              · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hpc
                exact Or.inl (Or.inr ⟨A, hA, by
                  simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true,
                    List.any_eq_true]
                  exact Or.inr ⟨.projLoans σ' τ' R', hp, hpc⟩⟩)
            | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
              exact Or.inl (Or.inr ⟨A, hA, by
                simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true,
                  List.any_eq_true]
                exact Or.inr ⟨_, hp, hpc⟩⟩)
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hAs
          exact Or.inl (Or.inr ⟨A, hA, hAs⟩)
    · exact Or.inr ⟨s, hs⟩
  | @projBorrows Ω₀ _ _ _ _ _ _ _ _ ancId A_anc pre suf _ _ hanc huniq hprojs _ _ _ _ _ _ hrest ih
  | @projBorrowsEmpty Ω₀ _ _ _ _ _ _ _ _ ancId A_anc pre suf _ hanc huniq hprojs _ _ _ _ _ _ hrest ih =>
    rcases ih hsym with h₁ | ⟨s, hs⟩
    · rcases h₁ with ⟨id, v, hid, hv⟩ | ⟨A', hA', hAs⟩
      · exact Or.inl (Or.inl ⟨id, v, hid, hv⟩)
      · simp only [State.updateAbsProjs, List.mem_map] at hA'
        obtain ⟨A, hA, rfl⟩ := hA'
        by_cases heq : A.absId == ancId
        · have hAeq : A = A_anc := mem_eq_findAbs?_of_unique hanc huniq hA heq
          subst hAeq
          simp only [heq, ↓reduceIte, RegionAbs.containsSym, RegionAbs.containsValsSym,
            RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true] at hAs
          rcases hAs with hv | ⟨p, hp, hpc⟩
          · exact Or.inl (Or.inr ⟨A, hA, by simp [RegionAbs.containsSym, RegionAbs.containsValsSym, List.any_eq_true, hv]⟩)
          · have hp_mem : p ∈ A.projs := by
              rw [hprojs]
              rcases List.mem_append.mp hp with hp₀ | hp₁
              · simp [hp₀]
              · simp [hp₁]
            exact Or.inl (Or.inr ⟨A, hA, by
              simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true,
                List.any_eq_true]
              exact Or.inr ⟨p, hp_mem, hpc⟩⟩)
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hAs
          exact Or.inl (Or.inr ⟨A, hA, hAs⟩)
    · exact Or.inr ⟨s, hs⟩

theorem ReleaseAbsProjsI.links_props {Ω Ω' : State} {ps : List AbsProj}
    {kpPairs : List (SymId × SymId)} {links : List ProjReleaseLink}
    (h : ReleaseAbsProjsI Ω ps kpPairs Ω' links) :
    ∀ link ∈ links,
      (∃ A ∈ Ω.abs, A.absId = link.ancId) ∧
      (∃ A' ∈ Ω'.abs, A'.absId = link.ancId) := by
  intro link hlink
  induction h with
  | nil _ _ => cases hlink
  | keyPres _ _ _ _ _ _ _ _ ih =>
    obtain ⟨⟨B, hB, hBid⟩, ⟨B', hB', hB'id⟩⟩ := ih hlink
    have hmem := List.mem_map.mpr ⟨B, hB, hBid⟩
    rw [State.abs_map_absId_updateAbsProjs] at hmem
    rcases List.mem_map.mp hmem with ⟨A₀, hA₀, hA₀id⟩
    exact ⟨⟨A₀, hA₀, hA₀id⟩, ⟨B', hB', hB'id⟩⟩
  | projBorrows hanc _ _ _ _ _ _ _ _ hrest ih =>
    rcases List.mem_cons.mp hlink with rfl | hlink'
    · have hAid : _ = _ := eq_of_beq (List.find?_some (p := fun A : RegionAbs => A.absId == _) hanc)
      refine ⟨⟨_, List.mem_of_find?_eq_some hanc, hAid⟩, ?_⟩
      have hmem := List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some hanc, hAid⟩
      have hmap := ReleaseAbsProjsI.abs_map_absId hrest
      rw [State.abs_map_absId_updateAbsProjs] at hmap
      rw [← hmap] at hmem
      rcases List.mem_map.mp hmem with ⟨A', hA', hA'id⟩
      exact ⟨A', hA', hA'id⟩
    · obtain ⟨⟨B, hB, hBid⟩, ⟨B', hB', hB'id⟩⟩ := ih hlink'
      have hmem := List.mem_map.mpr ⟨B, hB, hBid⟩
      rw [State.abs_map_absId_updateAbsProjs] at hmem
      rcases List.mem_map.mp hmem with ⟨A₀, hA₀, hA₀id⟩
      exact ⟨⟨A₀, hA₀, hA₀id⟩, ⟨B', hB', hB'id⟩⟩
  | projBorrowsEmpty _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨⟨B, hB, hBid⟩, ⟨B', hB', hB'id⟩⟩ := ih hlink
    have hmem := List.mem_map.mpr ⟨B, hB, hBid⟩
    rw [State.abs_map_absId_updateAbsProjs] at hmem
    rcases List.mem_map.mp hmem with ⟨A₀, hA₀, hA₀id⟩
    exact ⟨⟨A₀, hA₀, hA₀id⟩, ⟨B', hB', hB'id⟩⟩

/-! ### 3c. `substSymB`, `expandSym*`, and `toSymbolicWithBorrows` Pure Facts -/

@[simp]
theorem Val.substSymB_containsLoanShr (σ_new σ_old : SymId) (ℓ : Loan) (v : Val) :
    (v.substSymB σ_new σ_old).containsLoanShr ℓ = v.containsLoanShr ℓ := by
  induction v <;> simp [Val.substSymB, Val.containsLoanShr, *]

@[simp]
theorem Val.substSymB_containsLoanMut (σ_new σ_old : SymId) (ℓ : Loan) (v : Val) :
    (v.substSymB σ_new σ_old).containsLoanMut ℓ = v.containsLoanMut ℓ := by
  induction v <;> simp [Val.substSymB, Val.containsLoanMut, *]

@[simp]
theorem Val.substSymB_containsBorrowMut (σ_new σ_old : SymId) (ℓ : Loan) (v : Val) :
    (v.substSymB σ_new σ_old).containsBorrowMut ℓ = v.containsBorrowMut ℓ := by
  induction v <;> simp [Val.substSymB, Val.containsBorrowMut, *]

@[simp]
theorem Val.substSymB_containsBorrowShrRes (σ_new σ_old : SymId) (ℓ : Loan) (v : Val) :
    (v.substSymB σ_new σ_old).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ := by
  induction v <;> simp [Val.substSymB, Val.containsBorrowShrRes, *]

@[simp]
theorem Val.substSymB_containsLoan (σ_new σ_old : SymId) (ℓ : Loan) (v : Val) :
    (v.substSymB σ_new σ_old).containsLoan ℓ = v.containsLoan ℓ := by
  induction v <;> simp [Val.substSymB, Val.containsLoan, *]

@[simp]
theorem Val.substSymB_isPlainVal (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).isPlainVal = v.isPlainVal := by
  induction v <;> simp [Val.substSymB, Val.isPlainVal, *]

@[simp]
theorem Val.substSymB_hasNoBorrows (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).hasNoBorrows = v.hasNoBorrows := by
  induction v <;> simp [Val.substSymB, Val.hasNoBorrows, *]

@[simp]
theorem Val.substSymB_hasNoLoans (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).hasNoLoans = v.hasNoLoans := by
  induction v <;> simp [Val.substSymB, Val.hasNoLoans, *]

@[simp]
theorem Val.substSymB_hasNoBorrowsOrBot (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).hasNoBorrowsOrBot = v.hasNoBorrowsOrBot := by
  induction v <;> simp [Val.substSymB, Val.hasNoBorrowsOrBot, *]

@[simp]
theorem Val.substSymB_hasNoLoansOrBorrows (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).hasNoLoansOrBorrows = v.hasNoLoansOrBorrows := by
  induction v <;> simp [Val.substSymB, Val.hasNoLoansOrBorrows, *]

@[simp]
theorem Val.substSymB_isEnvVal (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).isEnvVal = v.isEnvVal := by
  induction v <;> simp [Val.substSymB, Val.isEnvVal, *]

@[simp]
theorem Val.substSymB_canTakeMutBor (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).canTakeMutBor = v.canTakeMutBor := by
  induction v <;> simp [Val.substSymB, Val.canTakeMutBor, *]

@[simp]
theorem Val.substSymB_canTakeImmBor (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).canTakeImmBor = v.canTakeImmBor := by
  induction v <;> simp [Val.substSymB, Val.canTakeImmBor, *]

@[simp]
theorem Val.substSymB_canEndMutBor (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).canEndMutBor = v.canEndMutBor := by
  induction v <;> simp [Val.substSymB, Val.canEndMutBor, *]

@[simp]
theorem Val.substSymB_hasOuterLoan (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).hasOuterLoan = v.hasOuterLoan := by
  induction v <;> simp [Val.substSymB, Val.hasOuterLoan, *]

@[simp]
theorem Val.substSymB_outerLoanShr?_isNone (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).outerLoanShr?.isNone = v.outerLoanShr?.isNone := by
  cases v <;> rfl

@[simp]
theorem Val.substSymB_noStackedLoanShr (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).noStackedLoanShr = v.noStackedLoanShr := by
  induction v <;> simp [Val.substSymB, Val.noStackedLoanShr, *]

@[simp]
theorem Val.substSymB_activeLoansMutData (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).activeLoansMutData = v.activeLoansMutData := by
  induction v <;> simp [Val.substSymB, Val.activeLoansMutData, *]

@[simp]
theorem Val.substSymB_activeBorrowsMutData (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).activeBorrowsMutData = v.activeBorrowsMutData := by
  induction v <;> simp [Val.substSymB, Val.activeBorrowsMutData, *]

theorem Val.substSymB_containsSym_imp {σ_new σ_old σ : SymId} {v : Val}
    (hc : (v.substSymB σ_new σ_old).containsSym σ = Bool.true) :
    (σ = σ_new ∧ v.containsSym σ_old = Bool.true) ∨ v.containsSym σ = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | loanMut _ _ | ignored _ =>
    simp [Val.substSymB, Val.containsSym] at hc
  | sym _ _ =>
    exact Or.inr hc
  | symB σ' _ =>
    simp only [Val.substSymB, Val.containsSym] at hc
    by_cases hEq : σ' = σ_old
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hc
      exact Or.inl ⟨hc, by simp [Val.containsSym]⟩
    · have hfalse : (σ' == σ_old) = Bool.false := beq_false_of_ne hEq
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hc
      subst hc
      exact Or.inr (by simp [Val.containsSym])
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.substSymB, Val.containsSym] using ih hc
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.substSymB, Val.containsSym, Bool.or_eq_true] at hc
    rcases hc with h₀ | h₁
    · rcases ih₀ h₀ with ⟨rfl, h⟩ | h
      · exact Or.inl ⟨rfl, by simp [Val.containsSym, h]⟩
      · exact Or.inr (by simp [Val.containsSym, h])
    · rcases ih₁ h₁ with ⟨rfl, h⟩ | h
      · exact Or.inl ⟨rfl, by simp [Val.containsSym, h]⟩
      · exact Or.inr (by simp [Val.containsSym, h])

@[simp]
theorem AbsProj.substSymB_containsLoan (σ_new σ_old : SymId) (ℓ : Loan) (p : AbsProj) :
    (p.substSymB σ_new σ_old).containsLoan ℓ = p.containsLoan ℓ := by
  cases p <;> rfl

@[simp]
theorem AbsProj.substSymB_isProjLoans (σ_new σ_old : SymId) (p : AbsProj) :
    (p.substSymB σ_new σ_old).isProjLoans = p.isProjLoans := by
  cases p <;> rfl

@[simp]
theorem AbsProj.substSymB_isProjBorrows (σ_new σ_old : SymId) (p : AbsProj) :
    (p.substSymB σ_new σ_old).isProjBorrows = p.isProjBorrows := by
  cases p <;> rfl

@[simp]
theorem AbsProj.substSymB_isKeyPres (σ_new σ_old : SymId) (p : AbsProj) :
    (p.substSymB σ_new σ_old).isKeyPres = p.isKeyPres := by
  cases p <;> rfl

@[simp]
theorem AbsProj.substSymB_regions (σ_new σ_old : SymId) (p : AbsProj) :
    (p.substSymB σ_new σ_old).regions = p.regions := by
  cases p <;> rfl

@[simp]
theorem AbsProj.substSymB_ty (σ_new σ_old : SymId) (p : AbsProj) :
    (p.substSymB σ_new σ_old).ty = p.ty := by
  cases p <;> rfl

theorem AbsProj.substSymB_containsSym_imp {σ_new σ_old σ : SymId} {p : AbsProj}
    (hc : (p.substSymB σ_new σ_old).containsSym σ = Bool.true) :
    (σ = σ_new ∧ p.containsSym σ_old = Bool.true) ∨ (σ ≠ σ_old ∧ p.containsSym σ = Bool.true) := by
  cases p with
  | projLoans σ' τ R | projBorrows σ' τ R | keyPres _ σ' τ =>
    simp only [AbsProj.substSymB, AbsProj.containsSym] at hc
    by_cases hEq : σ' = σ_old
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hc
      exact Or.inl ⟨hc, by simp [AbsProj.containsSym]⟩
    · have hfalse : (σ' == σ_old) = Bool.false := beq_false_of_ne hEq
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hc
      subst hc
      exact Or.inr ⟨hEq, by simp [AbsProj.containsSym]⟩
  | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
    simp [AbsProj.substSymB, AbsProj.containsSym] at hc

@[simp]
theorem RegionAbs.substSymB_absId (σ_new σ_old : SymId) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).absId = A.absId := rfl

@[simp]
theorem RegionAbs.substSymB_regions (σ_new σ_old : SymId) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).regions = A.regions := rfl

@[simp]
theorem RegionAbs.substSymB_containsLoanShr (σ_new σ_old : SymId) (ℓ : Loan) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).containsLoanShr ℓ = A.containsLoanShr ℓ := by
  simp [RegionAbs.substSymB, RegionAbs.containsLoanShr, List.any_map, Function.comp_def]

@[simp]
theorem RegionAbs.substSymB_containsLoanMut (σ_new σ_old : SymId) (ℓ : Loan) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).containsLoanMut ℓ = A.containsLoanMut ℓ := by
  simp [RegionAbs.substSymB, RegionAbs.containsLoanMut, List.any_map, Function.comp_def]

@[simp]
theorem RegionAbs.substSymB_containsBorrowMut (σ_new σ_old : SymId) (ℓ : Loan) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).containsBorrowMut ℓ = A.containsBorrowMut ℓ := by
  simp [RegionAbs.substSymB, RegionAbs.containsBorrowMut, List.any_map, Function.comp_def]

@[simp]
theorem RegionAbs.substSymB_containsBorrowShrRes (σ_new σ_old : SymId) (ℓ : Loan) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ := by
  simp [RegionAbs.substSymB, RegionAbs.containsBorrowShrRes, List.any_map, Function.comp_def]

@[simp]
theorem RegionAbs.substSymB_containsKeyPresLoan (σ_new σ_old : SymId) (ℓ : Loan) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).containsKeyPresLoan ℓ = A.containsKeyPresLoan ℓ := by
  simp [RegionAbs.substSymB, RegionAbs.containsKeyPresLoan, List.any_map, Function.comp_def]

@[simp]
theorem RegionAbs.substSymB_containsLoan (σ_new σ_old : SymId) (ℓ : Loan) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).containsLoan ℓ = A.containsLoan ℓ := by
  simp [RegionAbs.substSymB, RegionAbs.containsLoan, RegionAbs.containsValsLoan,
    RegionAbs.containsKeyPresLoan, List.any_map, Function.comp_def]

@[simp]
theorem AbsProj.substSymB_isActiveProj (σ_new σ_old : SymId) (p : AbsProj) :
    (p.substSymB σ_new σ_old).isActiveProj = p.isActiveProj := by
  cases p <;> rfl

@[simp]
theorem RegionAbs.substSymB_hasNoLoans (σ_new σ_old : SymId) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).hasNoLoans = A.hasNoLoans := by
  simp [RegionAbs.substSymB, RegionAbs.hasNoLoans, List.all_map, Function.comp_def]

theorem RegionAbs.substSymB_containsSym_imp {σ_new σ_old σ : SymId} {A : RegionAbs}
    (hc : (A.substSymB σ_new σ_old).containsSym σ = Bool.true) :
    (σ = σ_new ∧ A.containsSym σ_old = Bool.true) ∨ A.containsSym σ = Bool.true := by
  simp only [RegionAbs.substSymB, RegionAbs.containsSym, RegionAbs.containsValsSym,
    RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_map, List.any_eq_true,
    Function.comp_def] at hc
  rcases hc with ⟨v, hv, hvc⟩ | ⟨p, hp, hpc⟩
  · rcases Val.substSymB_containsSym_imp hvc with ⟨rfl, h⟩ | h
    · exact Or.inl ⟨rfl, by
        simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true,
          List.any_eq_true]
        exact Or.inl ⟨v, hv, h⟩⟩
    · exact Or.inr (by
        simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true,
          List.any_eq_true]
        exact Or.inl ⟨v, hv, h⟩)
  · rcases AbsProj.substSymB_containsSym_imp hpc with ⟨rfl, h⟩ | ⟨_, h⟩
    · exact Or.inl ⟨rfl, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true,
          List.any_eq_true]
        exact Or.inr ⟨p, hp, h⟩⟩
    · exact Or.inr (by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true,
          List.any_eq_true]
        exact Or.inr ⟨p, hp, h⟩)

@[simp]
theorem State.substSymB_abs_map_absId (Ω : State) (σ_new σ_old : SymId) :
    (Ω.substSymB σ_new σ_old).abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  simp [State.substSymB, List.map_map, Function.comp_def]

@[simp]
theorem State.substSymB_freshAbsId_iff (Ω : State) (σ_new σ_old : SymId) (id : AbsId) :
    (Ω.substSymB σ_new σ_old).FreshAbsId id ↔ Ω.FreshAbsId id := by
  simp [State.FreshAbsId, State.containsAbsId, State.substSymB]

@[simp]
theorem State.substSymB_uniqueAbsAt_iff (Ω : State) (σ_new σ_old : SymId) (id : AbsId) :
    (Ω.substSymB σ_new σ_old).UniqueAbsAt id ↔ Ω.UniqueAbsAt id := by
  simp only [State.UniqueAbsAt, State.substSymB]
  rw [List.countP_map]
  rfl

private theorem State.substSymB_vals_any_iff (Ω : State) (σ_new σ_old : SymId) (P : Val → Bool)
    (hP : ∀ v, P (v.substSymB σ_new σ_old) = P v) :
    ((∃ id v, (Ω.substSymB σ_new σ_old) id = some v ∧ P v = true) ∨
      (∃ A ∈ (Ω.substSymB σ_new σ_old).abs, A.vals.any P = true)) ↔
    ((∃ id v, Ω id = some v ∧ P v = true) ∨
      (∃ A ∈ Ω.abs, A.vals.any P = true)) := by
  constructor
  · rintro (⟨id, u, hid, hu⟩ | ⟨A', hA', hAc⟩)
    · simp only [State.substSymB_apply, Option.map_eq_some_iff] at hid
      obtain ⟨v, hv, rfl⟩ := hid
      exact Or.inl ⟨id, v, hv, hP v ▸ hu⟩
    · simp only [State.substSymB, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      simp only [RegionAbs.substSymB, List.any_map, Function.comp_def, hP] at hAc
      exact Or.inr ⟨A, hA, hAc⟩
  · rintro (⟨id, v, hv, hvs⟩ | ⟨A, hA, hAs⟩)
    · exact Or.inl ⟨id, v.substSymB σ_new σ_old, by simp [State.substSymB_apply, hv], (hP v).symm ▸ hvs⟩
    · exact Or.inr ⟨A.substSymB σ_new σ_old, by simp [State.substSymB]; exact ⟨A, hA, rfl⟩,
        by simpa [RegionAbs.substSymB, List.any_map, Function.comp_def, hP] using hAs⟩

theorem State.substSymB_containsLoanShr_iff (Ω : State) (σ_new σ_old : SymId) (ℓ : Loan) :
    (Ω.substSymB σ_new σ_old).containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ :=
  State.substSymB_vals_any_iff Ω σ_new σ_old (Val.containsLoanShr ℓ) (Val.substSymB_containsLoanShr σ_new σ_old ℓ)

theorem State.substSymB_containsLoanMut_iff (Ω : State) (σ_new σ_old : SymId) (ℓ : Loan) :
    (Ω.substSymB σ_new σ_old).containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ :=
  State.substSymB_vals_any_iff Ω σ_new σ_old (Val.containsLoanMut ℓ) (Val.substSymB_containsLoanMut σ_new σ_old ℓ)

theorem State.substSymB_containsBorrowMut_iff (Ω : State) (σ_new σ_old : SymId) (ℓ : Loan) :
    (Ω.substSymB σ_new σ_old).containsBorrowMut ℓ ↔ Ω.containsBorrowMut ℓ :=
  State.substSymB_vals_any_iff Ω σ_new σ_old (Val.containsBorrowMut ℓ) (Val.substSymB_containsBorrowMut σ_new σ_old ℓ)

theorem State.substSymB_containsBorrowShrRes_iff (Ω : State) (σ_new σ_old : SymId) (ℓ : Loan) :
    (Ω.substSymB σ_new σ_old).containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ :=
  State.substSymB_vals_any_iff Ω σ_new σ_old (Val.containsBorrowShrRes ℓ) (Val.substSymB_containsBorrowShrRes σ_new σ_old ℓ)

theorem State.substSymB_containsKeyPresLoan_iff (Ω : State) (σ_new σ_old : SymId) (ℓ : Loan) :
    (Ω.substSymB σ_new σ_old).containsKeyPresLoan ℓ ↔ Ω.containsKeyPresLoan ℓ := by
  simp only [State.containsKeyPresLoan, State.substSymB, List.mem_map]
  constructor
  · rintro ⟨A', ⟨A, hA, rfl⟩, hkp⟩
    exact ⟨A, hA, by simpa using hkp⟩
  · rintro ⟨A, hA, hkp⟩
    exact ⟨A.substSymB σ_new σ_old, ⟨A, hA, rfl⟩, by simpa using hkp⟩

theorem State.substSymB_containsLoan_iff (Ω : State) (σ_new σ_old : SymId) (ℓ : Loan) :
    (Ω.substSymB σ_new σ_old).containsLoan ℓ ↔ Ω.containsLoan ℓ := by
  constructor
  · rintro (⟨id, u, hid, hu⟩ | ⟨A', hA', hAc⟩)
    · simp only [State.substSymB_apply, Option.map_eq_some_iff] at hid
      obtain ⟨v, hv, rfl⟩ := hid
      exact Or.inl ⟨id, v, hv, by simpa using hu⟩
    · simp only [State.substSymB, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      exact Or.inr ⟨A, hA, by simpa using hAc⟩
  · rintro (⟨id, v, hv, hvs⟩ | ⟨A, hA, hAs⟩)
    · exact Or.inl ⟨id, v.substSymB σ_new σ_old, by simp [State.substSymB_apply, hv], by simpa using hvs⟩
    · exact Or.inr ⟨A.substSymB σ_new σ_old, by simp [State.substSymB]; exact ⟨A, hA, rfl⟩, by simpa using hAs⟩

@[simp]
theorem State.substSymB_freshLoan_iff (Ω : State) (σ_new σ_old : SymId) (ℓ : Loan) :
    (Ω.substSymB σ_new σ_old).FreshLoan ℓ ↔ Ω.FreshLoan ℓ := by
  simp [State.FreshLoan, State.substSymB_containsLoan_iff]

theorem State.substSymB_containsSym_imp {Ω : State} {σ_new σ_old σ : SymId}
    (hc : (Ω.substSymB σ_new σ_old).containsSym σ) :
    (σ = σ_new ∧ Ω.containsSym σ_old) ∨ Ω.containsSym σ := by
  rcases hc with ⟨id, u, hid, hu⟩ | ⟨A', hA', hAs⟩
  · simp only [State.substSymB_apply, Option.map_eq_some_iff] at hid
    obtain ⟨v, hv, rfl⟩ := hid
    rcases Val.substSymB_containsSym_imp hu with ⟨rfl, h⟩ | h
    · exact Or.inl ⟨rfl, Or.inl ⟨id, v, hv, h⟩⟩
    · exact Or.inr (Or.inl ⟨id, v, hv, h⟩)
  · simp only [State.substSymB, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    rcases RegionAbs.substSymB_containsSym_imp hAs with ⟨rfl, h⟩ | h
    · exact Or.inl ⟨rfl, Or.inr ⟨A, hA, h⟩⟩
    · exact Or.inr (Or.inr ⟨A, hA, h⟩)

theorem State.substSymB_freshSym_of_freshSym {Ω : State} {σ_new σ_old σ : SymId}
    (hfs : Ω.FreshSym σ) (hne : σ ≠ σ_new) :
    (Ω.substSymB σ_new σ_old).FreshSym σ := by
  intro hc
  rcases State.substSymB_containsSym_imp hc with ⟨rfl, _⟩ | h
  · exact hne rfl
  · exact hfs h

@[simp]
theorem AbsProj.expandSymPair_containsLoan (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) (ℓ : Loan) (p : AbsProj) :
    (p.expandSymPair σ σ₀ σ₁ τ₀ τ₁).any (AbsProj.containsLoan ℓ) = p.containsLoan ℓ := by
  cases p with
  | projLoans σ' τ R =>
    cases τ with
    | pair τ₀' τ₁' =>
      by_cases hs : σ' == σ
      · simp only [AbsProj.expandSymPair, hs, ↓reduceIte, List.any_append]
        split <;> split <;> simp [AbsProj.containsLoan]
      · simp [AbsProj.expandSymPair, hs, AbsProj.containsLoan]
    | _ => simp [AbsProj.expandSymPair, AbsProj.containsLoan]
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
    simp [AbsProj.expandSymPair]

@[simp]
theorem AbsProj.expandSymRef_containsLoan (σ σ₀ : SymId) (ρ : RegionVar) (τ₀ : Ty) (ℓ : Loan)
    (p : AbsProj) :
    (p.expandSymRef σ σ₀ ρ τ₀).any (AbsProj.containsLoan ℓ) = p.containsLoan ℓ := by
  cases p with
  | projLoans σ' τ R =>
    cases τ with
    | ref ρ' τ₀' =>
      by_cases hs : σ' == σ
      · simp only [AbsProj.expandSymRef, hs, ↓reduceIte]
        split <;> simp [AbsProj.containsLoan]
      · simp [AbsProj.expandSymRef, hs, AbsProj.containsLoan]
    | _ => simp [AbsProj.expandSymRef, AbsProj.containsLoan]
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
    simp [AbsProj.expandSymRef]

@[simp]
theorem AbsProj.expandSymSumLeft_containsLoan (σ σ₀ : SymId) (τ₀ : Ty) (ℓ : Loan) (p : AbsProj) :
    (p.expandSymSumLeft σ σ₀ τ₀).any (AbsProj.containsLoan ℓ) = p.containsLoan ℓ := by
  cases p with
  | projLoans σ' τ R =>
    cases τ with
    | sum τ₀' τ₁' =>
      by_cases hs : σ' == σ
      · simp only [AbsProj.expandSymSumLeft, hs, ↓reduceIte]
        split <;> simp [AbsProj.containsLoan]
      · simp [AbsProj.expandSymSumLeft, hs, AbsProj.containsLoan]
    | _ => simp [AbsProj.expandSymSumLeft, AbsProj.containsLoan]
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
    simp [AbsProj.expandSymSumLeft]

@[simp]
theorem AbsProj.expandSymSumRight_containsLoan (σ σ₁ : SymId) (τ₁ : Ty) (ℓ : Loan) (p : AbsProj) :
    (p.expandSymSumRight σ σ₁ τ₁).any (AbsProj.containsLoan ℓ) = p.containsLoan ℓ := by
  cases p with
  | projLoans σ' τ R =>
    cases τ with
    | sum τ₀' τ₁' =>
      by_cases hs : σ' == σ
      · simp only [AbsProj.expandSymSumRight, hs, ↓reduceIte]
        split <;> simp [AbsProj.containsLoan]
      · simp [AbsProj.expandSymSumRight, hs, AbsProj.containsLoan]
    | _ => simp [AbsProj.expandSymSumRight, AbsProj.containsLoan]
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
    simp [AbsProj.expandSymSumRight]

theorem AbsProj.expandSymPair_containsSym_imp {σ σ₀ σ₁ s : SymId} {τ₀ τ₁ : Ty} {p p' : AbsProj}
    (hp' : p' ∈ p.expandSymPair σ σ₀ σ₁ τ₀ τ₁) (hs : p'.containsSym s = Bool.true) :
    s = σ₀ ∨ s = σ₁ ∨ p.containsSym s = Bool.true := by
  cases p with
  | projLoans σ' τ R =>
    cases τ with
    | pair τ₀' τ₁' =>
      by_cases heq : σ' == σ
      · simp only [AbsProj.expandSymPair, heq, ↓reduceIte, List.mem_append] at hp'
        rcases hp' with h₀ | h₁
        · split at h₀
          · simp only [List.mem_singleton] at h₀
            subst h₀; simp only [AbsProj.containsSym, beq_iff_eq] at hs
            exact Or.inl hs
          · cases h₀
        · split at h₁
          · simp only [List.mem_singleton] at h₁
            subst h₁; simp only [AbsProj.containsSym, beq_iff_eq] at hs
            exact Or.inr (Or.inl hs)
          · cases h₁
      · simp only [AbsProj.expandSymPair, heq, Bool.false_eq_true, ↓reduceIte,
          List.mem_singleton] at hp'
        subst hp'
        exact Or.inr (Or.inr hs)
    | _ =>
      simp only [AbsProj.expandSymPair, List.mem_singleton] at hp'
      subst hp'
      exact Or.inr (Or.inr hs)
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
    simp only [AbsProj.expandSymPair, List.mem_singleton] at hp'
    subst hp'
    exact Or.inr (Or.inr hs)

theorem AbsProj.expandSymRef_containsSym_imp {σ σ₀ s : SymId} {ρ : RegionVar} {τ₀ : Ty}
    {p p' : AbsProj}
    (hp' : p' ∈ p.expandSymRef σ σ₀ ρ τ₀) (hs : p'.containsSym s = Bool.true) :
    s = σ₀ ∨ p.containsSym s = Bool.true := by
  cases p with
  | projLoans σ' τ R =>
    cases τ with
    | ref ρ' τ₀' =>
      by_cases heq : σ' == σ
      · simp only [AbsProj.expandSymRef, heq, ↓reduceIte] at hp'
        split at hp'
        · simp only [List.mem_singleton] at hp'; subst hp'
          simp only [AbsProj.containsSym, beq_iff_eq] at hs
          exact Or.inl hs
        · cases hp'
      · simp only [AbsProj.expandSymRef, heq, Bool.false_eq_true, ↓reduceIte,
          List.mem_singleton] at hp'
        subst hp'
        exact Or.inr hs
    | _ =>
      simp only [AbsProj.expandSymRef, List.mem_singleton] at hp'
      subst hp'
      exact Or.inr hs
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
    simp only [AbsProj.expandSymRef, List.mem_singleton] at hp'
    subst hp'
    exact Or.inr hs

theorem AbsProj.expandSymSumLeft_containsSym_imp {σ σ₀ s : SymId} {τ₀ : Ty} {p p' : AbsProj}
    (hp' : p' ∈ p.expandSymSumLeft σ σ₀ τ₀) (hs : p'.containsSym s = Bool.true) :
    s = σ₀ ∨ p.containsSym s = Bool.true := by
  cases p with
  | projLoans σ' τ R =>
    cases τ with
    | sum τ₀' τ₁' =>
      by_cases heq : σ' == σ
      · simp only [AbsProj.expandSymSumLeft, heq, ↓reduceIte] at hp'
        split at hp'
        · simp only [List.mem_singleton] at hp'; subst hp'
          simp only [AbsProj.containsSym, beq_iff_eq] at hs
          exact Or.inl hs
        · cases hp'
      · simp only [AbsProj.expandSymSumLeft, heq, Bool.false_eq_true, ↓reduceIte,
          List.mem_singleton] at hp'
        subst hp'
        exact Or.inr hs
    | _ =>
      simp only [AbsProj.expandSymSumLeft, List.mem_singleton] at hp'
      subst hp'
      exact Or.inr hs
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
    simp only [AbsProj.expandSymSumLeft, List.mem_singleton] at hp'
    subst hp'
    exact Or.inr hs

theorem AbsProj.expandSymSumRight_containsSym_imp {σ σ₁ s : SymId} {τ₁ : Ty} {p p' : AbsProj}
    (hp' : p' ∈ p.expandSymSumRight σ σ₁ τ₁) (hs : p'.containsSym s = Bool.true) :
    s = σ₁ ∨ p.containsSym s = Bool.true := by
  cases p with
  | projLoans σ' τ R =>
    cases τ with
    | sum τ₀' τ₁' =>
      by_cases heq : σ' == σ
      · simp only [AbsProj.expandSymSumRight, heq, ↓reduceIte] at hp'
        split at hp'
        · simp only [List.mem_singleton] at hp'; subst hp'
          simp only [AbsProj.containsSym, beq_iff_eq] at hs
          exact Or.inl hs
        · cases hp'
      · simp only [AbsProj.expandSymSumRight, heq, Bool.false_eq_true, ↓reduceIte,
          List.mem_singleton] at hp'
        subst hp'
        exact Or.inr hs
    | _ =>
      simp only [AbsProj.expandSymSumRight, List.mem_singleton] at hp'
      subst hp'
      exact Or.inr hs
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
    simp only [AbsProj.expandSymSumRight, List.mem_singleton] at hp'
    subst hp'
    exact Or.inr hs

private theorem list_any_flatMap {α β : Type} (xs : List α) (f : α → List β) (P : β → Bool) :
    (xs.flatMap f).any P = xs.any (fun x => (f x).any P) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.any_append, ih]

@[simp]
theorem RegionAbs.expandSymPair_absId (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) (A : RegionAbs) :
    (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁).absId = A.absId := rfl

@[simp]
theorem RegionAbs.expandSymRef_absId (σ σ₀ : SymId) (ρ : RegionVar) (τ₀ : Ty) (A : RegionAbs) :
    (A.expandSymRef σ σ₀ ρ τ₀).absId = A.absId := rfl

@[simp]
theorem RegionAbs.expandSymSumLeft_absId (σ σ₀ : SymId) (τ₀ : Ty) (A : RegionAbs) :
    (A.expandSymSumLeft σ σ₀ τ₀).absId = A.absId := rfl

@[simp]
theorem RegionAbs.expandSymSumRight_absId (σ σ₁ : SymId) (τ₁ : Ty) (A : RegionAbs) :
    (A.expandSymSumRight σ σ₁ τ₁).absId = A.absId := rfl

@[simp]
theorem RegionAbs.expandSymPair_vals (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) (A : RegionAbs) :
    (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁).vals = A.vals := rfl

@[simp]
theorem RegionAbs.expandSymRef_vals (σ σ₀ : SymId) (ρ : RegionVar) (τ₀ : Ty) (A : RegionAbs) :
    (A.expandSymRef σ σ₀ ρ τ₀).vals = A.vals := rfl

@[simp]
theorem RegionAbs.expandSymSumLeft_vals (σ σ₀ : SymId) (τ₀ : Ty) (A : RegionAbs) :
    (A.expandSymSumLeft σ σ₀ τ₀).vals = A.vals := rfl

@[simp]
theorem RegionAbs.expandSymSumRight_vals (σ σ₁ : SymId) (τ₁ : Ty) (A : RegionAbs) :
    (A.expandSymSumRight σ σ₁ τ₁).vals = A.vals := rfl

@[simp]
theorem RegionAbs.expandSymPair_containsLoan (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) (ℓ : Loan) (A : RegionAbs) :
    (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁).containsLoan ℓ = A.containsLoan ℓ := by
  simp [RegionAbs.expandSymPair, RegionAbs.containsLoan, RegionAbs.containsValsLoan,
    RegionAbs.containsKeyPresLoan]

@[simp]
theorem RegionAbs.expandSymRef_containsLoan (σ σ₀ : SymId) (ρ : RegionVar) (τ₀ : Ty) (ℓ : Loan)
    (A : RegionAbs) :
    (A.expandSymRef σ σ₀ ρ τ₀).containsLoan ℓ = A.containsLoan ℓ := by
  simp [RegionAbs.expandSymRef, RegionAbs.containsLoan, RegionAbs.containsValsLoan,
    RegionAbs.containsKeyPresLoan]

@[simp]
theorem RegionAbs.expandSymSumLeft_containsLoan (σ σ₀ : SymId) (τ₀ : Ty) (ℓ : Loan) (A : RegionAbs) :
    (A.expandSymSumLeft σ σ₀ τ₀).containsLoan ℓ = A.containsLoan ℓ := by
  simp [RegionAbs.expandSymSumLeft, RegionAbs.containsLoan, RegionAbs.containsValsLoan,
    RegionAbs.containsKeyPresLoan]

@[simp]
theorem RegionAbs.expandSymSumRight_containsLoan (σ σ₁ : SymId) (τ₁ : Ty) (ℓ : Loan) (A : RegionAbs) :
    (A.expandSymSumRight σ σ₁ τ₁).containsLoan ℓ = A.containsLoan ℓ := by
  simp [RegionAbs.expandSymSumRight, RegionAbs.containsLoan, RegionAbs.containsValsLoan,
    RegionAbs.containsKeyPresLoan]

theorem RegionAbs.expandSymPair_containsSym_imp {σ σ₀ σ₁ s : SymId} {τ₀ τ₁ : Ty} {A : RegionAbs}
    (hs : (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁).containsSym s = Bool.true) :
    s = σ₀ ∨ s = σ₁ ∨ A.containsSym s = Bool.true := by
  simp only [RegionAbs.expandSymPair, RegionAbs.containsSym, RegionAbs.containsValsSym,
    RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true, List.mem_flatMap] at hs
  rcases hs with ⟨v, hv, hvs⟩ | ⟨p', ⟨p, hp, hp'⟩, hps⟩
  · exact Or.inr (Or.inr (by
      simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
      exact Or.inl ⟨v, hv, hvs⟩))
  · rcases AbsProj.expandSymPair_containsSym_imp hp' hps with rfl | rfl | hp_s
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨p, hp, hp_s⟩))

theorem RegionAbs.expandSymRef_containsSym_imp {σ σ₀ s : SymId} {ρ : RegionVar} {τ₀ : Ty}
    {A : RegionAbs} (hs : (A.expandSymRef σ σ₀ ρ τ₀).containsSym s = Bool.true) :
    s = σ₀ ∨ A.containsSym s = Bool.true := by
  simp only [RegionAbs.expandSymRef, RegionAbs.containsSym, RegionAbs.containsValsSym,
    RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true, List.mem_flatMap] at hs
  rcases hs with ⟨v, hv, hvs⟩ | ⟨p', ⟨p, hp, hp'⟩, hps⟩
  · exact Or.inr (by
      simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
      exact Or.inl ⟨v, hv, hvs⟩)
  · rcases AbsProj.expandSymRef_containsSym_imp hp' hps with rfl | hp_s
    · exact Or.inl rfl
    · exact Or.inr (by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨p, hp, hp_s⟩)

theorem RegionAbs.expandSymSumLeft_containsSym_imp {σ σ₀ s : SymId} {τ₀ : Ty} {A : RegionAbs}
    (hs : (A.expandSymSumLeft σ σ₀ τ₀).containsSym s = Bool.true) :
    s = σ₀ ∨ A.containsSym s = Bool.true := by
  simp only [RegionAbs.expandSymSumLeft, RegionAbs.containsSym, RegionAbs.containsValsSym,
    RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true, List.mem_flatMap] at hs
  rcases hs with ⟨v, hv, hvs⟩ | ⟨p', ⟨p, hp, hp'⟩, hps⟩
  · exact Or.inr (by
      simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
      exact Or.inl ⟨v, hv, hvs⟩)
  · rcases AbsProj.expandSymSumLeft_containsSym_imp hp' hps with rfl | hp_s
    · exact Or.inl rfl
    · exact Or.inr (by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨p, hp, hp_s⟩)

theorem RegionAbs.expandSymSumRight_containsSym_imp {σ σ₁ s : SymId} {τ₁ : Ty} {A : RegionAbs}
    (hs : (A.expandSymSumRight σ σ₁ τ₁).containsSym s = Bool.true) :
    s = σ₁ ∨ A.containsSym s = Bool.true := by
  simp only [RegionAbs.expandSymSumRight, RegionAbs.containsSym, RegionAbs.containsValsSym,
    RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true, List.mem_flatMap] at hs
  rcases hs with ⟨v, hv, hvs⟩ | ⟨p', ⟨p, hp, hp'⟩, hps⟩
  · exact Or.inr (by
      simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
      exact Or.inl ⟨v, hv, hvs⟩)
  · rcases AbsProj.expandSymSumRight_containsSym_imp hp' hps with rfl | hp_s
    · exact Or.inl rfl
    · exact Or.inr (by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨p, hp, hp_s⟩)

@[simp]
theorem State.expandSymPairProjs_apply (Ω : State) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) (id : Ident) :
    (Ω.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁) id = Ω id := rfl

@[simp]
theorem State.expandSymRefProjs_apply (Ω : State) (ownerId : AbsId) (ℓ : Loan)
    (σ σ₀ : SymId) (ρ : RegionVar) (τ₀ : Ty) (id : Ident) :
    (Ω.expandSymRefProjs ownerId ℓ σ σ₀ ρ τ₀) id = Ω id := rfl

@[simp]
theorem State.expandSymSumLeftProjs_apply (Ω : State) (σ σ₀ : SymId) (τ₀ : Ty) (id : Ident) :
    (Ω.expandSymSumLeftProjs σ σ₀ τ₀) id = Ω id := rfl

@[simp]
theorem State.expandSymSumRightProjs_apply (Ω : State) (σ σ₁ : SymId) (τ₁ : Ty) (id : Ident) :
    (Ω.expandSymSumRightProjs σ σ₁ τ₁) id = Ω id := rfl

@[simp]
theorem State.expandSymPairProjs_abs_map_absId (Ω : State) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) :
    (Ω.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁).abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  simp [State.expandSymPairProjs, List.map_map, Function.comp_def]

@[simp]
theorem State.expandSymRefProjs_abs_map_absId (Ω : State) (ownerId : AbsId) (ℓ : Loan)
    (σ σ₀ : SymId) (ρ : RegionVar) (τ₀ : Ty) :
    (Ω.expandSymRefProjs ownerId ℓ σ σ₀ ρ τ₀).abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  simp only [State.expandSymRefProjs, List.map_map, Function.comp_def]
  congr 1; funext A; by_cases h : A.absId == ownerId <;> simp [h]

@[simp]
theorem State.expandSymSumLeftProjs_abs_map_absId (Ω : State) (σ σ₀ : SymId) (τ₀ : Ty) :
    (Ω.expandSymSumLeftProjs σ σ₀ τ₀).abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  simp [State.expandSymSumLeftProjs, List.map_map, Function.comp_def]

@[simp]
theorem State.expandSymSumRightProjs_abs_map_absId (Ω : State) (σ σ₁ : SymId) (τ₁ : Ty) :
    (Ω.expandSymSumRightProjs σ σ₁ τ₁).abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  simp [State.expandSymSumRightProjs, List.map_map, Function.comp_def]

@[simp]
theorem State.expandSymPairProjs_containsLoan_iff (Ω : State) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) (ℓ : Loan) :
    (Ω.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁).containsLoan ℓ ↔ Ω.containsLoan ℓ := by
  simp only [State.containsLoan, State.expandSymPairProjs, List.mem_map]
  constructor
  · rintro (h | ⟨A', ⟨A, hA, rfl⟩, hAl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨A, hA, by simpa using hAl⟩
  · rintro (h | ⟨A, hA, hAl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨A.expandSymPair σ σ₀ σ₁ τ₀ τ₁, ⟨A, hA, rfl⟩, by simpa using hAl⟩

@[simp]
theorem State.expandSymSumLeftProjs_containsLoan_iff (Ω : State) (σ σ₀ : SymId) (τ₀ : Ty) (ℓ : Loan) :
    (Ω.expandSymSumLeftProjs σ σ₀ τ₀).containsLoan ℓ ↔ Ω.containsLoan ℓ := by
  simp only [State.containsLoan, State.expandSymSumLeftProjs, List.mem_map]
  constructor
  · rintro (h | ⟨A', ⟨A, hA, rfl⟩, hAl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨A, hA, by simpa using hAl⟩
  · rintro (h | ⟨A, hA, hAl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨A.expandSymSumLeft σ σ₀ τ₀, ⟨A, hA, rfl⟩, by simpa using hAl⟩

@[simp]
theorem State.expandSymSumRightProjs_containsLoan_iff (Ω : State) (σ σ₁ : SymId) (τ₁ : Ty) (ℓ : Loan) :
    (Ω.expandSymSumRightProjs σ σ₁ τ₁).containsLoan ℓ ↔ Ω.containsLoan ℓ := by
  simp only [State.containsLoan, State.expandSymSumRightProjs, List.mem_map]
  constructor
  · rintro (h | ⟨A', ⟨A, hA, rfl⟩, hAl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨A, hA, by simpa using hAl⟩
  · rintro (h | ⟨A, hA, hAl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨A.expandSymSumRight σ σ₁ τ₁, ⟨A, hA, rfl⟩, by simpa using hAl⟩

theorem State.expandSymRefProjs_containsLoan_imp {Ω : State} {ownerId : AbsId} {ℓ_new ℓ : Loan}
    {σ σ₀ : SymId} {ρ : RegionVar} {τ₀ : Ty}
    (hc : (Ω.expandSymRefProjs ownerId ℓ_new σ σ₀ ρ τ₀).containsLoan ℓ) :
    ℓ = ℓ_new ∨ Ω.containsLoan ℓ := by
  rcases hc with ⟨id, v, hid, hv⟩ | ⟨A', hA', hAl⟩
  · exact Or.inr (Or.inl ⟨id, v, hid, hv⟩)
  · simp only [State.expandSymRefProjs, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    by_cases heq : A.absId == ownerId
    · simp only [heq, ↓reduceIte, RegionAbs.containsLoan, RegionAbs.containsValsLoan,
        RegionAbs.containsKeyPresLoan, RegionAbs.expandSymRef_vals, List.any_append, List.any_cons,
        List.any_nil, Bool.or_false, Bool.or_eq_true] at hAl
      rcases hAl with (hv | hl) | hk
      · exact Or.inr (Or.inr ⟨A, hA, by
          simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true]
          exact Or.inl hv⟩)
      · simp only [Val.containsLoan, Bool.or_false, Val.mkSym_containsLoan, beq_iff_eq] at hl
        exact Or.inl hl
      · exact Or.inr (Or.inr ⟨A, hA, by
          simp only [RegionAbs.containsLoan, RegionAbs.containsKeyPresLoan, Bool.or_eq_true]
          exact Or.inr (by simpa [RegionAbs.expandSymRef, list_any_flatMap] using hk)⟩)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, RegionAbs.expandSymRef_containsLoan] at hAl
      exact Or.inr (Or.inr ⟨A, hA, hAl⟩)

theorem State.expandSymPairProjs_containsSym_imp {Ω : State} {σ σ₀ σ₁ s : SymId} {τ₀ τ₁ : Ty}
    (hs : (Ω.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁).containsSym s) :
    s = σ₀ ∨ s = σ₁ ∨ Ω.containsSym s := by
  rcases hs with ⟨id, v, hid, hv⟩ | ⟨A', hA', hAs⟩
  · exact Or.inr (Or.inr (Or.inl ⟨id, v, hid, hv⟩))
  · simp only [State.expandSymPairProjs, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    rcases RegionAbs.expandSymPair_containsSym_imp hAs with rfl | rfl | hA_s
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨A, hA, hA_s⟩))

theorem State.expandSymRefProjs_containsSym_imp {Ω : State} {ownerId : AbsId} {ℓ : Loan}
    {σ σ₀ s : SymId} {ρ : RegionVar} {τ₀ : Ty}
    (hs : (Ω.expandSymRefProjs ownerId ℓ σ σ₀ ρ τ₀).containsSym s) :
    s = σ₀ ∨ Ω.containsSym s := by
  rcases hs with ⟨id, v, hid, hv⟩ | ⟨A', hA', hAs⟩
  · exact Or.inr (Or.inl ⟨id, v, hid, hv⟩)
  · simp only [State.expandSymRefProjs, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    by_cases heq : A.absId == ownerId
    · simp only [heq, ↓reduceIte, RegionAbs.containsSym, RegionAbs.containsValsSym,
        RegionAbs.containsProjsSym, RegionAbs.expandSymRef_vals, List.any_append, List.any_cons,
        List.any_nil, Bool.or_false, Bool.or_eq_true] at hAs
      rcases hAs with (hv | hl) | hk
      · exact Or.inr (Or.inr ⟨A, hA, by
          simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true]
          exact Or.inl hv⟩)
      · simp only [Val.containsSym, Val.mkSym_containsSym, beq_iff_eq] at hl
        exact Or.inl hl
      · have hsub := RegionAbs.expandSymRef_containsSym_imp (σ := σ) (σ₀ := σ₀) (s := s) (ρ := ρ)
          (τ₀ := τ₀) (A := A) (by
            simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true]
            exact Or.inr hk)
        exact hsub.imp_right fun h => Or.inr ⟨A, hA, h⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hAs
      exact (RegionAbs.expandSymRef_containsSym_imp hAs).imp_right fun h => Or.inr ⟨A, hA, h⟩

theorem State.expandSymSumLeftProjs_containsSym_imp {Ω : State} {σ σ₀ s : SymId} {τ₀ : Ty}
    (hs : (Ω.expandSymSumLeftProjs σ σ₀ τ₀).containsSym s) :
    s = σ₀ ∨ Ω.containsSym s := by
  rcases hs with ⟨id, v, hid, hv⟩ | ⟨A', hA', hAs⟩
  · exact Or.inr (Or.inl ⟨id, v, hid, hv⟩)
  · simp only [State.expandSymSumLeftProjs, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    exact (RegionAbs.expandSymSumLeft_containsSym_imp hAs).imp_right fun h => Or.inr ⟨A, hA, h⟩

theorem State.expandSymSumRightProjs_containsSym_imp {Ω : State} {σ σ₁ s : SymId} {τ₁ : Ty}
    (hs : (Ω.expandSymSumRightProjs σ σ₁ τ₁).containsSym s) :
    s = σ₁ ∨ Ω.containsSym s := by
  rcases hs with ⟨id, v, hid, hv⟩ | ⟨A', hA', hAs⟩
  · exact Or.inr (Or.inl ⟨id, v, hid, hv⟩)
  · simp only [State.expandSymSumRightProjs, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    exact (RegionAbs.expandSymSumRight_containsSym_imp hAs).imp_right fun h => Or.inr ⟨A, hA, h⟩

@[simp]
theorem Val.mutBorrowPayloadsPlain_pair (v₀ v₁ : Val) :
    (Val.pair v₀ v₁).mutBorrowPayloadsPlain = (v₀.mutBorrowPayloadsPlain && v₁.mutBorrowPayloadsPlain) := rfl

@[simp]
theorem Val.mutBorrowPayloadsPlain_left (v : Val) (τ₁ : Ty) :
    (Val.left v τ₁).mutBorrowPayloadsPlain = v.mutBorrowPayloadsPlain := rfl

@[simp]
theorem Val.mutBorrowPayloadsPlain_right (v : Val) (τ₀ : Ty) :
    (Val.right v τ₀).mutBorrowPayloadsPlain = v.mutBorrowPayloadsPlain := rfl

@[simp]
theorem Val.mutBorrowPayloadsPlain_borrowMut (ℓ : Loan) (v : Val) :
    (Val.borrowMut ℓ v).mutBorrowPayloadsPlain = v.isPlainVal := rfl

theorem Val.mutBorrowPayloadsPlain_of_isPlainVal {v : Val}
    (h : v.isPlainVal = Bool.true) : v.mutBorrowPayloadsPlain = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    simp [Val.isPlainVal] at h

theorem collectHelperOutTable_mem_loan {regVals : List (RegionVar × DataVal)}
    {v : Val} {τ : Ty} {t : List ((SlotKey × DataTy) × DataVal)}
    (h : collectHelperOutTable regVals v τ = some t) :
    ∀ k dty dv, ((k, dty), dv) ∈ t → ∃ ℓ, k = .loan ℓ ∧ v.containsBorrowMut ℓ = Bool.true := by
  induction v generalizing regVals τ t with
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [collectHelperOutTable] at h
      split at h
      · rename_i t₀ t₁ h₀ h₁
        simp only [Option.some.injEq] at h
        subst h
        intro k dty dv hm
        rcases List.mem_append.mp hm with hm₀ | hm₁
        · obtain ⟨ℓ, rfl, hc⟩ := ih₀ h₀ k dty dv hm₀
          exact ⟨ℓ, rfl, by simp [Val.containsBorrowMut, hc]⟩
        · obtain ⟨ℓ, rfl, hc⟩ := ih₁ h₁ k dty dv hm₁
          exact ⟨ℓ, rfl, by simp [Val.containsBorrowMut, hc]⟩
      · contradiction
    | _ => simp [collectHelperOutTable] at h
  | left v₀ _ ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      intro k dty dv hm
      obtain ⟨ℓ, rfl, hc⟩ := ih h k dty dv hm
      exact ⟨ℓ, rfl, hc⟩
    | _ => simp [collectHelperOutTable] at h
  | right v₁ _ ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      intro k dty dv hm
      obtain ⟨ℓ, rfl, hc⟩ := ih h k dty dv hm
      exact ⟨ℓ, rfl, hc⟩
    | _ => simp [collectHelperOutTable] at h
  | borrowMut ℓ v' _ =>
    cases τ with
    | refMut r τ' =>
      simp only [collectHelperOutTable] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h
        intro k dty dv hm
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨⟨rfl, _⟩, _⟩ := hm
        exact ⟨ℓ, rfl, by simp [Val.containsBorrowMut]⟩
      · contradiction
    | _ => simp [collectHelperOutTable] at h
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | borrowShr _ _ | borrowRes _ _
  | loanShr _ _ | loanMut _ _ | bot _ | ignored _ =>
    simp only [collectHelperOutTable, Option.some.injEq] at h
    subst h
    intro _ _ _ hm; cases hm

theorem State.absIds_nodup_removeAbs {Ω : State} (hnd : (Ω.abs.map RegionAbs.absId).Nodup)
    (id : AbsId) :
    ((Ω.removeAbs id).abs.map RegionAbs.absId).Nodup :=
  (List.filter_sublist.map RegionAbs.absId).nodup hnd

/-! ## 4. `SymEvalContITree`, `SymEvalLoopContITree`, and `SymEvalStmtITree` Pure Branch Bridges -/

end LeanDev.LLBCSharp.IrisWP
