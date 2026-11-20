import LeanDev.LLBCSharp.IrisWP.PureCallSpecFacts

/-!
# Pure `Hole` / `ValHole` / `ReorgHLLCM` / `StateRelHLLC` / `SymEvalStmtHLLC` Facts (`PureReorgRelFacts`)

`StepEval`-free, `StateWF`-free, `OwnVal`-free pure structural lemmas for:
1. `Hole` ↔ `(HoleRoot, Hole.ValHole)` translation, `State.lookup`/`update` decomposition,
   `ResolvePlace`/`ReadPlace` hole invariants, and `Hole.Disjoint` criteria.
2. `SharedReborrowVal` and `RewriteBorrowShr` / `RewriteBorrowShrRes` / `RewriteBorrowShrList`
   pure value, loan, and abstraction preservation lemmas.
3. `ReleaseAbsValsHLLC`, `ToAbs`, `MergeAbs`, and `StateRelHLLC` / `ReorgHLLCM` pure invariants.
4. `SymEvalStmtHLLC`, `SymEvalContHLLC`, and `SymEvalLoopContHLLC` branch indexing and outcomes.
-/

namespace LeanDev.LLBCSharp.IrisWP

open LeanDev.LLBCSharp

/-! ## 1. `Hole` ↔ `(HoleRoot, Hole.ValHole)` Path Translation & `ResolvePlace` Facts -/

/-- Extract the relative `ValHole` path from any `Hole` below its root. -/
def holeToValHole : Hole → ValHole
  | .id _ | .abs _ _ => .here
  | .step h δ => .step (holeToValHole h) δ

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

/-! ## 3. `ReleaseAbsValsHLLC`, `ToAbs`, `MergeAbs`, and `StateRelHLLC` / `ReorgHLLCM` Pure Facts -/

theorem ReleaseAbsValsHLLC.abs_eq {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) :
    Ω'.abs = Ω.abs := by
  induction hrel with
  | nil => rfl
  | plain _ _ ih => exact ih
  | sharedBorrow _ _ ih => exact ih.trans (State.set_abs _ _ _)
  | mutBorrow _ _ _ _ _ _ ih => exact ih.trans (State.set_abs _ _ _)

theorem ReleaseAbsValsHLLC.var_eq {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) (x : Var) :
    Ω' (.var x) = Ω (.var x) := by
  induction hrel with
  | nil => rfl
  | plain _ _ ih => exact ih
  | sharedBorrow _ _ ih => exact ih.trans (State.set_ne _ _ (by intro h; cases h))
  | mutBorrow _ _ _ _ _ _ ih => exact ih.trans (State.set_ne _ _ (by intro h; cases h))

theorem ReleaseAbsValsHLLC.unnamed_preserved {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {u : Unnamed} {w : Val}
    (hlook : Ω (.unnamed u) = some w) :
    Ω' (.unnamed u) = some w := by
  induction hrel with
  | nil => exact hlook
  | plain _ _ ih => exact ih hlook
  | @sharedBorrow Ω₀ _ _ _ _ u₀ _ _ hfresh _ ih =>
    have hne : u₀ ≠ u := fun h => by subst h; rw [hfresh] at hlook; cases hlook
    exact ih (by simpa [State.set_apply, hne.symm] using hlook)
  | @mutBorrow Ω₀ _ _ _ _ u₀ _ _ _ _ hfresh _ _ _ _ _ ih =>
    have hne : u₀ ≠ u := fun h => by subst h; rw [hfresh] at hlook; cases hlook
    exact ih (by simpa [State.set_apply, hne.symm] using hlook)

theorem ReleaseAbsValsHLLC.props {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) :
    (pairs.map Prod.fst ++ shrPairs.map Prod.fst).Nodup ∧
    (pairs.map (fun p => p.2.1)).Nodup ∧
    (∀ p ∈ pairs, Ω (.unnamed p.1) = none ∧ Ω.FreshSym p.2.1 ∧
      ∃ ℓ, Ω' (.unnamed p.1) = some (.borrowMut ℓ (.sym p.2.1 p.2.2))) ∧
    (∀ q ∈ shrPairs, Ω (.unnamed q.1) = none ∧
      Ω' (.unnamed q.1) = some (.borrowShr q.2.1 q.2.2)) := by
  induction hrel with
  | nil => exact ⟨.nil, .nil, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | plain _ _ ih => exact ih
  | @sharedBorrow Ω₀ Ω₁ ℓ τ vs₀ u₀ p₀ s₀ hfresh hrest ih =>
    rcases ih with ⟨hnd_u, hnd_s, hp, hq⟩
    have hlook₁ : (Ω₀.set (.unnamed u₀) (.borrowShr ℓ τ)) (.unnamed u₀) = some (.borrowShr ℓ τ) := by
      simp [State.set_apply]
    have hlook' := ReleaseAbsValsHLLC.unnamed_preserved hrest hlook₁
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
  | @mutBorrow Ω₀ Ω₁ ℓ v' vs₀ u₀ σ₀ τ₀ p₀ s₀ hfreshA hfreshS hrest _ _ _ ih =>
    rcases ih with ⟨hnd_u, hnd_s, hp, hq⟩
    have hlook₁ : (Ω₀.set (.unnamed u₀) (.borrowMut ℓ (.sym σ₀ τ₀))) (.unnamed u₀) =
        some (.borrowMut ℓ (.sym σ₀ τ₀)) := by simp [State.set_apply]
    have hlook' := ReleaseAbsValsHLLC.unnamed_preserved hrest hlook₁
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
      · exact ⟨hfreshA, hfreshS, ℓ, hlook'⟩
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

private theorem ReleaseAbsValsHLLC.state_any_imp {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {P : Val → Bool}
    (hShr : ∀ ℓ τ, P (.borrowShr ℓ τ) = false)
    (hMut : ∀ ℓ σ τ, P (.borrowMut ℓ (.sym σ τ)) = false)
    (h : (∃ id v, Ω' id = some v ∧ P v = true) ∨ (∃ A ∈ Ω'.abs, A.vals.any P = true)) :
    (∃ id v, Ω id = some v ∧ P v = true) ∨ (∃ A ∈ Ω.abs, A.vals.any P = true) := by
  induction hrel with
  | nil => exact h
  | plain _ _ ih => exact ih h
  | @sharedBorrow Ω₀ _ ℓ τ _ u₀ _ _ _ _ ih =>
    rcases ih h with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
    · by_cases heq : id = .unnamed u₀
      · subst heq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid
        subst hid; simp [hShr] at hvs
      · exact Or.inl ⟨id, v, by simpa [State.set_apply, heq] using hid, hvs⟩
    · exact Or.inr ⟨A, by simpa [State.set_abs] using hA, hAs⟩
  | @mutBorrow Ω₀ _ ℓ _ _ u₀ σ₀ τ₀ _ _ _ _ _ _ _ _ ih =>
    rcases ih h with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
    · by_cases heq : id = .unnamed u₀
      · subst heq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid
        subst hid; simp [hMut] at hvs
      · exact Or.inl ⟨id, v, by simpa [State.set_apply, heq] using hid, hvs⟩
    · exact Or.inr ⟨A, by simpa [State.set_abs] using hA, hAs⟩

theorem ReleaseAbsValsHLLC.containsLoanMut_imp {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {ℓ : Loan}
    (h : Ω'.containsLoanMut ℓ) : Ω.containsLoanMut ℓ :=
  ReleaseAbsValsHLLC.state_any_imp hrel (fun _ _ => rfl) (fun _ _ _ => rfl) (by
    simpa [State.containsLoanMut, RegionAbs.containsLoanMut] using h)

theorem ReleaseAbsValsHLLC.containsLoanShr_imp {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {ℓ : Loan}
    (h : Ω'.containsLoanShr ℓ) : Ω.containsLoanShr ℓ :=
  ReleaseAbsValsHLLC.state_any_imp hrel (fun _ _ => rfl) (fun _ _ _ => rfl) (by
    simpa [State.containsLoanShr, RegionAbs.containsLoanShr] using h)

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

theorem MergeAbs.containsLoanMut_imp {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) {ℓ : Loan}
    (hA : A.containsLoanMut ℓ) : A₀.containsLoanMut ℓ ∨ A₁.containsLoanMut ℓ := by
  simpa [RegionAbs.containsLoanMut] using MergeAbs.any_imp h (Val.containsLoanMut ℓ) (by
    simpa [RegionAbs.containsLoanMut] using hA)

theorem MergeAbs.containsLoanShr_imp {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) {ℓ : Loan}
    (hA : A.containsLoanShr ℓ) : A₀.containsLoanShr ℓ ∨ A₁.containsLoanShr ℓ := by
  simpa [RegionAbs.containsLoanShr] using MergeAbs.any_imp h (Val.containsLoanShr ℓ) (by
    simpa [RegionAbs.containsLoanShr] using hA)

theorem State.absIds_nodup_removeAbs {Ω : State} (hnd : (Ω.abs.map RegionAbs.absId).Nodup)
    (id : AbsId) :
    ((Ω.removeAbs id).abs.map RegionAbs.absId).Nodup :=
  (List.filter_sublist.map RegionAbs.absId).nodup hnd

/-! ## 4. `SymEvalContHLLC`, `SymEvalLoopContHLLC`, and `SymEvalStmtHLLC` Pure Branch Bridges -/

end LeanDev.LLBCSharp.IrisWP
