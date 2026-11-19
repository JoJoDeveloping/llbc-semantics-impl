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
theorem holeToValHole_ofRoot (r : HoleRoot) :
    holeToValHole (Hole.ofRoot r) = .here := by
  cases r <;> rfl

@[simp]
theorem holeToValHole_append (h : Hole) (vh : ValHole) :
    holeToValHole (h.append vh) = (holeToValHole h).append vh := by
  induction vh with
  | here => rfl
  | step vh δ ih => simp [Hole.append, holeToValHole, ValHole.append, ih]

@[simp]
theorem holeToValHole_insideSharedValue (h : Hole) :
    (holeToValHole h).insideSharedValue = h.insideSharedValue := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih => simp [holeToValHole, ValHole.insideSharedValue, Hole.insideSharedValue, ih]

@[simp]
theorem holeToValHole_insideBorrowedValue (h : Hole) :
    (holeToValHole h).insideBorrowedValue = h.insideBorrowedValue := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp [holeToValHole, ValHole.insideBorrowedValue, Hole.insideBorrowedValue, ih]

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

theorem ResolvePlace.mut_holeToValHole_insideSharedValue_false {Ω : State} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω .mut p h) :
    (holeToValHole h).insideSharedValue = Bool.false := by
  rw [holeToValHole_insideSharedValue]
  exact ResolvePlace.insideSharedValue_false_of_ne_imm hres (by decide)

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

theorem ReadPlace.hole_props {Ω : State} {k : Cap} {p : Place} {v : Val}
    (hrd : ReadPlace Ω k p v) (hk : k ≠ .imm) :
    ∃ h, ResolvePlace Ω k p h ∧ Ω.lookup h = some v ∧
      h.root = .id (.var p.rootVar) ∧
      h.insideAbs = Bool.false ∧
      h.insideSharedValue = Bool.false := by
  cases hrd with
  | @mk h hres hlook _ =>
    exact ⟨h, hres, hlook, ResolvePlace.root_of_ne_imm hres hk,
      ResolvePlace.insideAbs_false_of_ne_imm hres hk,
      ResolvePlace.insideSharedValue_false_of_ne_imm hres hk⟩

def valHoleDisjoint (vh₁ vh₂ : ValHole) : Prop :=
  (∀ vh : ValHole, vh₂ ≠ vh₁.append vh) ∧ (∀ vh : ValHole, vh₁ ≠ vh₂.append vh)

@[simp]
theorem valHole_here_append (vh : ValHole) : ValHole.here.append vh = vh := by
  induction vh with
  | here => rfl
  | step vh δ ih => simp [ValHole.append, ih]

theorem Hole.disjoint_of_valHoleDisjoint {r : HoleRoot} {vh₁ vh₂ : ValHole}
    (hdisj : valHoleDisjoint vh₁ vh₂) :
    ((Hole.ofRoot r).append vh₁).Disjoint ((Hole.ofRoot r).append vh₂) := by
  refine ⟨?_, ?_⟩
  · intro hp
    obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [Hole.append_assoc] at heq
    have hvh : vh₂ = vh₁.append vh := by
      simpa using congrArg holeToValHole heq
    exact hdisj.1 vh hvh
  · intro hp
    obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [Hole.append_assoc] at heq
    have hvh : vh₁ = vh₂.append vh := by
      simpa using congrArg holeToValHole heq
    exact hdisj.2 vh hvh

theorem Hole.disjoint_of_ne_of_eq_depth {h₁ h₂ : Hole}
    (hne : h₁ ≠ h₂) (hdep : h₁.depth = h₂.depth) :
    h₁.Disjoint h₂ := by
  refine ⟨?_, ?_⟩ <;> intro hp <;> obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
  · have hd := congrArg Hole.depth heq
    rw [Hole.depth_append] at hd
    cases vh with
    | here => exact hne heq.symm
    | step vh' _ => simp [ValHole.depth] at hd; omega
  · have hd := congrArg Hole.depth heq
    rw [Hole.depth_append] at hd
    cases vh with
    | here => exact hne heq
    | step vh' _ => simp [ValHole.depth] at hd; omega

theorem Hole.disjoint_of_both_lookup_isAtomic {Ω : State} {h₁ h₂ : Hole} {v₁ v₂ : Val}
    (hlook₁ : Ω.lookup h₁ = some v₁) (ha₁ : v₁.IsAtomic)
    (hlook₂ : Ω.lookup h₂ = some v₂) (ha₂ : v₂.IsAtomic)
    (hne : h₁ ≠ h₂) :
    h₁.Disjoint h₂ := by
  rcases Hole.trichotomy_of_lookup_isAtomic hlook₁ ha₁ hlook₂ with ⟨vh, heq⟩ | hdisj
  · subst heq
    rw [State.lookup_append hlook₂ vh] at hlook₁
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic ha₂ hlook₁
    exact absurd rfl hne
  · exact hdisj

/-! ## 2. `SharedReborrowVal` & `RewriteBorrowShr*` Pure Lemmas -/

theorem SharedReborrowVal.sizeof_eq {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    v_k.sizeof = v.sizeof ∧ v_f.sizeof = v.sizeof := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => exact ⟨rfl, rfl⟩
  | sym _ _ hsize _ => exact ⟨rfl, hsize.symm⟩
  | left τ _ ih => simp [Val.sizeof, ih.1, ih.2]
  | right τ _ ih => simp [Val.sizeof, ih.1, ih.2]
  | pair _ _ _ iha ihb => simp [Val.sizeof, iha.1, iha.2, ihb.1, ihb.2]
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => exact ih

theorem SharedReborrowVal.isEnvVal {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    v.isEnvVal = Bool.true ∧ v_k.isEnvVal = Bool.true ∧ v_f.isEnvVal = Bool.true := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => exact ⟨rfl, rfl, rfl⟩
  | sym hplain _ _ _ =>
    exact ⟨Val.isEnvVal_of_isPlainVal hplain, Val.isEnvVal_of_isPlainVal hplain, rfl⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => exact ih
  | pair _ _ _ iha ihb => simp [Val.isEnvVal, iha.1, iha.2.1, iha.2.2, ihb.1, ihb.2.1, ihb.2.2]

theorem SharedReborrowVal.containsBorrowMut_false {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) (ℓ : Loan) :
    v.containsBorrowMut ℓ = Bool.false ∧
    v_k.containsBorrowMut ℓ = Bool.false ∧
    v_f.containsBorrowMut ℓ = Bool.false := by
  have hp : ∀ {w : Val}, w.isPlainVal = Bool.true → w.containsBorrowMut ℓ = Bool.false := by
    intro w hw; induction w <;> simp_all [Val.isPlainVal, Val.containsBorrowMut]
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => exact ⟨rfl, rfl, rfl⟩
  | sym hplain _ _ _ => exact ⟨hp hplain, hp hplain, rfl⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => exact ih
  | pair _ _ _ iha ihb =>
    simp [Val.containsBorrowMut, iha.1, iha.2.1, iha.2.2, ihb.1, ihb.2.1, ihb.2.2]

theorem SharedReborrowVal.containsBorrowShrRes_sub {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) (ℓ : Loan) :
    (v_k.containsBorrowShrRes ℓ = Bool.true → v.containsBorrowShrRes ℓ = Bool.true) ∧
    (v_f.containsBorrowShrRes ℓ = Bool.true → v.containsBorrowShrRes ℓ = Bool.true) := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => exact ⟨id, id⟩
  | sym _ _ _ _ => exact ⟨id, fun h => by simp [Val.containsBorrowShrRes] at h⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => exact ih
  | pair _ _ _ iha ihb =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true]
    exact ⟨fun hk => hk.imp iha.1 ihb.1, fun hf => hf.imp iha.2 ihb.2⟩

theorem SharedReborrowVal.containsSym_keep {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) {σ : SymId} :
    v_k.containsSym σ = Bool.true → v.containsSym σ = Bool.true := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ | sym _ _ _ _ => exact id
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => exact ih
  | pair _ _ _ iha ihb =>
    simp only [Val.containsSym, Bool.or_eq_true]
    exact fun hk => hk.imp iha ihb

theorem SharedReborrowVal.containsSym_fresh {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) {σ : SymId} :
    v_f.containsSym σ = Bool.true → v.containsSym σ = Bool.true ∨ Ω.FreshSym σ := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => exact fun hs => Or.inl hs
  | sym _ hfresh _ _ =>
    intro hs; simp only [Val.containsSym, beq_iff_eq] at hs; exact Or.inr (hs ▸ hfresh)
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => exact ih
  | pair _ _ _ iha ihb =>
    simp only [Val.containsSym, Bool.or_eq_true]
    rintro (ha | hb)
    · exact (iha ha).imp Or.inl id
    · exact (ihb hb).imp Or.inr id

theorem SharedReborrowVal.splits_mem {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits)
    {ℓ_a ℓ_r : Loan} (hm : (ℓ_a, ℓ_r) ∈ splits) :
    v.containsLoanShr ℓ_a = Bool.true ∧
    ((v_k.containsLoanShr ℓ_a = Bool.true ∧ v_f.containsLoanShr ℓ_r = Bool.true) ∨
     (v_k.containsLoanShr ℓ_r = Bool.true ∧ v_f.containsLoanShr ℓ_a = Bool.true)) := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ | sym _ _ _ _ => cases hm
  | left _ _ ih | right _ _ ih => exact ih hm
  | loanShr_keep _ ih =>
    obtain ⟨hv, hkf⟩ := ih hm
    refine ⟨by simp [Val.containsLoanShr, hv], ?_⟩
    rcases hkf with ⟨hk, hf⟩ | ⟨hk, hf⟩
    · exact Or.inl ⟨by simp [Val.containsLoanShr, hk], hf⟩
    · exact Or.inr ⟨by simp [Val.containsLoanShr, hk], hf⟩
  | loanShr_fresh _ ih =>
    obtain ⟨hv, hkf⟩ := ih hm
    refine ⟨by simp [Val.containsLoanShr, hv], ?_⟩
    rcases hkf with ⟨hk, hf⟩ | ⟨hk, hf⟩
    · exact Or.inl ⟨hk, by simp [Val.containsLoanShr, hf]⟩
    · exact Or.inr ⟨hk, by simp [Val.containsLoanShr, hf]⟩
  | pair _ _ _ iha ihb =>
    rcases List.mem_append.mp hm with hma | hmb
    · obtain ⟨hva, hkf⟩ := iha hma
      refine ⟨by simp [Val.containsLoanShr, hva], ?_⟩
      rcases hkf with ⟨hk, hf⟩ | ⟨hk, hf⟩
      · exact Or.inl ⟨by simp [Val.containsLoanShr, hk], by simp [Val.containsLoanShr, hf]⟩
      · exact Or.inr ⟨by simp [Val.containsLoanShr, hk], by simp [Val.containsLoanShr, hf]⟩
    · obtain ⟨hvb, hkf⟩ := ihb hmb
      refine ⟨by simp [Val.containsLoanShr, hvb], ?_⟩
      rcases hkf with ⟨hk, hf⟩ | ⟨hk, hf⟩
      · exact Or.inl ⟨by simp [Val.containsLoanShr, hk], by simp [Val.containsLoanShr, hf]⟩
      · exact Or.inr ⟨by simp [Val.containsLoanShr, hk], by simp [Val.containsLoanShr, hf]⟩
  | loanShr_split_keep _ ih =>
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq
      exact ⟨by simp [Val.containsLoanShr],
        Or.inl ⟨by simp [Val.containsLoanShr], by simp [Val.containsLoanShr]⟩⟩
    · obtain ⟨hv, hkf⟩ := ih hm'
      refine ⟨by simp [Val.containsLoanShr, hv], ?_⟩
      rcases hkf with ⟨hk, hf⟩ | ⟨hk, hf⟩
      · exact Or.inl ⟨by simp [Val.containsLoanShr, hk], by simp [Val.containsLoanShr, hf]⟩
      · exact Or.inr ⟨by simp [Val.containsLoanShr, hk], by simp [Val.containsLoanShr, hf]⟩
  | loanShr_split_fresh _ ih =>
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq
      exact ⟨by simp [Val.containsLoanShr],
        Or.inr ⟨by simp [Val.containsLoanShr], by simp [Val.containsLoanShr]⟩⟩
    · obtain ⟨hv, hkf⟩ := ih hm'
      refine ⟨by simp [Val.containsLoanShr, hv], ?_⟩
      rcases hkf with ⟨hk, hf⟩ | ⟨hk, hf⟩
      · exact Or.inl ⟨by simp [Val.containsLoanShr, hk], by simp [Val.containsLoanShr, hf]⟩
      · exact Or.inr ⟨by simp [Val.containsLoanShr, hk], by simp [Val.containsLoanShr, hf]⟩

theorem SharedReborrowVal.containsLoanShr_keep_or_fresh {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) (ℓ : Loan) :
    (v_k.containsLoanShr ℓ = Bool.true → v.containsLoanShr ℓ = Bool.true ∨ ∃ p ∈ splits, p.2 = ℓ) ∧
    (v_f.containsLoanShr ℓ = Bool.true → v.containsLoanShr ℓ = Bool.true ∨ ∃ p ∈ splits, p.2 = ℓ) := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => exact ⟨fun hc => Or.inl hc, fun hc => Or.inl hc⟩
  | sym _ _ _ _ => exact ⟨fun hc => Or.inl hc, fun hc => by simp [Val.containsLoanShr] at hc⟩
  | left _ _ ih | right _ _ ih => exact ih
  | pair _ _ _ iha ihb =>
    simp only [Val.containsLoanShr, Bool.or_eq_true]
    refine ⟨?_, ?_⟩
    · rintro (ha | hb)
      · exact (iha.1 ha).imp Or.inl (fun ⟨p, hp, h2⟩ => ⟨p, List.mem_append_left _ hp, h2⟩)
      · exact (ihb.1 hb).imp Or.inr (fun ⟨p, hp, h2⟩ => ⟨p, List.mem_append_right _ hp, h2⟩)
    · rintro (ha | hb)
      · exact (iha.2 ha).imp Or.inl (fun ⟨p, hp, h2⟩ => ⟨p, List.mem_append_left _ hp, h2⟩)
      · exact (ihb.2 hb).imp Or.inr (fun ⟨p, hp, h2⟩ => ⟨p, List.mem_append_right _ hp, h2⟩)
  | @loanShr_keep ℓ₀ _ _ _ _ _ ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_true]
    refine ⟨?_, fun hf => (ih.2 hf).imp Or.inr id⟩
    rintro (h0 | hm)
    · exact Or.inl (Or.inl h0)
    · exact (ih.1 hm).imp Or.inr id
  | @loanShr_fresh ℓ₀ _ _ _ _ _ ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_true]
    refine ⟨fun hk => (ih.1 hk).imp Or.inr id, ?_⟩
    rintro (h0 | hm)
    · exact Or.inl (Or.inl h0)
    · exact (ih.2 hm).imp Or.inr id
  | @loanShr_split_keep ℓ_a ℓ_r _ _ _ _ _ ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq]
    refine ⟨?_, ?_⟩
    · rintro (rfl | hk)
      · exact Or.inl (Or.inl rfl)
      · exact (ih.1 hk).imp Or.inr (fun ⟨p, hp, h2⟩ => ⟨p, .tail _ hp, h2⟩)
    · rintro (rfl | hf)
      · exact Or.inr ⟨(ℓ_a, ℓ), .head _, rfl⟩
      · exact (ih.2 hf).imp Or.inr (fun ⟨p, hp, h2⟩ => ⟨p, .tail _ hp, h2⟩)
  | @loanShr_split_fresh ℓ_a ℓ_r _ _ _ _ _ ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq]
    refine ⟨?_, ?_⟩
    · rintro (rfl | hk)
      · exact Or.inr ⟨(ℓ_a, ℓ), .head _, rfl⟩
      · exact (ih.1 hk).imp Or.inr (fun ⟨p, hp, h2⟩ => ⟨p, .tail _ hp, h2⟩)
    · rintro (rfl | hf)
      · exact Or.inl (Or.inl rfl)
      · exact (ih.2 hf).imp Or.inr (fun ⟨p, hp, h2⟩ => ⟨p, .tail _ hp, h2⟩)

theorem State.abs_map_regions_of_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.regions = Ω.abs.map RegionAbs.regions := by
  induction h generalizing w Ω' with
  | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    cases hA : Ω.findAbs? absId with
    | none => simp [hA] at hupd
    | some A₀ =>
      simp only [hA] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd; subst hupd
      simp only [State.updateAbsVals, List.map_map]
      refine List.map_congr_left (fun A _ => ?_)
      dsimp only [Function.comp_def]; split <;> rfl
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;>
      (split at hupd <;> try contradiction) <;> exact ih hupd

theorem State.abs_length_of_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') : Ω'.abs.length = Ω.abs.length := by
  have hmap := State.abs_map_regions_of_update hupd
  simpa using congrArg List.length hmap

theorem RewriteBorrowShr.abs_length {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) : Ω₂.abs.length = Ω₁.abs.length := by
  induction hrew with
  | refl => rfl
  | step _ _ hupd _ ih => exact (State.abs_length_of_update hupd).trans ih

theorem RewriteBorrowShrRes.abs_length {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) : Ω₂.abs.length = Ω₁.abs.length := by
  induction hrew with
  | refl => rfl
  | stepShr _ _ hupd _ ih | stepRes _ _ hupd _ ih =>
    exact (State.abs_length_of_update hupd).trans ih

theorem RewriteBorrowShrList.abs_length {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) : Ω₂.abs.length = Ω₁.abs.length := by
  induction hrew with
  | nil => rfl
  | cons hstep _ ih => exact ih.trans (RewriteBorrowShr.abs_length hstep)

theorem RewriteBorrowShr.preserves_noLoanShr {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hno : ¬ Ω₁.containsLoanShr ℓ) :
    ¬ Ω₂.containsLoanShr ℓ := by
  induction hrew with
  | refl => exact hno
  | step _ _ hupd _ ih => exact State.not_containsLoanShr_of_update_any hupd ih rfl

theorem RewriteBorrowShrRes.preserves_noLoanShr {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hno : ¬ Ω₁.containsLoanShr ℓ) :
    ¬ Ω₂.containsLoanShr ℓ := by
  induction hrew with
  | refl => exact hno
  | stepShr _ _ hupd _ ih | stepRes _ _ hupd _ ih =>
    exact State.not_containsLoanShr_of_update_any hupd ih rfl

theorem RewriteBorrowShrList.preserves_noLoanShr {splits : List (Loan × Loan)} {ℓ : Loan}
    {Ω₁ Ω₂ : State} (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hno : ¬ Ω₁.containsLoanShr ℓ) :
    ¬ Ω₂.containsLoanShr ℓ := by
  induction hrew with
  | nil => exact hno
  | cons hstep _ ih => exact ih (RewriteBorrowShr.preserves_noLoanShr hstep hno)

theorem RewriteBorrowShrList.preserves_noLoanMut {splits : List (Loan × Loan)} {ℓ : Loan}
    {Ω₁ Ω₂ : State} (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hno : ¬ Ω₁.containsLoanMut ℓ) :
    ¬ Ω₂.containsLoanMut ℓ := by
  induction hrew with
  | nil => exact hno
  | cons hstep _ ih => exact ih (RewriteBorrowShr.preserves_noLoanMut hstep hno)

theorem RewriteBorrowShr.containsSym_imp {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) {σ : SymId} (hsym : Ω₂.containsSym σ) :
    Ω₁.containsSym σ := by
  induction hrew with
  | refl => exact hsym
  | step _ _ hupd _ ih =>
    rcases EnvState.containsSym_of_update hupd hsym with hw | hprev
    · simp [Val.containsSym] at hw
    · exact ih hprev

theorem RewriteBorrowShrRes.containsSym_imp {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) {σ : SymId} (hsym : Ω₂.containsSym σ) :
    Ω₁.containsSym σ := by
  induction hrew with
  | refl => exact hsym
  | stepShr _ _ hupd _ ih | stepRes _ _ hupd _ ih =>
    rcases EnvState.containsSym_of_update hupd hsym with hw | hprev
    · simp [Val.containsSym] at hw
    · exact ih hprev

theorem RewriteBorrowShrList.containsSym_imp {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) {σ : SymId} (hsym : Ω₂.containsSym σ) :
    Ω₁.containsSym σ := by
  induction hrew with
  | nil => exact hsym
  | cons hstep _ ih => exact RewriteBorrowShr.containsSym_imp hstep (ih hsym)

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

theorem ReleaseAbsValsHLLC.containsSym_mono {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {σ : SymId}
    (hsym : Ω.containsSym σ) : Ω'.containsSym σ := by
  rcases hsym with ⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩
  · cases id with
    | var x => exact Or.inl ⟨.var x, v, (ReleaseAbsValsHLLC.var_eq hrel x).symm ▸ hid, hvs⟩
    | unnamed u => exact Or.inl ⟨.unnamed u, v, ReleaseAbsValsHLLC.unnamed_preserved hrel hid, hvs⟩
  · exact Or.inr ⟨A, (ReleaseAbsValsHLLC.abs_eq hrel).symm ▸ hA, hAs⟩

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

theorem ReleaseAbsValsHLLC.nodup_unnamed {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) :
    (pairs.map Prod.fst ++ shrPairs.map Prod.fst).Nodup :=
  (ReleaseAbsValsHLLC.props hrel).1

theorem ReleaseAbsValsHLLC.nodup_syms {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) :
    (pairs.map (fun p => p.2.1)).Nodup :=
  (ReleaseAbsValsHLLC.props hrel).2.1

theorem ReleaseAbsValsHLLC.fresh_pairs {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) :
    ∀ p ∈ pairs, Ω (.unnamed p.1) = none ∧ Ω.FreshSym p.2.1 ∧
      ∃ ℓ, Ω' (.unnamed p.1) = some (.borrowMut ℓ (.sym p.2.1 p.2.2)) :=
  (ReleaseAbsValsHLLC.props hrel).2.2.1

theorem ReleaseAbsValsHLLC.fresh_shrPairs {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) :
    ∀ q ∈ shrPairs, Ω (.unnamed q.1) = none ∧
      Ω' (.unnamed q.1) = some (.borrowShr q.2.1 q.2.2) :=
  (ReleaseAbsValsHLLC.props hrel).2.2.2

theorem ReleaseAbsValsHLLC.freshAbsId {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {absId : AbsId}
    (hf : Ω.FreshAbsId absId) : Ω'.FreshAbsId absId := by
  intro ⟨A, hA, hid⟩
  rw [ReleaseAbsValsHLLC.abs_eq hrel] at hA
  exact hf ⟨A, hA, hid⟩

theorem ReleaseAbsValsHLLC.containsSym_imp {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {σ : SymId}
    (hsym : Ω'.containsSym σ) :
    Ω.containsSym σ ∨ ∃ p ∈ pairs, p.2.1 = σ := by
  induction hrel with
  | nil => exact Or.inl hsym
  | plain _ _ ih => exact ih hsym
  | @sharedBorrow Ω₀ _ ℓ τ _ u₀ _ _ _ _ ih =>
    rcases ih hsym with (⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩) | ⟨p, hp, rfl⟩
    · by_cases heq : id = .unnamed u₀
      · subst heq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid
        subst hid; simp [Val.containsSym] at hvs
      · exact Or.inl (Or.inl ⟨id, v, by simpa [State.set_apply, heq] using hid, hvs⟩)
    · exact Or.inl (Or.inr ⟨A, by simpa [State.set_abs] using hA, hAs⟩)
    · exact Or.inr ⟨p, hp, rfl⟩
  | @mutBorrow Ω₀ _ ℓ _ _ u₀ σ₀ τ₀ _ _ _ _ _ _ _ _ ih =>
    rcases ih hsym with (⟨id, v, hid, hvs⟩ | ⟨A, hA, hAs⟩) | ⟨p, hp, rfl⟩
    · by_cases heq : id = .unnamed u₀
      · subst heq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid
        subst hid; simp only [Val.containsSym, beq_iff_eq] at hvs
        exact Or.inr ⟨(u₀, σ₀, τ₀), List.mem_cons_self, hvs.symm⟩
      · exact Or.inl (Or.inl ⟨id, v, by simpa [State.set_apply, heq] using hid, hvs⟩)
    · exact Or.inl (Or.inr ⟨A, by simpa [State.set_abs] using hA, hAs⟩)
    · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, rfl⟩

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

theorem ToAbs.containsSym_imp {v : Val} {As : List RegionAbs} (h : ToAbs v As) {σ : SymId} :
    ∀ A ∈ As, A.containsSym σ → v.containsSym σ = true := by
  intro A hA hAs
  exact ToAbs.any_imp h (Val.containsSym σ)
    (by simp [Val.containsSym]) (by simp [Val.containsSym])
    (by intro _ _ h; simp [Val.containsSym, h]) (by intro _ _ h; simp [Val.containsSym, h])
    (by intro _ _ _ h; simp [Val.containsSym] at h) (by simp [Val.containsSym])
    A hA (by simpa [RegionAbs.containsSym] using hAs)

theorem ToAbs.containsLoan_imp {v : Val} {As : List RegionAbs} (h : ToAbs v As) {ℓ : Loan} :
    ∀ A ∈ As, A.containsLoan ℓ → v.containsLoan ℓ = true := by
  intro A hA hAl
  exact ToAbs.any_imp h (Val.containsLoan ℓ)
    (by simp [Val.containsLoan]) (by simp [Val.containsLoan])
    (by intro _ _ h; simp [Val.containsLoan, h]) (by intro _ _ h; simp [Val.containsLoan, h])
    (by intro _ _ _ h; simp [Val.containsLoan] at h ⊢; exact Or.inl h) (by intro _ _ h; simp [Val.containsLoan, h])
    A hA (by simpa [RegionAbs.containsLoan] using hAl)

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

theorem MergeAbs.containsSym_imp {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) {σ : SymId}
    (hA : A.containsSym σ) : A₀.containsSym σ ∨ A₁.containsSym σ := by
  simpa [RegionAbs.containsSym] using MergeAbs.any_imp h (Val.containsSym σ) (by
    simpa [RegionAbs.containsSym] using hA)

theorem MergeAbs.containsLoan_imp {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) {ℓ : Loan}
    (hA : A.containsLoan ℓ) : A₀.containsLoan ℓ ∨ A₁.containsLoan ℓ := by
  simpa [RegionAbs.containsLoan] using MergeAbs.any_imp h (Val.containsLoan ℓ) (by
    simpa [RegionAbs.containsLoan] using hA)

theorem MergeAbs.containsLoanMut_imp {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) {ℓ : Loan}
    (hA : A.containsLoanMut ℓ) : A₀.containsLoanMut ℓ ∨ A₁.containsLoanMut ℓ := by
  simpa [RegionAbs.containsLoanMut] using MergeAbs.any_imp h (Val.containsLoanMut ℓ) (by
    simpa [RegionAbs.containsLoanMut] using hA)

theorem MergeAbs.containsLoanShr_imp {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) {ℓ : Loan}
    (hA : A.containsLoanShr ℓ) : A₀.containsLoanShr ℓ ∨ A₁.containsLoanShr ℓ := by
  simpa [RegionAbs.containsLoanShr] using MergeAbs.any_imp h (Val.containsLoanShr ℓ) (by
    simpa [RegionAbs.containsLoanShr] using hA)

theorem State.abs_map_absId_of_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  induction h generalizing w Ω' with
  | id _ => simp [State.update] at hupd; subst hupd; rfl
  | abs id₀ _ =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    simp only [State.updateAbsVals, List.map_map, Function.comp_def]
    simp only [List.map_eq_map_iff]
    intro a _; split <;> rfl
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;>
      (split at hupd <;> try contradiction) <;> exact ih hupd

theorem State.absIds_nodup_pushAbs {Ω : State} (hnd : (Ω.abs.map RegionAbs.absId).Nodup)
    {A : RegionAbs} (hfresh : Ω.FreshAbsId A.absId) :
    ((Ω.pushAbs A).abs.map RegionAbs.absId).Nodup := by
  simp only [State.pushAbs, List.map_append, List.map_singleton, List.nodup_append,
    List.mem_singleton, ne_eq]
  refine ⟨hnd, by simp, fun id hmem b hb hid => ?_⟩
  subst hb; subst hid
  obtain ⟨B, hB, heq⟩ := List.mem_map.mp hmem
  exact hfresh ⟨B, hB, heq⟩

theorem State.absIds_nodup_pushAbsList {Ω : State} (hnd : (Ω.abs.map RegionAbs.absId).Nodup)
    {As : List RegionAbs} (hAs : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ A ∈ As, Ω.FreshAbsId A.absId) :
    ((Ω.pushAbsList As).abs.map RegionAbs.absId).Nodup := by
  simp only [State.pushAbsList, List.map_append, List.nodup_append, ne_eq]
  refine ⟨hnd, hAs, fun id hm₁ id₂ hm₂ hEq => ?_⟩
  subst hEq
  obtain ⟨A, hA, hidA⟩ := List.mem_map.mp hm₁
  obtain ⟨B, hB, hidB⟩ := List.mem_map.mp hm₂
  exact hfresh B hB ⟨A, hA, hidA.trans hidB.symm⟩

theorem State.absIds_nodup_removeAbs {Ω : State} (hnd : (Ω.abs.map RegionAbs.absId).Nodup)
    (id : AbsId) :
    ((Ω.removeAbs id).abs.map RegionAbs.absId).Nodup :=
  (List.filter_sublist.map RegionAbs.absId).nodup hnd

theorem State.absIds_nodup_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) (hupd : Ω.update h w = some Ω') :
    (Ω'.abs.map RegionAbs.absId).Nodup := by
  rw [State.abs_map_absId_of_update hupd]; exact hnd

private theorem Val.containsLoan_of_update {v w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hupd : v.update vh w = some v') (hcon : v'.containsLoan ℓ = true) :
    v.containsLoan ℓ = true ∨ w.containsLoan ℓ = true := by
  induction vh generalizing w v' with
  | here => simp [Val.update] at hupd; subst hupd; exact Or.inr hcon
  | step vh δ ih =>
    cases δ <;> simp only [Val.update] at hupd <;> split at hupd <;> try contradiction
    · rcases ih hupd hcon with hv | hpw
      · exact Or.inl hv
      · simp only [Val.containsLoan, Bool.or_eq_true] at hpw
        rcases hpw with hw | hv₁
        · exact Or.inr hw
        · exact Or.inl (Val.containsLoan_of_lookup ‹_› (by simp [Val.containsLoan, hv₁]))
    · rcases ih hupd hcon with hv | hpw
      · exact Or.inl hv
      · simp only [Val.containsLoan, Bool.or_eq_true] at hpw
        rcases hpw with hv₀ | hw
        · exact Or.inl (Val.containsLoan_of_lookup ‹_› (by simp [Val.containsLoan, hv₀]))
        · exact Or.inr hw
    · rcases ih hupd hcon with hv | hpw
      · exact Or.inl hv
      · exact Or.inr (by simpa [Val.containsLoan] using hpw)
    · rcases ih hupd hcon with hv | hpw
      · exact Or.inl hv
      · exact Or.inr (by simpa [Val.containsLoan] using hpw)
    · rcases ih hupd hcon with hv | hpw
      · exact Or.inl hv
      · simp only [Val.containsLoan, Bool.or_eq_true] at hpw
        rcases hpw with hℓ | hw
        · exact Or.inl (Val.containsLoan_of_lookup ‹_› (by simp [Val.containsLoan, hℓ]))
        · exact Or.inr hw
    · rcases ih hupd hcon with hv | hpw
      · exact Or.inl hv
      · simp only [Val.containsLoan, Bool.or_eq_true] at hpw
        rcases hpw with hℓ | hw
        · exact Or.inl (Val.containsLoan_of_lookup ‹_› (by simp [Val.containsLoan, hℓ]))
        · exact Or.inr hw

theorem State.FreshLoan.set {Ω : State} {ℓ : Loan} (hfresh : Ω.FreshLoan ℓ)
    (id : Ident) {w : Val} (hw : w.containsLoan ℓ = false) :
    (Ω.set id w).FreshLoan ℓ := by
  rintro (⟨id', v', hget, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hget
    split at hget
    · cases hget; rw [hw] at hcon; contradiction
    · exact hfresh (Or.inl ⟨id', v', hget, hcon⟩)
  · exact hfresh (Or.inr ⟨A, by simpa [State.set_abs] using hA, hcon⟩)

theorem State.FreshLoan.update_any {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hfresh : Ω.FreshLoan ℓ) (hw : w.containsLoan ℓ = false) :
    Ω'.FreshLoan ℓ := by
  rcases State.update_eq_root_cases hupd with ⟨i, _, _, rfl⟩ | ⟨v_r, v_r', hlook, hvupd, hrupd⟩
  · exact State.FreshLoan.set hfresh i hw
  · have hvr : v_r.containsLoan ℓ = false := State.FreshLoan.containsLoan_false_of_lookup hfresh hlook
    have hvr' : v_r'.containsLoan ℓ = false := by
      cases hbv : v_r'.containsLoan ℓ with
      | false => rfl
      | true =>
        rcases Val.containsLoan_of_update hvupd hbv with h₁ | h₂
        · rw [hvr] at h₁; contradiction
        · rw [hw] at h₂; contradiction
    cases hr : h.root with
    | id i =>
      rw [hr] at hrupd; simp [Hole.ofRoot, State.update] at hrupd; subst hrupd
      exact State.FreshLoan.set hfresh i hvr'
    | abs id₀ idx =>
      rw [hr] at hrupd; simp only [Hole.ofRoot, State.update] at hrupd
      cases hfind : Ω.findAbs? id₀ with
      | none => simp [hfind] at hrupd
      | some A =>
        simp only [hfind] at hrupd; split at hrupd <;> try contradiction
        simp only [Option.some.injEq] at hrupd; subst hrupd
        rintro (⟨id', v', hget, hcon⟩ | ⟨B', hB', hcon⟩)
        · exact hfresh (Or.inl ⟨id', v', hget, hcon⟩)
        · simp only [State.updateAbsVals, List.mem_map] at hB'
          obtain ⟨B, hB, rfl⟩ := hB'
          split at hcon
          · simp only [RegionAbs.containsLoan, List.any_eq_true] at hcon
            obtain ⟨u, hu, hucon⟩ := hcon
            rcases List.mem_or_eq_of_mem_set hu with huA | rfl
            · have hfA := State.FreshLoan.containsLoan_false_of_mem_abs hfresh (List.mem_of_find?_eq_some hfind) huA
              rw [hfA] at hucon; contradiction
            · rw [hvr'] at hucon; contradiction
          · exact hfresh (Or.inr ⟨B, hB, hcon⟩)

theorem State.FreshLoan.removeAbs {Ω : State} {ℓ : Loan} (hfresh : Ω.FreshLoan ℓ)
    (absId : AbsId) : (Ω.removeAbs absId).FreshLoan ℓ := by
  rintro (⟨id', v', hget, hcon⟩ | ⟨A, hA, hcon⟩)
  · exact hfresh (Or.inl ⟨id', v', hget, hcon⟩)
  · exact hfresh (Or.inr ⟨A, (List.mem_filter.mp hA).1, hcon⟩)

theorem ReleaseAbsValsHLLC.freshLoan {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {ℓ : Loan}
    (hf : Ω.FreshLoan ℓ) (hvs : ∀ v ∈ vs, v.containsLoan ℓ = false) :
    Ω'.FreshLoan ℓ := by
  induction hrel with
  | nil => exact hf
  | plain _ _ ih => exact ih hf fun v hv => hvs v (List.mem_cons_of_mem _ hv)
  | @sharedBorrow _ _ ℓ₀ τ _ _ _ _ _ _ ih =>
    have h0 : (Val.borrowShr ℓ₀ τ).containsLoan ℓ = false := hvs _ List.mem_cons_self
    exact ih (State.FreshLoan.set hf _ h0) fun v hv => hvs v (List.mem_cons_of_mem _ hv)
  | @mutBorrow _ _ ℓ₀ v' _ _ σ τ _ _ _ _ _ _ _ _ ih =>
    have h0 : (Val.borrowMut ℓ₀ v').containsLoan ℓ = false := hvs _ List.mem_cons_self
    have h1 : (Val.borrowMut ℓ₀ (.sym σ τ)).containsLoan ℓ = false := by
      simp [Val.containsLoan] at h0 ⊢; exact h0.1
    exact ih (State.FreshLoan.set hf _ h1) fun v hv => hvs v (List.mem_cons_of_mem _ hv)

theorem ReorgHLLCM.freshAbsId {m : SymMode} {Ω Ω' : State} {k k' : HLLC.Expr}
    (hreorg : ReorgHLLCM m Ω Ω' k k') {absId : AbsId}
    (hf : Ω.FreshAbsId absId) : Ω'.FreshAbsId absId := by
  induction hreorg with
  | endMutBorrow _ _ _ _ _ hupd₁ hupd₂ =>
    exact State.freshAbsId_of_update (State.freshAbsId_of_update hf hupd₁) hupd₂
  | endSharedReservedBorrow _ _ _ _ _ hupd | endSharedLoan _ _ hupd =>
    exact State.freshAbsId_of_update hf hupd
  | activateReserved _ _ _ _ _ _ _ _ _ hupd₁ hupd₂ =>
    exact State.freshAbsId_of_update (State.freshAbsId_of_update hf hupd₁) hupd₂
  | expandPair _ _ _ _ _ hupd => exact State.freshAbsId_of_update hf hupd
  | endAbstraction _ _ hrel =>
    refine ReleaseAbsValsHLLC.freshAbsId hrel ?_
    intro ⟨B, hB, hid⟩; exact hf ⟨B, (List.mem_filter.mp hB).1, hid⟩
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hf)
  | none => exact hf

theorem ReorgHLLCM.absIds_nodup {m : SymMode} {Ω Ω' : State} {k k' : HLLC.Expr}
    (hreorg : ReorgHLLCM m Ω Ω' k k')
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) :
    (Ω'.abs.map RegionAbs.absId).Nodup := by
  induction hreorg with
  | endMutBorrow _ _ _ _ _ hupd₁ hupd₂ =>
    exact State.absIds_nodup_update (State.absIds_nodup_update hnd hupd₁) hupd₂
  | endSharedReservedBorrow _ _ _ _ _ hupd | endSharedLoan _ _ hupd =>
    exact State.absIds_nodup_update hnd hupd
  | activateReserved _ _ _ _ _ _ _ _ _ hupd₁ hupd₂ =>
    exact State.absIds_nodup_update (State.absIds_nodup_update hnd hupd₁) hupd₂
  | expandPair _ _ _ _ _ hupd => exact State.absIds_nodup_update hnd hupd
  | endAbstraction _ _ hrel =>
    rw [ReleaseAbsValsHLLC.abs_eq hrel]; exact State.absIds_nodup_removeAbs hnd _
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hnd)
  | none => exact hnd

theorem ReorgHLLCM.freshLoan {m : SymMode} {Ω Ω' : State} {k k' : HLLC.Expr}
    (hreorg : ReorgHLLCM m Ω Ω' k k') {ℓ : Loan}
    (hf : Ω.FreshLoan ℓ) : Ω'.FreshLoan ℓ := by
  induction hreorg with
  | endMutBorrow _ hbor _ _ _ hupd₁ hupd₂ =>
    have hv := State.FreshLoan.containsLoan_false_of_lookup hf hbor
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hv
    exact State.FreshLoan.update_any hupd₂ (State.FreshLoan.update_any hupd₁ hf rfl) hv.2
  | endSharedReservedBorrow _ _ _ _ _ hupd =>
    exact State.FreshLoan.update_any hupd hf rfl
  | endSharedLoan hlook _ hupd =>
    have hv := State.FreshLoan.containsLoan_false_of_lookup hf hlook
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hv
    exact State.FreshLoan.update_any hupd hf hv.2
  | @activateReserved _ _ _ _ _ _ _ ℓ₀ τ _ v _ hloan _ _ _ _ _ _ _ _ hupd₁ hupd₂ =>
    have hlo := State.FreshLoan.containsLoan_false_of_lookup hf hloan
    simp [Val.containsLoan] at hlo
    have hbm : (Val.borrowMut ℓ₀ v).containsLoan ℓ = false := by simp [Val.containsLoan, hlo.1, hlo.2]
    have hlm : (Val.loanMut ℓ₀ τ).containsLoan ℓ = false := by simp [Val.containsLoan, hlo.1]
    exact State.FreshLoan.update_any hupd₂ (State.FreshLoan.update_any hupd₁ hf hbm) hlm
  | expandPair _ _ _ _ _ hupd => exact State.FreshLoan.update_any hupd hf rfl
  | endAbstraction _ hA hrel =>
    refine ReleaseAbsValsHLLC.freshLoan hrel (State.FreshLoan.removeAbs hf _) ?_
    intro w hw; exact State.FreshLoan.containsLoan_false_of_mem_abs hf (List.mem_of_find?_eq_some hA) hw
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hf)
  | none => exact hf

theorem ReorgHLLCM.not_containsLoanMut_of_freshLoan {m : SymMode} {Ω Ω' : State}
    {k k' : HLLC.Expr} (hreorg : ReorgHLLCM m Ω Ω' k k') {ℓ : Loan}
    (hf : Ω.FreshLoan ℓ) : ¬ Ω'.containsLoanMut ℓ :=
  fun hcm => ReorgHLLCM.freshLoan hreorg hf (State.containsLoan_of_containsLoanMut hcm)

/-! ## 4. `SymEvalContHLLC`, `SymEvalLoopContHLLC`, and `SymEvalStmtHLLC` Pure Branch Bridges -/

private theorem shift_branch_append {α β : Type _} {S₁ S_pre S_rest : List α} {K₁ K_pre K_rest : List β}
    (hlen : S_pre.length = K_pre.length)
    (hmap : ∀ l (hl : l < S₁.length) (hl_k : l < K₁.length),
      ∃ m, ∃ hm : m < S_rest.length, ∃ hm_k : m < K_rest.length, S_rest[m] = S₁[l] ∧ K_rest[m] = K₁[l]) :
    ∀ l (hl : l < S₁.length) (hl_k : l < K₁.length),
      ∃ m, ∃ hm : m < (S_pre ++ S_rest).length, ∃ hm_k : m < (K_pre ++ K_rest).length,
        (S_pre ++ S_rest)[m] = S₁[l] ∧ (K_pre ++ K_rest)[m] = K₁[l] := by
  intro l hl hl_k
  obtain ⟨m, hm, hm_k, hS, hK⟩ := hmap l hl hl_k
  refine ⟨S_pre.length + m, by simp; omega, by simp; omega, ?_, ?_⟩
  · simpa [List.getElem_append_right (Nat.le_add_right S_pre.length m)] using hS
  · simpa [hlen, List.getElem_append_right (Nat.le_add_right K_pre.length m)] using hK

private theorem shift_branch_cons {α β : Type _} (hd_S : α) (hd_K : β)
    {S₁ S_rest : List α} {K₁ K_rest : List β}
    (hmap : ∀ l (hl : l < S₁.length) (hl_k : l < K₁.length),
      ∃ m, ∃ hm : m < S_rest.length, ∃ hm_k : m < K_rest.length, S_rest[m] = S₁[l] ∧ K_rest[m] = K₁[l]) :
    ∀ l (hl : l < S₁.length) (hl_k : l < K₁.length),
      ∃ m, ∃ hm : m < (hd_S :: S_rest).length, ∃ hm_k : m < (hd_K :: K_rest).length,
        (hd_S :: S_rest)[m] = S₁[l] ∧ (hd_K :: K_rest)[m] = K₁[l] := by
  intro l hl hl_k
  obtain ⟨m, hm, hm_k, hS, hK⟩ := hmap l hl hl_k
  exact ⟨m + 1, by simp; omega, by simp; omega, hS, hK⟩

theorem SymEvalContHLLC.fwd_index {prog : Prog} {prog_hllc : HLLC.Prog}
    {S₀ : List (Outcome × State)} {s₁ : Stmt}
    {S : List (Outcome × State)} {K K₀ : List HLLC.Expr}
    (hcont : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀)
    {j : Nat} (hj : j < S₀.length) (hj_k : j < K₀.length) :
    (S₀[j].1 = .unit ∧ ∃ S₁ K₁,
      SymEvalStmtHLLC prog prog_hllc S₀[j].2 s₁ S₁ K₁ K₀[j] ∧
      ∀ l (hl : l < S₁.length) (hl_k : l < K₁.length),
        ∃ i, ∃ hi : i < S.length, ∃ hi_k : i < K.length, S[i] = S₁[l] ∧ K[i] = K₁[l]) ∨
    (S₀[j].1 ≠ .unit ∧
      ∃ i, ∃ hi : i < S.length, ∃ hi_k : i < K.length, S[i] = S₀[j] ∧ K[i] = K₀[j]) := by
  induction S₀ generalizing s₁ S K K₀ j with
  | nil => simp at hj
  | cons hd rest ih =>
    cases hcont with
    | @consUnit _ _ S₁ S_rest _ K₁ K_rest _ _ heval₁ hrest =>
      have hlen₁ := SymEvalStmtHLLC.length_eq heval₁
      cases j with
      | zero =>
        refine Or.inl ⟨rfl, S₁, K₁, heval₁, fun l hl hl_k => ?_⟩
        refine ⟨l, by simp; omega, by simp; omega, ?_, ?_⟩
        · simp [List.getElem_append_left hl]
        · simp [List.getElem_append_left hl_k]
      | succ j' =>
        rcases ih hrest (by simp at hj; omega) (by simp at hj_k; omega) with
          ⟨hunit, S₁', K₁', heval', hmap⟩ | ⟨hne, i, hi, hi_k, hS, hK⟩
        · exact Or.inl ⟨hunit, S₁', K₁', heval', shift_branch_append hlen₁ hmap⟩
        · refine Or.inr ⟨hne, S₁.length + i, by simp; omega, by simp; omega, ?_, ?_⟩
          · simpa [List.getElem_append_right (Nat.le_add_right S₁.length i)] using hS
          · simpa [hlen₁, List.getElem_append_right (Nat.le_add_right K₁.length i)] using hK
    | consNonUnit hne hrest =>
      cases j with
      | zero =>
        exact Or.inr ⟨hne, 0, by simp, by simp, rfl, rfl⟩
      | succ j' =>
        rcases ih hrest (by simp at hj; omega) (by simp at hj_k; omega) with
          ⟨hunit, S₁', K₁', heval', hmap⟩ | ⟨hne', i, hi, hi_k, hS, hK⟩
        · refine Or.inl ⟨hunit, S₁', K₁', heval', shift_branch_cons _ _ hmap⟩
        · exact Or.inr ⟨hne', i + 1, by simp; omega, by simp; omega, hS, hK⟩

theorem SymEvalContHLLC.index_cases {prog : Prog} {prog_hllc : HLLC.Prog}
    {S₀ : List (Outcome × State)} {s₁ : Stmt}
    {S : List (Outcome × State)} {K K₀ : List HLLC.Expr}
    (hcont : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀)
    {i : Nat} (hi : i < S.length) (hi_k : i < K.length) :
    (∃ j, ∃ hj : j < S₀.length, ∃ hj_k : j < K₀.length,
      S₀[j].1 = .unit ∧ ∃ S₁ K₁,
        SymEvalStmtHLLC prog prog_hllc S₀[j].2 s₁ S₁ K₁ K₀[j] ∧
        (∃ l, ∃ hl : l < S₁.length, ∃ hl_k : l < K₁.length, S[i] = S₁[l] ∧ K[i] = K₁[l]) ∧
        (∀ l, ∀ hl : l < S₁.length, ∀ hl_k : l < K₁.length,
          ∃ m, ∃ hm : m < S.length, ∃ hm_k : m < K.length, S[m] = S₁[l] ∧ K[m] = K₁[l])) ∨
    (∃ j, ∃ hj : j < S₀.length, ∃ hj_k : j < K₀.length,
      S₀[j].1 ≠ .unit ∧ S[i] = S₀[j] ∧ K[i] = K₀[j]) := by
  induction S₀ generalizing s₁ S K K₀ i with
  | nil => cases hcont; simp at hi
  | cons hd rest ih =>
    cases hcont with
    | @consUnit _ _ S₁ S_rest _ K₁ K_rest _ _ heval₁ hrest =>
      have hlen₁ := SymEvalStmtHLLC.length_eq heval₁
      by_cases hlt : i < S₁.length
      · refine Or.inl ⟨0, by simp, by simp, rfl, S₁, K₁, heval₁, ?_, ?_⟩
        · refine ⟨i, hlt, by omega, ?_, ?_⟩
          · simp [List.getElem_append_left hlt]
          · simp [List.getElem_append_left (by omega : i < K₁.length)]
        · intro l hl hl_k
          refine ⟨l, by simp; omega, by simp; omega, ?_, ?_⟩
          · simp [List.getElem_append_left hl]
          · simp [List.getElem_append_left hl_k]
      · have hi' : i - S₁.length < S_rest.length := by simp at hi; omega
        have hi_k' : i - K₁.length < K_rest.length := by simp at hi_k; omega
        have hsub : i - S₁.length = i - K₁.length := by simp [hlen₁]
        rcases ih hrest hi' (hsub ▸ hi_k') with
          ⟨j, hj, hj_k, hunit, S₁', K₁', heval', ⟨l, hl, hl_k, hSi, hKi⟩, hmap⟩ |
          ⟨j, hj, hj_k, hne, hSi, hKi⟩
        · refine Or.inl ⟨j + 1, by simp; omega, by simp; omega, hunit, S₁', K₁', heval', ?_, ?_⟩
          · refine ⟨l, hl, hl_k, ?_, ?_⟩
            · simpa [List.getElem_append_right (Nat.le_of_not_lt hlt)] using hSi
            · simpa [hlen₁, List.getElem_append_right (Nat.le_of_not_lt (by omega : ¬ i < K₁.length))] using hKi
          · exact shift_branch_append hlen₁ hmap
        · refine Or.inr ⟨j + 1, by simp; omega, by simp; omega, hne, ?_, ?_⟩
          · simpa [List.getElem_append_right (Nat.le_of_not_lt hlt)] using hSi
          · simpa [hlen₁, List.getElem_append_right (Nat.le_of_not_lt (by omega : ¬ i < K₁.length))] using hKi
    | consNonUnit hne hrest =>
      cases i with
      | zero => exact Or.inr ⟨0, by simp, by simp, hne, rfl, rfl⟩
      | succ i' =>
        rcases ih hrest (by simp at hi; omega) (by simp at hi_k; omega) with
          ⟨j, hj, hj_k, hunit, S₁', K₁', heval', hmem, hmap⟩ |
          ⟨j, hj, hj_k, hne', hSi, hKi⟩
        · refine Or.inl ⟨j + 1, by simp; omega, by simp; omega, hunit, S₁', K₁', heval', hmem,
            shift_branch_cons _ _ hmap⟩
        · exact Or.inr ⟨j + 1, by simp; omega, by simp; omega, hne', hSi, hKi⟩

private theorem loopFwd_shift_append {prog : Prog} {prog_hllc : HLLC.Prog}
    {s : Stmt} {r_o : Outcome} {Ω_o : State} {k_o : HLLC.Expr}
    {S_pre S_rest : List (Outcome × State)} {K_pre K_rest : List HLLC.Expr}
    (hlen : S_pre.length = K_pre.length)
    (h : (r_o = .brk 0 ∧ ∃ i, ∃ hi : i < S_rest.length, ∃ hi_k : i < K_rest.length,
          S_rest[i] = (.unit, Ω_o) ∧ K_rest[i] = k_o) ∨
        (∃ n, r_o = .brk (n + 1) ∧ ∃ i, ∃ hi : i < S_rest.length, ∃ hi_k : i < K_rest.length,
          S_rest[i] = (.brk n, Ω_o) ∧ K_rest[i] = k_o) ∨
        (r_o = .cont 0 ∧ ∃ S_loop K_loop,
          SymEvalStmtHLLC prog prog_hllc Ω_o (.loop s) S_loop K_loop k_o ∧
          ∀ l (hl : l < S_loop.length) (hl_k : l < K_loop.length),
            ∃ i, ∃ hi : i < S_rest.length, ∃ hi_k : i < K_rest.length,
              S_rest[i] = S_loop[l] ∧ K_rest[i] = K_loop[l]) ∨
        (∃ n, r_o = .cont (n + 1) ∧ ∃ i, ∃ hi : i < S_rest.length, ∃ hi_k : i < K_rest.length,
          S_rest[i] = (.cont n, Ω_o) ∧ K_rest[i] = k_o) ∨
        (r_o = .panic ∧ ∃ i, ∃ hi : i < S_rest.length, ∃ hi_k : i < K_rest.length,
          S_rest[i] = (.panic, Ω_o) ∧ K_rest[i] = k_o) ∨
        (r_o = .ret ∧ ∃ i, ∃ hi : i < S_rest.length, ∃ hi_k : i < K_rest.length,
          S_rest[i] = (.ret, Ω_o) ∧ K_rest[i] = k_o)) :
    (r_o = .brk 0 ∧ ∃ i, ∃ hi : i < (S_pre ++ S_rest).length, ∃ hi_k : i < (K_pre ++ K_rest).length,
        (S_pre ++ S_rest)[i] = (.unit, Ω_o) ∧ (K_pre ++ K_rest)[i] = k_o) ∨
      (∃ n, r_o = .brk (n + 1) ∧ ∃ i, ∃ hi : i < (S_pre ++ S_rest).length, ∃ hi_k : i < (K_pre ++ K_rest).length,
        (S_pre ++ S_rest)[i] = (.brk n, Ω_o) ∧ (K_pre ++ K_rest)[i] = k_o) ∨
      (r_o = .cont 0 ∧ ∃ S_loop K_loop,
        SymEvalStmtHLLC prog prog_hllc Ω_o (.loop s) S_loop K_loop k_o ∧
        ∀ l (hl : l < S_loop.length) (hl_k : l < K_loop.length),
          ∃ i, ∃ hi : i < (S_pre ++ S_rest).length, ∃ hi_k : i < (K_pre ++ K_rest).length,
            (S_pre ++ S_rest)[i] = S_loop[l] ∧ (K_pre ++ K_rest)[i] = K_loop[l]) ∨
      (∃ n, r_o = .cont (n + 1) ∧ ∃ i, ∃ hi : i < (S_pre ++ S_rest).length, ∃ hi_k : i < (K_pre ++ K_rest).length,
        (S_pre ++ S_rest)[i] = (.cont n, Ω_o) ∧ (K_pre ++ K_rest)[i] = k_o) ∨
      (r_o = .panic ∧ ∃ i, ∃ hi : i < (S_pre ++ S_rest).length, ∃ hi_k : i < (K_pre ++ K_rest).length,
        (S_pre ++ S_rest)[i] = (.panic, Ω_o) ∧ (K_pre ++ K_rest)[i] = k_o) ∨
      (r_o = .ret ∧ ∃ i, ∃ hi : i < (S_pre ++ S_rest).length, ∃ hi_k : i < (K_pre ++ K_rest).length,
        (S_pre ++ S_rest)[i] = (.ret, Ω_o) ∧ (K_pre ++ K_rest)[i] = k_o) := by
  have shiftIdx : ∀ {p : Outcome × State} {q : HLLC.Expr},
      (∃ i, ∃ hi : i < S_rest.length, ∃ hi_k : i < K_rest.length, S_rest[i] = p ∧ K_rest[i] = q) →
      (∃ i, ∃ hi : i < (S_pre ++ S_rest).length, ∃ hi_k : i < (K_pre ++ K_rest).length,
        (S_pre ++ S_rest)[i] = p ∧ (K_pre ++ K_rest)[i] = q) := by
    rintro p q ⟨i, hi, hi_k, hS, hK⟩
    refine ⟨S_pre.length + i, by simp; omega, by simp; omega, ?_, ?_⟩
    · simpa [List.getElem_append_right (Nat.le_add_right S_pre.length i)] using hS
    · simpa [hlen, List.getElem_append_right (Nat.le_add_right K_pre.length i)] using hK
  rcases h with ⟨hr, ex⟩ | ⟨n, hr, ex⟩ | ⟨hr, S_l, K_l, hloop, hmap⟩ | ⟨n, hr, ex⟩ | ⟨hr, ex⟩ | ⟨hr, ex⟩
  · exact Or.inl ⟨hr, shiftIdx ex⟩
  · exact Or.inr (Or.inl ⟨n, hr, shiftIdx ex⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hr, S_l, K_l, hloop, shift_branch_append hlen hmap⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hr, shiftIdx ex⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, shiftIdx ex⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr, shiftIdx ex⟩))))

theorem SymEvalLoopContHLLC.fwd_index {prog : Prog} {prog_hllc : HLLC.Prog}
    {S_exit : List (Outcome × State)} {s : Stmt}
    {S : List (Outcome × State)} {K K_exit : List HLLC.Expr}
    (hcont : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit)
    {j : Nat} (hj : j < S_exit.length) (hj_k : j < K_exit.length) :
    (S_exit[j].1 = .brk 0 ∧ ∃ i, ∃ hi : i < S.length, ∃ hi_k : i < K.length,
        S[i] = (.unit, S_exit[j].2) ∧ K[i] = K_exit[j]) ∨
      (∃ n, S_exit[j].1 = .brk (n + 1) ∧ ∃ i, ∃ hi : i < S.length, ∃ hi_k : i < K.length,
        S[i] = (.brk n, S_exit[j].2) ∧ K[i] = K_exit[j]) ∨
      (S_exit[j].1 = .cont 0 ∧ ∃ S_loop K_loop,
        SymEvalStmtHLLC prog prog_hllc S_exit[j].2 (.loop s) S_loop K_loop K_exit[j] ∧
        ∀ l (hl : l < S_loop.length) (hl_k : l < K_loop.length),
          ∃ i, ∃ hi : i < S.length, ∃ hi_k : i < K.length, S[i] = S_loop[l] ∧ K[i] = K_loop[l]) ∨
      (∃ n, S_exit[j].1 = .cont (n + 1) ∧ ∃ i, ∃ hi : i < S.length, ∃ hi_k : i < K.length,
        S[i] = (.cont n, S_exit[j].2) ∧ K[i] = K_exit[j]) ∨
      (S_exit[j].1 = .panic ∧ ∃ i, ∃ hi : i < S.length, ∃ hi_k : i < K.length,
        S[i] = (.panic, S_exit[j].2) ∧ K[i] = K_exit[j]) ∨
      (S_exit[j].1 = .ret ∧ ∃ i, ∃ hi : i < S.length, ∃ hi_k : i < K.length,
        S[i] = (.ret, S_exit[j].2) ∧ K[i] = K_exit[j]) := by
  induction S_exit generalizing S K K_exit j with
  | nil => cases hcont; simp at hj
  | cons hd rest ih =>
    cases hcont with
    | consBreakInner hrest =>
      cases j with
      | zero => exact Or.inl ⟨rfl, 0, by simp, by simp, rfl, rfl⟩
      | succ j' =>
        refine loopFwd_shift_append (S_pre := [_]) (K_pre := [_]) rfl ?_
        exact ih hrest (by simp at hj; omega) (by simp at hj_k; omega)
    | consBreakOuter hrest =>
      cases j with
      | zero => exact Or.inr (Or.inl ⟨_, rfl, 0, by simp, by simp, rfl, rfl⟩)
      | succ j' =>
        refine loopFwd_shift_append (S_pre := [_]) (K_pre := [_]) rfl ?_
        exact ih hrest (by simp at hj; omega) (by simp at hj_k; omega)
    | @consContinueInner _ _ S_loop S_rest _ K_loop K_rest _ e_loop hloop hrest =>
      have hlen_l := SymEvalStmtHLLC.length_eq hloop
      cases j with
      | zero =>
        refine Or.inr (Or.inr (Or.inl ⟨rfl, S_loop, K_loop, hloop, fun l hl hl_k => ?_⟩))
        exact ⟨l, by simp; omega, by simp; omega,
          by simp [List.getElem_append_left hl], by simp [List.getElem_append_left hl_k]⟩
      | succ j' =>
        refine loopFwd_shift_append hlen_l ?_
        exact ih hrest (by simp at hj; omega) (by simp at hj_k; omega)
    | consContinueOuter hrest =>
      cases j with
      | zero => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, 0, by simp, by simp, rfl, rfl⟩)))
      | succ j' =>
        refine loopFwd_shift_append (S_pre := [_]) (K_pre := [_]) rfl ?_
        exact ih hrest (by simp at hj; omega) (by simp at hj_k; omega)
    | consPanic hrest =>
      cases j with
      | zero => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 0, by simp, by simp, rfl, rfl⟩))))
      | succ j' =>
        refine loopFwd_shift_append (S_pre := [_]) (K_pre := [_]) rfl ?_
        exact ih hrest (by simp at hj; omega) (by simp at hj_k; omega)
    | consReturn hrest =>
      cases j with
      | zero => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, 0, by simp, by simp, rfl, rfl⟩))))
      | succ j' =>
        refine loopFwd_shift_append (S_pre := [_]) (K_pre := [_]) rfl ?_
        exact ih hrest (by simp at hj; omega) (by simp at hj_k; omega)

private theorem loopIdx_shift_tail {prog : Prog} {prog_hllc : HLLC.Prog}
    {s : Stmt} {hd_ex : Outcome × State} {k_ex : HLLC.Expr}
    {rest : List (Outcome × State)} {K_exit_rest : List HLLC.Expr}
    {S_pre S_rest : List (Outcome × State)} {K_pre K_rest : List HLLC.Expr}
    {i' : Nat} (hi' : i' < S_rest.length) (hi_k' : i' < K_rest.length)
    {s_out : Outcome × State} {k_out : HLLC.Expr}
    (hSi : s_out = S_rest[i']) (hKi : k_out = K_rest[i']) (hlen : S_pre.length = K_pre.length)
    (h : (S_rest[i'].1 = .unit ∧ ∃ j, ∃ hj : j < rest.length, ∃ hj_k : j < K_exit_rest.length,
          rest[j] = (.brk 0, S_rest[i'].2) ∧ K_exit_rest[j] = K_rest[i']) ∨
        (∃ n, S_rest[i'].1 = .brk n ∧ ∃ j, ∃ hj : j < rest.length, ∃ hj_k : j < K_exit_rest.length,
          rest[j] = (.brk (n + 1), S_rest[i'].2) ∧ K_exit_rest[j] = K_rest[i']) ∨
        (∃ j, ∃ hj : j < rest.length, ∃ hj_k : j < K_exit_rest.length,
          rest[j].1 = .cont 0 ∧ ∃ S_loop K_loop,
            SymEvalStmtHLLC prog prog_hllc rest[j].2 (.loop s) S_loop K_loop K_exit_rest[j] ∧
            (∃ l, ∃ hl : l < S_loop.length, ∃ hl_k : l < K_loop.length, S_rest[i'] = S_loop[l] ∧ K_rest[i'] = K_loop[l]) ∧
            (∀ l (hl : l < S_loop.length) (hl_k : l < K_loop.length),
              ∃ m, ∃ hm : m < S_rest.length, ∃ hm_k : m < K_rest.length, S_rest[m] = S_loop[l] ∧ K_rest[m] = K_loop[l])) ∨
        (∃ n, S_rest[i'].1 = .cont n ∧ ∃ j, ∃ hj : j < rest.length, ∃ hj_k : j < K_exit_rest.length,
          rest[j] = (.cont (n + 1), S_rest[i'].2) ∧ K_exit_rest[j] = K_rest[i']) ∨
        (S_rest[i'].1 = .panic ∧ ∃ j, ∃ hj : j < rest.length, ∃ hj_k : j < K_exit_rest.length,
          rest[j] = (.panic, S_rest[i'].2) ∧ K_exit_rest[j] = K_rest[i']) ∨
        (S_rest[i'].1 = .ret ∧ ∃ j, ∃ hj : j < rest.length, ∃ hj_k : j < K_exit_rest.length,
          rest[j] = (.ret, S_rest[i'].2) ∧ K_exit_rest[j] = K_rest[i'])) :
    (s_out.1 = .unit ∧ ∃ j, ∃ hj : j < (hd_ex :: rest).length, ∃ hj_k : j < (k_ex :: K_exit_rest).length,
        (hd_ex :: rest)[j] = (.brk 0, s_out.2) ∧ (k_ex :: K_exit_rest)[j] = k_out) ∨
      (∃ n, s_out.1 = .brk n ∧ ∃ j, ∃ hj : j < (hd_ex :: rest).length, ∃ hj_k : j < (k_ex :: K_exit_rest).length,
        (hd_ex :: rest)[j] = (.brk (n + 1), s_out.2) ∧ (k_ex :: K_exit_rest)[j] = k_out) ∨
      (∃ j, ∃ hj : j < (hd_ex :: rest).length, ∃ hj_k : j < (k_ex :: K_exit_rest).length,
        (hd_ex :: rest)[j].1 = .cont 0 ∧ ∃ S_loop K_loop,
          SymEvalStmtHLLC prog prog_hllc (hd_ex :: rest)[j].2 (.loop s) S_loop K_loop (k_ex :: K_exit_rest)[j] ∧
          (∃ l, ∃ hl : l < S_loop.length, ∃ hl_k : l < K_loop.length, s_out = S_loop[l] ∧ k_out = K_loop[l]) ∧
          (∀ l (hl : l < S_loop.length) (hl_k : l < K_loop.length),
            ∃ m, ∃ hm : m < (S_pre ++ S_rest).length, ∃ hm_k : m < (K_pre ++ K_rest).length,
              (S_pre ++ S_rest)[m] = S_loop[l] ∧ (K_pre ++ K_rest)[m] = K_loop[l])) ∨
      (∃ n, s_out.1 = .cont n ∧ ∃ j, ∃ hj : j < (hd_ex :: rest).length, ∃ hj_k : j < (k_ex :: K_exit_rest).length,
        (hd_ex :: rest)[j] = (.cont (n + 1), s_out.2) ∧ (k_ex :: K_exit_rest)[j] = k_out) ∨
      (s_out.1 = .panic ∧ ∃ j, ∃ hj : j < (hd_ex :: rest).length, ∃ hj_k : j < (k_ex :: K_exit_rest).length,
        (hd_ex :: rest)[j] = (.panic, s_out.2) ∧ (k_ex :: K_exit_rest)[j] = k_out) ∨
      (s_out.1 = .ret ∧ ∃ j, ∃ hj : j < (hd_ex :: rest).length, ∃ hj_k : j < (k_ex :: K_exit_rest).length,
        (hd_ex :: rest)[j] = (.ret, s_out.2) ∧ (k_ex :: K_exit_rest)[j] = k_out) := by
  subst hSi; subst hKi
  have shiftJ : ∀ {p q},
      (∃ j, ∃ hj : j < rest.length, ∃ hj_k : j < K_exit_rest.length, rest[j] = p ∧ K_exit_rest[j] = q) →
      (∃ j, ∃ hj : j < (hd_ex :: rest).length, ∃ hj_k : j < (k_ex :: K_exit_rest).length,
        (hd_ex :: rest)[j] = p ∧ (k_ex :: K_exit_rest)[j] = q) := by
    rintro p q ⟨j, hj, hj_k, hS, hK⟩; exact ⟨j + 1, by simp; omega, by simp; omega, hS, hK⟩
  rcases h with ⟨hr, ex⟩ | ⟨n, hr, ex⟩ | ⟨j, hj, hj_k, hr, S_l, K_l, hloop, hmem, hmap⟩ | ⟨n, hr, ex⟩ | ⟨hr, ex⟩ | ⟨hr, ex⟩
  · exact Or.inl ⟨hr, shiftJ ex⟩
  · exact Or.inr (Or.inl ⟨n, hr, shiftJ ex⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨j + 1, by simp; omega, by simp; omega, hr, S_l, K_l, hloop, hmem, shift_branch_append hlen hmap⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hr, shiftJ ex⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, shiftJ ex⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr, shiftJ ex⟩))))

theorem SymEvalLoopContHLLC.index_cases {prog : Prog} {prog_hllc : HLLC.Prog}
    {S_exit : List (Outcome × State)} {s : Stmt}
    {S : List (Outcome × State)} {K K_exit : List HLLC.Expr}
    (hcont : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit)
    {i : Nat} (hi : i < S.length) (hi_k : i < K.length) :
    (S[i].1 = .unit ∧ ∃ j, ∃ hj : j < S_exit.length, ∃ hj_k : j < K_exit.length,
        S_exit[j] = (.brk 0, S[i].2) ∧ K_exit[j] = K[i]) ∨
      (∃ n, S[i].1 = .brk n ∧ ∃ j, ∃ hj : j < S_exit.length, ∃ hj_k : j < K_exit.length,
        S_exit[j] = (.brk (n + 1), S[i].2) ∧ K_exit[j] = K[i]) ∨
      (∃ j, ∃ hj : j < S_exit.length, ∃ hj_k : j < K_exit.length,
        S_exit[j].1 = .cont 0 ∧ ∃ S_loop K_loop,
          SymEvalStmtHLLC prog prog_hllc S_exit[j].2 (.loop s) S_loop K_loop K_exit[j] ∧
          (∃ l, ∃ hl : l < S_loop.length, ∃ hl_k : l < K_loop.length, S[i] = S_loop[l] ∧ K[i] = K_loop[l]) ∧
          (∀ l (hl : l < S_loop.length) (hl_k : l < K_loop.length),
            ∃ m, ∃ hm : m < S.length, ∃ hm_k : m < K.length, S[m] = S_loop[l] ∧ K[m] = K_loop[l])) ∨
      (∃ n, S[i].1 = .cont n ∧ ∃ j, ∃ hj : j < S_exit.length, ∃ hj_k : j < K_exit.length,
        S_exit[j] = (.cont (n + 1), S[i].2) ∧ K_exit[j] = K[i]) ∨
      (S[i].1 = .panic ∧ ∃ j, ∃ hj : j < S_exit.length, ∃ hj_k : j < K_exit.length,
        S_exit[j] = (.panic, S[i].2) ∧ K_exit[j] = K[i]) ∨
      (S[i].1 = .ret ∧ ∃ j, ∃ hj : j < S_exit.length, ∃ hj_k : j < K_exit.length,
        S_exit[j] = (.ret, S[i].2) ∧ K_exit[j] = K[i]) := by
  induction S_exit generalizing S K K_exit i with
  | nil => cases hcont; simp at hi
  | cons hd rest ih =>
    cases hcont with
    | consBreakInner hrest =>
      cases i with
      | zero => exact Or.inl ⟨rfl, 0, by simp, by simp, rfl, rfl⟩
      | succ i' => exact loopIdx_shift_tail (S_pre := [_]) (K_pre := [_]) _ _ rfl rfl rfl (ih hrest (by simp at hi; omega) (by simp at hi_k; omega))
    | consBreakOuter hrest =>
      cases i with
      | zero => exact Or.inr (Or.inl ⟨_, rfl, 0, by simp, by simp, rfl, rfl⟩)
      | succ i' => exact loopIdx_shift_tail (S_pre := [_]) (K_pre := [_]) _ _ rfl rfl rfl (ih hrest (by simp at hi; omega) (by simp at hi_k; omega))
    | @consContinueInner _ _ S_loop S_rest _ K_loop K_rest _ e_loop hloop hrest =>
      have hlen_l := SymEvalStmtHLLC.length_eq hloop
      by_cases hlt : i < S_loop.length
      · refine Or.inr (Or.inr (Or.inl ⟨0, by simp, by simp, rfl, S_loop, K_loop, hloop, ?_, ?_⟩))
        · exact ⟨i, hlt, by omega, by simp [List.getElem_append_left hlt], by simp [List.getElem_append_left (by omega : i < K_loop.length)]⟩
        · intro l hl hl_k
          exact ⟨l, by simp; omega, by simp; omega, by simp [List.getElem_append_left hl], by simp [List.getElem_append_left hl_k]⟩
      · have hi' : i - S_loop.length < S_rest.length := by simp at hi; omega
        have hi_k' : i - K_loop.length < K_rest.length := by simp at hi_k; omega
        have hsub : i - S_loop.length = i - K_loop.length := by simp [hlen_l]
        refine loopIdx_shift_tail hi' (hsub ▸ hi_k')
          (by simp [List.getElem_append_right (Nat.le_of_not_lt hlt)])
          (by simp [hlen_l, List.getElem_append_right (Nat.le_of_not_lt (by omega : ¬ i < K_loop.length))])
          hlen_l (ih hrest hi' (hsub ▸ hi_k'))
    | consContinueOuter hrest =>
      cases i with
      | zero => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, 0, by simp, by simp, rfl, rfl⟩)))
      | succ i' => exact loopIdx_shift_tail (S_pre := [_]) (K_pre := [_]) _ _ rfl rfl rfl (ih hrest (by simp at hi; omega) (by simp at hi_k; omega))
    | consPanic hrest =>
      cases i with
      | zero => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 0, by simp, by simp, rfl, rfl⟩))))
      | succ i' => exact loopIdx_shift_tail (S_pre := [_]) (K_pre := [_]) _ _ rfl rfl rfl (ih hrest (by simp at hi; omega) (by simp at hi_k; omega))
    | consReturn hrest =>
      cases i with
      | zero => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, 0, by simp, by simp, rfl, rfl⟩))))
      | succ i' => exact loopIdx_shift_tail (S_pre := [_]) (K_pre := [_]) _ _ rfl rfl rfl (ih hrest (by simp at hi; omega) (by simp at hi_k; omega))

end LeanDev.LLBCSharp.IrisWP
