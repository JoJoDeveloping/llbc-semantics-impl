import LeanDev.LLBCSharp.HLLC.Basic.State

/-!
# HLLC-Instrumented State Refinement (`StateRel`, `StateRelHLLC`, `StateRelEnv`)

This file is the standalone drop-in replacement for `LeanDev.LLBCSharp.Basic.Refinement`
in `LeanDev.LLBCSharp.HLLC.Basic.Refinement`. It depends only on
`LeanDev.LLBCSharp.HLLC.Basic.State` (and transitively `Basic.Syntax`, `Basic.Holes`, `HLLC`),
and provides:
1. All base refinement definitions and lemmas (`ToAbs`, `MergeAbs`, `RewriteBorrowShr`,
   `RewriteBorrowShrRes`, `RewriteBorrowShrList`, `SharedReborrowVal`, `StateRel`,
   `ValStateRel`, `StateRelM`).
2. HLLC hole reading/updating and closure synthesis (`holeToExpr`, `holeUpdateExpr`,
   `holeToExprHLLC`, `holeUpdateExprHLLC`, `reconstructBorrowedVal`,
   `synthesizeToAbsCont`, `synthesizeMergeAbsCont`, `applyToAbsHLLC`, `applyMergeAbsHLLC`).
3. `StateRelHLLC`: the HLLC continuation-transforming refinement relation (`k_r ↦ k_l`)
   and its soundness/completeness with respect to `StateRel`.
4. `StateRelEnv`, `ValStateRelEnv`, and `StateRelMEnv` on bundled `EnvState`s (`S = (Ω, ρ)`),
   updating both `S.Ω` and `S.ρ` in lockstep.
-/

namespace LeanDev.LLBCSharp

/-! ## Multi-Hole Lookup and Update Helpers (`State.lookupAll`, `State.updateAll`) -/

namespace State

/-- Every hole `h ∈ hs` in `Ω` contains value `v`. -/
def lookupAll (Ω : State) (hs : List Hole) (v : Val) : Prop :=
  ∀ h ∈ hs, Ω.lookup h = some v

/-- Sequentially update a list of holes `hs` in `Ω` with `w`. -/
def updateAll (Ω : State) : List Hole → Val → Option State
  | [], _ => some Ω
  | h :: hs, w =>
    match Ω.update h w with
    | some Ω' => Ω'.updateAll hs w
    | none => none

@[simp]
theorem updateAll_nil (Ω : State) (w : Val) :
    Ω.updateAll [] w = some Ω := rfl

@[simp]
theorem updateAll_singleton (Ω : State) (h : Hole) (w : Val) :
    Ω.updateAll [h] w = Ω.update h w := by
  simp only [updateAll]
  cases Ω.update h w <;> rfl

end State

/-! ## Transforming Values to Region Abstractions (`⊢ v ≺_{to-abs} \vec{A}`, Figure 38) -/

/-- Value-to-abstraction judgment `⊢ v ≺_{to-abs} As` (Figure 38 of arXiv:2404.02680).
    Converts an anonymous value `v` into a list of fresh region abstractions `As`
    with pairwise distinct abstraction identifiers. -/
inductive ToAbs : Val → List RegionAbs → Type where
  /-- `ToAbs-Empty`: `no borrows, loans ∈ v` implies `⊢ v ≺_{to-abs} ∅`. -/
  | empty {v : Val}
      (hplain : v.hasNoLoansOrBorrows = Bool.true) :
      ToAbs v []

  /-- `ToAbs-Plain`: a plain value `v` (`no borrows, loans, ⊥ ∈ v`) can be placed into a singleton
      region abstraction `A { v }` (used when ending a mutable loan inside a region abstraction). -/
  | plain (absId : AbsId) (regions : List RegionVar) {v : Val}
      (hplain : v.isPlainVal = Bool.true) :
      ToAbs v [{ absId := absId, regions := regions, vals := [v] }]

  /-- `ToAbs-Sum` (`Left` case): `⊢ v' ≺_{to-abs} As` implies `⊢ Left v' ≺_{to-abs} As`. -/
  | sumLeft {v' : Val} {τ₁ : Ty} {As : List RegionAbs}
      (hinner : ToAbs v' As) :
      ToAbs (.left v' τ₁) As

  /-- `ToAbs-Sum` (`Right` case): `⊢ v' ≺_{to-abs} As` implies `⊢ Right v' ≺_{to-abs} As`. -/
  | sumRight {v' : Val} {τ₀ : Ty} {As : List RegionAbs}
      (hinner : ToAbs v' As) :
      ToAbs (.right v' τ₀) As

  /-- `ToAbs-Pair`: `⊢ v_l ≺_{to-abs} As_l` and `⊢ v_r ≺_{to-abs} As_r` with disjoint `absId`s
      implies `⊢ (v_l, v_r) ≺_{to-abs} As_l ++ As_r`. -/
  | pair {v_l v_r : Val} {As_l As_r : List RegionAbs}
      (hl : ToAbs v_l As_l)
      (hr : ToAbs v_r As_r)
      (hdisj : ∀ id ∈ As_l.map RegionAbs.absId, id ∉ As_r.map RegionAbs.absId) :
      ToAbs (.pair v_l v_r) (As_l ++ As_r)

  /-- `ToAbs-SharedBorrow`: `⊢ borrow^s ℓ ≺_{to-abs} A { borrow^s ℓ }`. -/
  | sharedBorrow (absId : AbsId) (regions : List RegionVar) (ℓ : Loan) :
      ToAbs (.borrowShr ℓ) [{ absId := absId, regions := regions, vals := [.borrowShr ℓ] }]

  /-- `ToAbs-SharedLoan`: `⊢ loan^s ℓ v ≺_{to-abs} A { loan^s ℓ v }`. -/
  | sharedLoan (absId : AbsId) (regions : List RegionVar) (ℓ : Loan) (v : Val) :
      ToAbs (.loanShr ℓ v) [{ absId := absId, regions := regions, vals := [.loanShr ℓ v] }]

  /-- `ToAbs-MutLoan`: `⊢ loan^m ℓ ≺_{to-abs} A { loan^m ℓ }`. -/
  | mutLoan (absId : AbsId) (regions : List RegionVar) (ℓ : Loan) (τ : Ty := .int) :
      ToAbs (.loanMut ℓ τ) [{ absId := absId, regions := regions, vals := [.loanMut ℓ τ] }]

  /-- `ToAbs-MutBorrow`: `no borrows, ⊥ ∈ v` and `⊢ v ≺_{to-abs} As` with `absId` distinct from `As`
      implies `⊢ borrow^m ℓ v ≺_{to-abs} A { borrow^m ℓ _, (∪ As) }`. -/
  | mutBorrow {ℓ : Loan} {v : Val} {As : List RegionAbs} (absId : AbsId) (regions : List RegionVar)
      {τ : Ty}
      (hnoBorBot : v.hasNoBorrowsOrBot = Bool.true)
      (hinner : ToAbs v As)
      (hnotMem : absId ∉ As.map RegionAbs.absId)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption) :
      ToAbs (.borrowMut ℓ v)
        [{ absId := absId
           regions := regions
           vals := .borrowMut ℓ (.ignored τ) :: As.flatMap RegionAbs.vals }]

/-- Every `ToAbs` derivation produces region abstractions with pairwise distinct `absId`s. -/
theorem ToAbs.nodup_absId {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    (As.map RegionAbs.absId).Nodup := by
  induction h with
  | empty => simp
  | plain => simp
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ hdisj ih_l ih_r =>
    rw [List.map_append, List.nodup_append]
    refine ⟨ih_l, ih_r, ?_⟩
    intro a ha b hb hEq
    subst hEq
    exact hdisj a ha hb
  | sharedBorrow | sharedLoan | mutLoan | mutBorrow => simp

/-! ## Merging Region Abstractions (`⊢ A₀ ⋈ A₁ = A`, Figure 39) -/

/-- Directional region abstraction merge judgment `⊢ A₀ ⋈ A₁ = A` (Figure 39 of arXiv:2404.02680).
    Note that `mutCancel` is intentionally asymmetric (a mutable loan in `A₀` on the left cancels
    with a mutable borrow in `A₁` on the right, never the reverse) for soundness. -/
inductive MergeAbs : RegionAbs → RegionAbs → RegionAbs → Prop where
  /-- `MergeAbs-Union`: `⊢ A₀ ⋈ A₁ = A₀ ∪ A₁`. -/
  | union (A₀ A₁ : RegionAbs) (absId : AbsId) :
      MergeAbs A₀ A₁
        { absId := absId
          regions := A₀.regions ++ A₁.regions
          vals := A₀.vals ++ A₁.vals }

  /-- `MergeAbs-Mut`: `⊢ A₀' ⋈ A₁' = A` implies
      `⊢ (A₀' ∪ {loan^m ℓ}) ⋈ (A₁' ∪ {borrow^m ℓ _}) = A`. -/
  | mutCancel {A₀ A₁ A : RegionAbs} {ℓ : Loan} {τ : Ty} {pre₀ suf₀ pre₁ suf₁ : List Val}
      (hvals₀ : A₀.vals = pre₀ ++ [.loanMut ℓ τ] ++ suf₀)
      (hvals₁ : A₁.vals = pre₁ ++ [.borrowMut ℓ (.ignored τ)] ++ suf₁)
      (hmerge : MergeAbs { A₀ with vals := pre₀ ++ suf₀ } { A₁ with vals := pre₁ ++ suf₁ } A) :
      MergeAbs A₀ A₁ A

  /-- `MergeAbs-Shared`: `⊢ (A₀ ∪ {loan^s ℓ v}) ⋈ A₁' = A` implies
      `⊢ (A₀ ∪ {loan^s ℓ v}) ⋈ (A₁' ∪ {borrow^s ℓ}) = A`. -/
  | sharedCancel {A₀ A₁ A : RegionAbs} {ℓ : Loan} {v : Val} {pre₁ suf₁ : List Val}
      (hloan : .loanShr ℓ v ∈ A₀.vals)
      (hvals₁ : A₁.vals = pre₁ ++ [.borrowShr ℓ] ++ suf₁)
      (hmerge : MergeAbs A₀ { A₁ with vals := pre₁ ++ suf₁ } A) :
      MergeAbs A₀ A₁ A

/-! ## Multi-Hole Borrow Rewriting (`RewriteBorrowShr`, `RewriteBorrowShrRes`) -/

/-- Multi-hole shared borrow rewrite `Ω₀[borrow^s ℓ₀^*] ↦ Ω₁[borrow^s ℓ₁^*]`
    (used in `Le-Reborrow-SharedBorrow`, Figure 37 of arXiv:2404.02680). -/
inductive RewriteBorrowShr (ℓ₀ ℓ₁ : Loan) : State → State → Prop where
  | refl (Ω : State) :
      RewriteBorrowShr ℓ₀ ℓ₁ Ω Ω
  | step {Ω₀ Ω₁ Ω₂ : State} {h : Hole}
      (hprev : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁)
      (hlook : Ω₁.lookup h = some (.borrowShr ℓ₀))
      (hupd : Ω₁.update h (.borrowShr ℓ₁) = some Ω₂)
      (huniq : h.UniqueAbsIn Ω₁ := by first | trivial | decide) :
      RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₂

theorem RewriteBorrowShr.trans {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ Ω₂ : State}
    (h₁ : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) (h₂ : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) :
    RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₂ := by
  induction h₂ with
  | refl => exact h₁
  | step _ hlook hupd huniq ih => exact .step ih hlook hupd huniq

/-- Multi-hole shared/reserved borrow rewrite `Ω₀[borrow^{s,r} ℓ₀^*] ↦ Ω₁[borrow^{s,r} ℓ₁^*]`
    (used in `Le-Reborrow-SharedLoan`, Figure 37 of arXiv:2404.02680). -/
inductive RewriteBorrowShrRes (ℓ₀ ℓ₁ : Loan) : State → State → Prop where
  | refl (Ω : State) :
      RewriteBorrowShrRes ℓ₀ ℓ₁ Ω Ω
  | stepShr {Ω₀ Ω₁ Ω₂ : State} {h : Hole}
      (hprev : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁)
      (hlook : Ω₁.lookup h = some (.borrowShr ℓ₀))
      (hupd : Ω₁.update h (.borrowShr ℓ₁) = some Ω₂)
      (huniq : h.UniqueAbsIn Ω₁ := by first | trivial | decide) :
      RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₂
  | stepRes {Ω₀ Ω₁ Ω₂ : State} {h : Hole}
      (hprev : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁)
      (hlook : Ω₁.lookup h = some (.borrowRes ℓ₀))
      (hupd : Ω₁.update h (.borrowRes ℓ₁) = some Ω₂)
      (huniq : h.UniqueAbsIn Ω₁ := by first | trivial | decide) :
      RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₂

theorem RewriteBorrowShrRes.trans {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ Ω₂ : State}
    (h₁ : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) (h₂ : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₂ := by
  induction h₂ with
  | refl => exact h₁
  | stepShr _ hlook hupd huniq ih => exact .stepShr ih hlook hupd huniq
  | stepRes _ hlook hupd huniq ih => exact .stepRes ih hlook hupd huniq

/-- Chained shared-borrow rewrites for inner loan splits `[(ℓ_old, ℓ_new), ...]`. -/
inductive RewriteBorrowShrList : List (Loan × Loan) → State → State → Prop where
  | nil (Ω : State) :
      RewriteBorrowShrList [] Ω Ω
  | cons {ℓ₀ ℓ₁ : Loan} {splits : List (Loan × Loan)} {Ω₀ Ω₁ Ω₂ : State}
      (hstep : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁)
      (hrest : RewriteBorrowShrList splits Ω₁ Ω₂) :
      RewriteBorrowShrList ((ℓ₀, ℓ₁) :: splits) Ω₀ Ω₂

theorem RewriteBorrowShrList.append {s₁ s₂ : List (Loan × Loan)} {Ω₀ Ω₁ Ω₂ : State}
    (h₁ : RewriteBorrowShrList s₁ Ω₀ Ω₁) (h₂ : RewriteBorrowShrList s₂ Ω₁ Ω₂) :
    RewriteBorrowShrList (s₁ ++ s₂) Ω₀ Ω₂ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hstep _ ih => exact .cons hstep (ih h₂)

/-! ## Shared Reborrow Value Partitioning & Symbolic Coarsening (`SharedReborrowVal`) -/

/-- Relates a value `v` inside a shared loan in `Ω` to `(v_keep, v_fresh)` in
    `Le-Reborrow-SharedLoan` and `Le-Reborrow-SharedBorrow`:
    - inner `loan^s ℓ' _` wrappers of `v` are partitioned between `v_keep` (kept on `ℓ₀`) and
      `v_fresh` (placed on fresh `ℓ₁`), or split into `(ℓ_a, ℓ_r)` recorded in `splits`, and
    - plain subtrees of `v` may be coarsened into fresh distinct symbolic values (`Ω.FreshSym`)
      inside `v_fresh` without duplicating existing symbolic value identifiers. -/
inductive SharedReborrowVal (Ω : State) : Val → Val → Val → List (Loan × Loan) → Prop where
  | lit (l : Lit) :
      SharedReborrowVal Ω (.lit l) (.lit l) (.lit l) []
  | borrowShr (ℓ : Loan) :
      SharedReborrowVal Ω (.borrowShr ℓ) (.borrowShr ℓ) (.borrowShr ℓ) []
  | sym {v : Val} {σ : SymId} {τ : Ty}
      (hplain : v.isPlainVal = Bool.true)
      (hfresh : Ω.FreshSym σ)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption) :
      SharedReborrowVal Ω v v (.sym σ τ) []
  | left {v v_k v_f : Val} (τ : Ty) {splits : List (Loan × Loan)}
      (hinner : SharedReborrowVal Ω v v_k v_f splits) :
      SharedReborrowVal Ω (.left v τ) (.left v_k τ) (.left v_f τ) splits
  | right {v v_k v_f : Val} (τ : Ty) {splits : List (Loan × Loan)}
      (hinner : SharedReborrowVal Ω v v_k v_f splits) :
      SharedReborrowVal Ω (.right v τ) (.right v_k τ) (.right v_f τ) splits
  | pair {a a_k a_f b b_k b_f : Val} {splits_a splits_b : List (Loan × Loan)}
      (ha : SharedReborrowVal Ω a a_k a_f splits_a)
      (hb : SharedReborrowVal Ω b b_k b_f splits_b)
      (hdisj : ∀ σ : SymId, a_f.containsSym σ = Bool.false ∨ b_f.containsSym σ = Bool.false) :
      SharedReborrowVal Ω (.pair a b) (.pair a_k b_k) (.pair a_f b_f) (splits_a ++ splits_b)
  | loanShr_keep {ℓ : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      (hinner : SharedReborrowVal Ω v v_k v_f splits) :
      SharedReborrowVal Ω (.loanShr ℓ v) (.loanShr ℓ v_k) v_f splits
  | loanShr_fresh {ℓ : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      (hinner : SharedReborrowVal Ω v v_k v_f splits) :
      SharedReborrowVal Ω (.loanShr ℓ v) v_k (.loanShr ℓ v_f) splits
  | loanShr_split_keep {ℓ_a ℓ_r : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      (hinner : SharedReborrowVal Ω v v_k v_f splits) :
      SharedReborrowVal Ω (.loanShr ℓ_a v) (.loanShr ℓ_a v_k) (.loanShr ℓ_r v_f) ((ℓ_a, ℓ_r) :: splits)
  | loanShr_split_fresh {ℓ_a ℓ_r : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      (hinner : SharedReborrowVal Ω v v_k v_f splits) :
      SharedReborrowVal Ω (.loanShr ℓ_a v) (.loanShr ℓ_r v_k) (.loanShr ℓ_a v_f) ((ℓ_a, ℓ_r) :: splits)

theorem SharedReborrowVal.mono_freshSym {Ω₁ Ω₂ : State}
    (hfresh : ∀ σ : SymId, Ω₁.FreshSym σ → Ω₂.FreshSym σ)
    {v v_k v_f : Val} {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω₁ v v_k v_f splits) :
    SharedReborrowVal Ω₂ v v_k v_f splits := by
  induction h with
  | lit l => exact .lit l
  | borrowShr ℓ => exact .borrowShr ℓ
  | sym hplain hfs hsize hty => exact .sym hplain (hfresh _ hfs) hsize hty
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | pair _ _ hdisj ih₁ ih₂ => exact .pair ih₁ ih₂ hdisj
  | loanShr_keep _ ih => exact .loanShr_keep ih
  | loanShr_fresh _ ih => exact .loanShr_fresh ih
  | loanShr_split_keep _ ih => exact .loanShr_split_keep ih
  | loanShr_split_fresh _ ih => exact .loanShr_split_fresh ih

theorem SharedReborrowVal.outerLoanShr?_isNone_of_isNone {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits)
    (hns : v.noStackedLoanShr = Bool.true) :
    (v.outerLoanShr?.isNone = Bool.true → v_k.outerLoanShr?.isNone = Bool.true ∧ v_f.outerLoanShr?.isNone = Bool.true) ∧
    v_k.noStackedLoanShr = Bool.true ∧ v_f.noStackedLoanShr = Bool.true := by
  induction h with
  | lit _ | borrowShr _ =>
    exact ⟨fun _ => ⟨rfl, rfl⟩, rfl, rfl⟩
  | sym hplain _ _ _ =>
    exact ⟨fun _ => ⟨Val.outerLoanShr?_isNone_of_isPlainVal hplain, rfl⟩,
      Val.noStackedLoanShr_of_isPlainVal hplain, rfl⟩
  | left τ _ ih =>
    simp only [Val.noStackedLoanShr] at hns
    obtain ⟨_, h_k, h_f⟩ := ih hns
    exact ⟨fun _ => ⟨rfl, rfl⟩, h_k, h_f⟩
  | right τ _ ih =>
    simp only [Val.noStackedLoanShr] at hns
    obtain ⟨_, h_k, h_f⟩ := ih hns
    exact ⟨fun _ => ⟨rfl, rfl⟩, h_k, h_f⟩
  | pair _ _ _ ih₁ ih₂ =>
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
    obtain ⟨_, h₁_k, h₁_f⟩ := ih₁ hns.1
    obtain ⟨_, h₂_k, h₂_f⟩ := ih₂ hns.2
    exact ⟨fun _ => ⟨rfl, rfl⟩, by simp [Val.noStackedLoanShr, h₁_k, h₂_k], by simp [Val.noStackedLoanShr, h₁_f, h₂_f]⟩
  | loanShr_keep _ ih =>
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
    obtain ⟨h_step, h_k, h_f⟩ := ih hns.2
    have h_none := h_step hns.1
    refine ⟨fun h => by contradiction, ?_, h_f⟩
    show _ && _ = true; rw [h_none.1, h_k]; rfl
  | loanShr_fresh _ ih =>
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
    obtain ⟨h_step, h_k, h_f⟩ := ih hns.2
    have h_none := h_step hns.1
    refine ⟨fun h => by contradiction, h_k, ?_⟩
    show _ && _ = true; rw [h_none.2, h_f]; rfl
  | loanShr_split_keep _ ih =>
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
    obtain ⟨h_step, h_k, h_f⟩ := ih hns.2
    have h_none := h_step hns.1
    refine ⟨fun h => by contradiction, ?_, ?_⟩
    · show _ && _ = true; rw [h_none.1, h_k]; rfl
    · show _ && _ = true; rw [h_none.2, h_f]; rfl
  | loanShr_split_fresh _ ih =>
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
    obtain ⟨h_step, h_k, h_f⟩ := ih hns.2
    have h_none := h_step hns.1
    refine ⟨fun h => by contradiction, ?_, ?_⟩
    · show _ && _ = true; rw [h_none.1, h_k]; rfl
    · show _ && _ = true; rw [h_none.2, h_f]; rfl

theorem SharedReborrowVal.noStackedLoanShr_keep {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits)
    (hns : v.noStackedLoanShr = Bool.true) : v_k.noStackedLoanShr = Bool.true :=
  (h.outerLoanShr?_isNone_of_isNone hns).2.1

theorem SharedReborrowVal.noStackedLoanShr_fresh {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits)
    (hns : v.noStackedLoanShr = Bool.true) : v_f.noStackedLoanShr = Bool.true :=
  (h.outerLoanShr?_isNone_of_isNone hns).2.2

/-! ## The `≤` Refinement Relation on `LLBC+` States (Figures 8 & 37 of arXiv:2404.02680) -/

/-- The refinement relation `Ω_l ≤ Ω_r` (`StateRel Ω_l Ω_r`) between `LLBC+` states
    (Figures 8 and 37 of arXiv:2404.02680, going from more concrete `Ω_l` to more abstract `Ω_r`). -/
inductive StateRel : State → State → Prop where
  /-- Reflexivity of `≤`. -/
  | refl (Ω : State) :
      StateRel Ω Ω

  /-- Transitivity of `≤`. -/
  | trans {Ω₀ Ω₁ Ω₂ : State}
      (h₁ : StateRel Ω₀ Ω₁)
      (h₂ : StateRel Ω₁ Ω₂) :
      StateRel Ω₀ Ω₂

  /-- `Le-ToSymbolic` (Figure 8):
      `Ω[v] ≤ Ω[σ : τ]` when `borrow^{s,m,r}, loan^{s,m}, ⊥ ∉ v` and `σ` is fresh in `Ω[v]`. -/
  | toSymbolic {Ω_l Ω_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
      (hlook : Ω_l.lookup h = some v)
      (hplain : v.isPlainVal = Bool.true)
      (hfresh : Ω_l.FreshSym σ)
      (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRel Ω_l Ω_r

  /-- `Le-MoveValue` (Figure 37):
      `Ω[v] ≤ Ω[⊥], _u ↦ v` when `v` has no outer loans and `h` is not inside a borrowed value
      or a region abstraction. -/
  | moveValue {Ω_l Ω₁ : State} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty}
      (hlook : Ω_l.lookup h = some v)
      (hnoOuterLoan : v.hasOuterLoan = Bool.false)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hupd : Ω_l.update h (.bot τ) = some Ω₁)
      (hfresh : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      StateRel Ω_l (Ω₁.set (.unnamed u) v)

  /-- `Le-ToAbs` (Figure 37):
      `(Ω, _u ↦ v) ≤ (Ω, As)` when `⊢ v ≺_{to-abs} As` and the abstraction IDs in `As` are
      pairwise distinct and fresh in `Ω_l`. -/
  | toAbs {Ω_l : State} {u : Unnamed} {v : Val} {As : List RegionAbs}
      (hlook : Ω_l (.unnamed u) = some v)
      (htoAbs : ToAbs v As)
      (hnodup : (As.map RegionAbs.absId).Nodup)
      (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId) :
      StateRel Ω_l ((Ω_l.erase (.unnamed u)).pushAbsList As)

  /-- `Le-MergeAbs` (Figure 37):
      `(Ω, A₀, A₁) ≤ (Ω, A)` when `⊢ A₀ ⋈ A₁ = A`. -/
  | mergeAbs {Ω_l : State} {A₀ A₁ A : RegionAbs}
      (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
      (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId)
      (hmerge : MergeAbs A₀ A₁ A)
      (huniq₀ : Ω_l.UniqueAbsAt A₀.absId := by first | trivial | decide)
      (huniq₁ : Ω_l.UniqueAbsAt A₁.absId := by first | trivial | decide)
      (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId := by decide)
      (hnoDupShr : ∀ ℓ : Loan,
        A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
          ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ :=
        by intro _ h₁ h₂; rw [h₁] at *; cases h₂)
      (hnoDupMut : ∀ ℓ : Loan,
        A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
          ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false :=
        by intro _ h₁ h₂; rw [h₁] at *; cases h₂) :
      StateRel Ω_l (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)

  /-- `Le-ClearAbs` (Figure 37):
      `(Ω, A {}) ≤ Ω`. -/
  | clearAbs {Ω_l : State} {A : RegionAbs}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hempty : A.vals = [])
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRel Ω_l (Ω_l.removeAbs A.absId)

  /-- `Le-Fresh-MutLoan` (Figure 37):
      `Ω[v] ≤ Ω[loan^m ℓ], _u ↦ borrow^m ℓ v` when `ℓ` is fresh and `h` is not inside a shared
      loan or a region abstraction. -/
  | freshMutLoan {Ω_l Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
      (hlook : Ω_l.lookup h = some v)
      (hfreshLoan : Ω_l.FreshLoan ℓ)
      (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide) :
      StateRel Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ v))

  /-- `Le-Fresh-SharedLoan` (Figure 37):
      `Ω[v] ≤ Ω[loan^s ℓ v]` when `v ≠ loan^s _ _` and `ℓ` is fresh. -/
  | freshSharedLoan {Ω_l Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan}
      (hlook : Ω_l.lookup h = some v)
      (hfreshLoan : Ω_l.FreshLoan ℓ)
      (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
      (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w := by rintro _ _ ⟨⟩)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hnotStepShr : ∀ h', h ≠ .step h' .loanShr := by rintro _ ⟨⟩) :
      StateRel Ω_l Ω_r

  /-- `Le-Reborrow-MutBorrow` (Figure 37):
      `Ω[borrow^m ℓ₀ v] ≤ Ω[borrow^m ℓ₁ v], _u ↦ borrow^m ℓ₀ (loan^m ℓ₁)` when `ℓ₁` is fresh. -/
  | reborrowMutBorrow {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
      (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v))
      (hfreshLoan : Ω_l.FreshLoan ℓ₁)
      (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRel Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))

  /-- `Le-Fresh-SharedBorrow` (Figure 37):
      `Ω[loan^s ℓ v] ≤ Ω[loan^s ℓ v], _u ↦ borrow^s ℓ`. -/
  | freshSharedBorrow {Ω_l : State} {h : Hole} {ℓ : Loan} {v : Val} {u : Unnamed}
      (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
      (hfreshAnon : Ω_l (.unnamed u) = none) :
      StateRel Ω_l (Ω_l.set (.unnamed u) (.borrowShr ℓ))

  /-- `Le-Reborrow-SharedLoan` (Figure 37):
      `Ω[loan^s ℓ₀ v, \vec{borrow^{s,r} ℓ₀}] ≤ Ω[loan^s ℓ₁ v_fresh, \vec{borrow^{s,r} ℓ₁}], A { borrow^s ℓ₁, loan^s ℓ₀ v_keep }`
      under `SharedReborrowVal Ω_l v v_keep v_fresh splits` when no other `loan^s ℓ₀ _` remains outside `h_loan`
      and `A, ℓ₁` are fresh. -/
  | reborrowSharedLoan {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar}
      (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
      (hfreshLoan : Ω_l.FreshLoan ℓ₁)
      (hfreshAbs : Ω_l.FreshAbsId absId)
      (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
      (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
      (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
      (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀) := by left; rfl)
      (hnodupInner : v.allLoansShr.Nodup := by decide)
      (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' :=
        by intro _ _ _ h; cases h)
      (huniq : h_loan.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2 := by rintro _ ⟨⟩)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁ := by rintro _ ⟨⟩)
      (hnodupSplits : (splits.map Prod.snd).Nodup := by simp)
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃ := by first | exact .nil _ | assumption) :
      StateRel Ω_l
        (Ω₃.pushAbs
          { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] })

  /-- `Le-Abs-End-SharedLoan` (Figure 37):
      `(Ω', A[loan^s ℓ v]) ≤ (Ω', A[v])` when `borrow^{s,r} ℓ ∉ Ω` and `ℓ` is fresh after removal. -/
  | absEndSharedLoan {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hinAbs : h.insideAbs = Bool.true)
      (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ)
      (hupd : Ω_l.update h v = some Ω_r)
      (hfreshLoan : Ω_r.FreshLoan ℓ)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRel Ω_l Ω_r

  /-- `Le-Abs-End-DupSharedBorrow` (Figure 37):
      `(Ω, A ∪ { borrow^s ℓ, borrow^s ℓ }) ≤ (Ω, A ∪ { borrow^s ℓ })` when `loan^s ℓ _ ∈ Ω`. -/
  | absEndDupSharedBorrow {Ω_l : State} {A : RegionAbs} {ℓ : Loan} {pre suf : List Val}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.borrowShr ℓ, .borrowShr ℓ] ++ suf)
      (hloan : ∃ h_loan v_loan, Ω_l.lookup h_loan = some (.loanShr ℓ v_loan))
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRel Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ suf))

  /-- `Le-Reborrow-SharedBorrow` (Figure 37):
      `Ω[loan^s ℓ₀ v, \vec{borrow^s ℓ₀}] ≤ Ω[loan^s ℓ₀ v_keep, \vec{borrow^s ℓ₁}], A { borrow^s ℓ₀, loan^s ℓ₁ v_fresh }`
      under `SharedReborrowVal Ω_l v v_keep v_fresh splits` when `ℓ₁, A` are fresh. -/
  | reborrowSharedBorrow {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar}
      (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
      (hfreshLoan : Ω_l.FreshLoan ℓ₁)
      (hfreshAbs : Ω_l.FreshAbsId absId)
      (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
      (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
      (hnodupInner : v.allLoansShr.Nodup := by decide)
      (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' :=
        by intro _ _ _ h; cases h)
      (huniq : h_loan.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2 := by rintro _ ⟨⟩)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁ := by rintro _ ⟨⟩)
      (hnodupSplits : (splits.map Prod.snd).Nodup := by simp)
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r := by first | exact .nil _ | assumption) :
      StateRel Ω_l
        (Ω_r.pushAbs
          { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] })

  /-- `Le-Abs-ClearValue` (Figure 37):
      `(Ω, A ∪ { v }) ≤ (Ω, A)` when `no borrows, loans ∈ v`. -/
  | absClearValue {Ω_l : State} {A : RegionAbs} {v : Val} {pre suf : List Val}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hvals : A.vals = pre ++ [v] ++ suf)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRel Ω_l (Ω_l.updateAbsVals A.absId (pre ++ suf))

  /-- `Le-Abs-DeconstructPair` (Figure 37):
      `(Ω, A ∪ { (v₀, v₁) }) ≤ (Ω, A ∪ { v₀, v₁ })` when `no borrows ∈ v₀, v₁`. -/
  | absDeconstructPair {Ω_l : State} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
      (hplain₀ : v₀.hasNoBorrows = Bool.true := by decide)
      (hplain₁ : v₁.hasNoBorrows = Bool.true := by decide)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRel Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf))

  /-- `Le-Abs-DeconstructSum` (Figure 37):
      `(Ω, A ∪ { C v }) ≤ (Ω, A ∪ { v })` for `C ∈ {Left, Right}` when `no borrows ∈ v`. -/
  | absDeconstructSum {Ω_l : State} {A : RegionAbs} {w v : Val} {τ : Ty} {pre suf : List Val}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hw : w = .left v τ ∨ w = .right v τ)
      (hvals : A.vals = pre ++ [w] ++ suf)
      (hplain : v.hasNoBorrows = Bool.true := by decide)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRel Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf))

  /-- `Le-AnonValue` (Figure 37):
      `Ω ≤ (Ω, _u ↦ v)` when `no symbolic values, borrows, loans ∈ v` (e.g. `v = ⊥`). -/
  | anonValue {Ω_l : State} {u : Unnamed} {v : Val}
      (hfreshAnon : Ω_l (.unnamed u) = none)
      (hclear : v.isAnonClearable = Bool.true) :
      StateRel Ω_l (Ω_l.set (.unnamed u) v)

  /-- `Le-Abs-Perm`: values inside a region abstraction form a multiset (order does not matter). -/
  | absPerm {Ω_l : State} {A : RegionAbs} {vals' : List Val}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hperm : A.vals.Perm vals')
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRel Ω_l (Ω_l.updateAbsVals A.absId vals')

  /-- `Le-Subst-Loan` (Lemma D.1 of arXiv:2404.02680):
      `Ω_l ≤ [ℓ_new / ℓ_old] Ω_l` when `ℓ_new` is fresh in `Ω_l` and `Ω_l` owns `ℓ_old`. -/
  | substLoan {Ω_l : State} {ℓ_new ℓ_old : Loan}
      (hfresh : Ω_l.FreshLoan ℓ_new)
      (hvalid : Ω_l.ValidSubstLoan ℓ_old) :
      StateRel Ω_l (Ω_l.substLoan ℓ_new ℓ_old)

/-- Extended relation `(v_l, Ω_l) ≤ (v_r, Ω_r)` on value-state pairs (Lemma C.1 of arXiv:2404.02680):
    relates `(Ω_l, x ↦ v_l) ≤ (Ω_r, x ↦ v_r)` for any fresh variable binding `x`
    (and consequently `(Ω_l, _u ↦ v_l) ≤ (Ω_r, _u ↦ v_r)` for fresh anonymous bindings `_u`). -/
def ValStateRel (v_l : Val) (Ω_l : State) (v_r : Val) (Ω_r : State) : Prop :=
  ∀ x : Var, Ω_l (.var x) = none → Ω_r (.var x) = none →
    StateRel (Ω_l.set (.var x) v_l) (Ω_r.set (.var x) v_r)

theorem ValStateRel.refl (v : Val) (Ω : State) : ValStateRel v Ω v Ω := by
  intro x _ _
  exact StateRel.refl (Ω.set (.var x) v)

/-! ## Derived Rules for `≤` (Figure 40 of arXiv:2404.02680) -/

/-- Erasing a freshly inserted binding restores the original state. -/
theorem State.erase_set_of_none {Ω : State} {id : Ident} (hnone : Ω id = none) (w : Val) :
    (Ω.set id w).erase id = Ω := by
  apply State.ext
  · intro id'
    simp only [State.erase_apply, State.set_apply]
    by_cases h : id' == id
    · have hEq : id' = id := eq_of_beq h
      subst hEq
      simp [hnone]
    · simp [h]
  · rfl

theorem State.FreshAbsId.set {Ω : State} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) (id : Ident) (w : Val) :
    (Ω.set id w).FreshAbsId absId :=
  hfresh

/-- Derived Rule `Le-Reborrow-MutBorrow-Abs` (Figure 8 & Figure 40 of arXiv:2404.02680):
    `Ω[borrow^m ℓ₀ v] ≤ Ω[borrow^m ℓ₁ v], A { borrow^m ℓ₀ _, loan^m ℓ₁ }`
    derived from `Le-Reborrow-MutBorrow` + `Le-ToAbs` (`ToAbs-MutBorrow` + `ToAbs-MutLoan`). -/
theorem StateRel.le_reborrow_mutBorrow_abs {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan}
    {v : Val} {τ : Ty} {u : Unnamed} {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = none)
    (hfreshAbs : Ω₁.FreshAbsId absId)
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
    StateRel Ω_l
      (Ω₁.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] }) := by
  have hstep₁ : StateRel Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) :=
    StateRel.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq
  have htoAbs : ToAbs (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))
      [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] }] :=
    ToAbs.mutBorrow absId regions rfl (ToAbs.mutLoan (absId + 1) regions ℓ₁ τ) (by simp) rfl
  have hstep₂ :=
    StateRel.toAbs (Ω_l := Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))
      (u := u) (State.set_self Ω₁ (.unnamed u) _) htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact hfreshAbs.set (.unnamed u) _)
  rw [State.erase_set_of_none hfreshAnon] at hstep₂
  exact StateRel.trans hstep₁ hstep₂

/-- Derived Rule `Le-Reborrow-MutLoan-Abs` (Figure 40 of arXiv:2404.02680):
    `Ω[loan^m ℓ₀] ≤ Ω[loan^m ℓ₁], A { borrow^m ℓ₁ _, loan^m ℓ₀ }`
    derived from `Le-Fresh-MutLoan` + `Le-ToAbs` (`ToAbs-MutBorrow` + `ToAbs-MutLoan`). -/
theorem StateRel.le_reborrow_mutLoan_abs {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan}
    {τ : Ty} {u : Unnamed} {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h = some (.loanMut ℓ₀ τ))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h (.loanMut ℓ₁ τ) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = none)
    (hfreshAbs : Ω₁.FreshAbsId absId)
    (hnotInShr : h.insideSharedValue = Bool.false := by decide)
    (hnotInAbs : h.insideAbs = Bool.false := by decide) :
    StateRel Ω_l
      (Ω₁.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ₁ (.ignored τ), .loanMut ℓ₀ τ] }) := by
  have hstep₁ : StateRel Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ₁ (.loanMut ℓ₀ τ))) :=
    StateRel.freshMutLoan hlook hfreshLoan hupd hfreshAnon rfl hnotInShr hnotInAbs
  have htoAbs : ToAbs (.borrowMut ℓ₁ (.loanMut ℓ₀ τ))
      [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₁ (.ignored τ), .loanMut ℓ₀ τ] }] :=
    ToAbs.mutBorrow absId regions rfl (ToAbs.mutLoan (absId + 1) regions ℓ₀ τ) (by simp) rfl
  have hstep₂ :=
    StateRel.toAbs (Ω_l := Ω₁.set (.unnamed u) (.borrowMut ℓ₁ (.loanMut ℓ₀ τ)))
      (u := u) (State.set_self Ω₁ (.unnamed u) _) htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact hfreshAbs.set (.unnamed u) _)
  rw [State.erase_set_of_none hfreshAnon] at hstep₂
  exact StateRel.trans hstep₁ hstep₂

/-- Derived Rule `Le-Fresh-MutLoan-Abs` (Figure 40 of arXiv:2404.02680):
    `Ω[v] ≤ Ω[loan^m ℓ], A { borrow^m ℓ _ }` when `no borrows, loans, ⊥ ∈ v`,
    derived from `Le-Fresh-MutLoan` + `Le-ToAbs` (`ToAbs-MutBorrow` + `ToAbs-Empty`). -/
theorem StateRel.le_fresh_mutLoan_abs {Ω_l Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan}
    {τ : Ty} {u : Unnamed} {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h = some v)
    (hnoLoansBorrows : v.hasNoLoansOrBorrows = Bool.true)
    (hnoBorBot : v.hasNoBorrowsOrBot = Bool.true)
    (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = none)
    (hfreshAbs : Ω₁.FreshAbsId absId)
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hty : v.ty = τ := by first | rfl | assumption)
    (hnotInShr : h.insideSharedValue = Bool.false := by decide)
    (hnotInAbs : h.insideAbs = Bool.false := by decide) :
    StateRel Ω_l
      (Ω₁.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ (.ignored τ)] }) := by
  have hstep₁ : StateRel Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) :=
    StateRel.freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs
  have htoAbs : ToAbs (.borrowMut ℓ v)
      [{ absId := absId, regions := regions, vals := [.borrowMut ℓ (.ignored τ)] }] :=
    ToAbs.mutBorrow absId regions hnoBorBot (ToAbs.empty hnoLoansBorrows) (by simp) hsize hty
  have hstep₂ :=
    StateRel.toAbs (Ω_l := Ω₁.set (.unnamed u) (.borrowMut ℓ v))
      (u := u) (State.set_self Ω₁ (.unnamed u) _) htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact hfreshAbs.set (.unnamed u) _)
  rw [State.erase_set_of_none hfreshAnon] at hstep₂
  exact StateRel.trans hstep₁ hstep₂

/-! ## Multiset Semantics & Hole Relocation Under `StateRel.absPerm` -/

/-- Any hole lookup and update in `Ω_l` transfers across `StateRel.absPerm` (`A.vals.Perm vals'`)
    to a relocated hole `h'` in `Ω_l.updateAbsVals A.absId vals'` whose updated state `Ω₁'`
    again refines `Ω₁` via `StateRel.absPerm`. -/
theorem StateRel.lookup_update_of_absPerm {Ω_l : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω_l.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {h : Hole} {v : Val} (hlook : Ω_l.lookup h = some v)
    (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
    ∃ h' : Hole,
      h'.absId? = h.absId? ∧
      h'.insideAbs = h.insideAbs ∧
      h'.insideBorrowedValue = h.insideBorrowedValue ∧
      h'.insideSharedValue = h.insideSharedValue ∧
      (h.insideAbs = Bool.false → h' = h) ∧
      (Ω_l.updateAbsVals A.absId vals').lookup h' = some v ∧
      ∀ (w : Val) (Ω₁ : State), Ω_l.update h w = some Ω₁ →
        ∃ Ω₁' : State,
          (Ω_l.updateAbsVals A.absId vals').update h' w = some Ω₁' ∧
          StateRel Ω₁ Ω₁' := by
  obtain ⟨h', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hlook', hupd⟩ :=
    State.lookup_update_of_perm_absVals hA hperm hlook
  refine ⟨h', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hlook', ?_⟩
  intro w Ω₁ hupd₁
  obtain ⟨A₁, vals₁', hA₁, hperm₁, hupd₁'⟩ := hupd w Ω₁ hupd₁
  have hId : A₁.absId = A.absId := by
    simp only [State.findAbs?] at hA₁
    exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA₁)
  have huniq₁ : Ω₁.UniqueAbsAt A₁.absId := hId ▸ (huniq.of_update hupd₁)
  refine ⟨Ω₁.updateAbsVals A.absId vals₁', hupd₁', ?_⟩
  rw [← hId]
  exact StateRel.absPerm (hId ▸ hA₁) hperm₁ huniq₁

/-- Place resolution (`ResolvePlace`) transfers across `StateRel.absPerm`, preserving hole
    flags, lookup values, and `StateRel` after hole updates. -/
theorem StateRel.resolvePlace_of_absPerm {Ω_l : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω_l.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {k : Cap} {p : Place} {h : Hole} (hres : ResolvePlace Ω_l k p h)
    (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
    ∃ h' : Hole,
      ResolvePlace (Ω_l.updateAbsVals A.absId vals') k p h' ∧
      h'.absId? = h.absId? ∧
      h'.insideAbs = h.insideAbs ∧
      h'.insideBorrowedValue = h.insideBorrowedValue ∧
      h'.insideSharedValue = h.insideSharedValue ∧
      (h.insideAbs = Bool.false → h' = h) ∧
      ∀ v : Val, Ω_l.lookup h = some v →
        (Ω_l.updateAbsVals A.absId vals').lookup h' = some v ∧
        ∀ (w : Val) (Ω₁ : State), Ω_l.update h w = some Ω₁ →
          ∃ Ω₁' : State,
            (Ω_l.updateAbsVals A.absId vals').update h' w = some Ω₁' ∧
            StateRel Ω₁ Ω₁' := by
  obtain ⟨h', hres', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hprop⟩ :=
    hres.of_perm_absVals hA hperm
  refine ⟨h', hres', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, ?_⟩
  intro v hlook
  obtain ⟨hlook', hupd⟩ := hprop v hlook
  refine ⟨hlook', ?_⟩
  intro w Ω₁ hupd₁
  obtain ⟨A₁, vals₁', hA₁, hperm₁, hupd₁'⟩ := hupd w Ω₁ hupd₁
  have hId : A₁.absId = A.absId := by
    simp only [State.findAbs?] at hA₁
    exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA₁)
  have huniq₁ : Ω₁.UniqueAbsAt A₁.absId := hId ▸ (huniq.of_update hupd₁)
  refine ⟨Ω₁.updateAbsVals A.absId vals₁', hupd₁', ?_⟩
  rw [← hId]
  exact StateRel.absPerm (hId ▸ hA₁) hperm₁ huniq₁

/-- Place reading (`ReadPlace`) is preserved across `StateRel.absPerm`. -/
theorem StateRel.readPlace_of_absPerm {Ω_l : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω_l.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {k : Cap} {p : Place} {v : Val} (hread : ReadPlace Ω_l k p v) :
    ReadPlace (Ω_l.updateAbsVals A.absId vals') k p v :=
  hread.of_perm_absVals hA hperm

/-- Commuting two value sublists `vs₁ ++ vs₂` and `vs₂ ++ vs₁` inside a region abstraction `A`
    is a valid `StateRel` step via `StateRel.absPerm`. -/
theorem StateRel.absPerm_append_comm {Ω_l : State} {A : RegionAbs} {vs₁ vs₂ : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = vs₁ ++ vs₂)
    (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
    StateRel Ω_l (Ω_l.updateAbsVals A.absId (vs₂ ++ vs₁)) := by
  refine StateRel.absPerm hA ?_ huniq
  rw [hvals]
  exact List.perm_append_comm

/-- Non-adjacent duplicate shared borrows `pre ++ [borrow^s ℓ] ++ mid ++ [borrow^s ℓ] ++ suf`
    inside a region abstraction `A` can be deduplicated to `pre ++ [borrow^s ℓ] ++ mid ++ suf`
    by permuting the two shared borrows together (`absPerm`) and applying `absEndDupSharedBorrow`. -/
theorem StateRel.absEndDupSharedBorrow_nonAdj {Ω_l : State} {A : RegionAbs} {ℓ : Loan}
    {pre mid suf : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.borrowShr ℓ] ++ mid ++ [.borrowShr ℓ] ++ suf)
    (hloan : ∃ h_loan v_loan, Ω_l.lookup h_loan = some (.loanShr ℓ v_loan))
    (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
    StateRel Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ mid ++ suf)) := by
  let vals_adj := pre ++ [.borrowShr ℓ, .borrowShr ℓ] ++ (mid ++ suf)
  have hperm : A.vals.Perm vals_adj := by
    rw [hvals]
    have hcomm := (List.perm_append_comm (l₁ := mid) (l₂ := [.borrowShr ℓ])).append_right suf
    have hcons := List.Perm.cons (.borrowShr ℓ) hcomm
    have happ := List.Perm.append_left pre hcons
    simpa only [vals_adj, List.append_assoc, List.cons_append, List.nil_append] using happ
  have hstep₁ : StateRel Ω_l (Ω_l.updateAbsVals A.absId vals_adj) :=
    StateRel.absPerm hA hperm huniq
  let A_adj : RegionAbs := { A with vals := vals_adj }
  have hA_adj : (Ω_l.updateAbsVals A.absId vals_adj).findAbs? A_adj.absId = some A_adj :=
    State.findAbs?_updateAbsVals_self hA vals_adj
  have hloan_adj : ∃ h_loan v_loan, (Ω_l.updateAbsVals A.absId vals_adj).lookup h_loan = some (.loanShr ℓ v_loan) := by
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan
    obtain ⟨h_l', _, _, _, _, _, hlook_l', _⟩ := State.lookup_update_of_perm_absVals hA hperm hlook_l
    exact ⟨h_l', v_l, hlook_l'⟩
  have huniq_adj : (Ω_l.updateAbsVals A.absId vals_adj).UniqueAbsAt A_adj.absId :=
    (State.uniqueAbsAt_updateAbsVals Ω_l A.absId vals_adj A.absId).mpr huniq
  have hstep₂ : StateRel (Ω_l.updateAbsVals A.absId vals_adj)
      ((Ω_l.updateAbsVals A.absId vals_adj).updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ (mid ++ suf))) :=
    StateRel.absEndDupSharedBorrow (A := A_adj) hA_adj rfl hloan_adj huniq_adj
  rw [State.updateAbsVals_updateAbsVals, ← List.append_assoc] at hstep₂
  exact StateRel.trans hstep₁ hstep₂

/-- Two states `Ω₁` and `Ω₂` have disjoint domains and disjoint region abstraction identifiers. -/
def State.Disjoint (Ω₁ Ω₂ : State) : Prop :=
  (∀ id : Ident, Ω₁ id = none ∨ Ω₂ id = none) ∧
  (∀ absId : AbsId, Ω₁.FreshAbsId absId ∨ Ω₂.FreshAbsId absId)

/-- Disjoint union of two states `Ω₁ ∪ Ω₂` (bindings in `Ω₂` are added to `Ω₁`, and `abs` lists are appended). -/
def State.union (Ω₁ Ω₂ : State) : State :=
  let Ω_env := (Iris.Std.FiniteMap.toList (M := StateF) Ω₂.env).foldr (fun (id, v) acc => acc.set id v) Ω₁
  { env := Ω_env.env, abs := Ω₁.abs ++ Ω₂.abs }

/-- Frame condition `Framable Ω_f Ω` (`framable Ω_f Ω` in Figure 43 of arXiv:2404.02680):
    1. `borrow^{s,m,r} ∉ Ω_f` (`¬ Ω_f.containsAnyBorrow`);
    2. `∀ ℓ ∈ Ω_f, ℓ ∉ Ω` (`∀ ℓ : Loan, Ω_f.containsLoan ℓ → Ω.FreshLoan ℓ`). -/
def Framable (Ω_f Ω : State) : Prop :=
  ¬ Ω_f.containsAnyBorrow ∧
  ∀ ℓ : Loan, Ω_f.containsLoan ℓ → Ω.FreshLoan ℓ

/-! ## `StateRel` Variable Domain Invariants -/

@[simp]
theorem State.substLoan_eq_none_iff (Ω : State) (id : Ident) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old) id = none ↔ Ω id = none := by
  simp

theorem State.update_eq_none_of_eq_none {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') {id : Ident} (hnone : Ω' id = none) :
    Ω id = none := by
  by_cases hr : h.root = .id id
  · obtain ⟨v₀, hv₀⟩ := update_root_id_isSome hupd hr
    rw [hnone] at hv₀
    contradiction
  · rw [← update_apply_ne_root hupd hr, hnone]

theorem State.root_ne_id_of_lookup_of_eq_none {Ω : State} {h : Hole} {v : Val} {id : Ident}
    (hlook : Ω.lookup h = some v) (hnone : Ω id = none) :
    h.root ≠ .id id := by
  intro hr
  obtain ⟨v₀, hv₀⟩ := lookup_root_isSome hlook
  rw [hr] at hv₀
  simp [Hole.ofRoot, lookup, hnone] at hv₀

theorem State.updateAll_eq_none_of_eq_none {Ω Ω' : State} {hs : List Hole} {w : Val}
    (hupds : Ω.updateAll hs w = some Ω') {id : Ident} (hnone : Ω' id = none) :
    Ω id = none := by
  induction hs generalizing Ω with
  | nil =>
    simp [updateAll] at hupds
    subst hupds
    exact hnone
  | cons h hs ih =>
    simp only [updateAll] at hupds
    cases hupd₁ : Ω.update h w with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      exact update_eq_none_of_eq_none hupd₁ (ih hupds)

theorem State.updateAll_apply_of_forall_root_ne {Ω Ω' : State} {hs : List Hole} {w : Val} {id : Ident}
    (hupds : Ω.updateAll hs w = some Ω') (hne : ∀ h ∈ hs, h.root ≠ .id id) :
    Ω' id = Ω id := by
  induction hs generalizing Ω with
  | nil =>
    simp [updateAll] at hupds
    subst hupds
    rfl
  | cons h hs ih =>
    simp only [updateAll] at hupds
    cases hupd₁ : Ω.update h w with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      rw [ih hupds (fun h' hh' => hne h' (.tail h hh')),
          update_apply_ne_root hupd₁ (hne h (.head hs))]

theorem State.forall_root_ne_of_lookupAll_of_eq_none {Ω : State} {hs : List Hole} {v : Val} {id : Ident}
    (hlooks : Ω.lookupAll hs v) (hnone : Ω id = none) :
    ∀ h ∈ hs, h.root ≠ .id id := by
  intro h hh
  exact root_ne_id_of_lookup_of_eq_none (hlooks h hh) hnone

/-- `StateRel` preserves named variable domain membership (`Ω_l (.var x) = none ↔ Ω_r (.var x) = none`). -/
theorem RewriteBorrowShr.eq_none_iff {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) (id : Ident) :
    Ω₀ id = none ↔ Ω₁ id = none := by
  induction hrew with
  | refl => exact Iff.rfl
  | step _ hlook hupd _ ih => exact ih.trans (State.update_eq_none_iff hlook hupd id).symm

theorem RewriteBorrowShrRes.eq_none_iff {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) (id : Ident) :
    Ω₀ id = none ↔ Ω₁ id = none := by
  induction hrew with
  | refl => exact Iff.rfl
  | stepShr _ hlook hupd _ ih => exact ih.trans (State.update_eq_none_iff hlook hupd id).symm
  | stepRes _ hlook hupd _ ih => exact ih.trans (State.update_eq_none_iff hlook hupd id).symm

theorem RewriteBorrowShrList.eq_none_iff {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrList splits Ω₀ Ω₁) (id : Ident) :
    Ω₀ id = none ↔ Ω₁ id = none := by
  induction hrew with
  | nil _ => exact Iff.rfl
  | cons hstep _ ih => exact (hstep.eq_none_iff id).trans ih

theorem StateRel.var_eq_none_iff {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r) (x : Var) :
    Ω_l (.var x) = none ↔ Ω_r (.var x) = none := by
  induction hrel with
  | refl _ => exact Iff.rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | toSymbolic hlook _ _ hupd _ _ _ =>
    exact (State.update_eq_none_iff hlook hupd (.var x)).symm
  | moveValue hlook _ _ _ hupd _ _ =>
    have h₁ := (State.update_eq_none_iff hlook hupd (.var x)).symm
    simpa using h₁
  | toAbs _ _ _ _ =>
    simp
  | mergeAbs _ _ _ _ _ _ _ _ _ =>
    exact Iff.rfl
  | clearAbs _ _ _ =>
    exact Iff.rfl
  | freshMutLoan hlook _ hupd _ _ _ _ =>
    have h₁ := (State.update_eq_none_iff hlook hupd (.var x)).symm
    simpa using h₁
  | freshSharedLoan hlook _ hupd _ _ _ =>
    exact (State.update_eq_none_iff hlook hupd (.var x)).symm
  | reborrowMutBorrow hlook _ hupd _ _ _ =>
    have h₁ := (State.update_eq_none_iff hlook hupd (.var x)).symm
    simpa using h₁
  | freshSharedBorrow _ _ =>
    simp
  | reborrowSharedLoan hlook _ _ _ hupd _ hrew _ _ _ _ _ _ _ hrewSplits =>
    have h₁ := ((State.update_eq_none_iff hlook hupd (.var x)).symm).trans (hrew.eq_none_iff (.var x))
    have h₂ := h₁.trans (hrewSplits.eq_none_iff (.var x))
    simpa using h₂
  | absEndSharedLoan _ hlook _ hupd _ _ =>
    exact (State.update_eq_none_iff hlook hupd (.var x)).symm
  | absEndDupSharedBorrow _ _ _ _ =>
    exact Iff.rfl
  | reborrowSharedBorrow hloan _ _ _ hupd hrew _ _ _ _ _ _ hrewSplits =>
    have h₁ := ((State.update_eq_none_iff hloan hupd (.var x)).symm).trans (hrew.eq_none_iff (.var x))
    have h₂ := h₁.trans (hrewSplits.eq_none_iff (.var x))
    simpa using h₂
  | absClearValue _ _ _ _ =>
    exact Iff.rfl
  | absDeconstructPair _ _ _ _ _ =>
    exact Iff.rfl
  | absDeconstructSum _ _ _ _ _ =>
    exact Iff.rfl
  | anonValue _ _ =>
    simp
  | absPerm _ _ _ =>
    exact Iff.rfl
  | substLoan _ _ =>
    simp

/-- `StateRel` preserves variable domain membership (`Ω_l.inDom x ↔ Ω_r.inDom x`). -/
theorem StateRel.inDom_iff {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r) (x : Var) :
    Ω_l.inDom x ↔ Ω_r.inDom x := by
  simp only [State.inDom, Option.isSome_iff_ne_none, ne_eq, hrel.var_eq_none_iff x]

/-- `StateRel` preserves `State.freshVarShift` since `Ω_l` and `Ω_r` have the same bound program variables. -/
theorem StateRel.freshVarShift_eq {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r) :
    Ω_l.freshVarShift = Ω_r.freshVarShift := by
  apply State.freshVarShift_eq_of_var_dom_iff
  intro x
  exact hrel.inDom_iff x

theorem MergeAbs.vals_subset {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) {w : Val} (hw : w ∈ A.vals) :
    w ∈ A₀.vals ∨ w ∈ A₁.vals := by
  induction h with
  | union A₀ A₁ _ =>
    exact List.mem_append.mp hw
  | @mutCancel A₀ A₁ A ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    rcases ih hw with h₀ | h₁
    · left; rw [hvals₀]
      rcases List.mem_append.mp h₀ with hpre | hsuf
      · exact List.mem_append_left _ (List.mem_append_left _ hpre)
      · exact List.mem_append_right _ hsuf
    · right; rw [hvals₁]
      rcases List.mem_append.mp h₁ with hpre | hsuf
      · exact List.mem_append_left _ (List.mem_append_left _ hpre)
      · exact List.mem_append_right _ hsuf
  | @sharedCancel A₀ A₁ A ℓ v pre₁ suf₁ _ hvals₁ _ ih =>
    rcases ih hw with h₀ | h₁
    · exact Or.inl h₀
    · right; rw [hvals₁]
      rcases List.mem_append.mp h₁ with hpre | hsuf
      · exact List.mem_append_left _ (List.mem_append_left _ hpre)
      · exact List.mem_append_right _ hsuf

theorem RewriteBorrowShr.abs_map_absId_eq {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) :
    Ω₂.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId := by
  induction hrew with
  | refl => rfl
  | step _ _ hupd _ ih => exact (State.abs_map_absId_update hupd).trans ih

theorem RewriteBorrowShrRes.abs_map_absId_eq {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) :
    Ω₂.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId := by
  induction hrew with
  | refl => rfl
  | stepShr _ _ hupd _ ih => exact (State.abs_map_absId_update hupd).trans ih
  | stepRes _ _ hupd _ ih => exact (State.abs_map_absId_update hupd).trans ih

theorem RewriteBorrowShrList.abs_map_absId_eq {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) :
    Ω₂.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId := by
  induction hrew with
  | nil _ => rfl
  | cons hstep _ ih => exact ih.trans (RewriteBorrowShr.abs_map_absId_eq hstep)

theorem SharedReborrowVal.containsLoanMut_fresh {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hp : SharedReborrowVal Ω v v_k v_f splits) (ℓ : Loan) :
    v_f.containsLoanMut ℓ = Bool.false := by
  induction hp with
  | lit => rfl
  | borrowShr => rfl
  | sym hplain => simp [Val.containsLoanMut]
  | left _ _ ih => exact ih
  | right _ _ ih => exact ih
  | pair _ _ _ iha ihb => simp [Val.containsLoanMut, iha, ihb]
  | loanShr_keep _ ih => exact ih
  | loanShr_fresh _ ih => simp [Val.containsLoanMut, ih]
  | loanShr_split_keep _ ih => simp [Val.containsLoanMut, ih]
  | loanShr_split_fresh _ ih => simp [Val.containsLoanMut, ih]

theorem SharedReborrowVal.containsLoanMut_keep {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hp : SharedReborrowVal Ω v v_k v_f splits) (ℓ : Loan) :
    v_k.containsLoanMut ℓ = Bool.false := by
  induction hp with
  | lit => rfl
  | borrowShr => rfl
  | sym hplain => exact Val.containsLoanMut_of_isPlainVal hplain ℓ
  | left _ _ ih => exact ih
  | right _ _ ih => exact ih
  | pair _ _ _ iha ihb => simp [Val.containsLoanMut, iha, ihb]
  | loanShr_keep _ ih => simp [Val.containsLoanMut, ih]
  | loanShr_fresh _ ih => exact ih
  | loanShr_split_keep _ ih => simp [Val.containsLoanMut, ih]
  | loanShr_split_fresh _ ih => simp [Val.containsLoanMut, ih]

theorem State.set_comm_of_ne (Ω : State) {id₁ id₂ : Ident} (hne : id₁ ≠ id₂) (v₁ v₂ : Val) :
    (Ω.set id₁ v₁).set id₂ v₂ = (Ω.set id₂ v₂).set id₁ v₁ := by
  apply State.ext
  · intro id'
    simp only [State.set_apply]
    by_cases h₁ : id' = id₁
    · subst h₁
      have h₂ : id' ≠ id₂ := hne
      simp [h₂]
    · by_cases h₂ : id' = id₂
      · subst h₂; simp [h₁]
      · simp [h₁, h₂]
  · rfl

theorem State.FreshSym.set_eq_of_containsSym_eq {Ω : State} {id : Ident} {w₁ w₂ : Val} {σ : SymId}
    (hsym : ∀ σ', w₂.containsSym σ' = w₁.containsSym σ')
    (hf : (Ω.set id w₁).FreshSym σ) :
    (Ω.set id w₂).FreshSym σ := by
  rintro (⟨id', z, hget, hcon⟩ | hA)
  · by_cases heq : id' = id
    · subst heq
      rw [State.set_self] at hget
      injection hget with hz; subst hz
      rw [hsym] at hcon
      exact hf (Or.inl ⟨id', w₁, State.set_self _ _ _, hcon⟩)
    · rw [State.set_ne _ _ heq] at hget
      exact hf (Or.inl ⟨id', z, by rw [State.set_ne _ _ heq, hget], hcon⟩)
  · exact hf (Or.inr hA)

theorem State.FreshLoan.containsLoan_false_of_mem_abs {Ω : State} {ℓ : Loan} {A : RegionAbs}
    (hf : Ω.FreshLoan ℓ) (hA : A ∈ Ω.abs) {w : Val} (hw : w ∈ A.vals) :
    w.containsLoan ℓ = Bool.false := by
  cases hc : w.containsLoan ℓ with
  | false => rfl
  | true =>
    exfalso
    exact hf (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨w, hw, hc⟩⟩)

alias State.FreshLoan.containsLoan_false_of_mem_abs' := State.FreshLoan.containsLoan_false_of_mem_abs

theorem State.containsLoanShr_set {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hls : Ω.containsLoanShr ℓ) (hnone : Ω id = none) :
    (Ω.set id v).containsLoanShr ℓ := by
  rcases hls with ⟨id', w, hlook, hc⟩ | ⟨A, hA, hc⟩
  · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
    exact Or.inl ⟨id', w, by rw [State.set_ne _ _ hne, hlook], hc⟩
  · exact Or.inr ⟨A, hA, hc⟩

theorem State.containsLoanShr_set_of_none {Ω : State} {id : Ident} {w : Val} {ℓ : Loan}
    (hnone : Ω id = Option.none) (hc : Ω.containsLoanShr ℓ) :
    (Ω.set id w).containsLoanShr ℓ := State.containsLoanShr_set hc hnone

theorem Val.containsLoanShr_false_of_lookup_not_containsLoanShr {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hno : ¬ Ω.containsLoanShr ℓ) :
    v.containsLoanShr ℓ = Bool.false := by
  induction h generalizing v with
  | id i =>
    rcases Bool.eq_false_or_eq_true (v.containsLoanShr ℓ) with ht | hf
    · exfalso; exact hno (Or.inl ⟨i, v, hlook, ht⟩)
    · exact hf
  | abs id₀ idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      rcases Bool.eq_false_or_eq_true (v.containsLoanShr ℓ) with ht | hf
      · exfalso
        refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
        simp only [RegionAbs.containsLoanShr, List.any_eq_true]
        exact ⟨v, List.mem_of_getElem? hlook, ht⟩
      · exact hf
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;> have hp := ih ‹_› <;> simp_all [Val.containsLoanShr]

theorem State.not_containsLoanShr_of_update_any {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hno : ¬ Ω.containsLoanShr ℓ)
    (hw : w.containsLoanShr ℓ = Bool.false) :
    ¬ Ω'.containsLoanShr ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd
    rintro (⟨id', v', hget, hcon⟩ | ⟨A, hA, hcon⟩)
    · simp only [State.set_apply] at hget
      split at hget
      · cases hget; rw [hw] at hcon; contradiction
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)
  | abs id₀ idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      cases hupd
      rintro (⟨id', v', hget, hcon⟩ | ⟨B', hB', hcon⟩)
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hEq : B.absId == id₀
        · simp only [hEq, ↓reduceIte, RegionAbs.containsLoanShr, List.any_eq_true] at hcon
          obtain ⟨u, hu, hucon⟩ := hcon
          rcases List.mem_or_eq_of_mem_set hu with huA | rfl
          · refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
            simp only [RegionAbs.containsLoanShr, List.any_eq_true]
            exact ⟨u, huA, hucon⟩
          · rw [hw] at hucon; contradiction
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
          exact hno (Or.inr ⟨B, hB, hcon⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanShr_false_of_lookup_not_containsLoanShr hpair hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanShr, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanShr_false_of_lookup_not_containsLoanShr hpair hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanShr, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := Val.containsLoanShr_false_of_lookup_not_containsLoanShr hloan hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanShr, hp.1, hw])

theorem Val.containsLoanMut_false_of_lookup_not_containsLoanMut {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hno : ¬ Ω.containsLoanMut ℓ) :
    v.containsLoanMut ℓ = Bool.false := by
  induction h generalizing v with
  | id i =>
    rcases Bool.eq_false_or_eq_true (v.containsLoanMut ℓ) with ht | hf
    · exfalso; exact hno (Or.inl ⟨i, v, hlook, ht⟩)
    · exact hf
  | abs id₀ idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      rcases Bool.eq_false_or_eq_true (v.containsLoanMut ℓ) with ht | hf
      · exfalso
        refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
        simp only [RegionAbs.containsLoanMut, List.any_eq_true]
        exact ⟨v, List.mem_of_getElem? hlook, ht⟩
      · exact hf
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;> have hp := ih ‹_› <;> simp_all [Val.containsLoanMut]

theorem State.not_containsLoanMut_of_update_any {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hno : ¬ Ω.containsLoanMut ℓ)
    (hw : w.containsLoanMut ℓ = Bool.false) :
    ¬ Ω'.containsLoanMut ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd
    rintro (⟨id', v', hget, hcon⟩ | ⟨A, hA, hcon⟩)
    · simp only [State.set_apply] at hget
      split at hget
      · cases hget; rw [hw] at hcon; contradiction
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)
  | abs id₀ idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      cases hupd
      rintro (⟨id', v', hget, hcon⟩ | ⟨B', hB', hcon⟩)
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hEq : B.absId == id₀
        · simp only [hEq, ↓reduceIte, RegionAbs.containsLoanMut, List.any_eq_true] at hcon
          obtain ⟨u, hu, hucon⟩ := hcon
          rcases List.mem_or_eq_of_mem_set hu with huA | rfl
          · refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
            simp only [RegionAbs.containsLoanMut, List.any_eq_true]
            exact ⟨u, huA, hucon⟩
          · rw [hw] at hucon; contradiction
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
          exact hno (Or.inr ⟨B, hB, hcon⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanMut_false_of_lookup_not_containsLoanMut hpair hno
      simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanMut, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanMut_false_of_lookup_not_containsLoanMut hpair hno
      simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanMut, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hborrow
      have hp := Val.containsLoanMut_false_of_lookup_not_containsLoanMut hborrow hno
      simp only [Val.containsLoanMut] at hp
      exact ih hupd hw
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := Val.containsLoanMut_false_of_lookup_not_containsLoanMut hloan hno
      simp only [Val.containsLoanMut] at hp
      exact ih hupd hw

theorem Val.containsBorrowMut_false_of_lookup_not_containsBorrowMut {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hno : ¬ Ω.containsBorrowMut ℓ) :
    v.containsBorrowMut ℓ = Bool.false := by
  induction h generalizing v with
  | id i =>
    rcases Bool.eq_false_or_eq_true (v.containsBorrowMut ℓ) with ht | hf
    · exfalso; exact hno (Or.inl ⟨i, v, hlook, ht⟩)
    · exact hf
  | abs id₀ idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      rcases Bool.eq_false_or_eq_true (v.containsBorrowMut ℓ) with ht | hf
      · exfalso
        refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
        simp only [RegionAbs.containsBorrowMut, List.any_eq_true]
        exact ⟨v, List.mem_of_getElem? hlook, ht⟩
      · exact hf
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;> have hp := ih ‹_› <;> simp_all [Val.containsBorrowMut]

theorem State.not_containsBorrowMut_of_update_any {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hno : ¬ Ω.containsBorrowMut ℓ)
    (hw : w.containsBorrowMut ℓ = Bool.false) :
    ¬ Ω'.containsBorrowMut ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd
    rintro (⟨id', v', hget, hcon⟩ | ⟨A, hA, hcon⟩)
    · simp only [State.set_apply] at hget
      split at hget
      · cases hget; rw [hw] at hcon; contradiction
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)
  | abs id₀ idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      cases hupd
      rintro (⟨id', v', hget, hcon⟩ | ⟨B', hB', hcon⟩)
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hEq : B.absId == id₀
        · simp only [hEq, ↓reduceIte, RegionAbs.containsBorrowMut, List.any_eq_true] at hcon
          obtain ⟨u, hu, hucon⟩ := hcon
          rcases List.mem_or_eq_of_mem_set hu with huA | rfl
          · refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
            simp only [RegionAbs.containsBorrowMut, List.any_eq_true]
            exact ⟨u, huA, hucon⟩
          · rw [hw] at hucon; contradiction
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
          exact hno (Or.inr ⟨B, hB, hcon⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsBorrowMut_false_of_lookup_not_containsBorrowMut hpair hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowMut, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsBorrowMut_false_of_lookup_not_containsBorrowMut hpair hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowMut, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hborrow
      have hp := Val.containsBorrowMut_false_of_lookup_not_containsBorrowMut hborrow hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowMut, hp.1, hw])
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := Val.containsBorrowMut_false_of_lookup_not_containsBorrowMut hloan hno
      simp only [Val.containsBorrowMut] at hp
      exact ih hupd hw

theorem not_contains_of_update_bot {Ω Ω' : State} {h : Hole} {ℓ : Loan}
    (hupd : Ω.update h .bot = some Ω')
    (hno : ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ) :
    ¬ Ω'.containsLoanShr ℓ ∧ ¬ Ω'.containsLoanMut ℓ ∧ ¬ Ω'.containsBorrowMut ℓ := by
  refine ⟨State.not_containsLoanShr_of_update_any hupd hno.1 rfl,
          State.not_containsLoanMut_of_update_any hupd hno.2.1 rfl,
          State.not_containsBorrowMut_of_update_any hupd hno.2.2 rfl⟩

theorem not_contains_of_update_canEndMutBor {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hvalid : w.canEndMutBor = Bool.true)
    (hno_bm : w.containsBorrowMut ℓ = Bool.false)
    (hno : ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ) :
    ¬ Ω'.containsLoanShr ℓ ∧ ¬ Ω'.containsLoanMut ℓ ∧ ¬ Ω'.containsBorrowMut ℓ := by
  refine ⟨State.not_containsLoanShr_of_update_any hupd hno.1 (Val.containsLoanShr_of_canEndMutBor hvalid ℓ),
          State.not_containsLoanMut_of_update_any hupd hno.2.1 (Val.containsLoanMut_of_canEndMutBor hvalid ℓ),
          State.not_containsBorrowMut_of_update_any hupd hno.2.2 hno_bm⟩

theorem RewriteBorrowShr.preserves_noLoanMut {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hno : ¬ Ω₁.containsLoanMut ℓ) :
    ¬ Ω₂.containsLoanMut ℓ := by
  induction hrew with
  | refl => exact hno
  | step _ _ hupd _ ih =>
    exact State.not_containsLoanMut_of_update_any hupd ih rfl

theorem RewriteBorrowShrRes.preserves_noLoanMut {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hno : ¬ Ω₁.containsLoanMut ℓ) :
    ¬ Ω₂.containsLoanMut ℓ := by
  induction hrew with
  | refl => exact hno
  | stepShr _ _ hupd _ ih | stepRes _ _ hupd _ ih =>
    exact State.not_containsLoanMut_of_update_any hupd ih rfl

theorem ne_of_lookup_loanMut_of_not_containsLoanMut {ℓ ℓ' : Loan} {Ω : State} {h : Hole} {τ : Ty}
    (hlook : Ω.lookup h = some (.loanMut ℓ τ)) (_huniq : h.UniqueAbsIn Ω)
    (hno : ¬ Ω.containsLoanMut ℓ') : ℓ ≠ ℓ' := by
  rintro rfl
  have hf := Val.containsLoanMut_false_of_lookup_not_containsLoanMut hlook hno
  simp [Val.containsLoanMut] at hf

theorem State.freshAbsId_of_update {Ω Ω' : State} {h : Hole} {w : Val} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) (hupd : Ω.update h w = some Ω') :
    Ω'.FreshAbsId absId := by
  induction h generalizing w Ω' with
  | id _ => simp [State.update] at hupd; subst hupd; exact hfresh
  | abs a idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    rintro ⟨B', hB', hId⟩
    simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    have hId' : B.absId = absId := by split at hId <;> exact hId
    exact hfresh ⟨B, hB, hId'⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;>
      (split at hupd <;> try contradiction) <;> exact ih hupd

theorem RewriteBorrowShr.preserves_freshAbsId {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) {absId : AbsId}
    (hf : Ω₁.FreshAbsId absId) : Ω₂.FreshAbsId absId := by
  intro ⟨A, hA, hid⟩
  have hmem : absId ∈ Ω₂.abs.map RegionAbs.absId := List.mem_map.mpr ⟨A, hA, hid⟩
  rw [RewriteBorrowShr.abs_map_absId_eq hrew] at hmem
  obtain ⟨A', hA', hid'⟩ := List.mem_map.mp hmem
  exact hf ⟨A', hA', hid'⟩

theorem RewriteBorrowShrRes.preserves_freshAbsId {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) {absId : AbsId}
    (hf : Ω₁.FreshAbsId absId) : Ω₂.FreshAbsId absId := by
  intro ⟨A, hA, hid⟩
  have hmem : absId ∈ Ω₂.abs.map RegionAbs.absId := List.mem_map.mpr ⟨A, hA, hid⟩
  rw [RewriteBorrowShrRes.abs_map_absId_eq hrew] at hmem
  obtain ⟨A', hA', hid'⟩ := List.mem_map.mp hmem
  exact hf ⟨A', hA', hid'⟩

alias RewriteBorrowShr.freshAbsId := RewriteBorrowShr.preserves_freshAbsId

alias RewriteBorrowShrRes.freshAbsId := RewriteBorrowShrRes.preserves_freshAbsId

/-- Derived 0-borrow symbolic `Le-Reborrow-SharedLoan`:
    `Ω[loan^s ℓ₀ v] ≤ Ω[loan^s ℓ₁ (σ : τ)], A { borrow^s ℓ₁, loan^s ℓ₀ v }`. -/
theorem StateRel.reborrowSharedLoanZero {Ω_l Ω₁ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val}
    {σ : SymId} {τ : Ty} {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hplain : v.isPlainVal = Bool.true)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshSym : Ω_l.FreshSym σ)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ (.sym σ τ)) = some Ω₁)
    (hnoLoanShr : ∀ Ω_mid, Ω_l.update h_loan (.loanShr ℓ₁ v) = some Ω_mid → ¬ Ω_mid.containsLoanShr ℓ₀)
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hty : v.ty = τ := by first | rfl | assumption)
    (huniq : h_loan.UniqueAbsIn Ω_l := by first | trivial | decide) :
    StateRel Ω_l
      (Ω₁.pushAbs
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v] }) := by
  obtain ⟨Ω_mid, hupd_mid, hlook_mid⟩ := State.update_lookup_self hlook (.loanShr ℓ₁ v)
  have hupd_step_mid : Ω_mid.update (.step h_loan .loanShr) (.sym σ τ) = some Ω₁ := by
    have happ := State.update_append hlook_mid (.step .here .loanShr) (w := .sym σ τ) (v' := .loanShr ℓ₁ (.sym σ τ)) rfl
    simpa only [Hole.append] using happ.trans ((State.update_idem hupd_mid _).trans hupd)
  have hnoLoanShr₁ : ¬ Ω₁.containsLoanShr ℓ₀ :=
    State.not_containsLoanShr_of_update_any hupd_step_mid (hnoLoanShr Ω_mid hupd_mid) rfl
  exact StateRel.reborrowSharedLoan hlook (.sym hplain hfreshSym hsize hty)
    hfreshLoan hfreshAbs hupd hnoLoanShr₁ (.refl Ω₁) (Or.inl rfl)
    (by simp [Val.allLoansShr_eq_nil_of_isPlainVal hplain])
    (by intro _ _ _ h; simp [Val.allLoansShr_eq_nil_of_isPlainVal hplain] at h)
    huniq

/-- Derived single-hole symbolic `Le-Reborrow-SharedBorrow`:
    `Ω[borrow^s ℓ₀] ≤ Ω[borrow^s ℓ₁], A { borrow^s ℓ₀, loan^s ℓ₁ (σ : τ) }`. -/
theorem StateRel.reborrowSharedBorrow_sym {Ω_l Ω₁ : State} {h_loan h_bor : Hole} {ℓ₀ ℓ₁ : Loan}
    {v : Val} {σ : SymId} {τ : Ty} {absId : AbsId} {regions : List RegionVar}
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hplain : v.isPlainVal = Bool.true)
    (hbor : Ω_l.lookup h_bor = some (.borrowShr ℓ₀))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshSym : Ω_l.FreshSym σ)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_bor (.borrowShr ℓ₁) = some Ω₁)
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hty : v.ty = τ := by first | rfl | assumption)
    (huniq_loan : h_loan.UniqueAbsIn Ω_l := by first | trivial | decide)
    (huniq_bor : h_bor.UniqueAbsIn Ω_l := by first | trivial | decide) :
    StateRel Ω_l
      (Ω₁.pushAbs
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ (.sym σ τ)] }) := by
  have hupd_self : Ω_l.update h_loan (.loanShr ℓ₀ v) = some Ω_l :=
    State.update_self_of_lookup_uniqueAbsIn huniq_loan hloan
  exact StateRel.reborrowSharedBorrow hloan (.sym hplain hfreshSym hsize hty)
    hfreshLoan hfreshAbs hupd_self (.step (.refl Ω_l) hbor hupd huniq_bor)
    (by simp [Val.allLoansShr_eq_nil_of_isPlainVal hplain])
    (by intro _ _ _ h; simp [Val.allLoansShr_eq_nil_of_isPlainVal hplain] at h)
    huniq_loan

/-! ## `mergeAbs`-Count-Indexed Refinement (`StateRelM`) -/

/-- `mergeAbs`-count-indexed version of `StateRel`: `StateRelM m Ω_l Ω_r` witnesses `StateRel Ω_l Ω_r`
    using exactly `m` `StateRel.mergeAbs` steps. -/
inductive StateRelM : Nat → State → State → Prop where
  | refl (Ω : State) : StateRelM 0 Ω Ω
  | trans {m₁ m₂ : Nat} {Ω₀ Ω₁ Ω₂ : State}
      (h₁ : StateRelM m₁ Ω₀ Ω₁) (h₂ : StateRelM m₂ Ω₁ Ω₂) :
      StateRelM (m₁ + m₂) Ω₀ Ω₂
  | toSymbolic {Ω_l Ω_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
      (hlook : Ω_l.lookup h = some v) (hplain : v.isPlainVal = Bool.true)
      (hfresh : Ω_l.FreshSym σ) (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelM 0 Ω_l Ω_r
  | moveValue {Ω_l Ω₁ : State} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty}
      (hlook : Ω_l.lookup h = some v) (hnoOuterLoan : v.hasOuterLoan = Bool.false)
      (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
      (hupd : Ω_l.update h (.bot τ) = some Ω₁) (hfresh : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      StateRelM 0 Ω_l (Ω₁.set (.unnamed u) v)
  | toAbs {Ω_l : State} {u : Unnamed} {v : Val} {As : List RegionAbs}
      (hlook : Ω_l (.unnamed u) = some v) (htoAbs : ToAbs v As)
      (hnodup : (As.map RegionAbs.absId).Nodup) (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId) :
      StateRelM 0 Ω_l ((Ω_l.erase (.unnamed u)).pushAbsList As)
  | mergeAbs {Ω_l : State} {A₀ A₁ A : RegionAbs}
      (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId) (hmerge : MergeAbs A₀ A₁ A)
      (huniq₀ : Ω_l.UniqueAbsAt A₀.absId := by first | trivial | decide)
      (huniq₁ : Ω_l.UniqueAbsAt A₁.absId := by first | trivial | decide)
      (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId := by decide)
      (hnoDupShr : ∀ ℓ : Loan,
        A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
          ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ :=
        by intro _ h₁ h₂; rw [h₁] at *; cases h₂)
      (hnoDupMut : ∀ ℓ : Loan,
        A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
          ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false :=
        by intro _ h₁ h₂; rw [h₁] at *; cases h₂) :
      StateRelM 1 Ω_l (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)
  | clearAbs {Ω_l : State} {A : RegionAbs}
      (hA : Ω_l.findAbs? A.absId = some A) (hempty : A.vals = [])
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelM 0 Ω_l (Ω_l.removeAbs A.absId)
  | freshMutLoan {Ω_l Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
      (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
      (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide) :
      StateRelM 0 Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ v))
  | freshSharedLoan {Ω_l Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan}
      (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
      (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
      (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w := by rintro _ _ ⟨⟩)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hnotStepShr : ∀ h', h ≠ .step h' .loanShr := by rintro _ ⟨⟩) :
      StateRelM 0 Ω_l Ω_r
  | reborrowMutBorrow {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
      (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v)) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
      (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelM 0 Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))
  | freshSharedBorrow {Ω_l : State} {h : Hole} {ℓ : Loan} {v : Val} {u : Unnamed}
      (hlook : Ω_l.lookup h = some (.loanShr ℓ v)) (hfreshAnon : Ω_l (.unnamed u) = none) :
      StateRelM 0 Ω_l (Ω_l.set (.unnamed u) (.borrowShr ℓ))
  | reborrowSharedLoan {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar}
      (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v)) (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
      (hfreshLoan : Ω_l.FreshLoan ℓ₁) (hfreshAbs : Ω_l.FreshAbsId absId)
      (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
      (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀) (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
      (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀) := by left; rfl)
      (hnodupInner : v.allLoansShr.Nodup := by decide)
      (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' :=
        by intro _ _ _ h; cases h)
      (huniq : h_loan.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2 := by rintro _ ⟨⟩)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁ := by rintro _ ⟨⟩)
      (hnodupSplits : (splits.map Prod.snd).Nodup := by simp)
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃ := by first | exact .nil _ | assumption) :
      StateRelM 0 Ω_l (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] })
  | absEndSharedLoan {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hinAbs : h.insideAbs = Bool.true) (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ) (hupd : Ω_l.update h v = some Ω_r)
      (hfreshLoan : Ω_r.FreshLoan ℓ) (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelM 0 Ω_l Ω_r
  | absEndDupSharedBorrow {Ω_l : State} {A : RegionAbs} {ℓ : Loan} {pre suf : List Val}
      (hA : Ω_l.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [.borrowShr ℓ, .borrowShr ℓ] ++ suf)
      (hloan : ∃ h_loan v_loan, Ω_l.lookup h_loan = some (.loanShr ℓ v_loan))
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelM 0 Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ suf))
  | reborrowSharedBorrow {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar}
      (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v)) (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
      (hfreshLoan : Ω_l.FreshLoan ℓ₁) (hfreshAbs : Ω_l.FreshAbsId absId)
      (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁) (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
      (hnodupInner : v.allLoansShr.Nodup := by decide)
      (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' :=
        by intro _ _ _ h; cases h)
      (huniq : h_loan.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2 := by rintro _ ⟨⟩)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁ := by rintro _ ⟨⟩)
      (hnodupSplits : (splits.map Prod.snd).Nodup := by simp)
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r := by first | exact .nil _ | assumption) :
      StateRelM 0 Ω_l (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] })
  | absClearValue {Ω_l : State} {A : RegionAbs} {v : Val} {pre suf : List Val}
      (hA : Ω_l.findAbs? A.absId = some A) (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hvals : A.vals = pre ++ [v] ++ suf) (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelM 0 Ω_l (Ω_l.updateAbsVals A.absId (pre ++ suf))
  | absDeconstructPair {Ω_l : State} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val}
      (hA : Ω_l.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
      (hplain₀ : v₀.hasNoBorrows = Bool.true := by decide) (hplain₁ : v₁.hasNoBorrows = Bool.true := by decide)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelM 0 Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf))
  | absDeconstructSum {Ω_l : State} {A : RegionAbs} {w v : Val} {τ : Ty} {pre suf : List Val}
      (hA : Ω_l.findAbs? A.absId = some A) (hw : w = .left v τ ∨ w = .right v τ)
      (hvals : A.vals = pre ++ [w] ++ suf) (hplain : v.hasNoBorrows = Bool.true := by decide)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelM 0 Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf))
  | anonValue {Ω_l : State} {u : Unnamed} {v : Val}
      (hfreshAnon : Ω_l (.unnamed u) = none) (hclear : v.isAnonClearable = Bool.true) :
      StateRelM 0 Ω_l (Ω_l.set (.unnamed u) v)
  | absPerm {Ω_l : State} {A : RegionAbs} {vals' : List Val}
      (hA : Ω_l.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelM 0 Ω_l (Ω_l.updateAbsVals A.absId vals')
  | substLoan {Ω_l : State} {ℓ_new ℓ_old : Loan}
      (hfresh : Ω_l.FreshLoan ℓ_new) (hvalid : Ω_l.ValidSubstLoan ℓ_old) :
      StateRelM 0 Ω_l (Ω_l.substLoan ℓ_new ℓ_old)

theorem StateRelM.to_stateRel {m : Nat} {Ω_l Ω_r : State}
    (h : StateRelM m Ω_l Ω_r) : StateRel Ω_l Ω_r := by
  induction h with
  | refl Ω => exact .refl Ω
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | toSymbolic hlook hplain hfresh hupd hsize hty huniq =>
    exact .toSymbolic hlook hplain hfresh hupd hsize hty huniq
  | moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize =>
    exact .moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize
  | toAbs hlook htoAbs hnodup hfresh => exact .toAbs hlook htoAbs hnodup hfresh
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact .mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
  | clearAbs hA hempty huniq => exact .clearAbs hA hempty huniq
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    exact .freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr =>
    exact .freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    exact .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq
  | freshSharedBorrow hlook hfreshAnon => exact .freshSharedBorrow hlook hfreshAnon
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact .absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq
  | absEndDupSharedBorrow hA hvals hloan huniq => exact .absEndDupSharedBorrow hA hvals hloan huniq
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absClearValue hA hplain hvals huniq => exact .absClearValue hA hplain hvals huniq
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | absDeconstructSum hA hw hvals hplain huniq => exact .absDeconstructSum hA hw hvals hplain huniq
  | anonValue hfreshAnon hclear => exact .anonValue hfreshAnon hclear
  | absPerm hA hperm huniq => exact .absPerm hA hperm huniq
  | substLoan hfresh hvalid => exact .substLoan hfresh hvalid

theorem StateRel.to_stateRelM {Ω_l Ω_r : State}
    (h : StateRel Ω_l Ω_r) : ∃ m, StateRelM m Ω_l Ω_r := by
  induction h with
  | refl Ω => exact ⟨0, .refl Ω⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨m₁, h₁⟩ := ih₁; obtain ⟨m₂, h₂⟩ := ih₂
    exact ⟨m₁ + m₂, .trans h₁ h₂⟩
  | toSymbolic hlook hplain hfresh hupd hsize hty huniq =>
    exact ⟨0, .toSymbolic hlook hplain hfresh hupd hsize hty huniq⟩
  | moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize =>
    exact ⟨0, .moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize⟩
  | toAbs hlook htoAbs hnodup hfresh => exact ⟨0, .toAbs hlook htoAbs hnodup hfresh⟩
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact ⟨1, .mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut⟩
  | clearAbs hA hempty huniq => exact ⟨0, .clearAbs hA hempty huniq⟩
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    exact ⟨0, .freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs⟩
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr =>
    exact ⟨0, .freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr⟩
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    exact ⟨0, .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq⟩
  | freshSharedBorrow hlook hfreshAnon => exact ⟨0, .freshSharedBorrow hlook hfreshAnon⟩
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact ⟨0, .reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits⟩
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact ⟨0, .absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq⟩
  | absEndDupSharedBorrow hA hvals hloan huniq => exact ⟨0, .absEndDupSharedBorrow hA hvals hloan huniq⟩
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact ⟨0, .reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits⟩
  | absClearValue hA hplain hvals huniq => exact ⟨0, .absClearValue hA hplain hvals huniq⟩
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact ⟨0, .absDeconstructPair hA hvals hplain₀ hplain₁ huniq⟩
  | absDeconstructSum hA hw hvals hplain huniq => exact ⟨0, .absDeconstructSum hA hw hvals hplain huniq⟩
  | anonValue hfreshAnon hclear => exact ⟨0, .anonValue hfreshAnon hclear⟩
  | absPerm hA hperm huniq => exact ⟨0, .absPerm hA hperm huniq⟩
  | substLoan hfresh hvalid => exact ⟨0, .substLoan hfresh hvalid⟩

theorem StateRel.iff_exists_stateRelM {Ω_l Ω_r : State} :
    StateRel Ω_l Ω_r ↔ ∃ m, StateRelM m Ω_l Ω_r :=
  ⟨StateRel.to_stateRelM, fun ⟨_, h⟩ => h.to_stateRel⟩


/-! ## HLLC Hole Expressions and Functional Updates -/

/-- Read the HLLC expression corresponding to a `Hole` (legacy unprefixed variant). -/
def holeToExpr : Hole → Option HLLC.Expr
  | .id (.var x) => some (.var x)
  | .id (.unnamed u) => some (.var s!"_unnamed_{u}")
  | .abs _ _ => none
  | .step h .fst => (holeToExpr h).map .fst
  | .step h .snd => (holeToExpr h).map .snd
  | .step h .borrowMut => holeToExpr h
  | .step h .loanShr => holeToExpr h
  | .step h .left =>
    (holeToExpr h).map (fun e => .matchSum e "_v" (.var "_v") "_v" .panic)
  | .step h .right =>
    (holeToExpr h).map (fun e => .matchSum e "_v" .panic "_v" (.var "_v"))

/-- Functional update of a `Hole` with `rhs` (legacy unprefixed variant). -/
def holeUpdateExpr : Hole → HLLC.Expr → Option (Var × HLLC.Expr)
  | .id (.var x), rhs => some (x, rhs)
  | .id (.unnamed u), rhs => some (s!"_unnamed_{u}", rhs)
  | .abs absId _, rhs => some (s!"_back_arg_{absId}", rhs)
  | .step h .borrowMut, rhs => holeUpdateExpr h rhs
  | .step h .loanShr, rhs => holeUpdateExpr h rhs
  | .step h .left, rhs => holeUpdateExpr h (.inl rhs)
  | .step h .right, rhs => holeUpdateExpr h (.inr rhs)
  | .step h .fst, rhs =>
    match holeToExpr h with
    | some e => holeUpdateExpr h (.pair rhs (.snd e))
    | none => none
  | .step h .snd, rhs =>
    match holeToExpr h with
    | some e => holeUpdateExpr h (.pair (.fst e) rhs)
    | none => none

/-- Read the HLLC expression corresponding to a `Hole` using disambiguated variable
names (`identToHLLC` and `tmpVar`). -/
def holeToExprHLLC : Hole → Option HLLC.Expr
  | .id x => some (.var (identToHLLC x))
  | .abs _ _ => none
  | .step h .fst => (holeToExprHLLC h).map .fst
  | .step h .snd => (holeToExprHLLC h).map .snd
  | .step h .borrowMut => holeToExprHLLC h
  | .step h .loanShr => holeToExprHLLC h
  | .step h .left =>
    (holeToExprHLLC h).map (fun e => .matchSum e (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic)
  | .step h .right =>
    (holeToExprHLLC h).map (fun e => .matchSum e (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0)))

/-- Read a hole `h` in state `Ω` using `symVar σ` when `Ω.lookup h` resolves to a symbolic value. -/
def holeToExprStateHLLC (Ω : State) (h : Hole) : Option HLLC.Expr :=
  match Ω.lookup h with
  | some (.sym σ _) => some (.var (symVar σ))
  | some (.borrowMut _ (.sym σ _)) => some (.var (symVar σ))
  | _ => holeToExprHLLC h

/-- Functional update of a `Hole` with `rhs` using disambiguated variable names (`identToHLLC`). -/
def holeUpdateExprHLLC : Hole → HLLC.Expr → Option (Var × HLLC.Expr)
  | .id x, rhs => some (identToHLLC x, rhs)
  | .abs _ _, _ => none
  | .step h .borrowMut, rhs => holeUpdateExprHLLC h rhs
  | .step h .loanShr, rhs => holeUpdateExprHLLC h rhs
  | .step h .left, rhs => holeUpdateExprHLLC h (.inl rhs)
  | .step h .right, rhs => holeUpdateExprHLLC h (.inr rhs)
  | .step h .fst, rhs =>
    match holeToExprHLLC h with
    | some e => holeUpdateExprHLLC h (.pair rhs (.snd e))
    | none => none
  | .step h .snd, rhs =>
    match holeToExprHLLC h with
    | some e => holeUpdateExprHLLC h (.pair (.fst e) rhs)
    | none => none

/-! ## Region Abstraction Closure Synthesis (`ToAbs`, `MergeAbs`) -/

/-- Reconstruct the borrowed value expression inside `ToAbs.mutBorrow` by plugging
active `.loanMut` input variables `loanVars` into the `.loanMut` positions of `v`
and reading `e_u` at loan-free subtrees. -/
def reconstructBorrowedVal : Val → HLLC.Expr → List Var → HLLC.Expr × List Var
  | .loanMut _ _, _, z :: rest => (.var z, rest)
  | .loanMut _ _, e_u, [] => (e_u, [])
  | .pair v₀ v₁, e_u, vars =>
    if (v₀.activeLoansMut ++ v₁.activeLoansMut).isEmpty then
      (e_u, vars)
    else
      let (e₀, vars₁) := reconstructBorrowedVal v₀ (.fst e_u) vars
      let (e₁, vars₂) := reconstructBorrowedVal v₁ (.snd e_u) vars₁
      (.pair e₀ e₁, vars₂)
  | .left v _, e_u, vars =>
    if v.activeLoansMut.isEmpty then
      (e_u, vars)
    else
      let e_in := HLLC.Expr.matchSum e_u (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic
      let (e', vars') := reconstructBorrowedVal v e_in vars
      (.inl e', vars')
  | .right v _, e_u, vars =>
    if v.activeLoansMut.isEmpty then
      (e_u, vars)
    else
      let e_in := HLLC.Expr.matchSum e_u (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))
      let (e', vars') := reconstructBorrowedVal v e_in vars
      (.inr e', vars')
  | .borrowMut _ v, e_u, vars => reconstructBorrowedVal v e_u vars
  | .loanShr _ v, e_u, vars => reconstructBorrowedVal v e_u vars
  | _, e_u, vars => (e_u, vars)

/-- Synthesize the HLLC `let`-bindings for `backVar A.absId` ($A \in As$) induced by
a `ToAbs v As` derivation from source expression `e_u` around continuation `k`. -/
def synthesizeToAbsCont (e_u : HLLC.Expr) :
    {v : Val} → {As : List RegionAbs} → ToAbs v As → HLLC.Expr → Nat → HLLC.Expr
  | _, _, .empty _, k, _ => k
  | _, _, .plain absId _ _, k, idx =>
    .letIn (backVar absId) (.val (.lam (tmpVar idx) (.val (.lit .unit)))) k
  | _, _, .sharedBorrow absId _ _, k, idx =>
    .letIn (backVar absId) (.val (.lam (tmpVar idx) (.val (.lit .unit)))) k
  | _, _, .sharedLoan absId _ _ _, k, idx =>
    .letIn (backVar absId) (.val (.lam (tmpVar idx) (.val (.lit .unit)))) k
  | _, _, .mutLoan absId _ _ _, k, idx =>
    .letIn (backVar absId) (.val (.lam (tmpVar idx) (.val (.lit .unit)))) k
  | _, _, .sumLeft hinner, k, idx =>
    let t := tmpVar idx
    let v_match := tmpVar (idx + 1)
    .letIn t (.matchSum e_u v_match (.var v_match) v_match .panic)
      (synthesizeToAbsCont (.var t) hinner k (idx + 2))
  | _, _, .sumRight hinner, k, idx =>
    let t := tmpVar idx
    let v_match := tmpVar (idx + 1)
    .letIn t (.matchSum e_u v_match .panic v_match (.var v_match))
      (synthesizeToAbsCont (.var t) hinner k (idx + 2))
  | _, _, .pair hl hr _, k, idx =>
    let tl := tmpVar idx
    let tr := tmpVar (idx + 1)
    .letIn tl (.fst e_u)
      (.letIn tr (.snd e_u)
        (synthesizeToAbsCont (.var tl) hl
          (synthesizeToAbsCont (.var tr) hr k (idx + 2)) (idx + 2)))
  | _, _, @ToAbs.mutBorrow _ v As absId _ _ _ _hinner _ _ _, k, idx =>
    let q := (As.flatMap RegionAbs.vals).flatMap Val.activeLoansMut |>.length
    if q == 0 then
      .letIn (backVar absId) (.lam (tmpVar idx) e_u) k
    else
      let param := tmpVar idx
      let loanVars := (List.range q).map (fun i => tmpVar (idx + 1 + i))
      let (outExpr, _) := reconstructBorrowedVal v e_u loanVars
      let body := letTuple loanVars (.var param) outExpr (idx + 1 + q)
      .letIn (backVar absId) (.lam param body) k

/-- Synthesize the HLLC closure expression for `MergeAbs A₀ A₁ A` around continuation `k`. -/
def synthesizeMergeAbsCont (A₀ A₁ A : RegionAbs) (k : HLLC.Expr) : HLLC.Expr :=
  let sharedLoans := A₀.loansMut.filter (fun ℓ => A₁.borrowsMut.any (fun p => p.1 == ℓ))
  let m₀ := A₀.numLoansMut
  let m₁ := A₁.numLoansMut
  let n₀ := A₀.numBorrowsMut
  let n₁ := A₁.numBorrowsMut
  let inVars₀ := (List.range m₀).map (fun i => tmpVar (1 + i))
  let inVars₁ := (List.range m₁).map (fun i => tmpVar (1 + m₀ + i))
  let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m₀ + m₁ + i))
  let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m₀ + m₁ + n₁ + i))
  let extInVars₀ := (A₀.loansMut.zip inVars₀).filterMap (fun (ℓ, v) =>
    if sharedLoans.contains ℓ then none else some v)
  let mergedInVars := extInVars₀ ++ inVars₁
  let argsFor₀ : List HLLC.Expr := (A₀.loansMut.zip inVars₀).map (fun (ℓ, v) =>
    match A₁.indexOfBorrowMut? ℓ with
    | some j => .var (outVars₁.getD j v)
    | none => .var v)
  let extOutExprs₁ : List HLLC.Expr := (A₁.borrowsMut.zip outVars₁).filterMap (fun ((ℓ, _), v) =>
    if sharedLoans.contains ℓ then none else some (.var v))
  let mergedOutExprs := (outVars₀.map HLLC.Expr.var) ++ extOutExprs₁
  let call₁ := HLLC.Expr.app (.var (backVar A₁.absId)) (mkTupleExpr (inVars₁.map HLLC.Expr.var))
  let call₀ := HLLC.Expr.app (.var (backVar A₀.absId)) (mkTupleExpr argsFor₀)
  let tmpScratch := 1 + m₀ + m₁ + n₁ + n₀ + 1
  let body :=
    letTuple mergedInVars (.var (tmpVar 0))
      (letTuple outVars₁ call₁
        (letTuple outVars₀ call₀
          (mkTupleExpr mergedOutExprs)
          (tmpScratch + mergedInVars.length + outVars₁.length))
        (tmpScratch + mergedInVars.length))
      tmpScratch
  .letIn (backVar A.absId) (.lam (tmpVar 0) body) k

/-- Update `ρ` when creating a fresh region abstraction `absId` from value `v` in `(Ω, ρ)`. -/
def applyToAbsHLLC (Ω : State) (absId : AbsId) (v : Val) (ρ : HLLCEnv) : HLLCEnv :=
  let f : HLLC.Val :=
    match v with
    | .borrowMut _ w =>
      if w.activeLoansMut.isEmpty then
        match evalVal Ω ρ w with
        | some hw => .lam (tmpVar 0) (.val hw)
        | none => .lam (tmpVar 0) (.var (tmpVar 0))
      else
        .lam (tmpVar 0) (.var (tmpVar 0))
    | _ => .lam (tmpVar 0) (.var (tmpVar 0))
  ρ.set (backVar absId) f

/-- Update `ρ` for every region abstraction in `As` induced by `ToAbs v As`. -/
def applyToAbsListHLLC (Ω : State) (v : Val) (As : List RegionAbs) (ρ : HLLCEnv) : HLLCEnv :=
  As.foldl (fun acc A => applyToAbsHLLC Ω A.absId v acc) ρ

/-- Compose the backward closures of `A₀` and `A₁` into `A` in `ρ` (`StateRel.mergeAbs`). -/
def applyMergeAbsHLLC (A₀ A₁ A : RegionAbs) (ρ : HLLCEnv) : HLLCEnv :=
  let sharedLoans := A₀.loansMut.filter (fun ℓ => A₁.borrowsMut.any (fun p => p.1 == ℓ))
  let m₀ := A₀.numLoansMut
  let m₁ := A₁.numLoansMut
  let n₀ := A₀.numBorrowsMut
  let n₁ := A₁.numBorrowsMut
  let inVars₀ := (List.range m₀).map (fun i => tmpVar (1 + i))
  let inVars₁ := (List.range m₁).map (fun i => tmpVar (1 + m₀ + i))
  let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m₀ + m₁ + i))
  let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m₀ + m₁ + n₁ + i))
  let extInVars₀ := (A₀.loansMut.zip inVars₀).filterMap (fun (ℓ, v) =>
    if sharedLoans.contains ℓ then none else some v)
  let mergedInVars := extInVars₀ ++ inVars₁
  let argsFor₀ : List HLLC.Expr := (A₀.loansMut.zip inVars₀).map (fun (ℓ, v) =>
    match A₁.indexOfBorrowMut? ℓ with
    | some j => .var (outVars₁.getD j v)
    | none => .var v)
  let extOutExprs₁ : List HLLC.Expr := (A₁.borrowsMut.zip outVars₁).filterMap (fun ((ℓ, _), v) =>
    if sharedLoans.contains ℓ then none else some (.var v))
  let mergedOutExprs := (outVars₀.map HLLC.Expr.var) ++ extOutExprs₁
  let call₁ := HLLC.Expr.app (.var (backVar A₁.absId)) (mkTupleExpr (inVars₁.map HLLC.Expr.var))
  let call₀ := HLLC.Expr.app (.var (backVar A₀.absId)) (mkTupleExpr argsFor₀)
  let tmpScratch := 1 + m₀ + m₁ + n₁ + n₀ + 1
  let body :=
    letTuple mergedInVars (.var (tmpVar 0))
      (letTuple outVars₁ call₁
        (letTuple outVars₀ call₀
          (mkTupleExpr mergedOutExprs)
          (tmpScratch + mergedInVars.length + outVars₁.length))
        (tmpScratch + mergedInVars.length))
      tmpScratch
  let f_merged : HLLC.Val := .lam (tmpVar 0) body
  ((ρ.erase (backVar A₀.absId)).erase (backVar A₁.absId)).set (backVar A.absId) f_merged

/-! ## HLLC Continuation-Transforming Refinement (`StateRelHLLC`) -/

/-- Step-by-step HLLC continuation transformer for `StateRel`:
given `Ω_l ≤ Ω_r` and continuation `k_r` for `Ω_r`, synthesizes continuation `k_l` for `Ω_l`. -/
inductive StateRelHLLC : State → State → HLLC.Expr → HLLC.Expr → Prop where
  | refl (Ω : State) (k : HLLC.Expr) :
      StateRelHLLC Ω Ω k k
  | trans {Ω₀ Ω₁ Ω₂ : State} {k₀ k₁ k₂ : HLLC.Expr}
      (h₀₁ : StateRelHLLC Ω₀ Ω₁ k₁ k₀)
      (h₁₂ : StateRelHLLC Ω₁ Ω₂ k₂ k₁) :
      StateRelHLLC Ω₀ Ω₂ k₂ k₀
  | toSymbolic {Ω_l Ω_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty} {e_h k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some v)
      (hplain : v.isPlainVal = Bool.true)
      (hfresh : Ω_l.FreshSym σ)
      (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
      (he : holeToExprStateHLLC Ω_l h = some e_h)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelHLLC Ω_l Ω_r k_r (.letIn (symVar σ) e_h k_r)
  | moveValue {Ω_l Ω₁ : State} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty} {e_h k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some v)
      (hnoOuterLoan : v.hasOuterLoan = Bool.false)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hupd : Ω_l.update h (.bot τ) = some Ω₁)
      (hfresh : Ω₁ (.unnamed u) = none)
      (he : holeToExprStateHLLC Ω_l h = some e_h)
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      StateRelHLLC Ω_l (Ω₁.set (.unnamed u) v) k_r (.letIn (anonVar u) e_h k_r)
  | freshMutLoan {Ω_l Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed} {e_h k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some v)
      (hfreshLoan : Ω_l.FreshLoan ℓ)
      (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (he : holeToExprStateHLLC Ω_l h = some e_h)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide) :
      StateRelHLLC Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) k_r (.letIn (anonVar u) e_h k_r)
  | toAbs {Ω_l : State} {u : Unnamed} {v : Val} {As : List RegionAbs} {k_r : HLLC.Expr}
      (hlook : Ω_l (.unnamed u) = some v)
      (htoAbs : ToAbs v As)
      (hnodup : (As.map RegionAbs.absId).Nodup)
      (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId) :
      StateRelHLLC Ω_l ((Ω_l.erase (.unnamed u)).pushAbsList As) k_r
        (synthesizeToAbsCont (.var (anonVar u)) htoAbs k_r 0)
  | mergeAbs {Ω_l : State} {A₀ A₁ A : RegionAbs} {k_r : HLLC.Expr}
      (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
      (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId)
      (hmerge : MergeAbs A₀ A₁ A)
      (huniq₀ : Ω_l.UniqueAbsAt A₀.absId := by first | trivial | decide)
      (huniq₁ : Ω_l.UniqueAbsAt A₁.absId := by first | trivial | decide)
      (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId := by decide)
      (hnoDupShr : ∀ ℓ : Loan,
        A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
          ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ :=
        by intro _ h₁ h₂; rw [h₁] at *; cases h₂)
      (hnoDupMut : ∀ ℓ : Loan,
        A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
          ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false :=
        by intro _ h₁ h₂; rw [h₁] at *; cases h₂) :
      StateRelHLLC Ω_l (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) k_r
        (synthesizeMergeAbsCont A₀ A₁ A k_r)
  | step {Ω₀ Ω₁ : State} (k : HLLC.Expr)
      (h_rel : StateRel Ω₀ Ω₁) :
      StateRelHLLC Ω₀ Ω₁ k k

theorem StateRelHLLC.toStateRel {Ω₀ Ω₁ : State} {k₁ k₀ : HLLC.Expr}
    (h : StateRelHLLC Ω₀ Ω₁ k₁ k₀) : StateRel Ω₀ Ω₁ := by
  induction h with
  | refl Ω _ => exact StateRel.refl Ω
  | trans _ _ ih₁ ih₂ => exact StateRel.trans ih₁ ih₂
  | toSymbolic hlook hplain hfresh hupd _ hsize hty huniq =>
    exact StateRel.toSymbolic hlook hplain hfresh hupd hsize hty huniq
  | moveValue hlook hnoOuter hnotBor hnotAbs hupd hfresh _ hsize =>
    exact StateRel.moveValue hlook hnoOuter hnotBor hnotAbs hupd hfresh hsize
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon _ hsize hnotShr hnotAbs =>
    exact StateRel.freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotShr hnotAbs
  | toAbs hlook htoAbs hnodup hfresh =>
    exact StateRel.toAbs hlook htoAbs hnodup hfresh
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact StateRel.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
  | step _ h_rel => exact h_rel

theorem StateRel.exists_hllc {Ω₀ Ω₁ : State} (k₁ : HLLC.Expr)
    (h : StateRel Ω₀ Ω₁) : ∃ k₀, StateRelHLLC Ω₀ Ω₁ k₁ k₀ :=
  ⟨k₁, .step k₁ h⟩

/-! ## Bundled `EnvState` Refinement (`StateRelEnv`, `ValStateRelEnv`, `StateRelMEnv`) -/

/-- State refinement on bundled `EnvState`s (`S₀ ≤ S₁`), tracking both the LLBC# refinement
`StateRel S₀.Ω S₁.Ω` and the induced HLLC environment transition `S₀.ρ ↦ S₁.ρ`. -/
inductive StateRelEnv : EnvState → EnvState → Prop where
  | refl (S : EnvState) :
      StateRelEnv S S
  | trans {S₀ S₁ S₂ : EnvState}
      (h₀₁ : StateRelEnv S₀ S₁)
      (h₁₂ : StateRelEnv S₁ S₂) :
      StateRelEnv S₀ S₂
  | toSymbolic {S_l : EnvState} {Ω_r : State} {h : Hole} {v : Val} {hv : HLLC.Val} {σ : SymId} {τ : Ty}
      (hlook : S_l.lookup h = some v)
      (hplain : v.isPlainVal = Bool.true)
      (hfresh : S_l.FreshSym σ)
      (hupd : S_l.Ω.update h (.sym σ τ) = some Ω_r)
      (heval : evalVal S_l.Ω S_l.ρ v = some hv)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
      StateRelEnv S_l { Ω := Ω_r, ρ := S_l.ρ.set (symVar σ) hv }
  | moveValue {S_l : EnvState} {Ω₁ : State} {h : Hole} {v : Val} {hv : HLLC.Val} {u : Unnamed} {τ : Ty}
      (hlook : S_l.lookup h = some v)
      (hnoOuterLoan : v.hasOuterLoan = Bool.false)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hupd : S_l.Ω.update h (.bot τ) = some Ω₁)
      (hfresh : Ω₁ (.unnamed u) = none)
      (heval : evalVal S_l.Ω S_l.ρ v = some hv)
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      StateRelEnv S_l { Ω := Ω₁.set (.unnamed u) v, ρ := S_l.ρ.set (anonVar u) hv }
  | freshMutLoan {S_l : EnvState} {Ω₁ : State} {h : Hole} {v : Val} {hv : HLLC.Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
      (hlook : S_l.lookup h = some v)
      (hfreshLoan : S_l.FreshLoan ℓ)
      (hupd : S_l.Ω.update h (.loanMut ℓ τ) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (heval : evalVal S_l.Ω S_l.ρ v = some hv)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide) :
      StateRelEnv S_l { Ω := Ω₁.set (.unnamed u) (.borrowMut ℓ v), ρ := S_l.ρ.set (anonVar u) hv }
  | toAbs {S_l : EnvState} {u : Unnamed} {v : Val} {As : List RegionAbs}
      (hlook : S_l (.unnamed u) = some v)
      (htoAbs : ToAbs v As)
      (hnodup : (As.map RegionAbs.absId).Nodup)
      (hfresh : ∀ A ∈ As, S_l.FreshAbsId A.absId) :
      StateRelEnv S_l
        { Ω := (S_l.Ω.erase (.unnamed u)).pushAbsList As
          ρ := applyToAbsListHLLC S_l.Ω v As (S_l.ρ.erase (anonVar u)) }
  | mergeAbs {S_l : EnvState} {A₀ A₁ A : RegionAbs}
      (hA₀ : S_l.findAbs? A₀.absId = some A₀)
      (hA₁ : S_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId)
      (hmerge : MergeAbs A₀ A₁ A)
      (huniq₀ : S_l.UniqueAbsAt A₀.absId := by first | trivial | decide)
      (huniq₁ : S_l.UniqueAbsAt A₁.absId := by first | trivial | decide)
      (hfreshAbs : ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId := by decide)
      (hnoDupShr : ∀ ℓ : Loan,
        A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
          ¬ ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ :=
        by intro _ h₁ h₂; rw [h₁] at *; cases h₂)
      (hnoDupMut : ∀ ℓ : Loan,
        A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
          ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false :=
        by intro _ h₁ h₂; rw [h₁] at *; cases h₂) :
      StateRelEnv S_l
        { Ω := ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A
          ρ := applyMergeAbsHLLC A₀ A₁ A S_l.ρ }
  | ofStateRel {S₀ S₁ : EnvState}
      (hrel : StateRel S₀.Ω S₁.Ω) :
      StateRelEnv S₀ S₁

theorem StateRelEnv.toStateRel {S₀ S₁ : EnvState} (h : StateRelEnv S₀ S₁) :
    StateRel S₀.Ω S₁.Ω := by
  induction h with
  | refl S => exact StateRel.refl S.Ω
  | trans _ _ ih₁ ih₂ => exact StateRel.trans ih₁ ih₂
  | toSymbolic hlook hplain hfresh hupd _ hsize hty huniq =>
    exact StateRel.toSymbolic hlook hplain hfresh hupd hsize hty huniq
  | moveValue hlook hnoOuter hnotBor hnotAbs hupd hfresh _ hsize =>
    exact StateRel.moveValue hlook hnoOuter hnotBor hnotAbs hupd hfresh hsize
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon _ hsize hnotShr hnotAbs =>
    exact StateRel.freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotShr hnotAbs
  | toAbs hlook htoAbs hnodup hfresh =>
    exact StateRel.toAbs hlook htoAbs hnodup hfresh
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact StateRel.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
  | ofStateRel hrel => exact hrel

/-- Value-in-state refinement lifted to bundled `EnvState`s. -/
def ValStateRelEnv (v₀ : Val) (S₀ : EnvState) (v₁ : Val) (S₁ : EnvState) : Prop :=
  ∀ x : Var, S₀ (.var x) = none → S₁ (.var x) = none →
    StateRelEnv (S₀.set (.var x) v₀) (S₁.set (.var x) v₁)

/-- Step-indexed state refinement lifted to bundled `EnvState`s. -/
def StateRelMEnv (m : Nat) (S₀ S₁ : EnvState) : Prop :=
  StateRelM m S₀.Ω S₁.Ω

namespace StateRelEnv

theorem le_reborrow_mutBorrow_abs {S_l S₁ : EnvState} {h : Hole} {ℓ₀ ℓ₁ : Loan}
    {v : Val} {τ : Ty} {u : Unnamed} {absId : AbsId} {regions : List RegionVar}
    (hlook : S_l.lookup h = some (.borrowMut ℓ₀ v))
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hupd : S_l.update h (.borrowMut ℓ₁ v) = some S₁)
    (hfreshAnon : S₁ (.unnamed u) = none)
    (hfreshAbs : S₁.FreshAbsId absId)
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
    StateRelEnv S_l
      (S₁.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] }) :=
  .ofStateRel (StateRel.le_reborrow_mutBorrow_abs hlook hfreshLoan (EnvState.update_Ω_eq hupd)
    hfreshAnon hfreshAbs hsize huniq)

theorem le_reborrow_mutLoan_abs {S_l S₁ : EnvState} {h : Hole} {ℓ₀ ℓ₁ : Loan}
    {τ : Ty} {u : Unnamed} {absId : AbsId} {regions : List RegionVar}
    (hlook : S_l.lookup h = some (.loanMut ℓ₀ τ))
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hupd : S_l.update h (.loanMut ℓ₁ τ) = some S₁)
    (hfreshAnon : S₁ (.unnamed u) = none)
    (hfreshAbs : S₁.FreshAbsId absId)
    (hnotInShr : h.insideSharedValue = Bool.false := by decide)
    (hnotInAbs : h.insideAbs = Bool.false := by decide) :
    StateRelEnv S_l
      (S₁.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ₁ (.ignored τ), .loanMut ℓ₀ τ] }) :=
  .ofStateRel (StateRel.le_reborrow_mutLoan_abs hlook hfreshLoan (EnvState.update_Ω_eq hupd)
    hfreshAnon hfreshAbs hnotInShr hnotInAbs)

theorem le_fresh_mutLoan_abs {S_l S₁ : EnvState} {h : Hole} {v : Val} {ℓ : Loan}
    {τ : Ty} {u : Unnamed} {absId : AbsId} {regions : List RegionVar}
    (hlook : S_l.lookup h = some v)
    (hnoLoansBorrows : v.hasNoLoansOrBorrows = Bool.true)
    (hnoBorBot : v.hasNoBorrowsOrBot = Bool.true)
    (hfreshLoan : S_l.FreshLoan ℓ)
    (hupd : S_l.update h (.loanMut ℓ τ) = some S₁)
    (hfreshAnon : S₁ (.unnamed u) = none)
    (hfreshAbs : S₁.FreshAbsId absId)
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hty : v.ty = τ := by first | rfl | assumption)
    (hnotInShr : h.insideSharedValue = Bool.false := by decide)
    (hnotInAbs : h.insideAbs = Bool.false := by decide) :
    StateRelEnv S_l
      (S₁.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ (.ignored τ)] }) :=
  .ofStateRel (StateRel.le_fresh_mutLoan_abs hlook hnoLoansBorrows hnoBorBot hfreshLoan
    (EnvState.update_Ω_eq hupd) hfreshAnon hfreshAbs hsize hty hnotInShr hnotInAbs)

theorem lookup_update_of_absPerm {S_l : EnvState} {A : RegionAbs} {vals' : List Val}
    (hA : S_l.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {h : Hole} {v : Val} (hlook : S_l.lookup h = some v)
    (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
    ∃ h' : Hole,
      h'.absId? = h.absId? ∧
      h'.insideAbs = h.insideAbs ∧
      h'.insideBorrowedValue = h.insideBorrowedValue ∧
      h'.insideSharedValue = h.insideSharedValue ∧
      (h.insideAbs = Bool.false → h' = h) ∧
      (S_l.updateAbsVals A.absId vals').lookup h' = some v ∧
      ∀ (w : Val) (S₁ : EnvState), S_l.update h w = some S₁ →
        ∃ S₁' : EnvState,
          (S_l.updateAbsVals A.absId vals').update h' w = some S₁' ∧
          StateRelEnv S₁ S₁' := by
  obtain ⟨h', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hlook', hupd⟩ :=
    StateRel.lookup_update_of_absPerm hA hperm hlook huniq
  refine ⟨h', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hlook', ?_⟩
  intro w S₁ hupd₁
  obtain ⟨Ω₁', hupd₁', hrel₁⟩ := hupd w S₁.Ω (EnvState.update_Ω_eq hupd₁)
  obtain ⟨ρ', hupd_env⟩ := EnvState.exists_update_of_Ω_update (S := S_l.updateAbsVals A.absId vals') hupd₁'
  exact ⟨{ Ω := Ω₁', ρ := ρ' }, hupd_env, .ofStateRel hrel₁⟩

theorem resolvePlace_of_absPerm {S_l : EnvState} {A : RegionAbs} {vals' : List Val}
    (hA : S_l.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {k : Cap} {p : Place} {h : Hole} (hres : ResolvePlace S_l.Ω k p h)
    (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
    ∃ h' : Hole,
      ResolvePlace (S_l.updateAbsVals A.absId vals').Ω k p h' ∧
      h'.absId? = h.absId? ∧
      h'.insideAbs = h.insideAbs ∧
      h'.insideBorrowedValue = h.insideBorrowedValue ∧
      h'.insideSharedValue = h.insideSharedValue ∧
      (h.insideAbs = Bool.false → h' = h) ∧
      ∀ v : Val, S_l.lookup h = some v →
        (S_l.updateAbsVals A.absId vals').lookup h' = some v ∧
        ∀ (w : Val) (S₁ : EnvState), S_l.update h w = some S₁ →
          ∃ S₁' : EnvState,
            (S_l.updateAbsVals A.absId vals').update h' w = some S₁' ∧
            StateRelEnv S₁ S₁' := by
  obtain ⟨h', hres', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hprop⟩ :=
    StateRel.resolvePlace_of_absPerm hA hperm hres huniq
  refine ⟨h', hres', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, ?_⟩
  intro v hlook
  obtain ⟨hlook', hupd⟩ := hprop v hlook
  refine ⟨hlook', ?_⟩
  intro w S₁ hupd₁
  obtain ⟨Ω₁', hupd₁', hrel₁⟩ := hupd w S₁.Ω (EnvState.update_Ω_eq hupd₁)
  obtain ⟨ρ', hupd_env⟩ := EnvState.exists_update_of_Ω_update (S := S_l.updateAbsVals A.absId vals') hupd₁'
  exact ⟨{ Ω := Ω₁', ρ := ρ' }, hupd_env, .ofStateRel hrel₁⟩

theorem readPlace_of_absPerm {S_l : EnvState} {A : RegionAbs} {vals' : List Val}
    (hA : S_l.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {k : Cap} {p : Place} {v : Val} (hread : ReadPlace S_l.Ω k p v) :
    ReadPlace (S_l.updateAbsVals A.absId vals').Ω k p v :=
  StateRel.readPlace_of_absPerm hA hperm hread

theorem absPerm_append_comm {S_l : EnvState} {A : RegionAbs} {vs₁ vs₂ : List Val}
    (hA : S_l.findAbs? A.absId = some A)
    (hvals : A.vals = vs₁ ++ vs₂)
    (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
    StateRelEnv S_l (S_l.updateAbsVals A.absId (vs₂ ++ vs₁)) :=
  .ofStateRel (StateRel.absPerm_append_comm hA hvals huniq)

theorem absEndDupSharedBorrow_nonAdj {S_l : EnvState} {A : RegionAbs} {ℓ : Loan}
    {pre mid suf : List Val}
    (hA : S_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.borrowShr ℓ] ++ mid ++ [.borrowShr ℓ] ++ suf)
    (hloan : ∃ h_loan v_loan, S_l.lookup h_loan = some (.loanShr ℓ v_loan))
    (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
    StateRelEnv S_l (S_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ mid ++ suf)) :=
  .ofStateRel (StateRel.absEndDupSharedBorrow_nonAdj hA hvals hloan huniq)

theorem var_eq_none_iff {S₀ S₁ : EnvState} (h : StateRelEnv S₀ S₁) (x : Var) :
    S₀ (.var x) = none ↔ S₁ (.var x) = none :=
  StateRel.var_eq_none_iff h.toStateRel x

theorem inDom_iff {S₀ S₁ : EnvState} (h : StateRelEnv S₀ S₁) (x : Var) :
    S₀.inDom x ↔ S₁.inDom x :=
  StateRel.inDom_iff h.toStateRel x

theorem freshVarShift_eq {S₀ S₁ : EnvState} (h : StateRelEnv S₀ S₁) :
    S₀.freshVarShift = S₁.freshVarShift :=
  StateRel.freshVarShift_eq h.toStateRel

theorem iff_exists_stateRelMEnv {S₀ S₁ : EnvState} :
    StateRelEnv S₀ S₁ ↔ ∃ m, StateRelMEnv m S₀ S₁ :=
  ⟨fun h => StateRel.iff_exists_stateRelM.mp h.toStateRel,
   fun ⟨_m, hm⟩ => .ofStateRel (StateRelM.to_stateRel hm)⟩

end StateRelEnv

theorem StateRelMEnv.to_stateRelEnv {m : Nat} {S₀ S₁ : EnvState}
    (h : StateRelMEnv m S₀ S₁) : StateRelEnv S₀ S₁ :=
  .ofStateRel (StateRelM.to_stateRel h)

theorem StateRelEnv.to_stateRelMEnv {S₀ S₁ : EnvState}
    (h : StateRelEnv S₀ S₁) : ∃ m, StateRelMEnv m S₀ S₁ :=
  StateRel.to_stateRelM h.toStateRel

end LeanDev.LLBCSharp
