/-
  Refinement Relation `Ω_l ≤ Ω_r` (`StateRel`) on `LLBC+` States, Value-to-Abstraction
  Conversion (`ToAbs`), Abstraction Merging (`MergeAbs`), and Derived Rules
  (Figures 8, 37, 38, 39, 40 of arXiv:2404.02680).
-/
import LeanDev.LLBCSharp.Holes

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
inductive ToAbs : Val → List RegionAbs → Prop where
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

  /-- `ToAbs-SharedLoan`: `⊢ loan^s ℓ v ≺_{to-abs} A { loan^s ℓ v }`.
      FIXME: `henv : v.isEnvVal = Bool.true` temporarily enforces locally that environment values
      contain no `.ignored` placeholders (Figure 35, p. 60); this ought to be in `State.WF`
      and will be moved there at a later time. -/
  | sharedLoan (absId : AbsId) (regions : List RegionVar) (ℓ : Loan) (v : Val)
      (henv : v.isEnvVal = Bool.true := by rfl) :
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

end LeanDev.LLBCSharp
