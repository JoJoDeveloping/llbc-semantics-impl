/-
  Refinement Relation `Ω_l ≤ Ω_r` (`StateRel`) on `LLBC+` States, Value-to-Abstraction
  Conversion (`ToAbs`), Abstraction Merging (`MergeAbs`), and Derived Rules
  (Figures 8, 37, 38, 39, 40 of arXiv:2404.02680).
-/
import LeanDev.LLBCSharp.Basic.Holes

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

  /-- `ToAbs-SharedBorrow`: `⊢ borrow^s ℓ τ ≺_{to-abs} A { borrow^s ℓ τ }`. -/
  | sharedBorrow (absId : AbsId) (regions : List RegionVar) (ℓ : Loan) (τ : Ty) :
      ToAbs (.borrowShr ℓ τ) [{ absId := absId, regions := regions, vals := [.borrowShr ℓ τ] }]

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
      `⊢ (A₀ ∪ {loan^s ℓ v}) ⋈ (A₁' ∪ {borrow^s ℓ τ}) = A`. -/
  | sharedCancel {A₀ A₁ A : RegionAbs} {ℓ : Loan} {τ : Ty} {v : Val} {pre₁ suf₁ : List Val}
      (hloan : .loanShr ℓ v ∈ A₀.vals)
      (hvals₁ : A₁.vals = pre₁ ++ [.borrowShr ℓ τ] ++ suf₁)
      (hmerge : MergeAbs A₀ { A₁ with vals := pre₁ ++ suf₁ } A) :
      MergeAbs A₀ A₁ A

/-! ## Multi-Hole Borrow Rewriting (`RewriteBorrowShr`, `RewriteBorrowShrRes`) -/

/-- Multi-hole shared borrow rewrite `Ω₀[borrow^s ℓ₀^*] ↦ Ω₁[borrow^s ℓ₁^*]`
    (used in `Le-Reborrow-SharedBorrow`, Figure 37 of arXiv:2404.02680). -/
inductive RewriteBorrowShr (ℓ₀ ℓ₁ : Loan) : State → State → Prop where
  | refl (Ω : State) :
      RewriteBorrowShr ℓ₀ ℓ₁ Ω Ω
  | step {Ω₀ Ω₁ Ω₂ : State} {h : Hole} {τ : Ty}
      (hprev : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁)
      (hlook : Ω₁.lookup h = some (.borrowShr ℓ₀ τ))
      (hupd : Ω₁.update h (.borrowShr ℓ₁ τ) = some Ω₂)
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
  | stepShr {Ω₀ Ω₁ Ω₂ : State} {h : Hole} {τ : Ty}
      (hprev : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁)
      (hlook : Ω₁.lookup h = some (.borrowShr ℓ₀ τ))
      (hupd : Ω₁.update h (.borrowShr ℓ₁ τ) = some Ω₂)
      (huniq : h.UniqueAbsIn Ω₁ := by first | trivial | decide) :
      RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₂
  | stepRes {Ω₀ Ω₁ Ω₂ : State} {h : Hole} {τ : Ty}
      (hprev : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁)
      (hlook : Ω₁.lookup h = some (.borrowRes ℓ₀ τ))
      (hupd : Ω₁.update h (.borrowRes ℓ₁ τ) = some Ω₂)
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
  | borrowShr (ℓ : Loan) (τ : Ty) :
      SharedReborrowVal Ω (.borrowShr ℓ τ) (.borrowShr ℓ τ) (.borrowShr ℓ τ) []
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

theorem SharedReborrowVal.ty_eq {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    v_k.ty = v.ty ∧ v_f.ty = v.ty := by
  induction h with
  | lit _ | borrowShr _ _ => exact ⟨rfl, rfl⟩
  | sym _ _ _ hty => exact ⟨rfl, hty.symm⟩
  | left τ _ ih => simp [Val.ty, ih.1, ih.2]
  | right τ _ ih => simp [Val.ty, ih.1, ih.2]
  | pair _ _ _ iha ihb => simp [Val.ty, iha.1, iha.2, ihb.1, ihb.2]
  | loanShr_keep _ ih => simp [Val.ty, ih.1, ih.2]
  | loanShr_fresh _ ih => simp [Val.ty, ih.1, ih.2]
  | loanShr_split_keep _ ih => simp [Val.ty, ih.1, ih.2]
  | loanShr_split_fresh _ ih => simp [Val.ty, ih.1, ih.2]

theorem SharedReborrowVal.mono_freshSym {Ω₁ Ω₂ : State}
    (hfresh : ∀ σ : SymId, Ω₁.FreshSym σ → Ω₂.FreshSym σ)
    {v v_k v_f : Val} {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω₁ v v_k v_f splits) :
    SharedReborrowVal Ω₂ v v_k v_f splits := by
  induction h with
  | lit l => exact .lit l
  | borrowShr ℓ τ => exact .borrowShr ℓ τ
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
  | lit _ | borrowShr _ _ =>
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


/-! ## Pure `State` Freshness and Value Helpers -/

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

theorem Val.isBot_false_of_hasNoBorrowsOrBot {v : Val} (h : v.hasNoBorrowsOrBot = Bool.true) :
    v.isBot = Bool.false := by
  cases v <;> simp_all [Val.hasNoBorrowsOrBot, Val.isBot]

theorem Val.isBot_false_of_stripLoans_isBot_false {v : Val}
    (h : v.stripLoans.isBot = Bool.false) : v.isBot = Bool.false := by
  cases v <;> simp_all [Val.stripLoans, Val.isBot]

theorem Val.stripLoans_isBot_false_of_hasNoBorrowsOrBot {v : Val}
    (h : v.hasNoBorrowsOrBot = Bool.true) : v.stripLoans.isBot = Bool.false := by
  induction v <;> simp_all [Val.hasNoBorrowsOrBot, Val.stripLoans, Val.isBot]

theorem Val.stripLoans_isBot_false_of_canTakeMutBor {v : Val}
    (h : v.canTakeMutBor = Bool.true) : v.stripLoans.isBot = Bool.false := by
  cases v <;> simp_all [Val.canTakeMutBor, Val.stripLoans, Val.isBot]

theorem Val.stripLoans_isBot_false_of_canTakeImmBor {v : Val}
    (h : v.canTakeImmBor = Bool.true) : v.stripLoans.isBot = Bool.false := by
  induction v <;> simp_all [Val.canTakeImmBor, Val.stripLoans, Val.isBot]

theorem Val.isBot_false_of_canTakeImmBor {v : Val}
    (h : v.canTakeImmBor = Bool.true) : v.isBot = Bool.false := by
  cases v <;> simp_all [Val.canTakeImmBor, Val.isBot]

theorem Val.stripLoans_isBot_false_of_isPlainVal {v : Val}
    (h : v.isPlainVal = Bool.true) : v.stripLoans.isBot = Bool.false := by
  cases v <;> simp_all [Val.isPlainVal, Val.stripLoans, Val.isBot]

theorem eqUpToRegions_stateValTy_of_ty_eq (Ω : State) {v : Val} {τ : Ty}
    (hty : v.ty = τ) :
    EqUpToRegions (stateValTy Ω v) τ := by
  simp [hty, EqUpToRegions.refl]

theorem eqUpToRegions_stateValTy_of_hasNoBorrowsOrBot (Ω : State) {v : Val} {τ : Ty}
    (_h : v.hasNoBorrowsOrBot = Bool.true) (hty : v.ty = τ) :
    EqUpToRegions (stateValTy Ω v) τ :=
  eqUpToRegions_stateValTy_of_ty_eq Ω hty


/-! ## `State` Disjointness, Union, Framable, and Variable Domain Invariants -/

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
  | @sharedCancel A₀ A₁ A ℓ τ v pre₁ suf₁ _ hvals₁ _ ih =>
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

theorem not_contains_of_update_bot {Ω Ω' : State} {h : Hole} {τ : Ty} {ℓ : Loan}
    (hupd : Ω.update h (.bot τ) = some Ω')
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


end LeanDev.LLBCSharp
