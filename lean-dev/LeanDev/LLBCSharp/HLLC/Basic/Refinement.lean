import LeanDev.LLBCSharp.HLLC.Basic.State

/-!
# HLLC-Instrumented State Refinement (`StateRel`, `StateRelHLLC`, `StateRelEnv`)

This file is the standalone drop-in replacement for `LeanDev.LLBCSharp.Basic.Refinement`
in `LeanDev.LLBCSharp.HLLC.Basic.Refinement`. It depends only on
`LeanDev.LLBCSharp.HLLC.Basic.State` (and transitively `Basic.Syntax`, `Basic.Holes`, `HLLC`),
and provides:
1. All base refinement definitions and lemmas (`ToAbsHLLC`, `MergeAbsHLLC`, `RewriteBorrowShrHLLC`,
   `RewriteBorrowShrResHLLC`, `RewriteBorrowShrListHLLC`, `SharedReborrowValHLLC`, `StateRel`,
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

/-! ## Multi-Hole Lookup and Update Helpers (`State.lookupAllHLLC`, `State.updateAllHLLC`) -/

namespace State

/-- Every hole `h ∈ hs` in `Ω` contains value `v`. -/
def lookupAllHLLC (Ω : State) (hs : List Hole) (v : Val) : Prop :=
  ∀ h ∈ hs, Ω.lookup h = some v

/-- Sequentially update a list of holes `hs` in `Ω` with `w`. -/
def updateAllHLLC (Ω : State) : List Hole → Val → Option State
  | [], _ => some Ω
  | h :: hs, w =>
    match Ω.update h w with
    | some Ω' => Ω'.updateAllHLLC hs w
    | none => none

@[simp]
theorem updateAllHLLC_nil (Ω : State) (w : Val) :
    Ω.updateAllHLLC [] w = some Ω := rfl

@[simp]
theorem updateAllHLLC_singleton (Ω : State) (h : Hole) (w : Val) :
    Ω.updateAllHLLC [h] w = Ω.update h w := by
  simp only [updateAllHLLC]
  cases Ω.update h w <;> rfl

end State

/-! ## Transforming Values to Region Abstractions (`⊢ v ≺_{to-abs} \vec{A}`, Figure 38) -/

/-- Value-to-abstraction judgment `⊢ v ≺_{to-abs} As` (Figure 38 of arXiv:2404.02680).
    Converts an anonymous value `v` into a list of fresh region abstractions `As`
    with pairwise distinct abstraction identifiers. -/
inductive ToAbsHLLC : Val → List RegionAbs → Type where
  /-- `ToAbsHLLC-Empty`: `no borrows, loans ∈ v` implies `⊢ v ≺_{to-abs} ∅`. -/
  | empty {v : Val}
      (hplain : v.hasNoLoansOrBorrows = Bool.true) :
      ToAbsHLLC v []

  /-- `ToAbsHLLC-Plain`: a plain value `v` (`no borrows, loans, ⊥ ∈ v`) can be placed into a singleton
      region abstraction `A { v }` (used when ending a mutable loan inside a region abstraction). -/
  | plain (absId : AbsId) (regions : List RegionVar) {v : Val}
      (hplain : v.isPlainVal = Bool.true) :
      ToAbsHLLC v [{ absId := absId, regions := regions, vals := [v] }]

  /-- `ToAbsHLLC-Sum` (`Left` case): `⊢ v' ≺_{to-abs} As` implies `⊢ Left v' ≺_{to-abs} As`. -/
  | sumLeft {v' : Val} {τ₁ : Ty} {As : List RegionAbs}
      (hinner : ToAbsHLLC v' As) :
      ToAbsHLLC (.left v' τ₁) As

  /-- `ToAbsHLLC-Sum` (`Right` case): `⊢ v' ≺_{to-abs} As` implies `⊢ Right v' ≺_{to-abs} As`. -/
  | sumRight {v' : Val} {τ₀ : Ty} {As : List RegionAbs}
      (hinner : ToAbsHLLC v' As) :
      ToAbsHLLC (.right v' τ₀) As

  /-- `ToAbsHLLC-Pair`: `⊢ v_l ≺_{to-abs} As_l` and `⊢ v_r ≺_{to-abs} As_r` with disjoint `absId`s
      implies `⊢ (v_l, v_r) ≺_{to-abs} As_l ++ As_r`. -/
  | pair {v_l v_r : Val} {As_l As_r : List RegionAbs}
      (hl : ToAbsHLLC v_l As_l)
      (hr : ToAbsHLLC v_r As_r)
      (hdisj : ∀ id ∈ As_l.map RegionAbs.absId, id ∉ As_r.map RegionAbs.absId) :
      ToAbsHLLC (.pair v_l v_r) (As_l ++ As_r)

  /-- `ToAbsHLLC-SharedBorrow`: `⊢ borrow^s ℓ ≺_{to-abs} A { borrow^s ℓ }`. -/
  | sharedBorrow (absId : AbsId) (regions : List RegionVar) (ℓ : Loan) :
      ToAbsHLLC (.borrowShr ℓ) [{ absId := absId, regions := regions, vals := [.borrowShr ℓ] }]

  /-- `ToAbsHLLC-SharedLoan`: `⊢ loan^s ℓ v ≺_{to-abs} A { loan^s ℓ v }`. -/
  | sharedLoan (absId : AbsId) (regions : List RegionVar) (ℓ : Loan) (v : Val) :
      ToAbsHLLC (.loanShr ℓ v) [{ absId := absId, regions := regions, vals := [.loanShr ℓ v] }]

  /-- `ToAbsHLLC-MutLoan`: `⊢ loan^m ℓ ≺_{to-abs} A { loan^m ℓ }`. -/
  | mutLoan (absId : AbsId) (regions : List RegionVar) (ℓ : Loan) (τ : Ty := .int) :
      ToAbsHLLC (.loanMut ℓ τ) [{ absId := absId, regions := regions, vals := [.loanMut ℓ τ] }]

  /-- `ToAbsHLLC-MutBorrow`: `no borrows, ⊥ ∈ v` and `⊢ v ≺_{to-abs} As` with `absId` distinct from `As`
      implies `⊢ borrow^m ℓ v ≺_{to-abs} A { borrow^m ℓ _, (∪ As) }`. -/
  | mutBorrow {ℓ : Loan} {v : Val} {As : List RegionAbs} (absId : AbsId) (regions : List RegionVar)
      {τ : Ty}
      (hnoBorBot : v.hasNoBorrowsOrBot = Bool.true)
      (hinner : ToAbsHLLC v As)
      (hnotMem : absId ∉ As.map RegionAbs.absId)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption) :
      ToAbsHLLC (.borrowMut ℓ v)
        [{ absId := absId
           regions := regions
           vals := .borrowMut ℓ (.ignored τ) :: As.flatMap RegionAbs.vals }]

/-- Every `ToAbsHLLC` derivation produces region abstractions with pairwise distinct `absId`s. -/
theorem ToAbsHLLC.nodup_absId {v : Val} {As : List RegionAbs} (h : ToAbsHLLC v As) :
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
inductive MergeAbsHLLC : RegionAbs → RegionAbs → RegionAbs → Prop where
  /-- `MergeAbsHLLC-Union`: `⊢ A₀ ⋈ A₁ = A₀ ∪ A₁`. -/
  | union (A₀ A₁ : RegionAbs) (absId : AbsId) :
      MergeAbsHLLC A₀ A₁
        { absId := absId
          regions := A₀.regions ++ A₁.regions
          vals := A₀.vals ++ A₁.vals }

  /-- `MergeAbsHLLC-Mut`: `⊢ A₀' ⋈ A₁' = A` implies
      `⊢ (A₀' ∪ {loan^m ℓ}) ⋈ (A₁' ∪ {borrow^m ℓ _}) = A`. -/
  | mutCancel {A₀ A₁ A : RegionAbs} {ℓ : Loan} {τ : Ty} {pre₀ suf₀ pre₁ suf₁ : List Val}
      (hvals₀ : A₀.vals = pre₀ ++ [.loanMut ℓ τ] ++ suf₀)
      (hvals₁ : A₁.vals = pre₁ ++ [.borrowMut ℓ (.ignored τ)] ++ suf₁)
      (hmerge : MergeAbsHLLC { A₀ with vals := pre₀ ++ suf₀ } { A₁ with vals := pre₁ ++ suf₁ } A) :
      MergeAbsHLLC A₀ A₁ A

  /-- `MergeAbsHLLC-Shared`: `⊢ (A₀ ∪ {loan^s ℓ v}) ⋈ A₁' = A` implies
      `⊢ (A₀ ∪ {loan^s ℓ v}) ⋈ (A₁' ∪ {borrow^s ℓ}) = A`. -/
  | sharedCancel {A₀ A₁ A : RegionAbs} {ℓ : Loan} {v : Val} {pre₁ suf₁ : List Val}
      (hloan : .loanShr ℓ v ∈ A₀.vals)
      (hvals₁ : A₁.vals = pre₁ ++ [.borrowShr ℓ] ++ suf₁)
      (hmerge : MergeAbsHLLC A₀ { A₁ with vals := pre₁ ++ suf₁ } A) :
      MergeAbsHLLC A₀ A₁ A

/-! ## Multi-Hole Borrow Rewriting (`RewriteBorrowShrHLLC`, `RewriteBorrowShrResHLLC`) -/

/-- Multi-hole shared borrow rewrite `Ω₀[borrow^s ℓ₀^*] ↦ Ω₁[borrow^s ℓ₁^*]`
    (used in `Le-Reborrow-SharedBorrow`, Figure 37 of arXiv:2404.02680). -/
inductive RewriteBorrowShrHLLC (ℓ₀ ℓ₁ : Loan) : State → State → Prop where
  | refl (Ω : State) :
      RewriteBorrowShrHLLC ℓ₀ ℓ₁ Ω Ω
  | step {Ω₀ Ω₁ Ω₂ : State} {h : Hole}
      (hprev : RewriteBorrowShrHLLC ℓ₀ ℓ₁ Ω₀ Ω₁)
      (hlook : Ω₁.lookup h = some (.borrowShr ℓ₀))
      (hupd : Ω₁.update h (.borrowShr ℓ₁) = some Ω₂)
      (huniq : h.UniqueAbsIn Ω₁ := by first | trivial | decide) :
      RewriteBorrowShrHLLC ℓ₀ ℓ₁ Ω₀ Ω₂

theorem RewriteBorrowShrHLLC.trans {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ Ω₂ : State}
    (h₁ : RewriteBorrowShrHLLC ℓ₀ ℓ₁ Ω₀ Ω₁) (h₂ : RewriteBorrowShrHLLC ℓ₀ ℓ₁ Ω₁ Ω₂) :
    RewriteBorrowShrHLLC ℓ₀ ℓ₁ Ω₀ Ω₂ := by
  induction h₂ with
  | refl => exact h₁
  | step _ hlook hupd huniq ih => exact .step ih hlook hupd huniq

/-- Multi-hole shared/reserved borrow rewrite `Ω₀[borrow^{s,r} ℓ₀^*] ↦ Ω₁[borrow^{s,r} ℓ₁^*]`
    (used in `Le-Reborrow-SharedLoan`, Figure 37 of arXiv:2404.02680). -/
inductive RewriteBorrowShrResHLLC (ℓ₀ ℓ₁ : Loan) : State → State → Prop where
  | refl (Ω : State) :
      RewriteBorrowShrResHLLC ℓ₀ ℓ₁ Ω Ω
  | stepShr {Ω₀ Ω₁ Ω₂ : State} {h : Hole}
      (hprev : RewriteBorrowShrResHLLC ℓ₀ ℓ₁ Ω₀ Ω₁)
      (hlook : Ω₁.lookup h = some (.borrowShr ℓ₀))
      (hupd : Ω₁.update h (.borrowShr ℓ₁) = some Ω₂)
      (huniq : h.UniqueAbsIn Ω₁ := by first | trivial | decide) :
      RewriteBorrowShrResHLLC ℓ₀ ℓ₁ Ω₀ Ω₂
  | stepRes {Ω₀ Ω₁ Ω₂ : State} {h : Hole}
      (hprev : RewriteBorrowShrResHLLC ℓ₀ ℓ₁ Ω₀ Ω₁)
      (hlook : Ω₁.lookup h = some (.borrowRes ℓ₀))
      (hupd : Ω₁.update h (.borrowRes ℓ₁) = some Ω₂)
      (huniq : h.UniqueAbsIn Ω₁ := by first | trivial | decide) :
      RewriteBorrowShrResHLLC ℓ₀ ℓ₁ Ω₀ Ω₂

theorem RewriteBorrowShrResHLLC.trans {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ Ω₂ : State}
    (h₁ : RewriteBorrowShrResHLLC ℓ₀ ℓ₁ Ω₀ Ω₁) (h₂ : RewriteBorrowShrResHLLC ℓ₀ ℓ₁ Ω₁ Ω₂) :
    RewriteBorrowShrResHLLC ℓ₀ ℓ₁ Ω₀ Ω₂ := by
  induction h₂ with
  | refl => exact h₁
  | stepShr _ hlook hupd huniq ih => exact .stepShr ih hlook hupd huniq
  | stepRes _ hlook hupd huniq ih => exact .stepRes ih hlook hupd huniq

/-- Chained shared-borrow rewrites for inner loan splits `[(ℓ_old, ℓ_new), ...]`. -/
inductive RewriteBorrowShrListHLLC : List (Loan × Loan) → State → State → Prop where
  | nil (Ω : State) :
      RewriteBorrowShrListHLLC [] Ω Ω
  | cons {ℓ₀ ℓ₁ : Loan} {splits : List (Loan × Loan)} {Ω₀ Ω₁ Ω₂ : State}
      (hstep : RewriteBorrowShrHLLC ℓ₀ ℓ₁ Ω₀ Ω₁)
      (hrest : RewriteBorrowShrListHLLC splits Ω₁ Ω₂) :
      RewriteBorrowShrListHLLC ((ℓ₀, ℓ₁) :: splits) Ω₀ Ω₂

theorem RewriteBorrowShrListHLLC.append {s₁ s₂ : List (Loan × Loan)} {Ω₀ Ω₁ Ω₂ : State}
    (h₁ : RewriteBorrowShrListHLLC s₁ Ω₀ Ω₁) (h₂ : RewriteBorrowShrListHLLC s₂ Ω₁ Ω₂) :
    RewriteBorrowShrListHLLC (s₁ ++ s₂) Ω₀ Ω₂ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hstep _ ih => exact .cons hstep (ih h₂)

/-! ## Shared Reborrow Value Partitioning & Symbolic Coarsening (`SharedReborrowValHLLC`) -/

/-- Relates a value `v` inside a shared loan in `Ω` to `(v_keep, v_fresh)` in
    `Le-Reborrow-SharedLoan` and `Le-Reborrow-SharedBorrow`:
    - inner `loan^s ℓ' _` wrappers of `v` are partitioned between `v_keep` (kept on `ℓ₀`) and
      `v_fresh` (placed on fresh `ℓ₁`), or split into `(ℓ_a, ℓ_r)` recorded in `splits`, and
    - plain subtrees of `v` may be coarsened into fresh distinct symbolic values (`Ω.FreshSym`)
      inside `v_fresh` without duplicating existing symbolic value identifiers. -/
inductive SharedReborrowValHLLC (Ω : State) : Val → Val → Val → List (Loan × Loan) → Prop where
  | lit (l : Lit) :
      SharedReborrowValHLLC Ω (.lit l) (.lit l) (.lit l) []
  | borrowShr (ℓ : Loan) :
      SharedReborrowValHLLC Ω (.borrowShr ℓ) (.borrowShr ℓ) (.borrowShr ℓ) []
  | sym {v : Val} {σ : SymId} {τ : Ty}
      (hplain : v.isPlainVal = Bool.true)
      (hfresh : Ω.FreshSym σ)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption) :
      SharedReborrowValHLLC Ω v v (.sym σ τ) []
  | left {v v_k v_f : Val} (τ : Ty) {splits : List (Loan × Loan)}
      (hinner : SharedReborrowValHLLC Ω v v_k v_f splits) :
      SharedReborrowValHLLC Ω (.left v τ) (.left v_k τ) (.left v_f τ) splits
  | right {v v_k v_f : Val} (τ : Ty) {splits : List (Loan × Loan)}
      (hinner : SharedReborrowValHLLC Ω v v_k v_f splits) :
      SharedReborrowValHLLC Ω (.right v τ) (.right v_k τ) (.right v_f τ) splits
  | pair {a a_k a_f b b_k b_f : Val} {splits_a splits_b : List (Loan × Loan)}
      (ha : SharedReborrowValHLLC Ω a a_k a_f splits_a)
      (hb : SharedReborrowValHLLC Ω b b_k b_f splits_b)
      (hdisj : ∀ σ : SymId, a_f.containsSym σ = Bool.false ∨ b_f.containsSym σ = Bool.false) :
      SharedReborrowValHLLC Ω (.pair a b) (.pair a_k b_k) (.pair a_f b_f) (splits_a ++ splits_b)
  | loanShr_keep {ℓ : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      (hinner : SharedReborrowValHLLC Ω v v_k v_f splits) :
      SharedReborrowValHLLC Ω (.loanShr ℓ v) (.loanShr ℓ v_k) v_f splits
  | loanShr_fresh {ℓ : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      (hinner : SharedReborrowValHLLC Ω v v_k v_f splits) :
      SharedReborrowValHLLC Ω (.loanShr ℓ v) v_k (.loanShr ℓ v_f) splits
  | loanShr_split_keep {ℓ_a ℓ_r : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      (hinner : SharedReborrowValHLLC Ω v v_k v_f splits) :
      SharedReborrowValHLLC Ω (.loanShr ℓ_a v) (.loanShr ℓ_a v_k) (.loanShr ℓ_r v_f) ((ℓ_a, ℓ_r) :: splits)
  | loanShr_split_fresh {ℓ_a ℓ_r : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      (hinner : SharedReborrowValHLLC Ω v v_k v_f splits) :
      SharedReborrowValHLLC Ω (.loanShr ℓ_a v) (.loanShr ℓ_r v_k) (.loanShr ℓ_a v_f) ((ℓ_a, ℓ_r) :: splits)

theorem SharedReborrowValHLLC.mono_freshSym {Ω₁ Ω₂ : State}
    (hfresh : ∀ σ : SymId, Ω₁.FreshSym σ → Ω₂.FreshSym σ)
    {v v_k v_f : Val} {splits : List (Loan × Loan)} (h : SharedReborrowValHLLC Ω₁ v v_k v_f splits) :
    SharedReborrowValHLLC Ω₂ v v_k v_f splits := by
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

theorem SharedReborrowValHLLC.outerLoanShr?_isNone_of_isNone {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowValHLLC Ω v v_k v_f splits)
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

theorem SharedReborrowValHLLC.noStackedLoanShr_keep {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowValHLLC Ω v v_k v_f splits)
    (hns : v.noStackedLoanShr = Bool.true) : v_k.noStackedLoanShr = Bool.true :=
  (h.outerLoanShr?_isNone_of_isNone hns).2.1

theorem SharedReborrowValHLLC.noStackedLoanShr_fresh {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowValHLLC Ω v v_k v_f splits)
    (hns : v.noStackedLoanShr = Bool.true) : v_f.noStackedLoanShr = Bool.true :=
  (h.outerLoanShr?_isNone_of_isNone hns).2.2

theorem State.erase_set_of_noneHLLC {Ω : State} {id : Ident} (hnone : Ω id = none) (w : Val) :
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

theorem State.FreshAbsId.setHLLC {Ω : State} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) (id : Ident) (w : Val) :
    (Ω.set id w).FreshAbsId absId :=
  hfresh

def State.DisjointHLLC (Ω₁ Ω₂ : State) : Prop :=
  (∀ id : Ident, Ω₁ id = none ∨ Ω₂ id = none) ∧
  (∀ absId : AbsId, Ω₁.FreshAbsId absId ∨ Ω₂.FreshAbsId absId)

/-- Disjoint union of two states `Ω₁ ∪ Ω₂` (bindings in `Ω₂` are added to `Ω₁`, and `abs` lists are appended). -/
def State.unionHLLC (Ω₁ Ω₂ : State) : State :=
  let Ω_env := (Iris.Std.FiniteMap.toList (M := StateF) Ω₂.env).foldr (fun (id, v) acc => acc.set id v) Ω₁
  { env := Ω_env.env, abs := Ω₁.abs ++ Ω₂.abs }

/-- Frame condition `FramableHLLC Ω_f Ω` (`framable Ω_f Ω` in Figure 43 of arXiv:2404.02680):
    1. `borrow^{s,m,r} ∉ Ω_f` (`¬ Ω_f.containsAnyBorrow`);
    2. `∀ ℓ ∈ Ω_f, ℓ ∉ Ω` (`∀ ℓ : Loan, Ω_f.containsLoan ℓ → Ω.FreshLoan ℓ`). -/
def FramableHLLC (Ω_f Ω : State) : Prop :=
  ¬ Ω_f.containsAnyBorrow ∧
  ∀ ℓ : Loan, Ω_f.containsLoan ℓ → Ω.FreshLoan ℓ

/-! ## `StateRel` Variable Domain Invariants -/

@[simp]
theorem State.substLoan_eq_none_iffHLLC (Ω : State) (id : Ident) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old) id = none ↔ Ω id = none := by
  simp

theorem State.update_eq_none_of_eq_noneHLLC {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') {id : Ident} (hnone : Ω' id = none) :
    Ω id = none := by
  by_cases hr : h.root = .id id
  · obtain ⟨v₀, hv₀⟩ := update_root_id_isSome hupd hr
    rw [hnone] at hv₀
    contradiction
  · rw [← update_apply_ne_root hupd hr, hnone]

theorem State.root_ne_id_of_lookup_of_eq_noneHLLC {Ω : State} {h : Hole} {v : Val} {id : Ident}
    (hlook : Ω.lookup h = some v) (hnone : Ω id = none) :
    h.root ≠ .id id := by
  intro hr
  obtain ⟨v₀, hv₀⟩ := lookup_root_isSome hlook
  rw [hr] at hv₀
  simp [Hole.ofRoot, lookup, hnone] at hv₀

theorem State.updateAllHLLC_eq_none_of_eq_none {Ω Ω' : State} {hs : List Hole} {w : Val}
    (hupds : Ω.updateAllHLLC hs w = some Ω') {id : Ident} (hnone : Ω' id = none) :
    Ω id = none := by
  induction hs generalizing Ω with
  | nil =>
    simp [updateAllHLLC] at hupds
    subst hupds
    exact hnone
  | cons h hs ih =>
    simp only [updateAllHLLC] at hupds
    cases hupd₁ : Ω.update h w with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      exact update_eq_none_of_eq_noneHLLC hupd₁ (ih hupds)

theorem State.updateAllHLLC_apply_of_forall_root_ne {Ω Ω' : State} {hs : List Hole} {w : Val} {id : Ident}
    (hupds : Ω.updateAllHLLC hs w = some Ω') (hne : ∀ h ∈ hs, h.root ≠ .id id) :
    Ω' id = Ω id := by
  induction hs generalizing Ω with
  | nil =>
    simp [updateAllHLLC] at hupds
    subst hupds
    rfl
  | cons h hs ih =>
    simp only [updateAllHLLC] at hupds
    cases hupd₁ : Ω.update h w with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      rw [ih hupds (fun h' hh' => hne h' (.tail h hh')),
          update_apply_ne_root hupd₁ (hne h (.head hs))]

theorem State.forall_root_ne_of_lookupAllHLLC_of_eq_none {Ω : State} {hs : List Hole} {v : Val} {id : Ident}
    (hlooks : Ω.lookupAllHLLC hs v) (hnone : Ω id = none) :
    ∀ h ∈ hs, h.root ≠ .id id := by
  intro h hh
  exact root_ne_id_of_lookup_of_eq_noneHLLC (hlooks h hh) hnone

/-- `StateRel` preserves named variable domain membership (`Ω_l (.var x) = none ↔ Ω_r (.var x) = none`). -/
theorem RewriteBorrowShrHLLC.eq_none_iff {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrHLLC ℓ₀ ℓ₁ Ω₀ Ω₁) (id : Ident) :
    Ω₀ id = none ↔ Ω₁ id = none := by
  induction hrew with
  | refl => exact Iff.rfl
  | step _ hlook hupd _ ih => exact ih.trans (State.update_eq_none_iff hlook hupd id).symm

theorem RewriteBorrowShrResHLLC.eq_none_iff {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrResHLLC ℓ₀ ℓ₁ Ω₀ Ω₁) (id : Ident) :
    Ω₀ id = none ↔ Ω₁ id = none := by
  induction hrew with
  | refl => exact Iff.rfl
  | stepShr _ hlook hupd _ ih => exact ih.trans (State.update_eq_none_iff hlook hupd id).symm
  | stepRes _ hlook hupd _ ih => exact ih.trans (State.update_eq_none_iff hlook hupd id).symm

theorem RewriteBorrowShrListHLLC.eq_none_iff {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrListHLLC splits Ω₀ Ω₁) (id : Ident) :
    Ω₀ id = none ↔ Ω₁ id = none := by
  induction hrew with
  | nil _ => exact Iff.rfl
  | cons hstep _ ih => exact (hstep.eq_none_iff id).trans ih


theorem MergeAbsHLLC.vals_subset {A₀ A₁ A : RegionAbs}
    (h : MergeAbsHLLC A₀ A₁ A) {w : Val} (hw : w ∈ A.vals) :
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

theorem RewriteBorrowShrHLLC.abs_map_absId_eq {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrHLLC ℓ₀ ℓ₁ Ω₁ Ω₂) :
    Ω₂.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId := by
  induction hrew with
  | refl => rfl
  | step _ _ hupd _ ih => exact (State.abs_map_absId_update hupd).trans ih

theorem RewriteBorrowShrResHLLC.abs_map_absId_eq {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrResHLLC ℓ₀ ℓ₁ Ω₁ Ω₂) :
    Ω₂.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId := by
  induction hrew with
  | refl => rfl
  | stepShr _ _ hupd _ ih => exact (State.abs_map_absId_update hupd).trans ih
  | stepRes _ _ hupd _ ih => exact (State.abs_map_absId_update hupd).trans ih

theorem RewriteBorrowShrListHLLC.abs_map_absId_eq {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrListHLLC splits Ω₁ Ω₂) :
    Ω₂.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId := by
  induction hrew with
  | nil _ => rfl
  | cons hstep _ ih => exact ih.trans (RewriteBorrowShrHLLC.abs_map_absId_eq hstep)

theorem SharedReborrowValHLLC.containsLoanMut_fresh {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hp : SharedReborrowValHLLC Ω v v_k v_f splits) (ℓ : Loan) :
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

theorem SharedReborrowValHLLC.containsLoanMut_keep {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hp : SharedReborrowValHLLC Ω v v_k v_f splits) (ℓ : Loan) :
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

theorem State.set_comm_of_neHLLC (Ω : State) {id₁ id₂ : Ident} (hne : id₁ ≠ id₂) (v₁ v₂ : Val) :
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

theorem State.FreshSym.set_eq_of_containsSym_eqHLLC {Ω : State} {id : Ident} {w₁ w₂ : Val} {σ : SymId}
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

theorem State.FreshLoan.containsLoan_false_of_mem_absHLLC {Ω : State} {ℓ : Loan} {A : RegionAbs}
    (hf : Ω.FreshLoan ℓ) (hA : A ∈ Ω.abs) {w : Val} (hw : w ∈ A.vals) :
    w.containsLoan ℓ = Bool.false := by
  cases hc : w.containsLoan ℓ with
  | false => rfl
  | true =>
    exfalso
    exact hf (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨w, hw, hc⟩⟩)

alias State.FreshLoan.containsLoan_false_of_mem_absHLLC' := State.FreshLoan.containsLoan_false_of_mem_absHLLC

theorem State.containsLoanShr_setHLLC {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hls : Ω.containsLoanShr ℓ) (hnone : Ω id = none) :
    (Ω.set id v).containsLoanShr ℓ := by
  rcases hls with ⟨id', w, hlook, hc⟩ | ⟨A, hA, hc⟩
  · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
    exact Or.inl ⟨id', w, by rw [State.set_ne _ _ hne, hlook], hc⟩
  · exact Or.inr ⟨A, hA, hc⟩

theorem State.containsLoanShr_set_of_noneHLLC {Ω : State} {id : Ident} {w : Val} {ℓ : Loan}
    (hnone : Ω id = Option.none) (hc : Ω.containsLoanShr ℓ) :
    (Ω.set id w).containsLoanShr ℓ := State.containsLoanShr_setHLLC hc hnone

theorem Val.containsLoanShr_false_of_lookup_not_containsLoanShrHLLC {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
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

theorem State.not_containsLoanShr_of_update_anyHLLC {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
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
      have hp := Val.containsLoanShr_false_of_lookup_not_containsLoanShrHLLC hpair hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanShr, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanShr_false_of_lookup_not_containsLoanShrHLLC hpair hno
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
      have hp := Val.containsLoanShr_false_of_lookup_not_containsLoanShrHLLC hloan hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanShr, hp.1, hw])

theorem Val.containsLoanMut_false_of_lookup_not_containsLoanMutHLLC {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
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

theorem State.not_containsLoanMut_of_update_anyHLLC {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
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
      have hp := Val.containsLoanMut_false_of_lookup_not_containsLoanMutHLLC hpair hno
      simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanMut, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanMut_false_of_lookup_not_containsLoanMutHLLC hpair hno
      simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanMut, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hborrow
      have hp := Val.containsLoanMut_false_of_lookup_not_containsLoanMutHLLC hborrow hno
      simp only [Val.containsLoanMut] at hp
      exact ih hupd hw
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := Val.containsLoanMut_false_of_lookup_not_containsLoanMutHLLC hloan hno
      simp only [Val.containsLoanMut] at hp
      exact ih hupd hw

theorem Val.containsBorrowMut_false_of_lookup_not_containsBorrowMutHLLC {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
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

theorem State.not_containsBorrowMut_of_update_anyHLLC {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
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
      have hp := Val.containsBorrowMut_false_of_lookup_not_containsBorrowMutHLLC hpair hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowMut, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsBorrowMut_false_of_lookup_not_containsBorrowMutHLLC hpair hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowMut, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hborrow
      have hp := Val.containsBorrowMut_false_of_lookup_not_containsBorrowMutHLLC hborrow hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowMut, hp.1, hw])
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := Val.containsBorrowMut_false_of_lookup_not_containsBorrowMutHLLC hloan hno
      simp only [Val.containsBorrowMut] at hp
      exact ih hupd hw

theorem not_contains_of_update_botHLLC {Ω Ω' : State} {h : Hole} {ℓ : Loan}
    (hupd : Ω.update h .bot = some Ω')
    (hno : ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ) :
    ¬ Ω'.containsLoanShr ℓ ∧ ¬ Ω'.containsLoanMut ℓ ∧ ¬ Ω'.containsBorrowMut ℓ := by
  refine ⟨State.not_containsLoanShr_of_update_anyHLLC hupd hno.1 rfl,
          State.not_containsLoanMut_of_update_anyHLLC hupd hno.2.1 rfl,
          State.not_containsBorrowMut_of_update_anyHLLC hupd hno.2.2 rfl⟩

theorem not_contains_of_update_canEndMutBorHLLC {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hvalid : w.canEndMutBor = Bool.true)
    (hno_bm : w.containsBorrowMut ℓ = Bool.false)
    (hno : ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ) :
    ¬ Ω'.containsLoanShr ℓ ∧ ¬ Ω'.containsLoanMut ℓ ∧ ¬ Ω'.containsBorrowMut ℓ := by
  refine ⟨State.not_containsLoanShr_of_update_anyHLLC hupd hno.1 (Val.containsLoanShr_of_canEndMutBor hvalid ℓ),
          State.not_containsLoanMut_of_update_anyHLLC hupd hno.2.1 (Val.containsLoanMut_of_canEndMutBor hvalid ℓ),
          State.not_containsBorrowMut_of_update_anyHLLC hupd hno.2.2 hno_bm⟩

theorem RewriteBorrowShrHLLC.preserves_noLoanMut {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrHLLC ℓ₀ ℓ₁ Ω₁ Ω₂) (hno : ¬ Ω₁.containsLoanMut ℓ) :
    ¬ Ω₂.containsLoanMut ℓ := by
  induction hrew with
  | refl => exact hno
  | step _ _ hupd _ ih =>
    exact State.not_containsLoanMut_of_update_anyHLLC hupd ih rfl

theorem RewriteBorrowShrResHLLC.preserves_noLoanMut {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrResHLLC ℓ₀ ℓ₁ Ω₁ Ω₂) (hno : ¬ Ω₁.containsLoanMut ℓ) :
    ¬ Ω₂.containsLoanMut ℓ := by
  induction hrew with
  | refl => exact hno
  | stepShr _ _ hupd _ ih | stepRes _ _ hupd _ ih =>
    exact State.not_containsLoanMut_of_update_anyHLLC hupd ih rfl

theorem ne_of_lookup_loanMut_of_not_containsLoanMutHLLC {ℓ ℓ' : Loan} {Ω : State} {h : Hole} {τ : Ty}
    (hlook : Ω.lookup h = some (.loanMut ℓ τ)) (_huniq : h.UniqueAbsIn Ω)
    (hno : ¬ Ω.containsLoanMut ℓ') : ℓ ≠ ℓ' := by
  rintro rfl
  have hf := Val.containsLoanMut_false_of_lookup_not_containsLoanMutHLLC hlook hno
  simp [Val.containsLoanMut] at hf

theorem State.freshAbsId_of_updateHLLC {Ω Ω' : State} {h : Hole} {w : Val} {absId : AbsId}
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

theorem RewriteBorrowShrHLLC.preserves_freshAbsId {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrHLLC ℓ₀ ℓ₁ Ω₁ Ω₂) {absId : AbsId}
    (hf : Ω₁.FreshAbsId absId) : Ω₂.FreshAbsId absId := by
  intro ⟨A, hA, hid⟩
  have hmem : absId ∈ Ω₂.abs.map RegionAbs.absId := List.mem_map.mpr ⟨A, hA, hid⟩
  rw [RewriteBorrowShrHLLC.abs_map_absId_eq hrew] at hmem
  obtain ⟨A', hA', hid'⟩ := List.mem_map.mp hmem
  exact hf ⟨A', hA', hid'⟩

theorem RewriteBorrowShrResHLLC.preserves_freshAbsId {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrResHLLC ℓ₀ ℓ₁ Ω₁ Ω₂) {absId : AbsId}
    (hf : Ω₁.FreshAbsId absId) : Ω₂.FreshAbsId absId := by
  intro ⟨A, hA, hid⟩
  have hmem : absId ∈ Ω₂.abs.map RegionAbs.absId := List.mem_map.mpr ⟨A, hA, hid⟩
  rw [RewriteBorrowShrResHLLC.abs_map_absId_eq hrew] at hmem
  obtain ⟨A', hA', hid'⟩ := List.mem_map.mp hmem
  exact hf ⟨A', hA', hid'⟩

alias RewriteBorrowShrHLLC.freshAbsId := RewriteBorrowShrHLLC.preserves_freshAbsId

alias RewriteBorrowShrResHLLC.freshAbsId := RewriteBorrowShrResHLLC.preserves_freshAbsId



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

/-! ## Region Abstraction Closure Synthesis (`ToAbsHLLC`, `MergeAbsHLLC`) -/

/-- Reconstruct the borrowed value expression inside `ToAbsHLLC.mutBorrow` by plugging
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
a `ToAbsHLLC v As` derivation from source expression `e_u` around continuation `k`. -/
def synthesizeToAbsCont (e_u : HLLC.Expr) :
    {v : Val} → {As : List RegionAbs} → ToAbsHLLC v As → HLLC.Expr → Nat → HLLC.Expr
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
  | _, _, @ToAbsHLLC.mutBorrow _ v As absId _ _ _ _hinner _ _ _, k, idx =>
    let q := (As.flatMap RegionAbs.vals).flatMap Val.activeLoansMut |>.length
    if q == 0 then
      .letIn (backVar absId) (.lam (tmpVar idx) e_u) k
    else
      let param := tmpVar idx
      let loanVars := (List.range q).map (fun i => tmpVar (idx + 1 + i))
      let (outExpr, _) := reconstructBorrowedVal v e_u loanVars
      let body := letTuple loanVars (.var param) outExpr (idx + 1 + q)
      .letIn (backVar absId) (.lam param body) k

/-- Synthesize the HLLC closure expression for `MergeAbsHLLC A₀ A₁ A` around continuation `k`. -/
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

/-- Translate a plain LLBC# `Val` directly into an HLLC expression. -/
def translateValHLLC : Val → HLLC.Expr
  | .lit l => .val (.lit (evalLit l))
  | .pair v₀ v₁ => .pair (translateValHLLC v₀) (translateValHLLC v₁)
  | .left v _ => .inl (translateValHLLC v)
  | .right v _ => .inr (translateValHLLC v)
  | .borrowMut _ v => translateValHLLC v
  | .loanShr _ v => translateValHLLC v
  | .sym σ _ => .var (symVar σ)
  | _ => .val (.lit .unit)

/-- Read a hole `h` in state `Ω`, falling back to `translateValHLLC v` when `h` is inside an abstraction. -/
def holeOrValToExprHLLC (Ω : State) (h : Hole) (v : Val) : HLLC.Expr :=
  (holeToExprStateHLLC Ω h).getD (translateValHLLC v)

/-- Project the `Left` payload of an HLLC expression `e` (simplifying `.val (.inl hv)` directly). -/
def projectSumLeftExpr (e : HLLC.Expr) (idx : Nat) : HLLC.Expr :=
  match e with
  | .val (.inl hv) => .val hv
  | .inl e' => e'
  | _ =>
    let v_match := tmpVar (idx + 1)
    .matchSum e v_match (.var v_match) v_match .panic

/-- Project the `Right` payload of an HLLC expression `e` (simplifying `.val (.inr hv)` directly). -/
def projectSumRightExpr (e : HLLC.Expr) (idx : Nat) : HLLC.Expr :=
  match e with
  | .val (.inr hv) => .val hv
  | .inr e' => e'
  | _ =>
    let v_match := tmpVar (idx + 1)
    .matchSum e v_match .panic v_match (.var v_match)

/-- Project the first component of an HLLC pair expression `e` (simplifying `.val (.pair hv₀ _)` directly). -/
def projectFstExpr : HLLC.Expr → HLLC.Expr
  | .val (.pair hv₀ _) => .val hv₀
  | .pair e₀ _ => e₀
  | e => .fst e

/-- Project the second component of an HLLC pair expression `e` (simplifying `.val (.pair _ hv₁)` directly). -/
def projectSndExpr : HLLC.Expr → HLLC.Expr
  | .val (.pair _ hv₁) => .val hv₁
  | .pair _ e₁ => e₁
  | e => .snd e

/-- Compute the closed HLLC backward closure(s) and update `ρ` for a `ToAbsHLLC v As` derivation,
matching `synthesizeToAbsCont e_u htoAbs k idx` evaluated under `ρ`. -/
def applyToAbsContEnv (e_u : HLLC.Expr) :
    {v : Val} → {As : List RegionAbs} → ToAbsHLLC v As → HLLCEnv → Nat → HLLCEnv
  | _, _, .empty _, ρ, _ => ρ
  | _, _, .plain absId _ _, ρ, idx =>
    ρ.set (backVar absId) (.lam (tmpVar idx) (.val (.lit .unit)))
  | _, _, .sharedBorrow absId _ _, ρ, idx =>
    ρ.set (backVar absId) (.lam (tmpVar idx) (.val (.lit .unit)))
  | _, _, .sharedLoan absId _ _ _, ρ, idx =>
    ρ.set (backVar absId) (.lam (tmpVar idx) (.val (.lit .unit)))
  | _, _, .mutLoan absId _ _ _, ρ, idx =>
    ρ.set (backVar absId) (.lam (tmpVar idx) (.val (.lit .unit)))
  | _, _, .sumLeft hinner, ρ, idx =>
    applyToAbsContEnv (projectSumLeftExpr e_u idx) hinner ρ (idx + 2)
  | _, _, .sumRight hinner, ρ, idx =>
    applyToAbsContEnv (projectSumRightExpr e_u idx) hinner ρ (idx + 2)
  | _, _, .pair hl hr _, ρ, idx =>
    let ρ₁ := applyToAbsContEnv (projectFstExpr e_u) hl ρ (idx + 2)
    applyToAbsContEnv (projectSndExpr e_u) hr ρ₁ (idx + 2)
  | _, _, @ToAbsHLLC.mutBorrow _ v As absId _ _ _ _hinner _ _ _, ρ, idx =>
    let q := (As.flatMap RegionAbs.vals).flatMap Val.activeLoansMut |>.length
    let f : HLLC.Val :=
      if q == 0 then
        .lam (tmpVar idx) (e_u.substMany ρ)
      else
        let param := tmpVar idx
        let loanVars := (List.range q).map (fun i => tmpVar (idx + 1 + i))
        let (outExpr, _) := reconstructBorrowedVal v (e_u.substMany ρ) loanVars
        let body := letTuple loanVars (.var param) outExpr (idx + 1 + q)
        .lam param body
    ρ.set (backVar absId) f

/-- Update `ρ` for every region abstraction in `As` induced by `ToAbsHLLC v As` at `.unnamed u`. -/
def applyToAbsListHLLC (Ω : State) (u : Unnamed) (v : Val) {As : List RegionAbs}
    (htoAbs : ToAbsHLLC v As) (ρ : HLLCEnv) : HLLCEnv :=
  let e_u : HLLC.Expr :=
    match ρ.lookup? (anonVar u) <|> evalVal Ω ρ v with
    | some hv => .val hv
    | none => (translateValHLLC v).substMany ρ
  applyToAbsContEnv e_u htoAbs (ρ.erase (anonVar u)) 0

/-- Compose the closed backward closures of `A₀` and `A₁` into `A` in `ρ` (`StateRel.mergeAbs`). -/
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
  let f_merged : HLLC.Val := .lam (tmpVar 0) (body.substMany ρ)
  ((ρ.erase (backVar A₀.absId)).erase (backVar A₁.absId)).set (backVar A.absId) f_merged

theorem HLLCEnv.noTmpVars_applyToAbsContEnv {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs}
    (htoAbs : ToAbsHLLC v As) {ρ : HLLCEnv} (h : ρ.NoTmpVars) (idx : Nat) :
    (applyToAbsContEnv e_u htoAbs ρ idx).NoTmpVars := by
  induction htoAbs generalizing e_u ρ idx with
  | empty _ => exact h
  | plain absId _ _ => exact HLLCEnv.noTmpVars_set h (backVar_ne_tmpVar absId) _
  | sharedBorrow absId _ _ => exact HLLCEnv.noTmpVars_set h (backVar_ne_tmpVar absId) _
  | sharedLoan absId _ _ _ => exact HLLCEnv.noTmpVars_set h (backVar_ne_tmpVar absId) _
  | mutLoan absId _ _ _ => exact HLLCEnv.noTmpVars_set h (backVar_ne_tmpVar absId) _
  | sumLeft _ ih => exact ih h (idx + 2)
  | sumRight _ ih => exact ih h (idx + 2)
  | pair _ _ _ ih_l ih_r => exact ih_r (ih_l h (idx + 2)) (idx + 2)
  | mutBorrow absId _ _ _ _ _ _ _ => exact HLLCEnv.noTmpVars_set h (backVar_ne_tmpVar absId) _

theorem HLLCEnv.noTmpVars_applyToAbsListHLLC {Ω : State} {u : Unnamed} {v : Val} {As : List RegionAbs}
    (htoAbs : ToAbsHLLC v As) {ρ : HLLCEnv} (h : ρ.NoTmpVars) :
    (applyToAbsListHLLC Ω u v htoAbs ρ).NoTmpVars :=
  HLLCEnv.noTmpVars_applyToAbsContEnv htoAbs (HLLCEnv.noTmpVars_erase h (anonVar u)) 0

theorem HLLCEnv.noTmpVars_applyMergeAbsHLLC {A₀ A₁ A : RegionAbs} {ρ : HLLCEnv}
    (h : ρ.NoTmpVars) :
    (applyMergeAbsHLLC A₀ A₁ A ρ).NoTmpVars := by
  unfold applyMergeAbsHLLC
  exact HLLCEnv.noTmpVars_set
    (HLLCEnv.noTmpVars_erase (HLLCEnv.noTmpVars_erase h _) _)
    (backVar_ne_tmpVar A.absId) _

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
  | toSymbolic {Ω_l Ω_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some v)
      (hplain : v.isPlainVal = Bool.true)
      (hfresh : Ω_l.FreshSym σ)
      (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelHLLC Ω_l Ω_r k_r (.letIn (symVar σ) (holeOrValToExprHLLC Ω_l h v) k_r)
  | moveValue {Ω_l Ω₁ : State} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some v)
      (hnoOuterLoan : v.hasOuterLoan = Bool.false)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hupd : Ω_l.update h (.bot τ) = some Ω₁)
      (hfresh : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      StateRelHLLC Ω_l (Ω₁.set (.unnamed u) v) k_r (.letIn (anonVar u) (holeOrValToExprHLLC Ω_l h v) k_r)
  | toAbs {Ω_l : State} {u : Unnamed} {v : Val} {As : List RegionAbs} {k_r : HLLC.Expr}
      (hlook : Ω_l (.unnamed u) = some v)
      (htoAbs : ToAbsHLLC v As)
      (hnodup : (As.map RegionAbs.absId).Nodup)
      (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId) :
      StateRelHLLC Ω_l ((Ω_l.erase (.unnamed u)).pushAbsList As) k_r
        (synthesizeToAbsCont (.var (anonVar u)) htoAbs k_r 0)
  | mergeAbs {Ω_l : State} {A₀ A₁ A : RegionAbs} {k_r : HLLC.Expr}
      (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
      (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId)
      (hmerge : MergeAbsHLLC A₀ A₁ A)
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
  | clearAbs {Ω_l : State} {A : RegionAbs} {k_r : HLLC.Expr}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hempty : A.vals = [])
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelHLLC Ω_l (Ω_l.removeAbs A.absId) k_r k_r
  | freshMutLoan {Ω_l Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some v)
      (hfreshLoan : Ω_l.FreshLoan ℓ)
      (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide) :
      StateRelHLLC Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) k_r
        (.letIn (anonVar u) (holeOrValToExprHLLC Ω_l h v) k_r)
  | freshSharedLoan {Ω_l Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some v)
      (hfreshLoan : Ω_l.FreshLoan ℓ)
      (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
      (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w := by rintro _ _ ⟨⟩)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hnotStepShr : ∀ h', h ≠ .step h' .loanShr := by rintro _ ⟨⟩) :
      StateRelHLLC Ω_l Ω_r k_r k_r
  | reborrowMutBorrow {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v))
      (hfreshLoan : Ω_l.FreshLoan ℓ₁)
      (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelHLLC Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) k_r
        (.letIn (anonVar u) (holeOrValToExprHLLC Ω_l h v) k_r)
  | freshSharedBorrow {Ω_l : State} {h : Hole} {ℓ : Loan} {v : Val} {u : Unnamed} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
      (hfreshAnon : Ω_l (.unnamed u) = none) :
      StateRelHLLC Ω_l (Ω_l.set (.unnamed u) (.borrowShr ℓ)) k_r
        (.letIn (anonVar u) (.val (.lit .unit)) k_r)
  | reborrowSharedLoan {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowValHLLC Ω_l v v_keep v_fresh splits)
      (hfreshLoan : Ω_l.FreshLoan ℓ₁)
      (hfreshAbs : Ω_l.FreshAbsId absId)
      (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
      (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
      (hrew : RewriteBorrowShrResHLLC ℓ₀ ℓ₁ Ω₁ Ω₂)
      (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀) := by left; rfl)
      (hnodupInner : v.allLoansShr.Nodup := by decide)
      (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' :=
        by intro _ _ _ h; cases h)
      (huniq : h_loan.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2 := by rintro _ ⟨⟩)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁ := by rintro _ ⟨⟩)
      (hnodupSplits : (splits.map Prod.snd).Nodup := by simp)
      (hrewSplits : RewriteBorrowShrListHLLC splits Ω₂ Ω₃ := by first | exact .nil _ | assumption) :
      StateRelHLLC Ω_l
        (Ω₃.pushAbs
          { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] })
        k_r
        (.letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r)
  | absEndSharedLoan {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val} {k_r : HLLC.Expr}
      (hinAbs : h.insideAbs = Bool.true)
      (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ)
      (hupd : Ω_l.update h v = some Ω_r)
      (hfreshLoan : Ω_r.FreshLoan ℓ)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelHLLC Ω_l Ω_r k_r k_r
  | absEndDupSharedBorrow {Ω_l : State} {A : RegionAbs} {ℓ : Loan} {pre suf : List Val} {k_r : HLLC.Expr}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.borrowShr ℓ, .borrowShr ℓ] ++ suf)
      (hloan : ∃ h_loan v_loan, Ω_l.lookup h_loan = some (.loanShr ℓ v_loan))
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelHLLC Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ suf)) k_r k_r
  | reborrowSharedBorrow {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar} {k_r : HLLC.Expr}
      (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowValHLLC Ω_l v v_keep v_fresh splits)
      (hfreshLoan : Ω_l.FreshLoan ℓ₁)
      (hfreshAbs : Ω_l.FreshAbsId absId)
      (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
      (hrew : RewriteBorrowShrHLLC ℓ₀ ℓ₁ Ω₁ Ω₂)
      (hnodupInner : v.allLoansShr.Nodup := by decide)
      (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' :=
        by intro _ _ _ h; cases h)
      (huniq : h_loan.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2 := by rintro _ ⟨⟩)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁ := by rintro _ ⟨⟩)
      (hnodupSplits : (splits.map Prod.snd).Nodup := by simp)
      (hrewSplits : RewriteBorrowShrListHLLC splits Ω₂ Ω_r := by first | exact .nil _ | assumption) :
      StateRelHLLC Ω_l
        (Ω_r.pushAbs
          { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] })
        k_r
        (.letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r)
  | absClearValue {Ω_l : State} {A : RegionAbs} {v : Val} {pre suf : List Val} {k_r : HLLC.Expr}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hvals : A.vals = pre ++ [v] ++ suf)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelHLLC Ω_l (Ω_l.updateAbsVals A.absId (pre ++ suf)) k_r k_r
  | absDeconstructPair {Ω_l : State} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val} {k_r : HLLC.Expr}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
      (hplain₀ : v₀.hasNoBorrows = Bool.true := by decide)
      (hplain₁ : v₁.hasNoBorrows = Bool.true := by decide)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelHLLC Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) k_r k_r
  | absDeconstructSum {Ω_l : State} {A : RegionAbs} {w v : Val} {τ : Ty} {pre suf : List Val} {k_r : HLLC.Expr}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hw : w = .left v τ ∨ w = .right v τ)
      (hvals : A.vals = pre ++ [w] ++ suf)
      (hplain : v.hasNoBorrows = Bool.true := by decide)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelHLLC Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)) k_r k_r
  | anonValue {Ω_l : State} {u : Unnamed} {v : Val} {k_r : HLLC.Expr}
      (hfreshAnon : Ω_l (.unnamed u) = none)
      (hclear : v.isAnonClearable = Bool.true) :
      StateRelHLLC Ω_l (Ω_l.set (.unnamed u) v) k_r (.letIn (anonVar u) (translateValHLLC v) k_r)
  | absPerm {Ω_l : State} {A : RegionAbs} {vals' : List Val} {k_r : HLLC.Expr}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hperm : A.vals.Perm vals')
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelHLLC Ω_l (Ω_l.updateAbsVals A.absId vals') k_r k_r
  | substLoan {Ω_l : State} {ℓ_new ℓ_old : Loan} {k_r : HLLC.Expr}
      (hfresh : Ω_l.FreshLoan ℓ_new)
      (hvalid : Ω_l.ValidSubstLoan ℓ_old) :
      StateRelHLLC Ω_l (Ω_l.substLoan ℓ_new ℓ_old) k_r k_r

theorem EnvState.RhoWF.updateAbsVals_of_perm {S : EnvState} {A : RegionAbs} {vals' : List Val}
    (hA : S.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    (hwf : S.RhoWF) :
    (S.updateAbsVals A.absId vals').RhoWF where
  sym_bound σ hnot := by
    apply hwf.sym_bound σ
    intro hfresh
    apply hnot
    rintro (⟨id, v, hlook, hsym⟩ | ⟨B', hB', hsym⟩)
    · exact hfresh (Or.inl ⟨id, v, hlook, hsym⟩)
    · simp only [EnvState.updateAbsVals, State.updateAbsVals, List.mem_map] at hB'
      obtain ⟨B, hB, hB'_eq⟩ := hB'
      by_cases h : B.absId == A.absId
      · simp only [h, ↓reduceIte] at hB'_eq
        subst hB'_eq
        simp only [RegionAbs.containsSym, List.any_eq_true] at hsym
        obtain ⟨v, hv', hvsym⟩ := hsym
        have hv : v ∈ A.vals := hperm.symm.subset hv'
        have hA_mem : A ∈ S.Ω.abs := List.mem_of_find?_eq_some hA
        exact hfresh (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨v, hv, hvsym⟩⟩)
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at hB'_eq
        subst hB'_eq
        exact hfresh (Or.inr ⟨B, hB, hsym⟩)
  abs_bound B' hB' := by
    simp only [EnvState.updateAbsVals, State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, hB'_eq⟩ := hB'
    have hId : B'.absId = B.absId := by
      by_cases h : B.absId == A.absId <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hB'_eq <;>
        subst hB'_eq <;> rfl
    rw [EnvState.ρ_updateAbsVals, hId]
    exact hwf.abs_bound B hB
  no_tmp := hwf.no_tmp

/-- State refinement on bundled `EnvState`s (`S₀ ≤ S₁`), tracking both the LLBC# refinement
`StateRel S₀.Ω S₁.Ω` and the induced HLLC environment transition `S₀.ρ ↦ S₁.ρ`. -/
inductive StateRelEnv : EnvState → EnvState → Prop where
  | refl (S : EnvState) :
      StateRelEnv S S
  | trans {S₀ S₁ S₂ : EnvState}
      (h₀₁ : StateRelEnv S₀ S₁)
      (h₁₂ : StateRelEnv S₁ S₂) :
      StateRelEnv S₀ S₂
  | toSymbolic {S_l : EnvState} {Ω_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
      (hlook : S_l.lookup h = some v)
      (hplain : v.isPlainVal = Bool.true)
      (hfresh : S_l.FreshSym σ)
      (hupd : S_l.Ω.update h (.sym σ τ) = some Ω_r)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
      StateRelEnv S_l
        (S_l.stepTo Ω_r
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (symVar σ) hv
           | none => S_l.ρ))
  | moveValue {S_l : EnvState} {Ω₁ : State} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty}
      (hlook : S_l.lookup h = some v)
      (hnoOuterLoan : v.hasOuterLoan = Bool.false)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hupd : S_l.Ω.update h (.bot τ) = some Ω₁)
      (hfresh : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      StateRelEnv S_l
        (S_l.stepTo (Ω₁.set (.unnamed u) v)
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (anonVar u) hv
           | none => S_l.ρ))
  | toAbs {S_l : EnvState} {u : Unnamed} {v : Val} {As : List RegionAbs}
      (hlook : S_l (.unnamed u) = some v)
      (htoAbs : ToAbsHLLC v As)
      (hnodup : (As.map RegionAbs.absId).Nodup)
      (hfresh : ∀ A ∈ As, S_l.FreshAbsId A.absId) :
      StateRelEnv S_l
        (S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As)
          (applyToAbsListHLLC S_l.Ω u v htoAbs S_l.ρ))
  | mergeAbs {S_l : EnvState} {A₀ A₁ A : RegionAbs}
      (hA₀ : S_l.findAbs? A₀.absId = some A₀)
      (hA₁ : S_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId)
      (hmerge : MergeAbsHLLC A₀ A₁ A)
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
        (S_l.stepTo (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)
          (applyMergeAbsHLLC A₀ A₁ A S_l.ρ))
  | clearAbs {S_l : EnvState} {A : RegionAbs}
      (hA : S_l.findAbs? A.absId = some A)
      (hempty : A.vals = [])
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelEnv S_l (S_l.stepTo (S_l.Ω.removeAbs A.absId) (S_l.ρ.erase (backVar A.absId)))
  | freshMutLoan {S_l : EnvState} {Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
      (hlook : S_l.lookup h = some v)
      (hfreshLoan : S_l.FreshLoan ℓ)
      (hupd : S_l.Ω.update h (.loanMut ℓ τ) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide) :
      StateRelEnv S_l
        (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ v))
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (anonVar u) hv
           | none => S_l.ρ))
  | freshSharedLoan {S_l : EnvState} {Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan}
      (hlook : S_l.lookup h = some v)
      (hfreshLoan : S_l.FreshLoan ℓ)
      (hupd : S_l.Ω.update h (.loanShr ℓ v) = some Ω_r)
      (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w := by rintro _ _ ⟨⟩)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide)
      (hnotStepShr : ∀ h', h ≠ .step h' .loanShr := by rintro _ ⟨⟩) :
      StateRelEnv S_l (S_l.stepTo Ω_r S_l.ρ)
  | reborrowMutBorrow {S_l : EnvState} {Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
      (hlook : S_l.lookup h = some (.borrowMut ℓ₀ v))
      (hfreshLoan : S_l.FreshLoan ℓ₁)
      (hupd : S_l.Ω.update h (.borrowMut ℓ₁ v) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
      StateRelEnv S_l
        (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (anonVar u) hv
           | none => S_l.ρ))
  | freshSharedBorrow {S_l : EnvState} {h : Hole} {ℓ : Loan} {v : Val} {u : Unnamed}
      (hlook : S_l.lookup h = some (.loanShr ℓ v))
      (hfreshAnon : S_l (.unnamed u) = none) :
      StateRelEnv S_l
        (S_l.stepTo (S_l.Ω.set (.unnamed u) (.borrowShr ℓ)) (S_l.ρ.set (anonVar u) (.lit .unit)))
  | reborrowSharedLoan {S_l : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar}
      (hlook : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowValHLLC S_l.Ω v v_keep v_fresh splits)
      (hfreshLoan : S_l.FreshLoan ℓ₁)
      (hfreshAbs : S_l.FreshAbsId absId)
      (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
      (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
      (hrew : RewriteBorrowShrResHLLC ℓ₀ ℓ₁ Ω₁ Ω₂)
      (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀) := by left; rfl)
      (hnodupInner : v.allLoansShr.Nodup := by decide)
      (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' :=
        by intro _ _ _ h; cases h)
      (huniq : h_loan.UniqueAbsIn S_l.Ω := by first | trivial | decide)
      (hfreshSplits : ∀ p ∈ splits, S_l.FreshLoan p.2 := by rintro _ ⟨⟩)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁ := by rintro _ ⟨⟩)
      (hnodupSplits : (splits.map Prod.snd).Nodup := by simp)
      (hrewSplits : RewriteBorrowShrListHLLC splits Ω₂ Ω₃ := by first | exact .nil _ | assumption) :
      StateRelEnv S_l
        (S_l.stepTo
          (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] })
          (S_l.ρ.set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))))
  | absEndSharedLoan {S_l : EnvState} {Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hinAbs : h.insideAbs = Bool.true)
      (hlook : S_l.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ S_l.Ω.containsBorrowShrRes ℓ)
      (hupd : S_l.Ω.update h v = some Ω_r)
      (hfreshLoan : Ω_r.FreshLoan ℓ)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
      StateRelEnv S_l (S_l.stepTo Ω_r S_l.ρ)
  | absEndDupSharedBorrow {S_l : EnvState} {A : RegionAbs} {ℓ : Loan} {pre suf : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.borrowShr ℓ, .borrowShr ℓ] ++ suf)
      (hloan : ∃ h_loan v_loan, S_l.lookup h_loan = some (.loanShr ℓ v_loan))
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelEnv S_l (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ suf)) S_l.ρ)
  | reborrowSharedBorrow {S_l : EnvState} {Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar}
      (hloan : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowValHLLC S_l.Ω v v_keep v_fresh splits)
      (hfreshLoan : S_l.FreshLoan ℓ₁)
      (hfreshAbs : S_l.FreshAbsId absId)
      (hupd : S_l.Ω.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
      (hrew : RewriteBorrowShrHLLC ℓ₀ ℓ₁ Ω₁ Ω₂)
      (hnodupInner : v.allLoansShr.Nodup := by decide)
      (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' :=
        by intro _ _ _ h; cases h)
      (huniq : h_loan.UniqueAbsIn S_l.Ω := by first | trivial | decide)
      (hfreshSplits : ∀ p ∈ splits, S_l.FreshLoan p.2 := by rintro _ ⟨⟩)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁ := by rintro _ ⟨⟩)
      (hnodupSplits : (splits.map Prod.snd).Nodup := by simp)
      (hrewSplits : RewriteBorrowShrListHLLC splits Ω₂ Ω_r := by first | exact .nil _ | assumption) :
      StateRelEnv S_l
        (S_l.stepTo
          (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] })
          (S_l.ρ.set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))))
  | absClearValue {S_l : EnvState} {A : RegionAbs} {v : Val} {pre suf : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hvals : A.vals = pre ++ [v] ++ suf)
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelEnv S_l (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ suf)) S_l.ρ)
  | absDeconstructPair {S_l : EnvState} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
      (hplain₀ : v₀.hasNoBorrows = Bool.true := by decide)
      (hplain₁ : v₁.hasNoBorrows = Bool.true := by decide)
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelEnv S_l (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) S_l.ρ)
  | absDeconstructSum {S_l : EnvState} {A : RegionAbs} {w v : Val} {τ : Ty} {pre suf : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hw : w = .left v τ ∨ w = .right v τ)
      (hvals : A.vals = pre ++ [w] ++ suf)
      (hplain : v.hasNoBorrows = Bool.true := by decide)
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelEnv S_l (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [v] ++ suf)) S_l.ρ)
  | anonValue {S_l : EnvState} {u : Unnamed} {v : Val}
      (hfreshAnon : S_l (.unnamed u) = none)
      (hclear : v.isAnonClearable = Bool.true) :
      StateRelEnv S_l
        (S_l.stepTo (S_l.Ω.set (.unnamed u) v)
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (anonVar u) hv
           | none => S_l.ρ))
  | absPerm {S_l : EnvState} {A : RegionAbs} {vals' : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hperm : A.vals.Perm vals')
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelEnv S_l (S_l.updateAbsVals A.absId vals')
  | substLoan {S_l : EnvState} {ℓ_new ℓ_old : Loan}
      (hfresh : S_l.FreshLoan ℓ_new)
      (hvalid : S_l.ValidSubstLoan ℓ_old) :
      StateRelEnv S_l (S_l.stepTo (S_l.Ω.substLoan ℓ_new ℓ_old) S_l.ρ)

theorem StateRelEnv.preserves_rhoWF {S₀ S₁ : EnvState}
    (h : StateRelEnv S₀ S₁) (hwf : S₀.RhoWF) : S₁.RhoWF := by
  induction h with
  | refl _ => exact hwf
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hwf)
  | @toSymbolic S_l _ _ v σ _ _ _ _ _ _ _ _ =>
    apply EnvState.rhoWF_stepTo
    cases evalVal S_l.Ω S_l.ρ v with
    | none => exact hwf.no_tmp
    | some hv => exact HLLCEnv.noTmpVars_set hwf.no_tmp (symVar_ne_tmpVar σ) hv
  | @moveValue S_l _ _ v u _ _ _ _ _ _ _ _ =>
    apply EnvState.rhoWF_stepTo
    cases evalVal S_l.Ω S_l.ρ v with
    | none => exact hwf.no_tmp
    | some hv => exact HLLCEnv.noTmpVars_set hwf.no_tmp (anonVar_ne_tmpVar u) hv
  | toAbs _ htoAbs _ _ =>
    exact EnvState.rhoWF_stepTo _ _
      (HLLCEnv.noTmpVars_applyToAbsListHLLC htoAbs hwf.no_tmp)
  | mergeAbs _ _ _ _ _ _ _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _ (HLLCEnv.noTmpVars_applyMergeAbsHLLC hwf.no_tmp)
  | clearAbs _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _ (HLLCEnv.noTmpVars_erase hwf.no_tmp _)
  | @freshMutLoan S_l _ _ v _ _ u _ _ _ _ _ _ _ =>
    apply EnvState.rhoWF_stepTo
    cases evalVal S_l.Ω S_l.ρ v with
    | none => exact hwf.no_tmp
    | some hv => exact HLLCEnv.noTmpVars_set hwf.no_tmp (anonVar_ne_tmpVar u) hv
  | freshSharedLoan _ _ _ _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _ hwf.no_tmp
  | @reborrowMutBorrow S_l _ _ _ _ v _ u _ _ _ _ _ _ =>
    apply EnvState.rhoWF_stepTo
    cases evalVal S_l.Ω S_l.ρ v with
    | none => exact hwf.no_tmp
    | some hv => exact HLLCEnv.noTmpVars_set hwf.no_tmp (anonVar_ne_tmpVar u) hv
  | @freshSharedBorrow _ _ _ _ u _ _ =>
    exact EnvState.rhoWF_stepTo _ _
      (HLLCEnv.noTmpVars_set hwf.no_tmp (anonVar_ne_tmpVar u) (.lit .unit))
  | @reborrowSharedLoan _ _ _ _ _ _ _ _ _ _ _ absId _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _
      (HLLCEnv.noTmpVars_set hwf.no_tmp (backVar_ne_tmpVar absId) _)
  | absEndSharedLoan _ _ _ _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _ hwf.no_tmp
  | absEndDupSharedBorrow _ _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _ hwf.no_tmp
  | @reborrowSharedBorrow _ _ _ _ _ _ _ _ _ _ _ absId _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _
      (HLLCEnv.noTmpVars_set hwf.no_tmp (backVar_ne_tmpVar absId) _)
  | absClearValue _ _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _ hwf.no_tmp
  | absDeconstructPair _ _ _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _ hwf.no_tmp
  | absDeconstructSum _ _ _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _ hwf.no_tmp
  | @anonValue S_l u v _ _ =>
    apply EnvState.rhoWF_stepTo
    cases evalVal S_l.Ω S_l.ρ v with
    | none => exact hwf.no_tmp
    | some hv => exact HLLCEnv.noTmpVars_set hwf.no_tmp (anonVar_ne_tmpVar u) hv
  | absPerm hA hperm _ =>
    exact EnvState.RhoWF.updateAbsVals_of_perm hA hperm hwf
  | substLoan _ _ =>
    exact EnvState.rhoWF_stepTo _ _ hwf.no_tmp

/-- Value-in-state refinement lifted to bundled `EnvState`s. -/
def ValStateRelEnv (v₀ : Val) (S₀ : EnvState) (v₁ : Val) (S₁ : EnvState) : Prop :=
  ∀ x : Var, S₀ (.var x) = none → S₁ (.var x) = none →
    StateRelEnv (S₀.set (.var x) v₀) (S₁.set (.var x) v₁)

/-- Step-indexed state refinement on bundled `EnvState`s (`S₀ ≤_m S₁`), counting
`mergeAbs` steps in `m` and tracking `S₀.ρ ↦ S₁.ρ` in lockstep with `StateRelEnv`. -/
inductive StateRelMEnv : Nat → EnvState → EnvState → Prop where
  | refl (S : EnvState) :
      StateRelMEnv 0 S S
  | trans {m₁ m₂ : Nat} {S₀ S₁ S₂ : EnvState}
      (h₀₁ : StateRelMEnv m₁ S₀ S₁)
      (h₁₂ : StateRelMEnv m₂ S₁ S₂) :
      StateRelMEnv (m₁ + m₂) S₀ S₂
  | toSymbolic {S_l : EnvState} {Ω_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
      (hlook : S_l.lookup h = some v)
      (hplain : v.isPlainVal = Bool.true)
      (hfresh : S_l.FreshSym σ)
      (hupd : S_l.Ω.update h (.sym σ τ) = some Ω_r)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
      StateRelMEnv 0 S_l
        (S_l.stepTo Ω_r
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (symVar σ) hv
           | none => S_l.ρ))
  | moveValue {S_l : EnvState} {Ω₁ : State} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty}
      (hlook : S_l.lookup h = some v)
      (hnoOuterLoan : v.hasOuterLoan = Bool.false)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hupd : S_l.Ω.update h (.bot τ) = some Ω₁)
      (hfresh : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      StateRelMEnv 0 S_l
        (S_l.stepTo (Ω₁.set (.unnamed u) v)
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (anonVar u) hv
           | none => S_l.ρ))
  | toAbs {S_l : EnvState} {u : Unnamed} {v : Val} {As : List RegionAbs}
      (hlook : S_l (.unnamed u) = some v)
      (htoAbs : ToAbsHLLC v As)
      (hnodup : (As.map RegionAbs.absId).Nodup)
      (hfresh : ∀ A ∈ As, S_l.FreshAbsId A.absId) :
      StateRelMEnv 0 S_l
        (S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As)
          (applyToAbsListHLLC S_l.Ω u v htoAbs S_l.ρ))
  | mergeAbs {S_l : EnvState} {A₀ A₁ A : RegionAbs}
      (hA₀ : S_l.findAbs? A₀.absId = some A₀)
      (hA₁ : S_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId)
      (hmerge : MergeAbsHLLC A₀ A₁ A)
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
      StateRelMEnv 1 S_l
        (S_l.stepTo (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)
          (applyMergeAbsHLLC A₀ A₁ A S_l.ρ))
  | clearAbs {S_l : EnvState} {A : RegionAbs}
      (hA : S_l.findAbs? A.absId = some A)
      (hempty : A.vals = [])
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelMEnv 0 S_l (S_l.stepTo (S_l.Ω.removeAbs A.absId) (S_l.ρ.erase (backVar A.absId)))
  | freshMutLoan {S_l : EnvState} {Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
      (hlook : S_l.lookup h = some v)
      (hfreshLoan : S_l.FreshLoan ℓ)
      (hupd : S_l.Ω.update h (.loanMut ℓ τ) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide) :
      StateRelMEnv 0 S_l
        (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ v))
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (anonVar u) hv
           | none => S_l.ρ))
  | freshSharedLoan {S_l : EnvState} {Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan}
      (hlook : S_l.lookup h = some v)
      (hfreshLoan : S_l.FreshLoan ℓ)
      (hupd : S_l.Ω.update h (.loanShr ℓ v) = some Ω_r)
      (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w := by rintro _ _ ⟨⟩)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide)
      (hnotStepShr : ∀ h', h ≠ .step h' .loanShr := by rintro _ ⟨⟩) :
      StateRelMEnv 0 S_l (S_l.stepTo Ω_r S_l.ρ)
  | reborrowMutBorrow {S_l : EnvState} {Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
      (hlook : S_l.lookup h = some (.borrowMut ℓ₀ v))
      (hfreshLoan : S_l.FreshLoan ℓ₁)
      (hupd : S_l.Ω.update h (.borrowMut ℓ₁ v) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
      StateRelMEnv 0 S_l
        (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (anonVar u) hv
           | none => S_l.ρ))
  | freshSharedBorrow {S_l : EnvState} {h : Hole} {ℓ : Loan} {v : Val} {u : Unnamed}
      (hlook : S_l.lookup h = some (.loanShr ℓ v))
      (hfreshAnon : S_l (.unnamed u) = none) :
      StateRelMEnv 0 S_l
        (S_l.stepTo (S_l.Ω.set (.unnamed u) (.borrowShr ℓ)) (S_l.ρ.set (anonVar u) (.lit .unit)))
  | reborrowSharedLoan {S_l : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar}
      (hlook : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowValHLLC S_l.Ω v v_keep v_fresh splits)
      (hfreshLoan : S_l.FreshLoan ℓ₁)
      (hfreshAbs : S_l.FreshAbsId absId)
      (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
      (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
      (hrew : RewriteBorrowShrResHLLC ℓ₀ ℓ₁ Ω₁ Ω₂)
      (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀) := by left; rfl)
      (hnodupInner : v.allLoansShr.Nodup := by decide)
      (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' :=
        by intro _ _ _ h; cases h)
      (huniq : h_loan.UniqueAbsIn S_l.Ω := by first | trivial | decide)
      (hfreshSplits : ∀ p ∈ splits, S_l.FreshLoan p.2 := by rintro _ ⟨⟩)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁ := by rintro _ ⟨⟩)
      (hnodupSplits : (splits.map Prod.snd).Nodup := by simp)
      (hrewSplits : RewriteBorrowShrListHLLC splits Ω₂ Ω₃ := by first | exact .nil _ | assumption) :
      StateRelMEnv 0 S_l
        (S_l.stepTo
          (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] })
          (S_l.ρ.set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))))
  | absEndSharedLoan {S_l : EnvState} {Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hinAbs : h.insideAbs = Bool.true)
      (hlook : S_l.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ S_l.Ω.containsBorrowShrRes ℓ)
      (hupd : S_l.Ω.update h v = some Ω_r)
      (hfreshLoan : Ω_r.FreshLoan ℓ)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
      StateRelMEnv 0 S_l (S_l.stepTo Ω_r S_l.ρ)
  | absEndDupSharedBorrow {S_l : EnvState} {A : RegionAbs} {ℓ : Loan} {pre suf : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.borrowShr ℓ, .borrowShr ℓ] ++ suf)
      (hloan : ∃ h_loan v_loan, S_l.lookup h_loan = some (.loanShr ℓ v_loan))
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelMEnv 0 S_l (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ suf)) S_l.ρ)
  | reborrowSharedBorrow {S_l : EnvState} {Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar}
      (hloan : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowValHLLC S_l.Ω v v_keep v_fresh splits)
      (hfreshLoan : S_l.FreshLoan ℓ₁)
      (hfreshAbs : S_l.FreshAbsId absId)
      (hupd : S_l.Ω.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
      (hrew : RewriteBorrowShrHLLC ℓ₀ ℓ₁ Ω₁ Ω₂)
      (hnodupInner : v.allLoansShr.Nodup := by decide)
      (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' :=
        by intro _ _ _ h; cases h)
      (huniq : h_loan.UniqueAbsIn S_l.Ω := by first | trivial | decide)
      (hfreshSplits : ∀ p ∈ splits, S_l.FreshLoan p.2 := by rintro _ ⟨⟩)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁ := by rintro _ ⟨⟩)
      (hnodupSplits : (splits.map Prod.snd).Nodup := by simp)
      (hrewSplits : RewriteBorrowShrListHLLC splits Ω₂ Ω_r := by first | exact .nil _ | assumption) :
      StateRelMEnv 0 S_l
        (S_l.stepTo
          (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] })
          (S_l.ρ.set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))))
  | absClearValue {S_l : EnvState} {A : RegionAbs} {v : Val} {pre suf : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hvals : A.vals = pre ++ [v] ++ suf)
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelMEnv 0 S_l (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ suf)) S_l.ρ)
  | absDeconstructPair {S_l : EnvState} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
      (hplain₀ : v₀.hasNoBorrows = Bool.true := by decide)
      (hplain₁ : v₁.hasNoBorrows = Bool.true := by decide)
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelMEnv 0 S_l (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) S_l.ρ)
  | absDeconstructSum {S_l : EnvState} {A : RegionAbs} {w v : Val} {τ : Ty} {pre suf : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hw : w = .left v τ ∨ w = .right v τ)
      (hvals : A.vals = pre ++ [w] ++ suf)
      (hplain : v.hasNoBorrows = Bool.true := by decide)
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelMEnv 0 S_l (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [v] ++ suf)) S_l.ρ)
  | anonValue {S_l : EnvState} {u : Unnamed} {v : Val}
      (hfreshAnon : S_l (.unnamed u) = none)
      (hclear : v.isAnonClearable = Bool.true) :
      StateRelMEnv 0 S_l
        (S_l.stepTo (S_l.Ω.set (.unnamed u) v)
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (anonVar u) hv
           | none => S_l.ρ))
  | absPerm {S_l : EnvState} {A : RegionAbs} {vals' : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hperm : A.vals.Perm vals')
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelMEnv 0 S_l (S_l.updateAbsVals A.absId vals')
  | substLoan {S_l : EnvState} {ℓ_new ℓ_old : Loan}
      (hfresh : S_l.FreshLoan ℓ_new)
      (hvalid : S_l.ValidSubstLoan ℓ_old) :
      StateRelMEnv 0 S_l (S_l.stepTo (S_l.Ω.substLoan ℓ_new ℓ_old) S_l.ρ)

theorem StateRelMEnv.to_stateRelEnv {m : Nat} {S₀ S₁ : EnvState}
    (h : StateRelMEnv m S₀ S₁) : StateRelEnv S₀ S₁ := by
  induction h with
  | refl S => exact .refl S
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

theorem StateRelEnv.to_stateRelMEnv {S₀ S₁ : EnvState}
    (h : StateRelEnv S₀ S₁) : ∃ m, StateRelMEnv m S₀ S₁ := by
  induction h with
  | refl S => exact ⟨0, .refl S⟩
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
    ∃ ρ',
      StateRelEnv S_l
        { Ω := S₁.Ω.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] }
          ρ := ρ' } := by
  let S_mid := S_l.stepTo (S₁.Ω.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))
    (match evalVal S_l.Ω S_l.ρ v with | some hv => S_l.ρ.set (anonVar u) hv | none => S_l.ρ)
  have hstep₁ : StateRelEnv S_l S_mid :=
    StateRelEnv.reborrowMutBorrow hlook hfreshLoan (EnvState.update_Ω_eq hupd) hfreshAnon hsize huniq
  have htoAbs : ToAbsHLLC (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))
      [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] }] :=
    ToAbsHLLC.mutBorrow absId regions rfl (ToAbsHLLC.mutLoan (absId + 1) regions ℓ₁ τ) (by simp) rfl
  have hstep₂ :=
    StateRelEnv.toAbs (S_l := S_mid)
      (u := u) (State.set_self S₁.Ω (.unnamed u) _) htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact hfreshAbs.setHLLC (.unnamed u) _)
  dsimp only [S_mid, EnvState.stepTo] at hstep₂
  rw [State.erase_set_of_noneHLLC hfreshAnon] at hstep₂
  exact ⟨_, StateRelEnv.trans hstep₁ hstep₂⟩

theorem le_reborrow_mutLoan_abs {S_l S₁ : EnvState} {h : Hole} {ℓ₀ ℓ₁ : Loan}
    {τ : Ty} {u : Unnamed} {absId : AbsId} {regions : List RegionVar}
    (hlook : S_l.lookup h = some (.loanMut ℓ₀ τ))
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hupd : S_l.update h (.loanMut ℓ₁ τ) = some S₁)
    (hfreshAnon : S₁ (.unnamed u) = none)
    (hfreshAbs : S₁.FreshAbsId absId)
    (hnotInShr : h.insideSharedValue = Bool.false := by decide)
    (hnotInAbs : h.insideAbs = Bool.false := by decide) :
    ∃ ρ',
      StateRelEnv S_l
        { Ω := S₁.Ω.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ₁ (.ignored τ), .loanMut ℓ₀ τ] }
          ρ := ρ' } := by
  let S_mid := S_l.stepTo (S₁.Ω.set (.unnamed u) (.borrowMut ℓ₁ (.loanMut ℓ₀ τ)))
    (match evalVal S_l.Ω S_l.ρ (.loanMut ℓ₀ τ) with | some hv => S_l.ρ.set (anonVar u) hv | none => S_l.ρ)
  have hstep₁ : StateRelEnv S_l S_mid :=
    StateRelEnv.freshMutLoan hlook hfreshLoan (EnvState.update_Ω_eq hupd) hfreshAnon rfl hnotInShr hnotInAbs
  have htoAbs : ToAbsHLLC (.borrowMut ℓ₁ (.loanMut ℓ₀ τ))
      [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₁ (.ignored τ), .loanMut ℓ₀ τ] }] :=
    ToAbsHLLC.mutBorrow absId regions rfl (ToAbsHLLC.mutLoan (absId + 1) regions ℓ₀ τ) (by simp) rfl
  have hstep₂ :=
    StateRelEnv.toAbs (S_l := S_mid)
      (u := u) (State.set_self S₁.Ω (.unnamed u) _) htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact hfreshAbs.setHLLC (.unnamed u) _)
  dsimp only [S_mid, EnvState.stepTo] at hstep₂
  rw [State.erase_set_of_noneHLLC hfreshAnon] at hstep₂
  exact ⟨_, StateRelEnv.trans hstep₁ hstep₂⟩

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
    ∃ ρ',
      StateRelEnv S_l
        { Ω := S₁.Ω.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ (.ignored τ)] }
          ρ := ρ' } := by
  let S_mid := S_l.stepTo (S₁.Ω.set (.unnamed u) (.borrowMut ℓ v))
    (match evalVal S_l.Ω S_l.ρ v with | some hv => S_l.ρ.set (anonVar u) hv | none => S_l.ρ)
  have hstep₁ : StateRelEnv S_l S_mid :=
    StateRelEnv.freshMutLoan hlook hfreshLoan (EnvState.update_Ω_eq hupd) hfreshAnon hsize hnotInShr hnotInAbs
  have htoAbs : ToAbsHLLC (.borrowMut ℓ v)
      [{ absId := absId, regions := regions, vals := [.borrowMut ℓ (.ignored τ)] }] :=
    ToAbsHLLC.mutBorrow absId regions hnoBorBot (ToAbsHLLC.empty hnoLoansBorrows) (by simp) hsize hty
  have hstep₂ :=
    StateRelEnv.toAbs (S_l := S_mid)
      (u := u) (State.set_self S₁.Ω (.unnamed u) _) htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact hfreshAbs.setHLLC (.unnamed u) _)
  dsimp only [S_mid, EnvState.stepTo] at hstep₂
  rw [State.erase_set_of_noneHLLC hfreshAnon] at hstep₂
  exact ⟨_, StateRelEnv.trans hstep₁ hstep₂⟩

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
    State.lookup_update_of_perm_absVals hA hperm hlook
  refine ⟨h', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hlook', ?_⟩
  intro w S₁ hupd₁
  have hΩ₁ := EnvState.update_Ω_eq hupd₁
  have hρ₁ := EnvState.update_ρ_eq hupd₁
  obtain ⟨A₁, vals₁', hA₁, hperm₁, hupd₁'⟩ := hupd w S₁.Ω hΩ₁
  have hId : A₁.absId = A.absId := by
    simp only [State.findAbs?] at hA₁
    exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA₁)
  have huniq₁ : S₁.UniqueAbsAt A₁.absId := hId ▸ (huniq.of_update hΩ₁)
  refine ⟨S₁.updateAbsVals A.absId vals₁', ?_, ?_⟩
  · unfold EnvState.update EnvState.updateAbsVals at *
    rw [hupd₁', hρ₁]
    rfl
  · rw [← hId]
    exact StateRelEnv.absPerm (hId ▸ hA₁) hperm₁ huniq₁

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
    hres.of_perm_absVals hA hperm
  refine ⟨h', hres', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, ?_⟩
  intro v hlook
  obtain ⟨hlook', hupd⟩ := hprop v hlook
  refine ⟨hlook', ?_⟩
  intro w S₁ hupd₁
  have hΩ₁ := EnvState.update_Ω_eq hupd₁
  have hρ₁ := EnvState.update_ρ_eq hupd₁
  obtain ⟨A₁, vals₁', hA₁, hperm₁, hupd₁'⟩ := hupd w S₁.Ω hΩ₁
  have hId : A₁.absId = A.absId := by
    simp only [State.findAbs?] at hA₁
    exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA₁)
  have huniq₁ : S₁.UniqueAbsAt A₁.absId := hId ▸ (huniq.of_update hΩ₁)
  refine ⟨S₁.updateAbsVals A.absId vals₁', ?_, ?_⟩
  · unfold EnvState.update EnvState.updateAbsVals at *
    rw [hupd₁', hρ₁]
    rfl
  · rw [← hId]
    exact StateRelEnv.absPerm (hId ▸ hA₁) hperm₁ huniq₁

theorem readPlace_of_absPerm {S_l : EnvState} {A : RegionAbs} {vals' : List Val}
    (hA : S_l.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {k : Cap} {p : Place} {v : Val} (hread : ReadPlace S_l.Ω k p v) :
    ReadPlace (S_l.updateAbsVals A.absId vals').Ω k p v :=
  hread.of_perm_absVals hA hperm

theorem absPerm_append_comm {S_l : EnvState} {A : RegionAbs} {vs₁ vs₂ : List Val}
    (hA : S_l.findAbs? A.absId = some A)
    (hvals : A.vals = vs₁ ++ vs₂)
    (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
    StateRelEnv S_l (S_l.updateAbsVals A.absId (vs₂ ++ vs₁)) := by
  refine StateRelEnv.absPerm hA ?_ huniq
  rw [hvals]
  exact List.perm_append_comm

theorem absEndDupSharedBorrow_nonAdj {S_l : EnvState} {A : RegionAbs} {ℓ : Loan}
    {pre mid suf : List Val}
    (hA : S_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.borrowShr ℓ] ++ mid ++ [.borrowShr ℓ] ++ suf)
    (hloan : ∃ h_loan v_loan, S_l.lookup h_loan = some (.loanShr ℓ v_loan))
    (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
    StateRelEnv S_l (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ mid ++ suf)) S_l.ρ) := by
  let vals_adj := pre ++ [.borrowShr ℓ, .borrowShr ℓ] ++ (mid ++ suf)
  have hperm : A.vals.Perm vals_adj := by
    rw [hvals]
    have hcomm := (List.perm_append_comm (l₁ := mid) (l₂ := [.borrowShr ℓ])).append_right suf
    have hcons := List.Perm.cons (.borrowShr ℓ) hcomm
    have happ := List.Perm.append_left pre hcons
    simpa only [vals_adj, List.append_assoc, List.cons_append, List.nil_append] using happ
  have hstep₁ : StateRelEnv S_l (S_l.updateAbsVals A.absId vals_adj) :=
    StateRelEnv.absPerm hA hperm huniq
  let A_adj : RegionAbs := { A with vals := vals_adj }
  have hA_adj : (S_l.updateAbsVals A.absId vals_adj).findAbs? A_adj.absId = some A_adj :=
    State.findAbs?_updateAbsVals_self hA vals_adj
  have hloan_adj : ∃ h_loan v_loan, (S_l.updateAbsVals A.absId vals_adj).lookup h_loan = some (.loanShr ℓ v_loan) := by
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan
    obtain ⟨h_l', _, _, _, _, _, hlook_l', _⟩ := State.lookup_update_of_perm_absVals hA hperm hlook_l
    exact ⟨h_l', v_l, hlook_l'⟩
  have huniq_adj : (S_l.updateAbsVals A.absId vals_adj).UniqueAbsAt A_adj.absId :=
    (State.uniqueAbsAt_updateAbsVals S_l.Ω A.absId vals_adj A.absId).mpr huniq
  have hstep₂ : StateRelEnv (S_l.updateAbsVals A.absId vals_adj)
      ((S_l.updateAbsVals A.absId vals_adj).stepTo
        ((S_l.updateAbsVals A.absId vals_adj).Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ (mid ++ suf)))
        (S_l.updateAbsVals A.absId vals_adj).ρ) :=
    StateRelEnv.absEndDupSharedBorrow (A := A_adj) hA_adj rfl hloan_adj huniq_adj
  have htarget_eq :
      (S_l.updateAbsVals A.absId vals_adj).stepTo
        ((S_l.updateAbsVals A.absId vals_adj).Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ (mid ++ suf)))
        (S_l.updateAbsVals A.absId vals_adj).ρ =
      S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ mid ++ suf)) S_l.ρ := by
    simp [EnvState.stepTo, EnvState.updateAbsVals, State.updateAbsVals_updateAbsVals, ← List.append_assoc]
  rw [htarget_eq] at hstep₂
  exact StateRelEnv.trans hstep₁ hstep₂



theorem var_eq_none_iff {S₀ S₁ : EnvState} (h : StateRelEnv S₀ S₁) (x : Var) :
    S₀ (.var x) = none ↔ S₁ (.var x) = none := by
  induction h with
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

theorem inDom_iff {S₀ S₁ : EnvState} (h : StateRelEnv S₀ S₁) (x : Var) :
    S₀.inDom x ↔ S₁.inDom x := by
  simp only [EnvState.inDom, State.inDom, Option.isSome_iff_ne_none, ne_eq]
  exact not_congr (h.var_eq_none_iff x)

theorem freshVarShift_eq {S₀ S₁ : EnvState} (h : StateRelEnv S₀ S₁) :
    S₀.freshVarShift = S₁.freshVarShift := by
  apply State.freshVarShift_eq_of_var_dom_iff
  intro x
  exact h.inDom_iff x

theorem iff_exists_stateRelMEnv {S₀ S₁ : EnvState} :
    StateRelEnv S₀ S₁ ↔ ∃ m, StateRelMEnv m S₀ S₁ :=
  ⟨StateRelEnv.to_stateRelMEnv, fun ⟨_, h⟩ => h.to_stateRelEnv⟩

end StateRelEnv

theorem ValStateRelEnv.refl (v : Val) (S : EnvState) : ValStateRelEnv v S v S := by
  intro x _ _
  exact .refl (S.set (.var x) v)

def EnvState.Disjoint (S₁ S₂ : EnvState) : Prop :=
  State.DisjointHLLC S₁.Ω S₂.Ω

def EnvState.union (S₁ S₂ : EnvState) : EnvState :=
  { Ω := State.unionHLLC S₁.Ω S₂.Ω, ρ := S₁.ρ ++ S₂.ρ }

def FramableEnv (S_f S : EnvState) : Prop :=
  FramableHLLC S_f.Ω S.Ω

end LeanDev.LLBCSharp
