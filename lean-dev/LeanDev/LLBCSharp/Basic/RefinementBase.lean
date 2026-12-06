/-
  Refinement Relation `Ω_l ≤ Ω_r` (`StateRel`) on `LLBC+` States, Value-to-Abstraction
  Conversion (`ToAbs`), Abstraction Merging (`MergeAbs`), and Derived Rules
  (Figures 8, 37, 38, 39, 40 of arXiv:2404.02680).
-/
import LeanDev.LLBCSharp.Basic.Holes

namespace LeanDev.LLBCSharp

/-! ## Multi-Hole Lookup and Update Helpers (`State.lookupAll`, `State.updateAll`) -/

namespace State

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
           vals := .borrowMut ℓ (.ignored τ) :: As.flatMap RegionAbs.vals
           projs := As.flatMap RegionAbs.projs }]

  /-- `ToAbs-SymB`: `τ.flatMut = true` and `τ.isFlatSymForget = true` implies
      `⊢ symB σ τ ≺_{to-abs} A { ∅; [proj_borrows σ τ [ρ] | ρ ∈ τ.distinctRegions] }`. -/
  | symB (absId : AbsId) (regions : List RegionVar) (σ : SymId) (τ : Ty)
      (hflat : τ.flatMut = Bool.true)
      (hforget : τ.isFlatSymForget = Bool.true) :
      ToAbs (.symB σ τ)
        [{ absId := absId
           regions := regions
           vals := []
           projs := τ.distinctRegions.map (fun ρ => .projBorrows σ τ [ρ]) }]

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
  | sharedBorrow | sharedLoan | mutLoan | mutBorrow | symB => simp

/-! ## Raw-Pointer Region-Absence Predicates (`Ty.noRawPtrRegions`) -/

mutual
/-- Whether `τs : LLBC.TyList` contains no region variables anywhere (including under `.rawPtr`). -/
def llbcListHasNoRegions : LLBC.TyList → Bool
  | .nil => Bool.true
  | .cons τ τs => llbcHasNoRegions τ && llbcListHasNoRegions τs

/-- Whether `s : LLBC.AdtSpec` contains no region variables anywhere (including under `.rawPtr`). -/
def llbcAdtHasNoRegions : LLBC.AdtSpec → Bool
  | .mk _ args _ _ _ rs _ => rs.isEmpty && llbcListHasNoRegions args

/-- Whether `τ : LLBC.Ty` contains no region variables anywhere (including under `.rawPtr`). -/
def llbcHasNoRegions : LLBC.Ty → Bool
  | .bool | .int | .unit => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => llbcHasNoRegions τ₀ && llbcHasNoRegions τ₁
  | .ref _ _ | .refMut _ _ => Bool.false
  | .rawPtr τ | .unsafeCell τ => llbcHasNoRegions τ
  | .adt s => llbcAdtHasNoRegions s
end

/-- Whether `τ : LLBCSharp.Ty` contains no region variables anywhere (including under `.rawPtr`). -/
def Ty.hasNoRegions : Ty → Bool
  | .bool | .int | .unit => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasNoRegions && τ₁.hasNoRegions
  | .ref _ _ | .refMut _ _ => Bool.false
  | .rawPtr τ | .unsafeCell τ => τ.hasNoRegions
  | .adt s => llbcAdtHasNoRegions s

mutual
/-- Whether `τs : LLBC.TyList` contains no regions in any `.rawPtr` target. -/
def llbcTyListNoRawPtrRegions : LLBC.TyList → Bool
  | .nil => Bool.true
  | .cons τ τs => llbcTyNoRawPtrRegions τ && llbcTyListNoRawPtrRegions τs

/-- Whether `s : LLBC.AdtSpec` contains no regions in any `.rawPtr` target. -/
def adtSpecNoRawPtrRegions : LLBC.AdtSpec → Bool
  | .mk _ args _ _ _ _ _ => llbcTyListNoRawPtrRegions args

/-- Whether `τ : LLBC.Ty` contains no regions in any `.rawPtr` target. -/
def llbcTyNoRawPtrRegions : LLBC.Ty → Bool
  | .bool | .int | .unit => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => llbcTyNoRawPtrRegions τ₀ && llbcTyNoRawPtrRegions τ₁
  | .ref _ τ | .refMut _ τ | .unsafeCell τ => llbcTyNoRawPtrRegions τ
  | .rawPtr τ => llbcHasNoRegions τ
  | .adt s => adtSpecNoRawPtrRegions s
end

/-- Whether `τ : LLBCSharp.Ty` contains no regions in any `.rawPtr` target. -/
def Ty.noRawPtrRegions : Ty → Bool
  | .bool | .int | .unit => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.noRawPtrRegions && τ₁.noRawPtrRegions
  | .ref _ τ | .refMut _ τ | .unsafeCell τ => τ.noRawPtrRegions
  | .rawPtr τ => τ.hasNoRegions
  | .adt s => adtSpecNoRawPtrRegions s

/-! ## Merging Region Abstractions (`⊢ A₀ ⋈ A₁ = A`, Figure 39) -/

/-- Deduplicate a list of `AbsId`s preserving first occurrences. -/
def dedupAbsIdsAux (seen : List AbsId) : List AbsId → List AbsId
  | [] => []
  | id :: rest => if seen.contains id then dedupAbsIdsAux seen rest else id :: dedupAbsIdsAux (id :: seen) rest

theorem mem_dedupAbsIdsAux {seen xs : List AbsId} {w : AbsId} :
    w ∈ dedupAbsIdsAux seen xs ↔ w ∈ xs ∧ w ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [dedupAbsIdsAux]
  | cons a rest ih =>
    simp only [dedupAbsIdsAux]
    by_cases hseen : seen.contains a
    · have hmem : a ∈ seen := List.contains_iff_mem.mp hseen
      simp only [hseen, ↓reduceIte, ih, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact False.elim (h2 hmem)
        · exact ⟨h1, h2⟩
    · have hnmem : a ∉ seen := fun h => hseen (List.contains_iff_mem.mpr h)
      simp only [hseen, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, hnmem⟩
        · exact ⟨Or.inr h1, fun h => h2 (Or.inr h)⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · by_cases heq : w = a
          · exact Or.inl heq
          · exact Or.inr ⟨h1, fun h => by
              rcases h with rfl | hw
              · exact heq rfl
              · exact h2 hw⟩

theorem nodup_dedupAbsIdsAux (seen xs : List AbsId) :
    (dedupAbsIdsAux seen xs).Nodup := by
  induction xs generalizing seen with
  | nil => simp [dedupAbsIdsAux]
  | cons a rest ih =>
    simp only [dedupAbsIdsAux]
    split
    · exact ih seen
    · refine List.nodup_cons.mpr ⟨?_, ih (a :: seen)⟩
      intro hmem
      have := (mem_dedupAbsIdsAux.mp hmem).2
      simp at this

/-- Directional region abstraction merge judgment `⊢ A₀ ⋈ A₁ = A` (Figure 39 of arXiv:2404.02680).
    Note that `mutCancel` and `projCancel` are intentionally asymmetric (loan in `A₀` on the left
    cancels with borrow in `A₁` on the right, never the reverse and never intra-abstraction) for soundness. -/
inductive MergeAbs : RegionAbs → RegionAbs → RegionAbs → Prop where
  /-- `MergeAbs-Union`: `⊢ A₀ ⋈ A₁ = A₀ ∪ A₁`, requiring neither abstraction waits on the other. -/
  | union (A₀ A₁ : RegionAbs) (absId : AbsId)
      (hwaits : A₀.absId ∉ A₁.waitsOn ∧ A₁.absId ∉ A₀.waitsOn := by decide) :
      MergeAbs A₀ A₁
        { absId := absId
          regions := (A₀.regions ++ A₁.regions).eraseDups
          vals := A₀.vals ++ A₁.vals
          projs := A₀.projs ++ A₁.projs
          waitsOn := dedupAbsIdsAux [] ((A₀.waitsOn ++ A₁.waitsOn).filter
            (fun id => id != A₀.absId && id != A₁.absId && id != absId))
          edgeOutTys := A₀.edgeOutTys ++ A₁.edgeOutTys
          noPureShr := A₀.noPureShr || A₁.noPureShr }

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

  /-- `MergeAbs-Proj`: `⊢ A₀' ⋈ A₁' = A` implies
      `⊢ (A₀' ∪ {proj_loans σ τ R}) ⋈ (A₁' ∪ {proj_borrows σ τ' R'}) = A`
      (inter-abstraction only, fixed direction `A₁ → A₀`). -/
  | projCancel {A₀ A₁ A : RegionAbs} {σ : SymId} {τ τ' : Ty} {R R' : List RegionVar}
      {pre₀ suf₀ pre₁ suf₁ : List AbsProj}
      (hprojs₀ : A₀.projs = pre₀ ++ [.projLoans σ τ R] ++ suf₀)
      (hprojs₁ : A₁.projs = pre₁ ++ [.projBorrows σ τ' R'] ++ suf₁)
      (hmatch : projMaskMatch τ R τ' R' = Bool.true)
      (hnr : τ.noRawPtrRegions = Bool.true := by decide)
      (hmerge : MergeAbs { A₀ with projs := pre₀ ++ suf₀ } { A₁ with projs := pre₁ ++ suf₁ } A) :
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

/-- Chained shared-borrow rewrites for inner loan splits `[(ℓ_old, ℓ_new), ...]`. -/
inductive RewriteBorrowShrList : List (Loan × Loan) → State → State → Prop where
  | nil (Ω : State) :
      RewriteBorrowShrList [] Ω Ω
  | cons {ℓ₀ ℓ₁ : Loan} {splits : List (Loan × Loan)} {Ω₀ Ω₁ Ω₂ : State}
      (hstep : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁)
      (hrest : RewriteBorrowShrList splits Ω₁ Ω₂) :
      RewriteBorrowShrList ((ℓ₀, ℓ₁) :: splits) Ω₀ Ω₂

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
  | rawPtr (bi off : Nat) (τ : Ty) :
      SharedReborrowVal Ω (.rawPtr bi off τ) (.rawPtr bi off τ) (.rawPtr bi off τ) []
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
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => exact ⟨rfl, rfl⟩
  | sym _ _ _ hty => exact ⟨rfl, hty.symm⟩
  | left τ _ ih => simp [Val.ty, ih.1, ih.2]
  | right τ _ ih => simp [Val.ty, ih.1, ih.2]
  | pair _ _ _ iha ihb => simp [Val.ty, iha.1, iha.2, ihb.1, ihb.2]
  | loanShr_keep _ ih => simp [Val.ty, ih.1, ih.2]
  | loanShr_fresh _ ih => simp [Val.ty, ih.1, ih.2]
  | loanShr_split_keep _ ih => simp [Val.ty, ih.1, ih.2]
  | loanShr_split_fresh _ ih => simp [Val.ty, ih.1, ih.2]

theorem SharedReborrowVal.outerLoanShr?_isNone_of_isNone {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits)
    (hns : v.noStackedLoanShr = Bool.true) :
    (v.outerLoanShr?.isNone = Bool.true → v_k.outerLoanShr?.isNone = Bool.true ∧ v_f.outerLoanShr?.isNone = Bool.true) ∧
    v_k.noStackedLoanShr = Bool.true ∧ v_f.noStackedLoanShr = Bool.true := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ =>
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

theorem Val.isBot_false_of_canTakeImmBor {v : Val}
    (h : v.canTakeImmBor = Bool.true) : v.isBot = Bool.false := by
  cases v <;> simp_all [Val.canTakeImmBor, Val.isBot]

theorem eqUpToRegions_stateValTy_of_ty_eq (Ω : State) {v : Val} {τ : Ty}
    (hty : v.ty = τ) :
    EqUpToRegions (stateValTy Ω v) τ := by
  simp [hty, EqUpToRegions.refl]

theorem eqUpToRegions_stateValTy_of_hasNoBorrowsOrBot (Ω : State) {v : Val} {τ : Ty}
    (_h : v.hasNoBorrowsOrBot = Bool.true) (hty : v.ty = τ) :
    EqUpToRegions (stateValTy Ω v) τ :=
  eqUpToRegions_stateValTy_of_ty_eq Ω hty


/-! ## `State` Disjointness, Union, Framable, and Variable Domain Invariants -/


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



theorem MergeAbs.vals_subset {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) {w : Val} (hw : w ∈ A.vals) :
    w ∈ A₀.vals ∨ w ∈ A₁.vals := by
  induction h with
  | union A₀ A₁ _ _ =>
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
  | projCancel _ _ _ _ _ ih =>
    exact ih hw

theorem MergeAbs.projs_subset {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) {p : AbsProj} (hp : p ∈ A.projs) :
    p ∈ A₀.projs ∨ p ∈ A₁.projs := by
  induction h with
  | union A₀ A₁ _ _ =>
    exact List.mem_append.mp hp
  | mutCancel _ _ _ ih =>
    exact ih hp
  | sharedCancel _ _ _ ih =>
    exact ih hp
  | @projCancel A₀ A₁ A σ τ τ' R R' pre₀ suf₀ pre₁ suf₁ hprojs₀ hprojs₁ _ _ _ ih =>
    rcases ih hp with h₀ | h₁
    · left; rw [hprojs₀]
      rcases List.mem_append.mp h₀ with hpre | hsuf
      · exact List.mem_append_left _ (List.mem_append_left _ hpre)
      · exact List.mem_append_right _ hsuf
    · right; rw [hprojs₁]
      rcases List.mem_append.mp h₁ with hpre | hsuf
      · exact List.mem_append_left _ (List.mem_append_left _ hpre)
      · exact List.mem_append_right _ hsuf

theorem MergeAbs.waitsOn_disjoint {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) :
    A₀.absId ∉ A₁.waitsOn ∧ A₁.absId ∉ A₀.waitsOn := by
  induction h with
  | union _ _ _ hwaits => exact hwaits
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih | projCancel _ _ _ _ _ ih => exact ih

theorem MergeAbs.waitsOn_subset {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) {w : AbsId} (hw : w ∈ A.waitsOn) :
    (w ∈ A₀.waitsOn ∨ w ∈ A₁.waitsOn) ∧ w ≠ A₀.absId ∧ w ≠ A₁.absId ∧ w ≠ A.absId := by
  induction h with
  | union A₀ A₁ absId _ =>
    simp only [mem_dedupAbsIdsAux, List.mem_filter, List.mem_append, Bool.and_eq_true,
      bne_iff_ne, ne_eq, List.not_mem_nil, not_false_eq_true, and_true] at hw
    exact ⟨hw.1, hw.2.1.1, hw.2.1.2, hw.2.2⟩
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih | projCancel _ _ _ _ _ ih =>
    exact ih hw

theorem MergeAbs.waitsOn_nodup {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) : A.waitsOn.Nodup := by
  induction h with
  | union A₀ A₁ absId _ =>
    exact nodup_dedupAbsIdsAux [] _
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih | projCancel _ _ _ _ _ ih =>
    exact ih

theorem MergeAbs.edgeOutTys_eq {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) : A.edgeOutTys = A₀.edgeOutTys ++ A₁.edgeOutTys := by
  induction h with
  | union => rfl
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih | projCancel _ _ _ _ _ ih => exact ih

theorem MergeAbs.childOutTys_eq {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) : A.childOutTys = A₀.childOutTys ++ A₁.childOutTys := by
  simp only [RegionAbs.childOutTys, h.edgeOutTys_eq, List.flatMap_append]

theorem MergeAbs.noPureShr_eq {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) : A.noPureShr = (A₀.noPureShr || A₁.noPureShr) := by
  induction h with
  | union => rfl
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih | projCancel _ _ _ _ _ ih => exact ih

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


end LeanDev.LLBCSharp
