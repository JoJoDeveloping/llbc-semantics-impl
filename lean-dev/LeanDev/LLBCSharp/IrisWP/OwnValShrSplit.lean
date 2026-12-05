import LeanDev.LLBC.Syntax
import LeanDev.LLBCSharp.Basic.Syntax
import LeanDev.LLBCSharp.Basic.State

/-!
# Positional Shared-Reference Token Splitter (`OwnValShrSplit`)

Polymorphic positional splitter for shared-reference borrow lists (`ShrList` in `OwnVal.lean`
and `CallShrList` in `StmtSoundProj`/`StmtSoundNested`).

For a symbolic value `(τ, v)` (or concrete `LLBC.Val`), `splitShrListFor getVal τ v xs`
consumes the exact prefix `s` of `xs` belonging to `(τ, v)`—recursing into `.ref _ τ'`
when `τ'.hasShrBorrows = true` (using `getVal a` for the pointed-to `LLBC.Val` stored in
`a`) and into `.refMut _ τ_in` when `τ_in.hasShrBorrows = true`—and returns `some (s, rem)`
with `s ++ rem = xs`.
-/

namespace LeanDev.LLBCSharp

/-- Whether `τ` contains any syntactic `.ref` node (ignoring `.adt` and `.unsafeCell` interiors). -/
def Ty.hasRef : Ty → Bool
  | .ref _ _ => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasRef || τ₁.hasRef
  | .refMut _ τ => τ.hasRef
  | .bool | .int | .unit | .rawPtr _ | .unsafeCell _ | .adt _ => Bool.false

theorem Ty.hasRef_eq_false_of_hasShrBorrows_false :
    ∀ {τ : Ty}, τ.hasShrBorrows = Bool.false → τ.hasRef = Bool.false := by
  intro τ h
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
  | ref _ _ => simp [Ty.hasShrBorrows] at h
  | refMut _ _ ih =>
      simp only [Ty.hasShrBorrows] at h
      exact ih h
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
      simp only [Ty.hasShrBorrows, Bool.or_eq_false_iff] at h
      simp [Ty.hasRef, ih₀ h.1, ih₁ h.2]

theorem Ty.hasRef_eq_of_eqUpToRegions {τ₁ τ₂ : Ty} (heq : EqUpToRegions τ₁ τ₂) :
    τ₁.hasRef = τ₂.hasRef := by
  induction heq with
  | bool | int | unit | rawPtr _ | ref _ _ _ | unsafeCell _ _ | adt _ => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ => simp only [Ty.hasRef, ih₀, ih₁]
  | refMut _ _ _ ih => simp only [Ty.hasRef, ih]

theorem Ty.hasRef_eq_false_of_hasBorrows_false :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false → τ.hasRef = Bool.false := by
  intro τ h
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
  | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at h
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
      simp [Ty.hasRef, ih₀ h.1, ih₁ h.2]

end LeanDev.LLBCSharp

namespace LeanDev.LLBCSharp.IrisWP

/-- Subtype-returning core for `splitShrListFor`, maintaining `rem.length ≤ xs.length` so
    termination on `(xs.length, sizeOf τ)` goes through cleanly. -/
def splitShrListForAux {α : Type _} (getVal : α → LLBC.Val) :
    (τ : LLBCSharp.Ty) → LLBC.Val → (xs : List α) →
      Option { p : List α × List α // p.2.length ≤ xs.length }
  | .pair τ₀ τ₁, .pair v₀ v₁, xs =>
      match splitShrListForAux getVal τ₀ v₀ xs with
      | some ⟨(s₀, rem₀), h₀⟩ =>
          match splitShrListForAux getVal τ₁ v₁ rem₀ with
          | some ⟨(s₁, rem₁), h₁⟩ => some ⟨(s₀ ++ s₁, rem₁), Nat.le_trans h₁ h₀⟩
          | none => none
      | none => none
  | .sum τ₀ _, .left v₀ _, xs => splitShrListForAux getVal τ₀ v₀ xs
  | .sum _ τ₁, .right v₁ _, xs => splitShrListForAux getVal τ₁ v₁ xs
  | .refMut _ τ_in, v, xs =>
      if τ_in.hasRef then
        match v with
        | .borrowMut _ v_in => splitShrListForAux getVal τ_in v_in xs
        | _ => none
      else some ⟨([], xs), Nat.le_refl _⟩
  | .ref _ τ', .borrowShr _, xs =>
      match xs with
      | a :: rest =>
          if τ'.hasRef then
            match splitShrListForAux getVal τ' (getVal a) rest with
            | some ⟨(s_in, rem), h⟩ => some ⟨(a :: s_in, rem), Nat.le_trans h (Nat.le_succ _)⟩
            | none => none
          else
            some ⟨([a], rest), Nat.le_succ _⟩
      | [] => none
  | .bool, _, xs | .int, _, xs | .unit, _, xs
  | .rawPtr _, _, xs | .unsafeCell _, _, xs | .adt _, _, xs =>
      some ⟨([], xs), Nat.le_refl _⟩
  | _, _, _ => none
termination_by τ _ xs => (xs.length, sizeOf τ)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.right _ (by simp [sizeOf]; omega)
  · rcases Nat.lt_or_eq_of_le h₀ with hlt | heq
    · exact Prod.Lex.left _ _ hlt
    · rw [heq]; exact Prod.Lex.right _ (by simp [sizeOf]; omega)
  · exact Prod.Lex.right _ (by simp [sizeOf]; omega)
  · exact Prod.Lex.right _ (by simp [sizeOf]; omega)
  · exact Prod.Lex.right _ (by simp [sizeOf]; omega)
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)

/-- Split `xs : List α` into `(s, rem)` where `s` is the positional sub-list of shared-borrow
    entries belonging to `(τ, v)` (recursing through `getVal` for nested shared references). -/
def splitShrListFor {α : Type _} (getVal : α → LLBC.Val) (τ : LLBCSharp.Ty) (v : LLBC.Val)
    (xs : List α) : Option (List α × List α) :=
  (splitShrListForAux getVal τ v xs).map Subtype.val

/-! ### Constructor Unfolding Lemmas for `splitShrListFor` -/

@[simp] theorem splitShrListFor_bool {α : Type _} (getVal : α → LLBC.Val)
    (v : LLBC.Val) (xs : List α) :
    splitShrListFor getVal .bool v xs = some ([], xs) := by
  dsimp only [splitShrListFor]; rw [splitShrListForAux]; rfl

@[simp] theorem splitShrListFor_int {α : Type _} (getVal : α → LLBC.Val)
    (v : LLBC.Val) (xs : List α) :
    splitShrListFor getVal .int v xs = some ([], xs) := by
  dsimp only [splitShrListFor]; rw [splitShrListForAux]; rfl

@[simp] theorem splitShrListFor_unit {α : Type _} (getVal : α → LLBC.Val)
    (v : LLBC.Val) (xs : List α) :
    splitShrListFor getVal .unit v xs = some ([], xs) := by
  dsimp only [splitShrListFor]; rw [splitShrListForAux]; rfl

@[simp] theorem splitShrListFor_rawPtr {α : Type _} (getVal : α → LLBC.Val)
    (τ : LLBCSharp.Ty) (v : LLBC.Val) (xs : List α) :
    splitShrListFor getVal (.rawPtr τ) v xs = some ([], xs) := by
  dsimp only [splitShrListFor]; rw [splitShrListForAux]; rfl

@[simp] theorem splitShrListFor_unsafeCell {α : Type _} (getVal : α → LLBC.Val)
    (τ : LLBCSharp.Ty) (v : LLBC.Val) (xs : List α) :
    splitShrListFor getVal (.unsafeCell τ) v xs = some ([], xs) := by
  dsimp only [splitShrListFor]; rw [splitShrListForAux]; rfl

@[simp] theorem splitShrListFor_adt {α : Type _} (getVal : α → LLBC.Val)
    (s : LLBC.AdtSpec) (v : LLBC.Val) (xs : List α) :
    splitShrListFor getVal (.adt s) v xs = some ([], xs) := by
  dsimp only [splitShrListFor]; rw [splitShrListForAux]; rfl

@[simp] theorem splitShrListFor_pair {α : Type _} (getVal : α → LLBC.Val)
    (τ₀ τ₁ : LLBCSharp.Ty) (v₀ v₁ : LLBC.Val) (xs : List α) :
    splitShrListFor getVal (.pair τ₀ τ₁) (.pair v₀ v₁) xs =
      match splitShrListFor getVal τ₀ v₀ xs with
      | some (s₀, rem₀) =>
          match splitShrListFor getVal τ₁ v₁ rem₀ with
          | some (s₁, rem₁) => some (s₀ ++ s₁, rem₁)
          | none => none
      | none => none := by
  dsimp only [splitShrListFor]
  rw [splitShrListForAux]
  cases splitShrListForAux getVal τ₀ v₀ xs with
  | none => rfl
  | some p₀ =>
      rcases p₀ with ⟨⟨s₀, rem₀⟩, h₀⟩
      dsimp only [Option.map]
      cases splitShrListForAux getVal τ₁ v₁ rem₀ with
      | none => rfl
      | some p₁ =>
          rcases p₁ with ⟨⟨s₁, rem₁⟩, h₁⟩
          rfl

@[simp] theorem splitShrListFor_sum_left {α : Type _} (getVal : α → LLBC.Val)
    (τ₀ τ₁ : LLBCSharp.Ty) (v₀ : LLBC.Val) (t : LLBC.Ty) (xs : List α) :
    splitShrListFor getVal (.sum τ₀ τ₁) (.left v₀ t) xs =
      splitShrListFor getVal τ₀ v₀ xs := by
  dsimp only [splitShrListFor]; rw [splitShrListForAux]

@[simp] theorem splitShrListFor_sum_right {α : Type _} (getVal : α → LLBC.Val)
    (τ₀ τ₁ : LLBCSharp.Ty) (v₁ : LLBC.Val) (t : LLBC.Ty) (xs : List α) :
    splitShrListFor getVal (.sum τ₀ τ₁) (.right v₁ t) xs =
      splitShrListFor getVal τ₁ v₁ xs := by
  dsimp only [splitShrListFor]; rw [splitShrListForAux]

@[simp] theorem splitShrListFor_refMut_borrowMut {α : Type _} (getVal : α → LLBC.Val)
    (ρ : LLBCSharp.RegionVar) (τ_in : LLBCSharp.Ty) (ℓ : LLBC.Loan)
    (v_in : LLBC.Val) (xs : List α) :
    splitShrListFor getVal (.refMut ρ τ_in) (.borrowMut ℓ v_in) xs =
      if τ_in.hasRef then splitShrListFor getVal τ_in v_in xs else some ([], xs) := by
  dsimp only [splitShrListFor]; rw [splitShrListForAux]; split <;> rfl

@[simp] theorem splitShrListFor_refMut_of_false {α : Type _} (getVal : α → LLBC.Val)
    (ρ : LLBCSharp.RegionVar) {τ_in : LLBCSharp.Ty} (hno : τ_in.hasRef = Bool.false)
    (v : LLBC.Val) (xs : List α) :
    splitShrListFor getVal (.refMut ρ τ_in) v xs = some ([], xs) := by
  cases v <;>
    (dsimp only [splitShrListFor]; rw [splitShrListForAux]; simp only [hno, Bool.false_eq_true, ↓reduceIte]
     all_goals first | rfl | (intros; contradiction))

@[simp] theorem splitShrListFor_ref_borrowShr_nil {α : Type _} (getVal : α → LLBC.Val)
    (ρ : LLBCSharp.RegionVar) (τ' : LLBCSharp.Ty) (ℓ : LLBC.Loan) :
    splitShrListFor getVal (.ref ρ τ') (.borrowShr ℓ) ([] : List α) = none := by
  dsimp only [splitShrListFor]; rw [splitShrListForAux]; rfl

@[simp] theorem splitShrListFor_ref_borrowShr_cons {α : Type _} (getVal : α → LLBC.Val)
    (ρ : LLBCSharp.RegionVar) (τ' : LLBCSharp.Ty) (ℓ : LLBC.Loan)
    (a : α) (rest : List α) :
    splitShrListFor getVal (.ref ρ τ') (.borrowShr ℓ) (a :: rest) =
      if τ'.hasRef then
        (splitShrListFor getVal τ' (getVal a) rest).map (fun p => (a :: p.1, p.2))
      else
        some ([a], rest) := by
  dsimp only [splitShrListFor]
  rw [splitShrListForAux]
  dsimp only
  split
  · cases splitShrListForAux getVal τ' (getVal a) rest with
    | none => rfl
    | some p => rcases p with ⟨⟨s_in, rem⟩, h⟩; rfl
  · rfl

private theorem splitShrListFor_pair_mismatch {α : Type _} (getVal : α → LLBC.Val)
    (τ₀ τ₁ : LLBCSharp.Ty) (v : LLBC.Val) (xs : List α)
    (h : ∀ v₀ v₁, v ≠ .pair v₀ v₁) :
    splitShrListFor getVal (.pair τ₀ τ₁) v xs = none := by
  cases v with
  | pair v₀ v₁ => exact absurd rfl (h v₀ v₁)
  | _ =>
      dsimp only [splitShrListFor]; rw [splitShrListForAux]
      all_goals first | rfl | (intros; contradiction)

private theorem splitShrListFor_sum_mismatch {α : Type _} (getVal : α → LLBC.Val)
    (τ₀ τ₁ : LLBCSharp.Ty) (v : LLBC.Val) (xs : List α)
    (hl : ∀ v₀ t, v ≠ .left v₀ t) (hr : ∀ v₁ t, v ≠ .right v₁ t) :
    splitShrListFor getVal (.sum τ₀ τ₁) v xs = none := by
  cases v with
  | left v₀ t => exact absurd rfl (hl v₀ t)
  | right v₁ t => exact absurd rfl (hr v₁ t)
  | _ =>
      dsimp only [splitShrListFor]; rw [splitShrListForAux]
      all_goals first | rfl | (intros; contradiction)

private theorem splitShrListFor_refMut_mismatch {α : Type _} (getVal : α → LLBC.Val)
    (ρ : LLBCSharp.RegionVar) (τ_in : LLBCSharp.Ty) (v : LLBC.Val) (xs : List α)
    (hhs : τ_in.hasRef = Bool.true)
    (h : ∀ ℓ v_in, v ≠ .borrowMut ℓ v_in) :
    splitShrListFor getVal (.refMut ρ τ_in) v xs = none := by
  cases v with
  | borrowMut ℓ v_in => exact absurd rfl (h ℓ v_in)
  | _ =>
      dsimp only [splitShrListFor]; rw [splitShrListForAux]
      simp only [hhs, ↓reduceIte]
      all_goals first | rfl | (intros; contradiction)

private theorem splitShrListFor_ref_mismatch {α : Type _} (getVal : α → LLBC.Val)
    (ρ : LLBCSharp.RegionVar) (τ' : LLBCSharp.Ty) (v : LLBC.Val) (xs : List α)
    (h : ∀ ℓ, v ≠ .borrowShr ℓ) :
    splitShrListFor getVal (.ref ρ τ') v xs = none := by
  cases v with
  | borrowShr ℓ => exact absurd rfl (h ℓ)
  | _ =>
      dsimp only [splitShrListFor]; rw [splitShrListForAux]
      all_goals first | rfl | (intros; contradiction)

/-! ### Core Pure Lemmas -/

theorem splitShrListFor_eq_some_append {α : Type _} (getVal : α → LLBC.Val) :
    ∀ {τ : LLBCSharp.Ty} {v : LLBC.Val} {xs s rem : List α},
      splitShrListFor getVal τ v xs = some (s, rem) →
      s ++ rem = xs ∧ rem.length ≤ xs.length := by
  suffices hgen : ∀ (n : Nat) (τ : LLBCSharp.Ty) (v : LLBC.Val) (xs s rem : List α),
      xs.length ≤ n →
      splitShrListFor getVal τ v xs = some (s, rem) →
      s ++ rem = xs ∧ rem.length ≤ xs.length from
    fun {τ v xs s rem} h => hgen xs.length τ v xs s rem (Nat.le_refl _) h
  intro n
  refine Nat.strongRecOn n (fun n ih_n => ?_)
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ =>
      intro v xs s rem _ h
      simp only [splitShrListFor_bool, splitShrListFor_int, splitShrListFor_unit,
        splitShrListFor_rawPtr, splitShrListFor_unsafeCell, splitShrListFor_adt,
        Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, Nat.le_refl _⟩
  | pair τ₀ τ₁ ih₀ ih₁ =>
      intro v xs s rem hlen h
      cases v with
      | pair v₀ v₁ =>
          rw [splitShrListFor_pair] at h
          cases h₀ : splitShrListFor getVal τ₀ v₀ xs with
          | none => rw [h₀] at h; cases h
          | some p₀ =>
              rcases p₀ with ⟨s₀, rem₀⟩
              rw [h₀] at h
              dsimp only at h
              obtain ⟨happ₀, hlen₀⟩ := ih₀ v₀ xs s₀ rem₀ hlen h₀
              cases h₁ : splitShrListFor getVal τ₁ v₁ rem₀ with
              | none => rw [h₁] at h; cases h
              | some p₁ =>
                  rcases p₁ with ⟨s₁, rem₁⟩
                  rw [h₁] at h
                  dsimp only at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  obtain ⟨happ₁, hlen₁⟩ := ih₁ v₁ rem₀ s₁ rem₁ (Nat.le_trans hlen₀ hlen) h₁
                  exact ⟨by rw [List.append_assoc, happ₁, happ₀], Nat.le_trans hlen₁ hlen₀⟩
      | _ =>
          rw [splitShrListFor_pair_mismatch getVal _ _ _ _ (fun _ _ he => by cases he)] at h
          cases h
  | sum τ₀ τ₁ ih₀ ih₁ =>
      intro v xs s rem hlen h
      cases v with
      | left v₀ t => rw [splitShrListFor_sum_left] at h; exact ih₀ v₀ xs s rem hlen h
      | right v₁ t => rw [splitShrListFor_sum_right] at h; exact ih₁ v₁ xs s rem hlen h
      | _ =>
          rw [splitShrListFor_sum_mismatch getVal _ _ _ _
            (fun _ _ he => by cases he) (fun _ _ he => by cases he)] at h
          cases h
  | refMut ρ τ_in ih =>
      intro v xs s rem hlen h
      cases v with
      | borrowMut ℓ v_in =>
          rw [splitShrListFor_refMut_borrowMut] at h
          split at h
          · exact ih v_in xs s rem hlen h
          · cases h; exact ⟨rfl, Nat.le_refl _⟩
      | _ =>
          cases hhs : τ_in.hasRef
          · simp only [splitShrListFor_refMut_of_false getVal ρ hhs, Option.some.injEq,
              Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, Nat.le_refl _⟩
          · rw [splitShrListFor_refMut_mismatch getVal _ _ _ _ hhs (fun _ _ he => by cases he)] at h
            cases h
  | ref ρ τ' _ =>
      intro v xs s rem hlen h
      cases v with
      | borrowShr ℓ =>
          cases xs with
          | nil => rw [splitShrListFor_ref_borrowShr_nil] at h; cases h
          | cons a rest =>
              rw [splitShrListFor_ref_borrowShr_cons] at h
              split at h
              · cases hsub : splitShrListFor getVal τ' (getVal a) rest with
                | none => rw [hsub] at h; cases h
                | some p =>
                    rcases p with ⟨s_in, rem'⟩
                    rw [hsub, Option.map_some, Option.some.injEq] at h
                    cases h
                    have hlt : rest.length < n := by simp at hlen; omega
                    obtain ⟨happ, hle⟩ := ih_n rest.length hlt τ' (getVal a) rest s_in rem' (Nat.le_refl _) hsub
                    exact ⟨by simp [happ], Nat.le_trans hle (Nat.le_succ _)⟩
              · cases h; exact ⟨rfl, Nat.le_succ _⟩
      | _ =>
          rw [splitShrListFor_ref_mismatch getVal _ _ _ _ (fun _ he => by cases he)] at h
          cases h

theorem splitShrListFor_map {α β : Type _} (getVal : α → LLBC.Val) (getVal' : β → LLBC.Val)
    (f : α → β) (hget : ∀ a, getVal' (f a) = getVal a) :
    ∀ (τ : LLBCSharp.Ty) (v : LLBC.Val) (xs : List α),
      splitShrListFor getVal' τ v (xs.map f) =
        (splitShrListFor getVal τ v xs).map (fun p => (p.1.map f, p.2.map f)) := by
  suffices hgen : ∀ (n : Nat) (τ : LLBCSharp.Ty) (v : LLBC.Val) (xs : List α),
      xs.length ≤ n →
      splitShrListFor getVal' τ v (xs.map f) =
        (splitShrListFor getVal τ v xs).map (fun p => (p.1.map f, p.2.map f)) from
    fun τ v xs => hgen xs.length τ v xs (Nat.le_refl _)
  intro n
  refine Nat.strongRecOn n (fun n ih_n => ?_)
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ =>
      intro v xs _
      simp
  | pair τ₀ τ₁ ih₀ ih₁ =>
      intro v xs hlen
      cases v with
      | pair v₀ v₁ =>
          rw [splitShrListFor_pair, splitShrListFor_pair, ih₀ v₀ xs hlen]
          cases h₀ : splitShrListFor getVal τ₀ v₀ xs with
          | none => rfl
          | some p₀ =>
              rcases p₀ with ⟨s₀, rem₀⟩
              dsimp only [Option.map]
              have hlen₀ := (splitShrListFor_eq_some_append getVal h₀).2
              rw [ih₁ v₁ rem₀ (Nat.le_trans hlen₀ hlen)]
              cases splitShrListFor getVal τ₁ v₁ rem₀ with
              | none => rfl
              | some p₁ => rcases p₁ with ⟨s₁, rem₁⟩; simp [List.map_append]
      | _ =>
          rw [splitShrListFor_pair_mismatch getVal' _ _ _ _ (fun _ _ he => by cases he),
              splitShrListFor_pair_mismatch getVal _ _ _ _ (fun _ _ he => by cases he)]
          rfl
  | sum τ₀ τ₁ ih₀ ih₁ =>
      intro v xs hlen
      cases v with
      | left v₀ t =>
          rw [splitShrListFor_sum_left, splitShrListFor_sum_left]
          exact ih₀ v₀ xs hlen
      | right v₁ t =>
          rw [splitShrListFor_sum_right, splitShrListFor_sum_right]
          exact ih₁ v₁ xs hlen
      | _ =>
          rw [splitShrListFor_sum_mismatch getVal' _ _ _ _
                (fun _ _ he => by cases he) (fun _ _ he => by cases he),
              splitShrListFor_sum_mismatch getVal _ _ _ _
                (fun _ _ he => by cases he) (fun _ _ he => by cases he)]
          rfl
  | refMut ρ τ_in ih =>
      intro v xs hlen
      cases v with
      | borrowMut ℓ v_in =>
          rw [splitShrListFor_refMut_borrowMut, splitShrListFor_refMut_borrowMut]
          split
          · exact ih v_in xs hlen
          · rfl
      | _ =>
          cases hhs : τ_in.hasRef
          · simp [splitShrListFor_refMut_of_false, hhs]
          · rw [splitShrListFor_refMut_mismatch getVal' _ _ _ _ hhs (fun _ _ he => by cases he),
                splitShrListFor_refMut_mismatch getVal _ _ _ _ hhs (fun _ _ he => by cases he)]
            rfl
  | ref ρ τ' _ =>
      intro v xs hlen
      cases v with
      | borrowShr ℓ =>
          cases xs with
          | nil => simp
          | cons a rest =>
              simp only [List.map_cons, splitShrListFor_ref_borrowShr_cons, hget a]
              split
              · have hlt : rest.length < n := by simp at hlen; omega
                rw [ih_n rest.length hlt τ' (getVal a) rest (Nat.le_refl _)]
                cases splitShrListFor getVal τ' (getVal a) rest <;> rfl
              · rfl
      | _ =>
          rw [splitShrListFor_ref_mismatch getVal' _ _ _ _ (fun _ he => by cases he),
              splitShrListFor_ref_mismatch getVal _ _ _ _ (fun _ he => by cases he)]
          rfl

private theorem llbc_hasShrBorrows_eraseRegions :
    ∀ τ : LLBC.Ty, τ.eraseRegions.hasShrBorrows = τ.hasShrBorrows := by
  let P1 : LLBC.Ty → Prop := fun τ => τ.eraseRegions.hasShrBorrows = τ.hasShrBorrows
  let P2 : LLBC.TyList → Prop := fun l => l.eraseRegions.hasShrBorrows = l.hasShrBorrows
  let P3 : LLBC.AdtSpec → Prop := fun s => s.eraseRegions.hasShrBorrows = s.hasShrBorrows
  exact (@LLBC.Ty.rec P2 P3 P1
    rfl
    (fun _ _ hhd htl => by simp [P1, P2, LLBC.TyList.eraseRegions, LLBC.TyList.hasShrBorrows, hhd, htl])
    (fun _ _ _ _ _ _ _ hargs => by
      dsimp only [P2] at hargs
      simp [P3, LLBC.AdtSpec.eraseRegions, LLBC.AdtSpec.typeArgs,
        LLBC.AdtSpec.regionBackModels, hargs])
    rfl rfl rfl
    (fun _ _ h0 h1 => by simp [P1, LLBC.Ty.eraseRegions, LLBC.Ty.hasShrBorrows, h0, h1])
    (fun _ _ h0 h1 => by simp [P1, LLBC.Ty.eraseRegions, LLBC.Ty.hasShrBorrows, h0, h1])
    (fun _ _ _ => rfl)
    (fun _ _ ih => by simp [P1, LLBC.Ty.eraseRegions, LLBC.Ty.hasShrBorrows, ih])
    (fun _ _ => rfl)
    (fun _ ih => by simp [P1, LLBC.Ty.eraseRegions, LLBC.Ty.hasShrBorrows, ih])
    (fun _ hs => hs))

private theorem llbc_hasShrBorrows_eq_of_eqUpToRegions {τ₁ τ₂ : LLBC.Ty}
    (heq : LLBC.Ty.EqUpToRegions τ₁ τ₂) : τ₁.hasShrBorrows = τ₂.hasShrBorrows := by
  rw [← llbc_hasShrBorrows_eraseRegions τ₁, ← llbc_hasShrBorrows_eraseRegions τ₂,
    LLBC.eraseRegions_eq_of_ty_eqUpToRegions heq]

theorem hasShrBorrows_eq_of_eqUpToRegions {τ₁ τ₂ : LLBCSharp.Ty}
    (heq : LLBCSharp.EqUpToRegions τ₁ τ₂) : τ₁.hasShrBorrows = τ₂.hasShrBorrows := by
  induction heq with
  | bool | int | unit | rawPtr _ => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
      simp only [LLBCSharp.Ty.hasShrBorrows, ih₀, ih₁]
  | ref _ _ _ => rfl
  | refMut _ _ _ ih | unsafeCell _ ih =>
      simp only [LLBCSharp.Ty.hasShrBorrows, ih]
  | adt hadt =>
      exact llbc_hasShrBorrows_eq_of_eqUpToRegions (.adt hadt)

theorem splitShrListFor_eq_of_eqUpToRegions {α : Type _} (getVal : α → LLBC.Val) :
    ∀ {τ₁ τ₂ : LLBCSharp.Ty}, LLBCSharp.EqUpToRegions τ₁ τ₂ →
      ∀ (v : LLBC.Val) (xs : List α),
        splitShrListFor getVal τ₁ v xs = splitShrListFor getVal τ₂ v xs := by
  suffices hgen : ∀ (n : Nat) (τ₁ τ₂ : LLBCSharp.Ty), LLBCSharp.EqUpToRegions τ₁ τ₂ →
      ∀ (v : LLBC.Val) (xs : List α), xs.length ≤ n →
        splitShrListFor getVal τ₁ v xs = splitShrListFor getVal τ₂ v xs from
    fun {τ₁ τ₂} heq v xs => hgen xs.length τ₁ τ₂ heq v xs (Nat.le_refl _)
  intro n
  refine Nat.strongRecOn n (fun n ih_n => ?_)
  intro τ₁ τ₂ heq
  induction heq with
  | bool | int | unit | rawPtr _ | unsafeCell _ _ | adt _ =>
      intro v xs _; simp
  | pair h₀ h₁ ih₀ ih₁ =>
      intro v xs hlen
      cases v with
      | pair v₀ v₁ =>
          rw [splitShrListFor_pair, splitShrListFor_pair, ih₀ v₀ xs hlen]
          cases hsplit : splitShrListFor getVal _ v₀ xs with
          | none => rfl
          | some p₀ =>
              rcases p₀ with ⟨s₀, rem₀⟩
              dsimp only
              have hlen₀ := (splitShrListFor_eq_some_append getVal hsplit).2
              rw [ih₁ v₁ rem₀ (Nat.le_trans hlen₀ hlen)]
      | _ =>
          rw [splitShrListFor_pair_mismatch getVal _ _ _ _ (fun _ _ he => by cases he),
              splitShrListFor_pair_mismatch getVal _ _ _ _ (fun _ _ he => by cases he)]
  | sum h₀ h₁ ih₀ ih₁ =>
      intro v xs hlen
      cases v with
      | left v₀ t =>
          rw [splitShrListFor_sum_left, splitShrListFor_sum_left]
          exact ih₀ v₀ xs hlen
      | right v₁ t =>
          rw [splitShrListFor_sum_right, splitShrListFor_sum_right]
          exact ih₁ v₁ xs hlen
      | _ =>
          rw [splitShrListFor_sum_mismatch getVal _ _ _ _
                (fun _ _ he => by cases he) (fun _ _ he => by cases he),
              splitShrListFor_sum_mismatch getVal _ _ _ _
                (fun _ _ he => by cases he) (fun _ _ he => by cases he)]
  | @refMut ρ₁ ρ₂ τ_in₁ τ_in₂ h ih =>
      intro v xs hlen
      cases v with
      | borrowMut ℓ v_in =>
          rw [splitShrListFor_refMut_borrowMut, splitShrListFor_refMut_borrowMut,
            LLBCSharp.Ty.hasRef_eq_of_eqUpToRegions h]
          split
          · exact ih v_in xs hlen
          · rfl
      | _ =>
          cases hhs : τ_in₁.hasRef
          · have hhs' : τ_in₂.hasRef = Bool.false :=
              (LLBCSharp.Ty.hasRef_eq_of_eqUpToRegions h).symm.trans hhs
            simp [splitShrListFor_refMut_of_false, hhs, hhs']
          · have hhs' : τ_in₂.hasRef = Bool.true :=
              (LLBCSharp.Ty.hasRef_eq_of_eqUpToRegions h).symm.trans hhs
            rw [splitShrListFor_refMut_mismatch getVal _ _ _ _ hhs (fun _ _ he => by cases he),
                splitShrListFor_refMut_mismatch getVal _ _ _ _ hhs' (fun _ _ he => by cases he)]
  | ref ρ₁ ρ₂ h _ =>
      intro v xs hlen
      cases v with
      | borrowShr ℓ =>
          cases xs with
          | nil => simp
          | cons a rest =>
              rw [splitShrListFor_ref_borrowShr_cons, splitShrListFor_ref_borrowShr_cons,
                LLBCSharp.Ty.hasRef_eq_of_eqUpToRegions h]
              split
              · have hlt : rest.length < n := by simp at hlen; omega
                rw [ih_n rest.length hlt _ _ h (getVal a) rest (Nat.le_refl _)]
              · rfl
      | _ =>
          rw [splitShrListFor_ref_mismatch getVal _ _ _ _ (fun _ he => by cases he),
              splitShrListFor_ref_mismatch getVal _ _ _ _ (fun _ he => by cases he)]

theorem splitShrListFor_append_extra {α : Type _} (getVal : α → LLBC.Val) :
    ∀ {τ : LLBCSharp.Ty} {v : LLBC.Val} {xs s rem extra : List α},
      splitShrListFor getVal τ v xs = some (s, rem) →
      splitShrListFor getVal τ v (xs ++ extra) = some (s, rem ++ extra) := by
  suffices hgen : ∀ (n : Nat) (τ : LLBCSharp.Ty) (v : LLBC.Val) (xs s rem extra : List α),
      xs.length ≤ n →
      splitShrListFor getVal τ v xs = some (s, rem) →
      splitShrListFor getVal τ v (xs ++ extra) = some (s, rem ++ extra) from
    fun {τ v xs s rem extra} h => hgen xs.length τ v xs s rem extra (Nat.le_refl _) h
  intro n
  refine Nat.strongRecOn n (fun n ih_n => ?_)
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ =>
      intro v xs s rem extra _ h
      simp only [splitShrListFor_bool, splitShrListFor_int, splitShrListFor_unit,
        splitShrListFor_rawPtr, splitShrListFor_unsafeCell, splitShrListFor_adt,
        Option.some.injEq, Prod.mk.injEq] at h ⊢
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | pair τ₀ τ₁ ih₀ ih₁ =>
      intro v xs s rem extra hlen h
      cases v with
      | pair v₀ v₁ =>
          rw [splitShrListFor_pair] at h ⊢
          cases h₀ : splitShrListFor getVal τ₀ v₀ xs with
          | none => rw [h₀] at h; cases h
          | some p₀ =>
              rcases p₀ with ⟨s₀, rem₀⟩
              rw [h₀] at h
              dsimp only at h
              have hlen₀ := (splitShrListFor_eq_some_append getVal h₀).2
              rw [ih₀ v₀ xs s₀ rem₀ extra hlen h₀]
              dsimp only
              cases h₁ : splitShrListFor getVal τ₁ v₁ rem₀ with
              | none => rw [h₁] at h; cases h
              | some p₁ =>
                  rcases p₁ with ⟨s₁, rem₁⟩
                  rw [h₁] at h
                  dsimp only at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  rw [ih₁ v₁ rem₀ s₁ rem₁ extra (Nat.le_trans hlen₀ hlen) h₁]
      | _ =>
          rw [splitShrListFor_pair_mismatch getVal _ _ _ _ (fun _ _ he => by cases he)] at h
          cases h
  | sum τ₀ τ₁ ih₀ ih₁ =>
      intro v xs s rem extra hlen h
      cases v with
      | left v₀ t =>
          rw [splitShrListFor_sum_left] at h ⊢; exact ih₀ v₀ xs s rem extra hlen h
      | right v₁ t =>
          rw [splitShrListFor_sum_right] at h ⊢; exact ih₁ v₁ xs s rem extra hlen h
      | _ =>
          rw [splitShrListFor_sum_mismatch getVal _ _ _ _
            (fun _ _ he => by cases he) (fun _ _ he => by cases he)] at h
          cases h
  | refMut ρ τ_in ih =>
      intro v xs s rem extra hlen h
      cases v with
      | borrowMut ℓ v_in =>
          rw [splitShrListFor_refMut_borrowMut] at h ⊢
          cases hht : τ_in.hasRef
          · simp only [hht, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
            rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
          · simp only [hht, ↓reduceIte] at h ⊢
            exact ih v_in xs s rem extra hlen h
      | _ =>
          cases hhs : τ_in.hasRef
          · simp only [splitShrListFor_refMut_of_false getVal ρ hhs, Option.some.injEq,
              Prod.mk.injEq] at h ⊢
            rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
          · rw [splitShrListFor_refMut_mismatch getVal _ _ _ _ hhs (fun _ _ he => by cases he)] at h
            cases h
  | ref ρ τ' _ =>
      intro v xs s rem extra hlen h
      cases v with
      | borrowShr ℓ =>
          cases xs with
          | nil => rw [splitShrListFor_ref_borrowShr_nil] at h; cases h
          | cons a rest =>
              rw [splitShrListFor_ref_borrowShr_cons] at h
              rw [List.cons_append, splitShrListFor_ref_borrowShr_cons]
              cases hht : τ'.hasRef
              · simp only [hht, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
                rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
              · simp only [hht, ↓reduceIte] at h ⊢
                cases hsub : splitShrListFor getVal τ' (getVal a) rest with
                | none => rw [hsub] at h; cases h
                | some p =>
                    rcases p with ⟨s_in, rem'⟩
                    rw [hsub, Option.map_some, Option.some.injEq] at h
                    simp only [Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    have hlt : rest.length < n := by simp at hlen; omega
                    rw [ih_n rest.length hlt τ' (getVal a) rest s_in rem' extra (Nat.le_refl _) hsub]
                    rfl
      | _ =>
          rw [splitShrListFor_ref_mismatch getVal _ _ _ _ (fun _ he => by cases he)] at h
          cases h

theorem splitShrListFor_append_right {α : Type _} (getVal : α → LLBC.Val)
    {τ : LLBCSharp.Ty} {v : LLBC.Val} {s rem : List α}
    (h : splitShrListFor getVal τ v s = some (s, [])) :
    splitShrListFor getVal τ v (s ++ rem) = some (s, rem) := by
  simpa only [List.nil_append] using splitShrListFor_append_extra getVal (extra := rem) h

/-! ### Stage 1a/1b Compatibility Helpers -/

/-- Shallow shape compatibility between `τ : LLBCSharp.Ty` and `v : LLBC.Val` needed for
    `splitShrListFor` when `hasShrBorrows = false` or `noNestedShrBorrows = true`. -/
inductive ValMatchesShape : LLBCSharp.Ty → LLBC.Val → Prop where
  | bool (v : LLBC.Val) : ValMatchesShape .bool v
  | int (v : LLBC.Val) : ValMatchesShape .int v
  | unit (v : LLBC.Val) : ValMatchesShape .unit v
  | rawPtr (τ : LLBCSharp.Ty) (v : LLBC.Val) : ValMatchesShape (.rawPtr τ) v
  | unsafeCell (τ : LLBCSharp.Ty) (v : LLBC.Val) : ValMatchesShape (.unsafeCell τ) v
  | adt (s : LLBC.AdtSpec) (v : LLBC.Val) : ValMatchesShape (.adt s) v
  | pair {τ₀ τ₁ : LLBCSharp.Ty} {v₀ v₁ : LLBC.Val}
      (h₀ : ValMatchesShape τ₀ v₀) (h₁ : ValMatchesShape τ₁ v₁) :
      ValMatchesShape (.pair τ₀ τ₁) (.pair v₀ v₁)
  | left {τ₀ τ₁ : LLBCSharp.Ty} {v₀ : LLBC.Val} {t : LLBC.Ty}
      (h₀ : ValMatchesShape τ₀ v₀) : ValMatchesShape (.sum τ₀ τ₁) (.left v₀ t)
  | right {τ₀ τ₁ : LLBCSharp.Ty} {v₁ : LLBC.Val} {t : LLBC.Ty}
      (h₁ : ValMatchesShape τ₁ v₁) : ValMatchesShape (.sum τ₀ τ₁) (.right v₁ t)
  | refMut (ρ : LLBCSharp.RegionVar) {τ_in : LLBCSharp.Ty} (ℓ : LLBC.Loan) {v_in : LLBC.Val}
      (h : τ_in.hasShrBorrows = Bool.true → ValMatchesShape τ_in v_in) :
      ValMatchesShape (.refMut ρ τ_in) (.borrowMut ℓ v_in)
  | ref (ρ : LLBCSharp.RegionVar) (τ' : LLBCSharp.Ty) (ℓ : LLBC.Loan) :
      ValMatchesShape (.ref ρ τ') (.borrowShr ℓ)

/-- Shallow count of top-level shared-reference leaves in `(τ, v)` (matching `OwnVal.symShrLeafCount`). -/
def shallowShrLeafCount : LLBCSharp.Ty → LLBC.Val → Nat
  | .pair τ₀ τ₁, .pair v₀ v₁ => shallowShrLeafCount τ₀ v₀ + shallowShrLeafCount τ₁ v₁
  | .sum τ₀ _, .left v₀ _ => shallowShrLeafCount τ₀ v₀
  | .sum _ τ₁, .right v₁ _ => shallowShrLeafCount τ₁ v₁
  | .ref _ _, .borrowShr _ => 1
  | _, _ => 0

/-- Syntactic absence of nested shared borrows below any `.ref` or `.refMut`. -/
def noNestedShrBorrows : LLBCSharp.Ty → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => noNestedShrBorrows τ₀ && noNestedShrBorrows τ₁
  | .ref _ τ' => !τ'.hasShrBorrows
  | .refMut _ τ_in => !τ_in.hasShrBorrows
  | _ => Bool.true

/-- Absence of `.adt s` with `s.hasShrBorrows = true` or `.unsafeCell τ'` with `τ'.hasShrBorrows = true`
    where `hasShrBorrows` must agree with shallow/nested shared-ref leaves. -/
def noOpaqueShrBorrows : LLBCSharp.Ty → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => noOpaqueShrBorrows τ₀ && noOpaqueShrBorrows τ₁
  | .ref _ τ' | .rawPtr τ' => noOpaqueShrBorrows τ'
  | .refMut _ τ' => noOpaqueShrBorrows τ'
  | .unsafeCell τ' => !τ'.hasShrBorrows
  | .adt s => !s.hasShrBorrows
  | _ => Bool.true

/-- Absence of shared borrows under `.refMut` (used with `noRefInRef` for Stage 1a/1b). -/
def noShrInRefMut : LLBCSharp.Ty → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => noShrInRefMut τ₀ && noShrInRefMut τ₁
  | .ref _ τ' => noShrInRefMut τ'
  | .refMut _ τ' => !τ'.hasShrBorrows
  | _ => Bool.true

private theorem hasShrBorrows_false_of_noTopRef :
    ∀ {τ : LLBCSharp.Ty},
      τ.hasTopRef = Bool.false →
      τ.noRefInRef = Bool.true →
      noShrInRefMut τ = Bool.true →
      noOpaqueShrBorrows τ = Bool.true →
      τ.hasShrBorrows = Bool.false := by
  intro τ htop hnref hnmut hop
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
      simp only [LLBCSharp.Ty.hasTopRef, Bool.or_eq_false_iff] at htop
      simp only [LLBCSharp.Ty.noRefInRef, Bool.and_eq_true] at hnref
      simp only [noShrInRefMut, Bool.and_eq_true] at hnmut
      simp only [noOpaqueShrBorrows, Bool.and_eq_true] at hop
      simp only [LLBCSharp.Ty.hasShrBorrows, ih₀ htop.1 hnref.1 hnmut.1 hop.1,
        ih₁ htop.2 hnref.2 hnmut.2 hop.2, Bool.or_self]
  | ref _ _ => simp [LLBCSharp.Ty.hasTopRef] at htop
  | refMut _ _ =>
      simp only [noShrInRefMut, Bool.not_eq_true'] at hnmut
      exact hnmut
  | unsafeCell _ =>
      simp only [noOpaqueShrBorrows, Bool.not_eq_true'] at hop
      exact hop
  | adt _ =>
      simp only [noOpaqueShrBorrows, Bool.not_eq_true'] at hop
      exact hop

theorem noNestedShrBorrows_of_noRefInRef :
    ∀ {τ : LLBCSharp.Ty},
      τ.noRefInRef = Bool.true →
      noShrInRefMut τ = Bool.true →
      noOpaqueShrBorrows τ = Bool.true →
      noNestedShrBorrows τ = Bool.true := by
  intro τ hnref hnmut hop
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
      simp only [LLBCSharp.Ty.noRefInRef, Bool.and_eq_true] at hnref
      simp only [noShrInRefMut, Bool.and_eq_true] at hnmut
      simp only [noOpaqueShrBorrows, Bool.and_eq_true] at hop
      simp only [noNestedShrBorrows, ih₀ hnref.1 hnmut.1 hop.1, ih₁ hnref.2 hnmut.2 hop.2,
        Bool.and_self]
  | ref _ τ' =>
      simp only [LLBCSharp.Ty.noRefInRef, Bool.and_eq_true, Bool.not_eq_true'] at hnref
      simp only [noShrInRefMut] at hnmut
      simp only [noOpaqueShrBorrows] at hop
      simp only [noNestedShrBorrows, Bool.not_eq_true']
      exact hasShrBorrows_false_of_noTopRef hnref.1 hnref.2 hnmut hop
  | refMut _ _ =>
      simp only [noShrInRefMut, Bool.not_eq_true'] at hnmut
      simp only [noNestedShrBorrows, Bool.not_eq_true']
      exact hnmut

theorem splitShrListFor_of_hasShrBorrows_false {α : Type _} (getVal : α → LLBC.Val) :
    ∀ {τ : LLBCSharp.Ty} {v : LLBC.Val} (xs : List α),
      ValMatchesShape τ v →
      τ.hasShrBorrows = Bool.false →
      splitShrListFor getVal τ v xs = some ([], xs) := by
  intro τ v xs hshape hno
  induction hshape generalizing xs with
  | bool _ | int _ | unit _ | rawPtr _ _ | unsafeCell _ _ | adt _ _ => simp
  | pair _ _ ih₀ ih₁ =>
      simp only [LLBCSharp.Ty.hasShrBorrows, Bool.or_eq_false_iff] at hno
      rw [splitShrListFor_pair, ih₀ xs hno.1]
      dsimp only
      rw [ih₁ xs hno.2]
      rfl
  | left _ ih =>
      simp only [LLBCSharp.Ty.hasShrBorrows, Bool.or_eq_false_iff] at hno
      rw [splitShrListFor_sum_left, ih xs hno.1]
  | right _ ih =>
      simp only [LLBCSharp.Ty.hasShrBorrows, Bool.or_eq_false_iff] at hno
      rw [splitShrListFor_sum_right, ih xs hno.2]
  | refMut ρ ℓ _ =>
      simp only [LLBCSharp.Ty.hasShrBorrows] at hno
      simp only [LLBCSharp.Ty.hasRef_eq_false_of_hasShrBorrows_false hno,
        splitShrListFor_refMut_borrowMut, Bool.false_eq_true, ↓reduceIte]
  | ref ρ τ' ℓ =>
      simp [LLBCSharp.Ty.hasShrBorrows] at hno

theorem splitShrListFor_noNestedShr_eq_take_drop {α : Type _} (getVal : α → LLBC.Val) :
    ∀ {τ : LLBCSharp.Ty} {v : LLBC.Val} (xs : List α),
      ValMatchesShape τ v →
      noNestedShrBorrows τ = Bool.true →
      shallowShrLeafCount τ v ≤ xs.length →
      splitShrListFor getVal τ v xs =
        some (xs.take (shallowShrLeafCount τ v), xs.drop (shallowShrLeafCount τ v)) := by
  intro τ v xs hshape hno hle
  induction hshape generalizing xs with
  | bool _ | int _ | unit _ | rawPtr _ _ | unsafeCell _ _ | adt _ _ =>
      simp [shallowShrLeafCount]
  | @pair τ₀ τ₁ v₀ v₁ _ _ ih₀ ih₁ =>
      simp only [noNestedShrBorrows, Bool.and_eq_true] at hno
      simp only [shallowShrLeafCount] at hle ⊢
      rw [splitShrListFor_pair, ih₀ xs hno.1 (Nat.le_trans (Nat.le_add_right _ _) hle)]
      dsimp only
      have hdrop : shallowShrLeafCount τ₁ v₁ ≤ (xs.drop (shallowShrLeafCount τ₀ v₀)).length := by
        rw [List.length_drop]; omega
      rw [ih₁ _ hno.2 hdrop]
      dsimp only
      rw [← List.take_add, List.drop_drop, Nat.add_comm]
  | left _ ih =>
      simp only [noNestedShrBorrows, Bool.and_eq_true] at hno
      simpa [shallowShrLeafCount] using ih xs hno.1 hle
  | right _ ih =>
      simp only [noNestedShrBorrows, Bool.and_eq_true] at hno
      simpa [shallowShrLeafCount] using ih xs hno.2 hle
  | refMut ρ ℓ _ =>
      simp only [noNestedShrBorrows, Bool.not_eq_true'] at hno
      simp only [shallowShrLeafCount, List.take_zero, List.drop_zero,
        splitShrListFor_refMut_borrowMut,
        LLBCSharp.Ty.hasRef_eq_false_of_hasShrBorrows_false hno,
        Bool.false_eq_true, ↓reduceIte]
  | ref ρ τ' ℓ =>
      simp only [noNestedShrBorrows, Bool.not_eq_true'] at hno
      simp only [shallowShrLeafCount] at hle ⊢
      cases xs with
      | nil => simp at hle
      | cons a rest =>
          simp only [splitShrListFor_ref_borrowShr_cons,
            LLBCSharp.Ty.hasRef_eq_false_of_hasShrBorrows_false hno,
            Bool.false_eq_true, ↓reduceIte]
          simp

theorem splitShrListFor_noRefInRef_eq_take_drop {α : Type _} (getVal : α → LLBC.Val)
    {τ : LLBCSharp.Ty} {v : LLBC.Val} (xs : List α)
    (hshape : ValMatchesShape τ v)
    (hnref : τ.noRefInRef = Bool.true)
    (hnmut : noShrInRefMut τ = Bool.true)
    (hop : noOpaqueShrBorrows τ = Bool.true)
    (hle : shallowShrLeafCount τ v ≤ xs.length) :
    splitShrListFor getVal τ v xs =
      some (xs.take (shallowShrLeafCount τ v), xs.drop (shallowShrLeafCount τ v)) :=
  splitShrListFor_noNestedShr_eq_take_drop getVal xs hshape
    (noNestedShrBorrows_of_noRefInRef hnref hnmut hop) hle

end LeanDev.LLBCSharp.IrisWP
