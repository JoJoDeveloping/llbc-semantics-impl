/-
  General coinductive fixpoint `CoInd F` for a polynomial functor `F`,
  represented via coherent approximation sequences (`CoIndN F n`).
  Adapted from `Aeneas.Data.Coinductive.CoInd` for Lean v4.35.0
  (constructive, without `PartialOrder` / `CCPO`).
-/

namespace LeanDev.ITree

/-- A polynomial functor, given by a set of shapes `In` and for each shape `i`,
    a type `Out i` describing child positions. -/
structure PFunctor : Type ((max u v) + 1) where
  In : Type u
  Out : In → Type v

/-- The application of a polynomial functor `PF` to a type `α`: a shape `i : PF.In`
    together with a function filling each position `PF.Out i → α`.
    The `obj_dummy` constructor prevents Lean from eta-expanding this type. -/
inductive PFunctor.Obj (PF : PFunctor.{u, v}) (α : Type w) : Type (max u v w) where
  | obj (i : PF.In) (k : PF.Out i → α)
  | obj_dummy (e : Empty)

/-- A functor `F` isomorphic to some polynomial functor `PFunctor`. -/
class PF (F : Type u → Type u) where
  P : PFunctor.{u, u}
  unpack {α : Type u} : F α → P.Obj α
  pack {α : Type u} : P.Obj α → F α
  unpack_pack {α : Type u} (x : F α) : pack (unpack x) = x
  pack_unpack {α : Type u} (x : P.Obj α) : unpack (pack x) = x

attribute [simp] PF.unpack_pack PF.pack_unpack

section CoInd

variable (F : Type u → Type u) [PF F]

/-- Map a function over `F` via the `PF` isomorphism. -/
def PF.map {α β : Type u} (f : α → β) (x : F α) : F β :=
  let .obj i k := unpack x
  pack (.obj i fun y => f (k y))

@[simp]
theorem PF.map_pack {α β : Type u} (f : α → β) (i : (PF.P F).In) (k : (PF.P F).Out i → α) :
    PF.map F f (PF.pack (.obj i k)) = PF.pack (.obj i fun y => f (k y)) := by
  simp [PF.map]

@[simp]
theorem PF.unpack_map {α β : Type u} (f : α → β) (x : F α) :
    PF.unpack (PF.map F f x) =
      let .obj i k := PF.unpack x
      .obj i fun y => f (k y) := by
  simp [PF.map]
  split
  simp

@[simp]
theorem PF.map_map {α β γ : Type u} (f : α → β) (g : β → γ) (x : F α) :
    PF.map F g (PF.map F f x) = PF.map F (fun y => g (f y)) x := by
  simp [PF.map]
  rcases h : PF.unpack (F := F) x with ⟨i, k⟩ | ⟨⟨⟩⟩
  simp

@[simp]
theorem PF.map_id {α : Type u} (x : F α) :
    PF.map F id x = x := by
  simp [PF.map]
  rcases h : PF.unpack (F := F) x with ⟨i, k⟩ | ⟨⟨⟩⟩
  have hx := PF.unpack_pack (F := F) x
  rw [h] at hx
  exact hx

/-- The `n`-step approximation of the coinductive fixpoint of `F`. -/
@[reducible]
def CoIndN : Nat → Type u
  | 0 => PUnit
  | n + 1 => F (CoIndN n)

/-- Two `PFunctor.Obj` values are coherent with respect to child relation `K`
    if they share the same shape and their children are pairwise related by `K`. -/
inductive coherent1 {PF : PFunctor} {α1 α2 : Type u} (K : α1 → α2 → Prop) :
    PF.Obj α1 → PF.Obj α2 → Prop where
  | single i i1 i2 k1 k2 :
    i1 = .obj i k1 →
    i2 = .obj i k2 →
    (∀ x, K (k1 x) (k2 x)) →
    coherent1 K i1 i2

/-- `coherent1` is monotone in its relation argument. -/
theorem coherent1_mono {PF : PFunctor} {α1 α2 : Type u} (K1 K2 : α1 → α2 → Prop)
    (i1 : PF.Obj α1) (i2 : PF.Obj α2) :
    coherent1 K1 i1 i2 →
    (∀ x y, K1 x y → K2 x y) →
    coherent1 K2 i1 i2 := by
  rintro ⟨_, _, _, _⟩ himp
  constructor <;> try assumption
  grind

/-- Two approximations `c1 : CoIndN F n` and `c2 : CoIndN F m` are coherent if they
    agree on shape and children wherever both are non-trivial. -/
def coherent {n m : Nat} (c1 : CoIndN F n) (c2 : CoIndN F m) : Prop :=
  match n, m with
  | 0, _ => True
  | _, 0 => True
  | _ + 1, _ + 1 => coherent1 coherent (PF.unpack c1) (PF.unpack c2)

/-- The coinductive fixpoint of `F`: a sequence of approximations `approx n : CoIndN F n`
    that are mutually coherent at every pair of depths. -/
structure CoInd : Type u where
  approx : ∀ n, CoIndN F n
  is_coherent : ∀ n m, coherent F (approx n) (approx m)

@[ext]
theorem CoInd.ext (c1 c2 : CoInd F) :
    (∀ n, c1.approx n = c2.approx n) → c1 = c2 := by
  intro hn; cases c1; cases c2; congr; ext; apply hn

/-- Folding: turn `F (CoInd F)` into `CoInd F`. -/
def CoInd.fold (x : F (CoInd F)) : CoInd F where
  approx
    | 0 => ⟨⟩
    | n + 1 => PF.map F (fun c => c.approx n) x
  is_coherent := by
    rintro ⟨⟩ ⟨⟩ <;> simp [coherent]
    split
    constructor <;> try rfl
    simp [is_coherent]

theorem CoInd.fold_approx (x : F (CoInd F)) (n : Nat) :
    (CoInd.fold F x).approx (n + 1) = PF.map F (fun c => c.approx n) x :=
  rfl

theorem coherent_eq_i (x : CoInd F) (n m : Nat) {i1 k1 i2 k2} :
    PF.unpack (x.approx (n + 1)) = .obj i1 k1 →
    PF.unpack (x.approx (m + 1)) = .obj i2 k2 →
    i1 = i2 := by
  have h := x.is_coherent (n + 1) (m + 1)
  simp [coherent] at h
  cases h
  grind

theorem coherent_eq_k (x : CoInd F) (n m : Nat) {i k1 k2 o} :
    PF.unpack (x.approx (n + 1)) = .obj i k1 →
    PF.unpack (x.approx (m + 1)) = .obj i k2 →
    coherent F (k1 o) (k2 o) := by
  intro h1 h2
  have h := x.is_coherent (n + 1) (m + 1)
  simp [coherent] at h
  cases h
  simp_all
  rcases h1 with ⟨_, _⟩
  subst_eqs
  simp [*]

/-- Unfolding: extract an `F (CoInd F)` from a `CoInd F`. -/
def CoInd.unfold (x : CoInd F) : F (CoInd F) :=
  match h1 : PF.unpack (x.approx 1) with
  | .obj i1 k1 =>
    PF.pack <| .obj i1 fun o => {
      approx n :=
        match h2 : PF.unpack (x.approx (n + 1)) with
        | .obj _ k2 => k2 (cast (congrArg _ (coherent_eq_i F x _ _ h1 h2)) o)
      is_coherent := by
        intro n m; split; split
        have := coherent_eq_i F x 0 n (by assumption) (by assumption)
        subst_eqs
        have := coherent_eq_i F x n m (by assumption) (by assumption)
        subst_eqs
        simp only [cast_eq]
        apply coherent_eq_k <;> assumption
    }

/-- `CoInd.fold` is a left inverse of `CoInd.unfold`. -/
@[simp]
theorem CoInd.fold_unfold (x : CoInd F) :
    CoInd.fold F (CoInd.unfold F x) = x := by
  ext n
  cases n with
  | zero => rfl
  | succ n =>
    simp [CoInd.fold, CoInd.unfold]
    split
    simp
    split
    have := coherent_eq_i F x 0 n (by assumption) (by assumption)
    subst_eqs
    simp
    rename_i h
    rw [← h]
    simp

/-- `CoInd.unfold` is a left inverse of `CoInd.fold`. -/
@[simp]
theorem CoInd.unfold_fold (x : F (CoInd F)) :
    CoInd.unfold F (CoInd.fold F x) = x := by
  conv => rhs; rw [← PF.unpack_pack (F := F) x]
  rcases hx : PF.unpack (F := F) x with ⟨i, k⟩ | ⟨⟨⟩⟩
  simp only [CoInd.unfold, CoInd.fold]
  split
  next h =>
    simp [hx] at h
    rcases h with ⟨rfl, _⟩
    congr 2
    funext o
    ext n
    simp only
    split
    next h2 =>
      simp [hx] at h2
      rcases h2 with ⟨rfl, h2'⟩
      cases eq_of_heq h2'
      rfl

/-- Depth-`n` approximation of `CoInd.cofix F f a`. -/
def CoInd.cofix_approx {α : Type u} (f : α → F α) (a : α) : ∀ n, CoIndN F n
  | 0 => ⟨⟩
  | n + 1 => PF.map F (fun a' => CoInd.cofix_approx f a' n) (f a)

/-- The cofixpoint of a coalgebra `f : α → F α`. -/
def CoInd.cofix {α : Type u} (f : α → F α) (a : α) : CoInd F where
  approx := CoInd.cofix_approx F f a
  is_coherent := by
    intro n m
    induction n generalizing m a with
    | zero => simp only [coherent]
    | succ n ih =>
      cases m with
      | zero => simp only [coherent]
      | succ m =>
        simp only [CoInd.cofix_approx, coherent]
        rw [PF.unpack_map]; split
        rw [PF.unpack_map]; split
        simp [*] at *
        rename_i h1 h2
        rcases h1 with ⟨_, _⟩; rcases h2 with ⟨_, _⟩
        subst_eqs
        constructor <;> try rfl
        grind

theorem CoInd.cofix_eq {α : Type u} (f : α → F α) (a : α) :
    CoInd.cofix F f a = CoInd.fold F (PF.map F (CoInd.cofix F f) (f a)) := by
  ext n
  cases n
  · rfl
  simp [CoInd.cofix, CoInd.fold, CoInd.cofix_approx]

/-- Depth-`n` approximation of primitive corecursion `CoInd.corec F f a`. -/
def CoInd.corec_approx {α : Type u} (f : α → F (α ⊕ CoInd F)) (a : α) : ∀ n, CoIndN F n
  | 0 => ⟨⟩
  | n + 1 =>
    PF.map F (fun | .inl a' => CoInd.corec_approx f a' n | .inr c => c.approx n) (f a)

/-- Primitive corecursion (apomorphism): a coalgebra step `f : α → F (α ⊕ CoInd F)`
    may either continue corecursing (`.inl a'`) or yield an already-built `CoInd F` (`.inr c`). -/
def CoInd.corec {α : Type u} (f : α → F (α ⊕ CoInd F)) (a : α) : CoInd F where
  approx := CoInd.corec_approx F f a
  is_coherent := by
    intro n m
    induction n generalizing m a with
    | zero => simp only [coherent]
    | succ n ih =>
      cases m with
      | zero => simp only [coherent]
      | succ m =>
        simp only [CoInd.corec_approx, coherent]
        rw [PF.unpack_map]; split
        rw [PF.unpack_map]; split
        simp [*] at *
        rename_i h1 h2
        rcases h1 with ⟨_, _⟩; rcases h2 with ⟨_, _⟩
        subst_eqs
        constructor <;> try rfl
        intro o
        split
        · apply ih
        · exact CoInd.is_coherent _ n m

theorem CoInd.corec_eq {α : Type u} (f : α → F (α ⊕ CoInd F)) (a : α) :
    CoInd.corec F f a = CoInd.fold F (PF.map F (Sum.elim (CoInd.corec F f) id) (f a)) := by
  ext n
  cases n
  · rfl
  simp only [CoInd.corec, CoInd.fold, CoInd.corec_approx, PF.map_map]
  congr 1
  funext x
  cases x <;> rfl

end CoInd

end LeanDev.ITree
