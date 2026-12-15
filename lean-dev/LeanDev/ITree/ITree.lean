/-
  Constructive Interaction Trees (`ITree E R`) built on `CoInd` and `Effect`.
  Adapted for Lean v4.35.0 without `PartialOrder` / `CCPO` / `partial_fixpoint`.
-/
import LeanDev.ITree.Effect
import LeanDev.ITree.CoInd

namespace LeanDev.ITree

/-- Base functor of interaction trees with effect `E`, return type `R`,
    and recursive subtree parameter `X`. -/
inductive ITreeF (E : Effect.{u}) (R : Type u) (X : Type u) : Type u where
  | ret (r : R)
  | later (next : X)
  | vis (i : E.I) (k : E.O i → X)

/-- Shape index for `ITreeF E R` as a polynomial functor. -/
inductive ITreeF.In (E : Effect.{u}) (R : Type u) : Type u where
  | ret (r : R)
  | later
  | vis (i : E.I)

instance (E : Effect.{u}) (R : Type u) : PF (ITreeF E R) where
  P := ⟨ITreeF.In E R, fun
    | .ret _ => PEmpty.{u + 1}
    | .later => PUnit.{u + 1}
    | .vis i => E.O i⟩
  unpack
    | .ret r => .obj (.ret r) PEmpty.elim
    | .later t => .obj .later (fun _ => t)
    | .vis i k => .obj (.vis i) k
  pack
    | .obj (.ret r) _ => .ret r
    | .obj .later k => .later (k ⟨⟩)
    | .obj (.vis i) k => .vis i k
    | .obj_dummy e => Empty.elim e
  unpack_pack := by
    intro α x
    cases x <;> rfl
  pack_unpack := by
    intro α x
    rcases x with ⟨i, k⟩ | ⟨⟨⟩⟩
    cases i <;> simp
    · funext y; cases y

section ITreeMap

variable {E : Effect.{u}} {R : Type u}

@[simp]
theorem ITreeF.map_ret {α β : Type u} (f : α → β) (r : R) :
    PF.map (ITreeF E R) f (.ret r) = .ret r := rfl

@[simp]
theorem ITreeF.map_later {α β : Type u} (f : α → β) (x : α) :
    PF.map (ITreeF E R) f (.later x) = .later (f x) := rfl

@[simp]
theorem ITreeF.map_vis {α β : Type u} (f : α → β) (i : E.I) (k : E.O i → α) :
    PF.map (ITreeF E R) f (.vis i k) = .vis i (fun o => f (k o)) := rfl

end ITreeMap

/-- Interaction tree with effect signature `E` and result type `R`. -/
abbrev ITree (E : Effect.{u}) (R : Type u) : Type u := CoInd (ITreeF E R)

/-- Depth-`n` approximation of `ITree E R`. -/
abbrev ITreeN (E : Effect.{u}) (R : Type u) (n : Nat) : Type u := CoIndN (ITreeF E R) n

section Constructors

variable {E : Effect.{u}} {R : Type u}

def ITree.fold (t : ITreeF E R (ITree E R)) : ITree E R := CoInd.fold _ t
def ITree.unfold (t : ITree E R) : ITreeF E R (ITree E R) := CoInd.unfold _ t
def ITree.ret (r : R) : ITree E R := ITree.fold (.ret r)
def ITree.later (t : ITree E R) : ITree E R := ITree.fold (.later t)
def ITree.vis (i : E.I) (k : E.O i → ITree E R) : ITree E R := ITree.fold (.vis i k)

@[simp]
theorem unfold_ret (r : R) :
    ITree.unfold (ITree.ret (E := E) r) = ITreeF.ret r := by
  simp [ITree.ret, ITree.fold, ITree.unfold]

@[simp]
theorem unfold_later (t : ITree E R) :
    ITree.unfold (ITree.later t) = ITreeF.later t := by
  simp [ITree.later, ITree.fold, ITree.unfold]

@[simp]
theorem unfold_vis (i : E.I) (k : E.O i → ITree E R) :
    ITree.unfold (ITree.vis i k) = ITreeF.vis i k := by
  simp [ITree.vis, ITree.fold, ITree.unfold]

@[simp]
theorem fold_ret (r : R) :
    ITree.fold (ITreeF.ret (E := E) r) = ITree.ret r := rfl

@[simp]
theorem fold_later (t : ITree E R) :
    ITree.fold (ITreeF.later t) = ITree.later t := rfl

@[simp]
theorem fold_vis (i : E.I) (k : E.O i → ITree E R) :
    ITree.fold (ITreeF.vis i k) = ITree.vis i k := rfl

@[simp]
theorem ITree.fold_unfold (t : ITree E R) :
    ITree.fold (ITree.unfold t) = t := by
  simp [ITree.fold, ITree.unfold]

@[simp]
theorem ITree.unfold_fold (t : ITreeF E R (ITree E R)) :
    ITree.unfold (ITree.fold t) = t := by
  simp [ITree.fold, ITree.unfold]

@[simp]
theorem ret_approx_succ (r : R) (n : Nat) :
    (ITree.ret (E := E) r).approx (n + 1) = ITreeF.ret r := rfl

@[simp]
theorem later_approx_succ (t : ITree E R) (n : Nat) :
    (ITree.later t).approx (n + 1) = ITreeF.later (t.approx n) := rfl

@[simp]
theorem vis_approx_succ (i : E.I) (k : E.O i → ITree E R) (n : Nat) :
    (ITree.vis i k).approx (n + 1) = ITreeF.vis i (fun o => (k o).approx n) := rfl

theorem ITree.fold_injective :
    Function.Injective (ITree.fold (E := E) (R := R)) := by
  intro a b h
  have := congrArg (ITree.unfold (E := E) (R := R)) h
  simpa [ITree.fold, ITree.unfold] using this

@[simp]
theorem ret_inj {x y : R} :
    (ITree.ret (E := E) x = ITree.ret y) ↔ x = y := by
  constructor
  · intro h
    have hu := congrArg ITree.unfold h
    simp only [unfold_ret, ITreeF.ret.injEq] at hu
    exact hu
  · intro h; subst h; rfl

@[simp]
theorem later_inj {t₁ t₂ : ITree E R} :
    (ITree.later t₁ = ITree.later t₂) ↔ t₁ = t₂ := by
  constructor
  · intro h
    have hu := congrArg ITree.unfold h
    simp only [unfold_later, ITreeF.later.injEq] at hu
    exact hu
  · intro h; subst h; rfl

theorem vis_inj {i i' : E.I} {k : E.O i → ITree E R} {k' : E.O i' → ITree E R}
    (hEq : ITree.vis i k = ITree.vis i' k') : i = i' ∧ HEq k k' := by
  have hUnfold := congrArg ITree.unfold hEq
  simp only [unfold_vis] at hUnfold
  injection hUnfold with hEffect hCont
  exact ⟨hEffect, hCont⟩

@[simp] theorem not_ret_later {r : R} {t : ITree E R} :
    ITree.ret r ≠ ITree.later t := by
  intro h; have hu := congrArg ITree.unfold h; simp at hu

@[simp] theorem not_ret_vis {r : R} {i : E.I} {k : E.O i → ITree E R} :
    ITree.ret r ≠ ITree.vis i k := by
  intro h; have hu := congrArg ITree.unfold h; simp at hu

@[simp] theorem not_later_vis {t : ITree E R} {i : E.I} {k : E.O i → ITree E R} :
    ITree.later t ≠ ITree.vis i k := by
  intro h; have hu := congrArg ITree.unfold h; simp at hu

end Constructors

section Bind

variable {E : Effect.{u}}

def ITree.bindStep {R S : Type u} (k : R → ITree E S) (t : ITree E R) :
    ITreeF E S (ITree E R ⊕ ITree E S) :=
  match t.unfold with
  | .ret r =>
    match (k r).unfold with
    | .ret s    => .ret s
    | .later t' => .later (.inr t')
    | .vis i k' => .vis i (fun o => .inr (k' o))
  | .later t' => .later (.inl t')
  | .vis i k' => .vis i (fun o => .inl (k' o))

def ITree.bind {R S : Type u} (t : ITree E R) (k : R → ITree E S) : ITree E S :=
  CoInd.corec (ITreeF E S) (ITree.bindStep k) t

@[simp]
theorem bind_ret {R S : Type u} (r : R) (k : R → ITree E S) :
    ITree.bind (ITree.ret r) k = k r := by
  rw [ITree.bind, CoInd.corec_eq]
  simp only [ITree.bindStep, unfold_ret]
  conv => rhs; rw [← ITree.fold_unfold (k r)]
  cases (k r).unfold <;> rfl

@[simp]
theorem bind_later {R S : Type u} (t : ITree E R) (k : R → ITree E S) :
    ITree.bind (ITree.later t) k = ITree.later (ITree.bind t k) := by
  rw [ITree.bind, CoInd.corec_eq]
  simp only [ITree.bindStep, unfold_later]
  rfl

@[simp]
theorem bind_vis {R S : Type u} (i : E.I) (k' : E.O i → ITree E R) (k : R → ITree E S) :
    ITree.bind (ITree.vis i k') k = ITree.vis i (fun o => ITree.bind (k' o) k) := by
  rw [ITree.bind, CoInd.corec_eq]
  simp only [ITree.bindStep, unfold_vis]
  rfl

@[simp]
theorem bind_ret_right {R : Type u} (t : ITree E R) :
    ITree.bind t ITree.ret = t := by
  ext n
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [← ITree.fold_unfold t]
    cases t.unfold with
    | ret r => simp [bind_ret]
    | later t' => simp [bind_later, later_approx_succ, ih]
    | vis i k' => simp [bind_vis, vis_approx_succ, ih]

@[simp]
theorem bind_assoc {R S T : Type u} (t : ITree E R) (f : R → ITree E S) (g : S → ITree E T) :
    ITree.bind (ITree.bind t f) g = ITree.bind t (fun r => ITree.bind (f r) g) := by
  ext n
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [← ITree.fold_unfold t]
    cases t.unfold with
    | ret r => simp [bind_ret]
    | later t' => simp [bind_later, later_approx_succ, ih]
    | vis i k' => simp [bind_vis, vis_approx_succ, ih]

end Bind

section MonadInstance

instance {E : Effect.{u}} : Monad (ITree.{u} E) where
  pure := ITree.ret
  bind := ITree.bind

@[simp]
theorem pure_eq_ret {E : Effect.{u}} {R : Type u} (r : R) :
    (pure r : ITree E R) = ITree.ret r := rfl

@[simp]
theorem bind_eq_bind {E : Effect.{u}} {R S : Type u} (t : ITree E R) (k : R → ITree E S) :
    (t >>= k) = ITree.bind t k := rfl

instance {E : Effect.{u}} : LawfulMonad (ITree.{u} E) := LawfulMonad.mk' (ITree.{u} E)
  (id_map := by
    intro α t
    change ITree.bind t (fun x => ITree.ret (id x)) = t
    exact bind_ret_right t)
  (pure_bind := by
    intro α β x f
    exact bind_ret x f)
  (bind_assoc := by
    intro α β γ t f g
    exact bind_assoc t f g)

end MonadInstance

section Effects

def ITree.trigger {E₁ E₂ : Effect.{u}} [sub : E₁ -< E₂] (i : E₁.I) : ITree E₂ (E₁.O i) :=
  let ⟨i₂, f⟩ := sub.map i
  .vis i₂ (fun o => .ret (f o))

def ITree.unwind {E : Effect.{u}} [sub : BaseE -< E] {R : Type u} : ITree E R :=
  let ⟨i, f⟩ := sub.map BaseE.I.unwind
  .vis i (fun o => PEmpty.elim (f o))

def ITree.abort {E : Effect.{u}} [sub : BaseE -< E] {R : Type u} : ITree E R :=
  let ⟨i, f⟩ := sub.map BaseE.I.abort
  .vis i (fun o => PEmpty.elim (f o))

def ITree.ub {E : Effect.{u}} [sub : BaseE -< E] {R : Type u} : ITree E R :=
  let ⟨i, f⟩ := sub.map BaseE.I.ub
  .vis i (fun o => PEmpty.elim (f o))

@[simp]
theorem bind_unwind {E : Effect.{u}} [sub : BaseE -< E] {R S : Type u} (k : R → ITree E S) :
    ITree.bind (ITree.unwind (E := E) (R := R)) k = ITree.unwind := by
  dsimp [ITree.unwind]
  rw [bind_vis]
  congr 1
  funext o
  exact PEmpty.elim ((sub.map BaseE.I.unwind).2 o)

@[simp]
theorem bind_abort {E : Effect.{u}} [sub : BaseE -< E] {R S : Type u} (k : R → ITree E S) :
    ITree.bind (ITree.abort (E := E) (R := R)) k = ITree.abort := by
  dsimp [ITree.abort]
  rw [bind_vis]
  congr 1
  funext o
  exact PEmpty.elim ((sub.map BaseE.I.abort).2 o)

@[simp]
theorem bind_ub {E : Effect.{u}} [sub : BaseE -< E] {R S : Type u} (k : R → ITree E S) :
    ITree.bind (ITree.ub (E := E) (R := R)) k = ITree.ub := by
  dsimp [ITree.ub]
  rw [bind_vis]
  congr 1
  funext o
  exact PEmpty.elim ((sub.map BaseE.I.ub).2 o)

theorem unwind_sumE {E : Effect.{u}} {R : Type u} :
    (ITree.unwind : ITree (BaseE ⊕ₑ E) R) =
      ITree.vis (E := BaseE ⊕ₑ E) (Sum.inl BaseE.I.unwind) PEmpty.elim := rfl

theorem abort_sumE {E : Effect.{u}} {R : Type u} :
    (ITree.abort : ITree (BaseE ⊕ₑ E) R) =
      ITree.vis (E := BaseE ⊕ₑ E) (Sum.inl BaseE.I.abort) PEmpty.elim := rfl

theorem ub_sumE {E : Effect.{u}} {R : Type u} :
    (ITree.ub : ITree (BaseE ⊕ₑ E) R) =
      ITree.vis (E := BaseE ⊕ₑ E) (Sum.inl BaseE.I.ub) PEmpty.elim := rfl

def ITree.spin {E : Effect.{u}} {R : Type u} : ITree E R :=
  CoInd.cofix (ITreeF E R) (fun _ : PUnit.{u + 1} => .later ⟨⟩) ⟨⟩

theorem spin_unfold {E : Effect.{u}} {R : Type u} :
    (ITree.spin : ITree E R) = ITree.later ITree.spin := by
  conv => lhs; unfold ITree.spin; rw [CoInd.cofix_eq]
  rfl

def ITree.translateStep {E₁ E₂ : Effect.{u}} (h : E₁ -< E₂) {R : Type u}
    (t : ITree E₁ R) : ITreeF E₂ R (ITree E₁ R) :=
  match t.unfold with
  | .ret r => .ret r
  | .later t' => .later t'
  | .vis i k =>
    let ⟨i₂, f⟩ := h.map i
    .vis i₂ (fun o => k (f o))

def ITree.translate {E₁ E₂ : Effect.{u}} (h : E₁ -< E₂) {R : Type u} :
    ITree E₁ R → ITree E₂ R :=
  CoInd.cofix (ITreeF E₂ R) (ITree.translateStep h)

@[simp]
theorem translate_ret {E₁ E₂ : Effect.{u}} (h : E₁ -< E₂) {R : Type u} (r : R) :
    ITree.translate h (ITree.ret r : ITree E₁ R) = ITree.ret r := by
  rw [ITree.translate, CoInd.cofix_eq]
  simp only [ITree.translateStep, unfold_ret]
  rfl

@[simp]
theorem translate_later {E₁ E₂ : Effect.{u}} (h : E₁ -< E₂) {R : Type u} (t : ITree E₁ R) :
    ITree.translate h (ITree.later t) = ITree.later (ITree.translate h t) := by
  rw [ITree.translate, CoInd.cofix_eq]
  simp only [ITree.translateStep, unfold_later]
  rfl

@[simp]
theorem translate_vis {E₁ E₂ : Effect.{u}} (h : E₁ -< E₂) {R : Type u}
    (i : E₁.I) (k : E₁.O i → ITree E₁ R) :
    ITree.translate h (ITree.vis i k) =
      let ⟨i₂, f⟩ := h.map i
      ITree.vis i₂ (fun o => ITree.translate h (k (f o))) := by
  rw [ITree.translate, CoInd.cofix_eq]
  simp only [ITree.translateStep, unfold_vis]
  rfl

@[simp]
theorem translate_bind {E₁ E₂ : Effect.{u}} (h : E₁ -< E₂) {R S : Type u}
    (t : ITree E₁ R) (k : R → ITree E₁ S) :
    ITree.translate h (ITree.bind t k) =
      ITree.bind (ITree.translate h t) (fun r => ITree.translate h (k r)) := by
  ext n
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [← ITree.fold_unfold t]
    cases t.unfold with
    | ret r => simp [bind_ret, translate_ret]
    | later t' => simp [translate_later, bind_later, later_approx_succ, ih]
    | vis i k' => simp [translate_vis, bind_vis, vis_approx_succ, ih]

private theorem translate_base_op (b : BaseE.I.{u}) {E₁ E₂ : Effect.{u}}
    [sub₁ : BaseE -< E₁] [sub₂ : BaseE -< E₂] (h : E₁ -< E₂) {R : Type u}
    (hmap : (h.map (sub₁.map b).1).1 = (sub₂.map b).1) :
    ITree.translate h
        (let ⟨i, f⟩ := sub₁.map b; ITree.vis i (fun o => PEmpty.elim (f o)) : ITree E₁ R) =
      (let ⟨i, f⟩ := sub₂.map b; ITree.vis i (fun o => PEmpty.elim (f o)) : ITree E₂ R) := by
  rcases h1 : sub₁.map b with ⟨i₁, f₁⟩
  rcases h2 : sub₂.map b with ⟨i₂', f₂'⟩
  dsimp only
  rw [translate_vis]
  rcases h3 : h.map i₁ with ⟨i₂, f₂⟩
  dsimp only
  have hi : i₂ = i₂' := by
    rw [h1] at hmap
    dsimp only at hmap
    rw [h3, h2] at hmap
    exact hmap
  subst hi
  congr 1
  funext o
  exact PEmpty.elim (f₁ (f₂ o))

theorem translate_unwind_of_map {E₁ E₂ : Effect.{u}} [sub₁ : BaseE -< E₁] [sub₂ : BaseE -< E₂]
    (h : E₁ -< E₂) {R : Type u}
    (hmap : (h.map (sub₁.map BaseE.I.unwind).1).1 = (sub₂.map BaseE.I.unwind).1 := by rfl) :
    ITree.translate h (ITree.unwind : ITree E₁ R) = (ITree.unwind : ITree E₂ R) :=
  translate_base_op BaseE.I.unwind h hmap

theorem translate_abort_of_map {E₁ E₂ : Effect.{u}} [sub₁ : BaseE -< E₁] [sub₂ : BaseE -< E₂]
    (h : E₁ -< E₂) {R : Type u}
    (hmap : (h.map (sub₁.map BaseE.I.abort).1).1 = (sub₂.map BaseE.I.abort).1 := by rfl) :
    ITree.translate h (ITree.abort : ITree E₁ R) = (ITree.abort : ITree E₂ R) :=
  translate_base_op BaseE.I.abort h hmap

theorem translate_ub_of_map {E₁ E₂ : Effect.{u}} [sub₁ : BaseE -< E₁] [sub₂ : BaseE -< E₂]
    (h : E₁ -< E₂) {R : Type u}
    (hmap : (h.map (sub₁.map BaseE.I.ub).1).1 = (sub₂.map BaseE.I.ub).1 := by rfl) :
    ITree.translate h (ITree.ub : ITree E₁ R) = (ITree.ub : ITree E₂ R) :=
  translate_base_op BaseE.I.ub h hmap

@[simp]
theorem translate_unwind {E E₂ : Effect.{u}} [subB : BaseE -< E₂] [subE : E -< E₂] {R : Type u} :
    ITree.translate (@instSubeffectSum BaseE E E₂ subB subE)
      (ITree.unwind : ITree (BaseE ⊕ₑ E) R) = (ITree.unwind : ITree E₂ R) :=
  translate_base_op BaseE.I.unwind _ rfl

@[simp]
theorem translate_abort {E E₂ : Effect.{u}} [subB : BaseE -< E₂] [subE : E -< E₂] {R : Type u} :
    ITree.translate (@instSubeffectSum BaseE E E₂ subB subE)
      (ITree.abort : ITree (BaseE ⊕ₑ E) R) = (ITree.abort : ITree E₂ R) :=
  translate_base_op BaseE.I.abort _ rfl

@[simp]
theorem translate_ub {E E₂ : Effect.{u}} [subB : BaseE -< E₂] [subE : E -< E₂] {R : Type u} :
    ITree.translate (@instSubeffectSum BaseE E E₂ subB subE)
      (ITree.ub : ITree (BaseE ⊕ₑ E) R) = (ITree.ub : ITree E₂ R) :=
  translate_base_op BaseE.I.ub _ rfl

@[simp]
theorem translate_unwind_base {E₂ : Effect.{u}} (h : BaseE -< E₂) {R : Type u} :
    ITree.translate h (ITree.unwind : ITree BaseE R) = @ITree.unwind E₂ h R :=
  @translate_base_op BaseE.I.unwind BaseE E₂ instSubeffectRefl h h R rfl

@[simp]
theorem translate_abort_base {E₂ : Effect.{u}} (h : BaseE -< E₂) {R : Type u} :
    ITree.translate h (ITree.abort : ITree BaseE R) = @ITree.abort E₂ h R :=
  @translate_base_op BaseE.I.abort BaseE E₂ instSubeffectRefl h h R rfl

@[simp]
theorem translate_ub_base {E₂ : Effect.{u}} (h : BaseE -< E₂) {R : Type u} :
    ITree.translate h (ITree.ub : ITree BaseE R) = @ITree.ub E₂ h R :=
  @translate_base_op BaseE.I.ub BaseE E₂ instSubeffectRefl h h R rfl

@[simp]
theorem translate_unwind_refl {E : Effect.{u}} [sub : BaseE -< E] {R : Type u} :
    ITree.translate (@instSubeffectRefl E) (ITree.unwind : ITree E R) = ITree.unwind :=
  translate_base_op BaseE.I.unwind _ rfl

@[simp]
theorem translate_abort_refl {E : Effect.{u}} [sub : BaseE -< E] {R : Type u} :
    ITree.translate (@instSubeffectRefl E) (ITree.abort : ITree E R) = ITree.abort :=
  translate_base_op BaseE.I.abort _ rfl

@[simp]
theorem translate_ub_refl {E : Effect.{u}} [sub : BaseE -< E] {R : Type u} :
    ITree.translate (@instSubeffectRefl E) (ITree.ub : ITree E R) = ITree.ub :=
  translate_base_op BaseE.I.ub _ rfl

@[simp]
theorem translate_unwind_inl {E₁ E' : Effect.{u}} [sub : BaseE -< E₁] {R : Type u} :
    ITree.translate (@instSubeffectInl E₁ E₁ E' instSubeffectRefl) (ITree.unwind : ITree E₁ R) =
      @ITree.unwind (E₁ ⊕ₑ E') (@instSubeffectInl BaseE E₁ E' sub) R :=
  @translate_base_op BaseE.I.unwind E₁ (E₁ ⊕ₑ E') sub (@instSubeffectInl BaseE E₁ E' sub) _ R rfl

@[simp]
theorem translate_abort_inl {E₁ E' : Effect.{u}} [sub : BaseE -< E₁] {R : Type u} :
    ITree.translate (@instSubeffectInl E₁ E₁ E' instSubeffectRefl) (ITree.abort : ITree E₁ R) =
      @ITree.abort (E₁ ⊕ₑ E') (@instSubeffectInl BaseE E₁ E' sub) R :=
  @translate_base_op BaseE.I.abort E₁ (E₁ ⊕ₑ E') sub (@instSubeffectInl BaseE E₁ E' sub) _ R rfl

@[simp]
theorem translate_ub_inl {E₁ E' : Effect.{u}} [sub : BaseE -< E₁] {R : Type u} :
    ITree.translate (@instSubeffectInl E₁ E₁ E' instSubeffectRefl) (ITree.ub : ITree E₁ R) =
      @ITree.ub (E₁ ⊕ₑ E') (@instSubeffectInl BaseE E₁ E' sub) R :=
  @translate_base_op BaseE.I.ub E₁ (E₁ ⊕ₑ E') sub (@instSubeffectInl BaseE E₁ E' sub) _ R rfl

@[simp]
theorem translate_unwind_inr {E₁ E' : Effect.{u}} [sub : BaseE -< E₁] {R : Type u} :
    ITree.translate (@instSubeffectInr E₁ E₁ E' instSubeffectRefl) (ITree.unwind : ITree E₁ R) =
      @ITree.unwind (E' ⊕ₑ E₁) (@instSubeffectInr BaseE E₁ E' sub) R :=
  @translate_base_op BaseE.I.unwind E₁ (E' ⊕ₑ E₁) sub (@instSubeffectInr BaseE E₁ E' sub) _ R rfl

@[simp]
theorem translate_abort_inr {E₁ E' : Effect.{u}} [sub : BaseE -< E₁] {R : Type u} :
    ITree.translate (@instSubeffectInr E₁ E₁ E' instSubeffectRefl) (ITree.abort : ITree E₁ R) =
      @ITree.abort (E' ⊕ₑ E₁) (@instSubeffectInr BaseE E₁ E' sub) R :=
  @translate_base_op BaseE.I.abort E₁ (E' ⊕ₑ E₁) sub (@instSubeffectInr BaseE E₁ E' sub) _ R rfl

@[simp]
theorem translate_ub_inr {E₁ E' : Effect.{u}} [sub : BaseE -< E₁] {R : Type u} :
    ITree.translate (@instSubeffectInr E₁ E₁ E' instSubeffectRefl) (ITree.ub : ITree E₁ R) =
      @ITree.ub (E' ⊕ₑ E₁) (@instSubeffectInr BaseE E₁ E' sub) R :=
  @translate_base_op BaseE.I.ub E₁ (E' ⊕ₑ E₁) sub (@instSubeffectInr BaseE E₁ E' sub) _ R rfl

/-- One-step coalgebra for catching `BaseE.I.unwind` into `.inr ()` while passing `.abort`, `.ub`,
    and external effects `E` through untouched. -/
def ITree.catchUnwindStep {E : Effect.{u}} {R : Type u}
    (t : ITree (BaseE.{u} ⊕ₑ E) R) :
    ITreeF (BaseE.{u} ⊕ₑ E) (R ⊕ PUnit.{u + 1}) (ITree (BaseE.{u} ⊕ₑ E) R) :=
  match t.unfold with
  | .ret r => .ret (.inl r)
  | .later t' => .later t'
  | .vis (.inl .unwind) _ => .ret (.inr PUnit.unit)
  | .vis (.inl .abort) _ => .vis (.inl .abort) PEmpty.elim
  | .vis (.inl .ub) _ => .vis (.inl .ub) PEmpty.elim
  | .vis (.inr e) k => .vis (.inr e) k

/-- Coinductive `UnwindE` handler: maps `.ret r ↦ .ret (.inl r)` and `.unwind ↦ .ret (.inr ⟨⟩)`,
    while leaving `.abort`, `.ub`, `.later`, and `E` effects intact. -/
def ITree.catchUnwind {E : Effect.{u}} {R : Type u} :
    ITree (BaseE.{u} ⊕ₑ E) R → ITree (BaseE.{u} ⊕ₑ E) (R ⊕ PUnit.{u + 1}) :=
  CoInd.cofix (ITreeF (BaseE.{u} ⊕ₑ E) (R ⊕ PUnit.{u + 1})) ITree.catchUnwindStep

@[simp]
theorem catchUnwind_ret {E : Effect.{u}} {R : Type u} (r : R) :
    (ITree.ret r : ITree (BaseE.{u} ⊕ₑ E) R).catchUnwind = ITree.ret (.inl r) := by
  dsimp [ITree.catchUnwind]
  rw [CoInd.cofix_eq]
  simp only [ITree.catchUnwindStep, unfold_ret, ITreeF.map_ret]
  rfl

@[simp]
theorem catchUnwind_later {E : Effect.{u}} {R : Type u} (t : ITree (BaseE.{u} ⊕ₑ E) R) :
    (ITree.later t).catchUnwind = ITree.later t.catchUnwind := by
  dsimp [ITree.catchUnwind]
  rw [CoInd.cofix_eq]
  simp only [ITree.catchUnwindStep, unfold_later, ITreeF.map_later]
  rfl

@[simp]
theorem catchUnwind_vis_unwind {E : Effect.{u}} {R : Type u}
    (k : (BaseE.{u} ⊕ₑ E).O (.inl .unwind) → ITree (BaseE.{u} ⊕ₑ E) R) :
    (ITree.vis (E := BaseE.{u} ⊕ₑ E) (.inl .unwind) k).catchUnwind = ITree.ret (.inr PUnit.unit) := by
  dsimp [ITree.catchUnwind]
  rw [CoInd.cofix_eq]
  dsimp only [ITree.catchUnwindStep]
  erw [unfold_vis]
  rfl

@[simp]
theorem catchUnwind_unwind {E : Effect.{u}} {R : Type u} :
    (ITree.unwind : ITree (BaseE.{u} ⊕ₑ E) R).catchUnwind = ITree.ret (.inr PUnit.unit) := by
  rw [unwind_sumE]
  exact catchUnwind_vis_unwind PEmpty.elim

@[simp]
theorem catchUnwind_vis_abort {E : Effect.{u}} {R : Type u}
    (k : (BaseE.{u} ⊕ₑ E).O (.inl .abort) → ITree (BaseE.{u} ⊕ₑ E) R) :
    (ITree.vis (E := BaseE.{u} ⊕ₑ E) (.inl .abort) k).catchUnwind = ITree.abort := by
  dsimp [ITree.catchUnwind]
  rw [CoInd.cofix_eq]
  dsimp only [ITree.catchUnwindStep]
  erw [unfold_vis]
  rw [abort_sumE]
  exact congrArg (ITree.vis (E := BaseE.{u} ⊕ₑ E) (Sum.inl BaseE.I.abort))
    (funext fun o => PEmpty.elim o)

@[simp]
theorem catchUnwind_abort {E : Effect.{u}} {R : Type u} :
    (ITree.abort : ITree (BaseE.{u} ⊕ₑ E) R).catchUnwind = ITree.abort := by
  rw [abort_sumE]
  exact catchUnwind_vis_abort PEmpty.elim

@[simp]
theorem catchUnwind_vis_ub {E : Effect.{u}} {R : Type u}
    (k : (BaseE.{u} ⊕ₑ E).O (.inl .ub) → ITree (BaseE.{u} ⊕ₑ E) R) :
    (ITree.vis (E := BaseE.{u} ⊕ₑ E) (.inl .ub) k).catchUnwind = ITree.ub := by
  dsimp [ITree.catchUnwind]
  rw [CoInd.cofix_eq]
  dsimp only [ITree.catchUnwindStep]
  erw [unfold_vis]
  rw [ub_sumE]
  exact congrArg (ITree.vis (E := BaseE.{u} ⊕ₑ E) (Sum.inl BaseE.I.ub))
    (funext fun o => PEmpty.elim o)

@[simp]
theorem catchUnwind_ub {E : Effect.{u}} {R : Type u} :
    (ITree.ub : ITree (BaseE.{u} ⊕ₑ E) R).catchUnwind = ITree.ub := by
  rw [ub_sumE]
  exact catchUnwind_vis_ub PEmpty.elim

@[simp]
theorem catchUnwind_vis_inr {E : Effect.{u}} {R : Type u}
    (e : E.I) (k : E.O e → ITree (BaseE.{u} ⊕ₑ E) R) :
    (ITree.vis (E := BaseE.{u} ⊕ₑ E) (.inr e) k).catchUnwind =
      ITree.vis (E := BaseE.{u} ⊕ₑ E) (.inr e) (fun o => (k o).catchUnwind) := by
  dsimp [ITree.catchUnwind]
  rw [CoInd.cofix_eq]
  dsimp only [ITree.catchUnwindStep]
  erw [unfold_vis]
  rfl

end Effects

section Loops

def ITree.loopStep {E : Effect.{u}} {A B : Type u} (body : A → ITree E (A ⊕ B))
    (t : ITree E (A ⊕ B)) : ITreeF E B (ITree E (A ⊕ B)) :=
  match t.unfold with
  | .ret (.inl a') => .later (body a')
  | .ret (.inr b) => .ret b
  | .later t' => .later t'
  | .vis i k => .vis i k

def ITree.loopAux {E : Effect.{u}} {A B : Type u} (body : A → ITree E (A ⊕ B)) :
    ITree E (A ⊕ B) → ITree E B :=
  CoInd.cofix (ITreeF E B) (ITree.loopStep body)

def ITree.loop {E : Effect.{u}} {A B : Type u} (body : A → ITree E (A ⊕ B))
    (init : A) : ITree E B :=
  ITree.loopAux body (body init)

@[simp]
theorem loopAux_ret_inl {E : Effect.{u}} {A B : Type u}
    (body : A → ITree E (A ⊕ B)) (a' : A) :
    ITree.loopAux body (ITree.ret (.inl a')) = ITree.later (ITree.loop body a') := by
  rw [ITree.loopAux, CoInd.cofix_eq]
  simp only [ITree.loopStep, unfold_ret, ITreeF.map_later]
  rfl

@[simp]
theorem loopAux_ret_inr {E : Effect.{u}} {A B : Type u}
    (body : A → ITree E (A ⊕ B)) (b : B) :
    ITree.loopAux body (ITree.ret (.inr b)) = ITree.ret b := by
  rw [ITree.loopAux, CoInd.cofix_eq]
  simp only [ITree.loopStep, unfold_ret, ITreeF.map_ret]
  rfl

@[simp]
theorem loopAux_later {E : Effect.{u}} {A B : Type u}
    (body : A → ITree E (A ⊕ B)) (t : ITree E (A ⊕ B)) :
    ITree.loopAux body (ITree.later t) = ITree.later (ITree.loopAux body t) := by
  rw [ITree.loopAux, CoInd.cofix_eq]
  simp only [ITree.loopStep, unfold_later, ITreeF.map_later]
  rfl

@[simp]
theorem loopAux_vis {E : Effect.{u}} {A B : Type u}
    (body : A → ITree E (A ⊕ B)) (i : E.I) (k : E.O i → ITree E (A ⊕ B)) :
    ITree.loopAux body (ITree.vis i k) = ITree.vis i (fun o => ITree.loopAux body (k o)) := by
  rw [ITree.loopAux, CoInd.cofix_eq]
  simp only [ITree.loopStep, unfold_vis, ITreeF.map_vis]
  rfl

theorem loopAux_eq_bind {E : Effect.{u}} {A B : Type u}
    (body : A → ITree E (A ⊕ B)) (t : ITree E (A ⊕ B)) :
    ITree.loopAux body t =
      ITree.bind t (fun | .inl a' => .later (ITree.loop body a') | .inr b => .ret b) := by
  ext n
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [← ITree.fold_unfold t]
    cases t.unfold with
    | ret r => cases r <;> simp
    | later t' => simp [later_approx_succ, ih]
    | vis i k => simp [vis_approx_succ, ih]

theorem loop_unfold {E : Effect.{u}} {A B : Type u}
    (body : A → ITree E (A ⊕ B)) (a : A) :
    ITree.loop body a =
      ITree.bind (body a) (fun | .inl a' => .later (ITree.loop body a') | .inr b => .ret b) :=
  loopAux_eq_bind body (body a)

end Loops

section MutualRecursion

def CallE (F : Type u) (Args : F → Type u) (Ret : F → Type u) : Effect.{u} :=
  ⟨Sigma Args, fun p => Ret p.1⟩

def ITree.call {F : Type u} {Args Ret : F → Type u} {E : Effect.{u}}
    (fn : F) (x : Args fn) : ITree (CallE F Args Ret ⊕ₑ E) (Ret fn) :=
  .vis (Sum.inl ⟨fn, x⟩) ITree.ret

def ITree.mrecStep {F : Type u} {Args Ret : F → Type u} {E : Effect.{u}}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {R : Type u} (t : ITree (CallE F Args Ret ⊕ₑ E) R) :
    ITreeF E R (ITree (CallE F Args Ret ⊕ₑ E) R) :=
  match t.unfold with
  | .ret r => .ret r
  | .later t' => .later t'
  | .vis i k =>
    match i, k with
    | .inl ⟨fn, x⟩, k => .later (ITree.bind (D fn x) k)
    | .inr i, k => .vis i k

def ITree.mrec {F : Type u} {Args Ret : F → Type u} {E : Effect.{u}}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {R : Type u} : ITree (CallE F Args Ret ⊕ₑ E) R → ITree E R :=
  CoInd.cofix (ITreeF E R) (ITree.mrecStep D)

@[simp]
theorem mrec_ret {F : Type u} {Args Ret : F → Type u} {E : Effect.{u}}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {R : Type u} (r : R) :
    ITree.mrec D (ITree.ret r) = ITree.ret r := by
  rw [ITree.mrec, CoInd.cofix_eq]
  simp only [ITree.mrecStep, unfold_ret, ITreeF.map_ret]
  rfl

@[simp]
theorem mrec_later {F : Type u} {Args Ret : F → Type u} {E : Effect.{u}}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {R : Type u} (t : ITree (CallE F Args Ret ⊕ₑ E) R) :
    ITree.mrec D (ITree.later t) = ITree.later (ITree.mrec D t) := by
  rw [ITree.mrec, CoInd.cofix_eq]
  simp only [ITree.mrecStep, unfold_later, ITreeF.map_later]
  rfl

@[simp]
theorem mrec_vis_inl {F : Type u} {Args Ret : F → Type u} {E : Effect.{u}}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {R : Type u} (fn : F) (x : Args fn) (k : Ret fn → ITree (CallE F Args Ret ⊕ₑ E) R) :
    ITree.mrec D (ITree.vis (Sum.inl ⟨fn, x⟩) k) =
      ITree.later (ITree.mrec D (ITree.bind (D fn x) k)) := by
  rw [ITree.mrec, CoInd.cofix_eq]
  rfl

@[simp]
theorem mrec_call {F : Type u} {Args Ret : F → Type u} {E : Effect.{u}}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    (fn : F) (x : Args fn) :
    ITree.mrec D (ITree.call fn x) = ITree.later (ITree.mrec D (D fn x)) := by
  rw [ITree.mrec, CoInd.cofix_eq]
  have hstep : ITree.mrecStep D (ITree.call fn x) = .later (ITree.bind (D fn x) ITree.ret) := by
    dsimp [ITree.mrecStep, ITree.call]
    erw [unfold_vis]
    rfl
  rw [hstep]
  simp only [ITreeF.map_later, bind_ret_right]
  rfl

@[simp]
theorem mrec_vis_inr {F : Type u} {Args Ret : F → Type u} {E : Effect.{u}}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {R : Type u} (i : E.I) (k : E.O i → ITree (CallE F Args Ret ⊕ₑ E) R) :
    ITree.mrec D (ITree.vis (Sum.inr i) k) =
      ITree.vis i (fun o => ITree.mrec D (k o)) := by
  rw [ITree.mrec, CoInd.cofix_eq]
  rfl

@[simp]
theorem mrec_unwind {F : Type u} {Args Ret : F → Type u} {E : Effect.{u}} [sub : BaseE -< E]
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {R : Type u} :
    ITree.mrec D (ITree.unwind : ITree (CallE F Args Ret ⊕ₑ E) R) = ITree.unwind := by
  have hu : (ITree.unwind : ITree (CallE F Args Ret ⊕ₑ E) R) =
      ITree.vis (Sum.inr (sub.map BaseE.I.unwind).1)
        (fun o => PEmpty.elim ((sub.map BaseE.I.unwind).2 o)) := rfl
  erw [hu, mrec_vis_inr]
  dsimp [ITree.unwind]
  congr 1
  funext o
  exact PEmpty.elim ((sub.map BaseE.I.unwind).2 o)

@[simp]
theorem mrec_abort {F : Type u} {Args Ret : F → Type u} {E : Effect.{u}} [sub : BaseE -< E]
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {R : Type u} :
    ITree.mrec D (ITree.abort : ITree (CallE F Args Ret ⊕ₑ E) R) = ITree.abort := by
  have ha : (ITree.abort : ITree (CallE F Args Ret ⊕ₑ E) R) =
      ITree.vis (Sum.inr (sub.map BaseE.I.abort).1)
        (fun o => PEmpty.elim ((sub.map BaseE.I.abort).2 o)) := rfl
  erw [ha, mrec_vis_inr]
  dsimp [ITree.abort]
  congr 1
  funext o
  exact PEmpty.elim ((sub.map BaseE.I.abort).2 o)

@[simp]
theorem mrec_ub {F : Type u} {Args Ret : F → Type u} {E : Effect.{u}} [sub : BaseE -< E]
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {R : Type u} :
    ITree.mrec D (ITree.ub : ITree (CallE F Args Ret ⊕ₑ E) R) = ITree.ub := by
  have hub : (ITree.ub : ITree (CallE F Args Ret ⊕ₑ E) R) =
      ITree.vis (Sum.inr (sub.map BaseE.I.ub).1)
        (fun o => PEmpty.elim ((sub.map BaseE.I.ub).2 o)) := rfl
  erw [hub, mrec_vis_inr]
  dsimp [ITree.ub]
  congr 1
  funext o
  exact PEmpty.elim ((sub.map BaseE.I.ub).2 o)

@[simp]
theorem mrec_bind {F : Type u} {Args Ret : F → Type u} {E : Effect.{u}}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {R S : Type u} (t : ITree (CallE F Args Ret ⊕ₑ E) R)
    (k : R → ITree (CallE F Args Ret ⊕ₑ E) S) :
    ITree.mrec D (ITree.bind t k) =
      ITree.bind (ITree.mrec D t) (fun r => ITree.mrec D (k r)) := by
  ext n
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [← ITree.fold_unfold t]
    cases t.unfold with
    | ret r => simp [bind_ret]
    | later t' => simp [later_approx_succ, ih]
    | vis i k' =>
      rcases i with ⟨fn, x⟩ | i
      · have h1 : ITree.mrec D (ITree.bind (ITree.fold (ITreeF.vis (Sum.inl ⟨fn, x⟩) k')) k) =
            ITree.later (ITree.mrec D (ITree.bind (ITree.bind (D fn x) k') k)) := by
          erw [fold_vis, bind_vis, mrec_vis_inl]
          exact congrArg ITree.later (congrArg (ITree.mrec D) (bind_assoc (D fn x) k' k).symm)
        have h2 : ITree.bind (ITree.mrec D (ITree.fold (ITreeF.vis (Sum.inl ⟨fn, x⟩) k')))
              (fun r => ITree.mrec D (k r)) =
            ITree.later (ITree.bind (ITree.mrec D (ITree.bind (D fn x) k'))
              (fun r => ITree.mrec D (k r))) := by
          erw [fold_vis, mrec_vis_inl, bind_later]
        rw [h1, h2]
        simp only [later_approx_succ, ih]
      · have h1 : ITree.mrec D (ITree.bind (ITree.fold (ITreeF.vis (Sum.inr i) k')) k) =
            ITree.vis i (fun o => ITree.mrec D (ITree.bind (k' o) k)) := by
          erw [fold_vis, bind_vis, mrec_vis_inr]
        have h2 : ITree.bind (ITree.mrec D (ITree.fold (ITreeF.vis (Sum.inr i) k')))
              (fun r => ITree.mrec D (k r)) =
            ITree.vis i (fun o => ITree.bind (ITree.mrec D (k' o)) (fun r => ITree.mrec D (k r))) := by
          erw [fold_vis, mrec_vis_inr, bind_vis]
        rw [h1, h2]
        simp only [vis_approx_succ, ih]

end MutualRecursion

end LeanDev.ITree
