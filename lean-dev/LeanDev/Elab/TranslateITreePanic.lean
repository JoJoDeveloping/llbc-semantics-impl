import LeanDev.Examples.Utils.BorrowCheck
import LeanDev.Examples.Utils.BorrowCheckDag
import LeanDev.Elab.StateRelITree

namespace LeanDev.LLBCSharp

open LeanDev.ITree (Effect ITree ITreeF ITreeN BaseE SumE CallE)

/-! ## `ITree.catchUnwind` & `NoUnwind` Equational Laws for Tier-1/2/3 Extraction -/

theorem catchUnwind_bind {E : Effect.{u}} {A B : Type u}
    (t : ITree (BaseE.{u} ⊕ₑ E) A) (k : A → ITree (BaseE.{u} ⊕ₑ E) B) :
    (ITree.bind t k).catchUnwind =
      ITree.bind t.catchUnwind (fun
        | .inl a => (k a).catchUnwind
        | .inr u => ITree.ret (.inr u)) := by
  ext n
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [← LeanDev.ITree.ITree.fold_unfold t]
    cases t.unfold with
    | ret a => simp
    | later t' =>
      simp [LeanDev.ITree.fold_later, LeanDev.ITree.bind_later, LeanDev.ITree.catchUnwind_later,
        LeanDev.ITree.later_approx_succ, ih]
    | vis i k' =>
      rcases i with b | e
      · cases b
        · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.bind_vis,
            LeanDev.ITree.catchUnwind_vis_unwind, LeanDev.ITree.catchUnwind_vis_unwind,
            LeanDev.ITree.bind_ret]
        · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.bind_vis,
            LeanDev.ITree.catchUnwind_vis_abort, LeanDev.ITree.catchUnwind_vis_abort,
            LeanDev.ITree.bind_abort]
        · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.bind_vis,
            LeanDev.ITree.catchUnwind_vis_ub, LeanDev.ITree.catchUnwind_vis_ub,
            LeanDev.ITree.bind_ub]
      · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.bind_vis,
          LeanDev.ITree.catchUnwind_vis_inr, LeanDev.ITree.catchUnwind_vis_inr,
          LeanDev.ITree.bind_vis, LeanDev.ITree.vis_approx_succ, LeanDev.ITree.vis_approx_succ]
        congr 1; funext o; exact ih (k' o)

theorem bind_catchUnwind_unwind {E : Effect.{u}} {R S : Type u}
    (t : ITree (BaseE.{u} ⊕ₑ E) R) (k : R → ITree (BaseE.{u} ⊕ₑ E) S) :
    ITree.bind t.catchUnwind (fun
      | .inl r => k r
      | .inr _ => ITree.unwind) = ITree.bind t k := by
  ext n
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [← LeanDev.ITree.ITree.fold_unfold t]
    cases t.unfold with
    | ret r => simp
    | later t' =>
      simp [LeanDev.ITree.fold_later, LeanDev.ITree.catchUnwind_later, LeanDev.ITree.bind_later,
        LeanDev.ITree.later_approx_succ, ih]
    | vis i k' =>
      rcases i with b | e
      · cases b
        · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.catchUnwind_vis_unwind,
            LeanDev.ITree.bind_ret, LeanDev.ITree.bind_vis, LeanDev.ITree.unwind_sumE]
          have hEq : ITree.vis (E := BaseE ⊕ₑ E) (Sum.inl BaseE.I.unwind) PEmpty.elim =
              ITree.vis (E := BaseE ⊕ₑ E) (Sum.inl BaseE.I.unwind) (fun o => ITree.bind (k' o) k) :=
            congrArg _ (funext fun o => PEmpty.elim o)
          exact congrArg (fun x => x.approx (n + 1)) hEq
        · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.catchUnwind_vis_abort,
            LeanDev.ITree.bind_abort, LeanDev.ITree.bind_vis, LeanDev.ITree.abort_sumE]
          have hEq : ITree.vis (E := BaseE ⊕ₑ E) (Sum.inl BaseE.I.abort) PEmpty.elim =
              ITree.vis (E := BaseE ⊕ₑ E) (Sum.inl BaseE.I.abort) (fun o => ITree.bind (k' o) k) :=
            congrArg _ (funext fun o => PEmpty.elim o)
          exact congrArg (fun x => x.approx (n + 1)) hEq
        · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.catchUnwind_vis_ub,
            LeanDev.ITree.bind_ub, LeanDev.ITree.bind_vis, LeanDev.ITree.ub_sumE]
          have hEq : ITree.vis (E := BaseE ⊕ₑ E) (Sum.inl BaseE.I.ub) PEmpty.elim =
              ITree.vis (E := BaseE ⊕ₑ E) (Sum.inl BaseE.I.ub) (fun o => ITree.bind (k' o) k) :=
            congrArg _ (funext fun o => PEmpty.elim o)
          exact congrArg (fun x => x.approx (n + 1)) hEq
      · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.catchUnwind_vis_inr, LeanDev.ITree.bind_vis,
          LeanDev.ITree.bind_vis, LeanDev.ITree.vis_approx_succ, LeanDev.ITree.vis_approx_succ]
        congr 1; funext o; exact ih (k' o)

theorem catchUnwind_cond_dist {E : Effect} {R : Type} (c : Bool)
    (t f : ITree (BaseE ⊕ₑ E) R) :
    (cond c t f).catchUnwind = cond c t.catchUnwind f.catchUnwind := by
  cases c <;> rfl

theorem catchUnwind_bool_casesOn {E : Effect} {R : Type} (c : Bool)
    (f t : ITree (BaseE ⊕ₑ E) R) :
    (Bool.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) R) c f t).catchUnwind =
      Bool.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) (R ⊕ PUnit)) c
        f.catchUnwind t.catchUnwind := by
  cases c <;> rfl

theorem catchUnwind_ite_dist {E : Effect} {R : Type} (c : Prop) [Decidable c]
    (t f : ITree (BaseE ⊕ₑ E) R) :
    (if c then t else f).catchUnwind = if c then t.catchUnwind else f.catchUnwind := by
  split <;> rfl

theorem catchUnwind_dite_dist {E : Effect} {R : Type} (c : Prop) [Decidable c]
    (t : c → ITree (BaseE ⊕ₑ E) R) (f : ¬c → ITree (BaseE ⊕ₑ E) R) :
    (if h : c then t h else f h).catchUnwind =
      if h : c then (t h).catchUnwind else (f h).catchUnwind := by
  split <;> rfl

theorem catchUnwind_sum_casesOn {E : Effect} {A B R : Type} (x : A ⊕ B)
    (fl : A → ITree (BaseE ⊕ₑ E) R) (fr : B → ITree (BaseE ⊕ₑ E) R) :
    (Sum.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) R) x fl fr).catchUnwind =
      Sum.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) (R ⊕ PUnit)) x
        (fun a => (fl a).catchUnwind) (fun b => (fr b).catchUnwind) := by
  cases x <;> rfl

theorem catchUnwind_prod_casesOn {E : Effect} {A B R : Type} (x : A × B)
    (f : A → B → ITree (BaseE ⊕ₑ E) R) :
    (Prod.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) R) x f).catchUnwind =
      Prod.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) (R ⊕ PUnit)) x
        (fun a b => (f a b).catchUnwind) := by
  cases x; rfl

theorem catchUnwind_option_casesOn {E : Effect} {A R : Type} (x : Option A)
    (fn : ITree (BaseE ⊕ₑ E) R) (fs : A → ITree (BaseE ⊕ₑ E) R) :
    (Option.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) R) x fn fs).catchUnwind =
      Option.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) (R ⊕ PUnit)) x
        fn.catchUnwind (fun a => (fs a).catchUnwind) := by
  cases x <;> rfl

theorem catchUnwind_bind_passthru {E : Effect} {A B : Type}
    (u₀ : ITree (BaseE ⊕ₑ E) A)
    (k_clean : A → ITree (BaseE ⊕ₑ E) B)
    (k_sum : A ⊕ PUnit → ITree (BaseE ⊕ₑ E) (B ⊕ PUnit))
    (hk_inl : ∀ a, (k_clean a).catchUnwind = k_sum (.inl a))
    (hk_inr : ∀ u : PUnit, ITree.ret (.inr u) = k_sum (.inr u)) :
    (ITree.bind u₀ k_clean).catchUnwind = ITree.bind u₀.catchUnwind k_sum := by
  rw [catchUnwind_bind]
  congr 1; funext s
  cases s with
  | inl a => exact hk_inl a
  | inr u => exact hk_inr u

/-! ### Step-Indexed `NoUnwindWith` & `HasDeepNoUnwind` -/

def isBaseUnwind {E : Effect} : (BaseE ⊕ₑ E).I → Bool
  | .inl .unwind => Bool.true
  | _ => Bool.false

def ITreeN.NoUnwindAt {E : Effect} {R : Type} (P : R → Prop) :
    ∀ (n : Nat), ITreeN (BaseE ⊕ₑ E) R n → Prop
  | 0, _ => True
  | _ + 1, .ret r => P r
  | n + 1, .later t => ITreeN.NoUnwindAt P n t
  | n + 1, .vis i k => isBaseUnwind i = Bool.false ∧ ∀ o, ITreeN.NoUnwindAt P n (k o)

def ITree.NoUnwindWith {E : Effect} {R : Type} (P : R → Prop)
    (t : ITree (BaseE ⊕ₑ E) R) : Prop :=
  ∀ n, ITreeN.NoUnwindAt P n (t.approx n)

abbrev ITree.NoUnwind {E : Effect} {R : Type} (t : ITree (BaseE ⊕ₑ E) R) : Prop :=
  ITree.NoUnwindWith (fun _ => True) t

class HasDeepNoUnwind (α : Type) where
  deepNoUnwind : α → Prop

instance (priority := low) instHasDeepNoUnwindDefault {α : Type} : HasDeepNoUnwind α where
  deepNoUnwind _ := True

instance instHasDeepNoUnwindITree {E : Effect} {R : Type} [HasDeepNoUnwind R] :
    HasDeepNoUnwind (ITree (BaseE ⊕ₑ E) R) where
  deepNoUnwind := ITree.NoUnwindWith HasDeepNoUnwind.deepNoUnwind

instance instHasDeepNoUnwindArrow {A B : Type} [HasDeepNoUnwind B] :
    HasDeepNoUnwind (A → B) where
  deepNoUnwind f := ∀ a, HasDeepNoUnwind.deepNoUnwind (f a)

instance instHasDeepNoUnwindProd {A B : Type} [HasDeepNoUnwind A] [HasDeepNoUnwind B] :
    HasDeepNoUnwind (A × B) where
  deepNoUnwind p := HasDeepNoUnwind.deepNoUnwind p.1 ∧ HasDeepNoUnwind.deepNoUnwind p.2

instance instHasDeepNoUnwindSum {A B : Type} [HasDeepNoUnwind A] [HasDeepNoUnwind B] :
    HasDeepNoUnwind (A ⊕ B) where
  deepNoUnwind
    | .inl a => HasDeepNoUnwind.deepNoUnwind a
    | .inr b => HasDeepNoUnwind.deepNoUnwind b

instance instHasDeepNoUnwindOption {A : Type} [HasDeepNoUnwind A] :
    HasDeepNoUnwind (Option A) where
  deepNoUnwind
    | none => True
    | some a => HasDeepNoUnwind.deepNoUnwind a

private theorem noUnwindAt_mono {E : Effect} {R : Type} {P Q : R → Prop}
    (hPQ : ∀ r, P r → Q r) :
    ∀ n (t : ITreeN (BaseE ⊕ₑ E) R n), ITreeN.NoUnwindAt P n t → ITreeN.NoUnwindAt Q n t
  | 0, _, _ => trivial
  | _ + 1, .ret r, h => hPQ r h
  | n + 1, .later t, h => noUnwindAt_mono hPQ n t h
  | n + 1, .vis _ _, ⟨hi, hk⟩ => ⟨hi, fun o => noUnwindAt_mono hPQ n _ (hk o)⟩

theorem noUnwindWith_mono {E : Effect} {R : Type} {P Q : R → Prop}
    (hPQ : ∀ r, P r → Q r) {t : ITree (BaseE ⊕ₑ E) R}
    (ht : ITree.NoUnwindWith P t) : ITree.NoUnwindWith Q t :=
  fun n => noUnwindAt_mono hPQ n (t.approx n) (ht n)

theorem noUnwind_of_noUnwindWith {E : Effect} {R : Type} {P : R → Prop}
    {t : ITree (BaseE ⊕ₑ E) R} (ht : ITree.NoUnwindWith P t) : ITree.NoUnwind t :=
  noUnwindWith_mono (fun _ _ => trivial) ht

theorem noUnwindWith_ret {E : Effect} {R : Type} {P : R → Prop} {r : R} (hr : P r) :
    ITree.NoUnwindWith (E := E) P (ITree.ret r) := by
  intro n; cases n with | zero => trivial | succ n => exact hr

theorem noUnwindWith_ub {E : Effect} {R : Type} {P : R → Prop} :
    ITree.NoUnwindWith (E := E) P ITree.ub := by
  intro n; cases n with
  | zero => trivial
  | succ n =>
    rw [LeanDev.ITree.ub_sumE]
    erw [LeanDev.ITree.vis_approx_succ]
    exact ⟨rfl, fun o => PEmpty.elim o⟩

theorem noUnwindWith_abort {E : Effect} {R : Type} {P : R → Prop} :
    ITree.NoUnwindWith (E := E) P ITree.abort := by
  intro n; cases n with
  | zero => trivial
  | succ n =>
    rw [LeanDev.ITree.abort_sumE]
    erw [LeanDev.ITree.vis_approx_succ]
    exact ⟨rfl, fun o => PEmpty.elim o⟩

theorem noUnwindWith_later {E : Effect} {R : Type} {P : R → Prop}
    {t : ITree (BaseE ⊕ₑ E) R} (ht : ITree.NoUnwindWith P t) :
    ITree.NoUnwindWith P (ITree.later t) := by
  intro n; cases n with
  | zero => trivial
  | succ n => rw [LeanDev.ITree.later_approx_succ]; exact ht n

theorem noUnwindWith_later_inv {E : Effect} {R : Type} {P : R → Prop}
    {t : ITree (BaseE ⊕ₑ E) R} (ht : ITree.NoUnwindWith P (ITree.later t)) :
    ITree.NoUnwindWith P t :=
  fun n => ht (n + 1)

theorem noUnwindWith_vis_inr {E : Effect} {R : Type} {P : R → Prop}
    (e : E.I) {k : E.O e → ITree (BaseE ⊕ₑ E) R}
    (hk : ∀ o, ITree.NoUnwindWith P (k o)) :
    ITree.NoUnwindWith P (ITree.vis (E := BaseE ⊕ₑ E) (Sum.inr e) k) := by
  intro n; cases n with
  | zero => trivial
  | succ n =>
    erw [LeanDev.ITree.vis_approx_succ]
    exact ⟨rfl, fun o => hk o n⟩

theorem noUnwindWith_vis_inr_inv {E : Effect} {R : Type} {P : R → Prop}
    {e : E.I} {k : E.O e → ITree (BaseE ⊕ₑ E) R}
    (ht : ITree.NoUnwindWith P (ITree.vis (E := BaseE ⊕ₑ E) (Sum.inr e) k)) (o : E.O e) :
    ITree.NoUnwindWith P (k o) :=
  fun n => (ht (n + 1)).2 o

theorem noUnwindWith_trigger_inr {E₁ E : Effect} [sub : LeanDev.ITree.Subeffect E₁ E]
    (i : E₁.I) {P : E₁.O i → Prop} (hP : ∀ o, P o) :
    ITree.NoUnwindWith P
      (@ITree.trigger E₁ (BaseE ⊕ₑ E) (@LeanDev.ITree.instSubeffectInr E₁ E BaseE sub) i) := by
  dsimp [ITree.trigger]
  rcases sub.map i with ⟨e, f⟩
  exact noUnwindWith_vis_inr e (fun o => noUnwindWith_ret (hP (f o)))

theorem noUnwindWith_catchUnwind {E : Effect} {R : Type}
    (t : ITree (BaseE ⊕ₑ E) R) {P : R ⊕ PUnit → Prop} (hP : ∀ s, P s) :
    ITree.NoUnwindWith P t.catchUnwind := by
  intro n
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    rw [← LeanDev.ITree.ITree.fold_unfold t]
    cases t.unfold with
    | ret r =>
      rw [LeanDev.ITree.fold_ret, LeanDev.ITree.catchUnwind_ret, LeanDev.ITree.ret_approx_succ]
      exact hP (.inl r)
    | later t' =>
      rw [LeanDev.ITree.fold_later, LeanDev.ITree.catchUnwind_later, LeanDev.ITree.later_approx_succ]
      exact ih t'
    | vis i k =>
      rcases i with b | e
      · cases b
        · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.catchUnwind_vis_unwind,
            LeanDev.ITree.ret_approx_succ]
          exact hP (.inr PUnit.unit)
        · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.catchUnwind_vis_abort]
          exact noUnwindWith_abort (n + 1)
        · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.catchUnwind_vis_ub]
          exact noUnwindWith_ub (n + 1)
      · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.catchUnwind_vis_inr, LeanDev.ITree.vis_approx_succ]
        exact ⟨rfl, fun o => ih (k o)⟩

theorem noUnwindWith_bind {E : Effect} {A B : Type} {P : A → Prop} {Q : B → Prop}
    {u : ITree (BaseE ⊕ₑ E) A} {k : A → ITree (BaseE ⊕ₑ E) B}
    (hu : ITree.NoUnwindWith P u)
    (hk : ∀ a, P a → ITree.NoUnwindWith Q (k a)) :
    ITree.NoUnwindWith Q (ITree.bind u k) := by
  intro n
  induction n generalizing u with
  | zero => trivial
  | succ n ih =>
    have hu_eq : ITree.fold u.unfold = u := LeanDev.ITree.ITree.fold_unfold u
    rw [← hu_eq] at hu ⊢
    cases huf : u.unfold with
    | ret a =>
      rw [huf, LeanDev.ITree.fold_ret] at hu
      have ha : P a := hu 1
      rw [LeanDev.ITree.fold_ret, LeanDev.ITree.bind_ret]
      exact hk a ha (n + 1)
    | later u' =>
      rw [huf, LeanDev.ITree.fold_later] at hu
      rw [LeanDev.ITree.fold_later, LeanDev.ITree.bind_later, LeanDev.ITree.later_approx_succ]
      exact ih (noUnwindWith_later_inv hu)
    | vis i k' =>
      rw [huf] at hu
      rcases i with b | e
      · cases b
        · have hu1 := hu 1
          erw [LeanDev.ITree.fold_vis, LeanDev.ITree.vis_approx_succ] at hu1
          exact False.elim (Bool.noConfusion hu1.1)
        · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.bind_vis, LeanDev.ITree.vis_approx_succ]
          exact ⟨rfl, fun o => PEmpty.elim o⟩
        · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.bind_vis, LeanDev.ITree.vis_approx_succ]
          exact ⟨rfl, fun o => PEmpty.elim o⟩
      · erw [LeanDev.ITree.fold_vis] at hu
        erw [LeanDev.ITree.fold_vis, LeanDev.ITree.bind_vis, LeanDev.ITree.vis_approx_succ]
        exact ⟨rfl, fun o => ih (noUnwindWith_vis_inr_inv hu o)⟩

theorem noUnwindWith_ite {E : Effect} {R : Type} {P : R → Prop}
    (c : Prop) [Decidable c] {t f : ITree (BaseE ⊕ₑ E) R}
    (ht : ITree.NoUnwindWith P t) (hf : ITree.NoUnwindWith P f) :
    ITree.NoUnwindWith P (if c then t else f) := by
  split <;> assumption

theorem noUnwindWith_dite {E : Effect} {R : Type} {P : R → Prop}
    (c : Prop) [Decidable c]
    {t : c → ITree (BaseE ⊕ₑ E) R} {f : ¬c → ITree (BaseE ⊕ₑ E) R}
    (ht : ∀ h, ITree.NoUnwindWith P (t h)) (hf : ∀ h, ITree.NoUnwindWith P (f h)) :
    ITree.NoUnwindWith P (if h : c then t h else f h) := by
  split
  · rename_i h; exact ht h
  · rename_i h; exact hf h

theorem noUnwindWith_cond {E : Effect} {R : Type} {P : R → Prop}
    (c : Bool) {t f : ITree (BaseE ⊕ₑ E) R}
    (ht : ITree.NoUnwindWith P t) (hf : ITree.NoUnwindWith P f) :
    ITree.NoUnwindWith P (cond c t f) := by
  cases c <;> assumption

theorem noUnwindWith_bool_casesOn {E : Effect} {R : Type} {P : R → Prop}
    (c : Bool) {f t : ITree (BaseE ⊕ₑ E) R}
    (hf : ITree.NoUnwindWith P f) (ht : ITree.NoUnwindWith P t) :
    ITree.NoUnwindWith P (Bool.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) R) c f t) := by
  cases c <;> assumption

theorem noUnwindWith_sum_casesOn {E : Effect} {A B R : Type}
    {PA : A → Prop} {PB : B → Prop} {Q : R → Prop}
    {x : A ⊕ B} (hx : Sum.casesOn x PA PB)
    {fl : A → ITree (BaseE ⊕ₑ E) R} {fr : B → ITree (BaseE ⊕ₑ E) R}
    (hfl : ∀ a, PA a → ITree.NoUnwindWith Q (fl a))
    (hfr : ∀ b, PB b → ITree.NoUnwindWith Q (fr b)) :
    ITree.NoUnwindWith Q (Sum.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) R) x fl fr) := by
  cases x with
  | inl a => exact hfl a hx
  | inr b => exact hfr b hx

theorem noUnwindWith_prod_casesOn {E : Effect} {A B R : Type}
    {PA : A → Prop} {PB : B → Prop} {Q : R → Prop}
    {x : A × B} (hx : PA x.1 ∧ PB x.2)
    {f : A → B → ITree (BaseE ⊕ₑ E) R}
    (hf : ∀ a b, PA a → PB b → ITree.NoUnwindWith Q (f a b)) :
    ITree.NoUnwindWith Q (Prod.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) R) x f) := by
  rcases x with ⟨a, b⟩
  exact hf a b hx.1 hx.2

theorem noUnwindWith_option_casesOn {E : Effect} {A R : Type}
    {PA : A → Prop} {Q : R → Prop}
    {x : Option A} (hx : Option.casesOn x True PA)
    {fn : ITree (BaseE ⊕ₑ E) R} {fs : A → ITree (BaseE ⊕ₑ E) R}
    (hfn : ITree.NoUnwindWith Q fn)
    (hfs : ∀ a, PA a → ITree.NoUnwindWith Q (fs a)) :
    ITree.NoUnwindWith Q (Option.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) R) x fn fs) := by
  cases x with
  | none => exact hfn
  | some a => exact hfs a hx

private theorem noUnwindAt_loopAux {E : Effect} {A B : Type}
    {PA : A → Prop} {PB : B → Prop}
    {body : A → ITree (BaseE ⊕ₑ E) (A ⊕ B)}
    (hbody : ∀ a, PA a → ITree.NoUnwindWith (fun | .inl a' => PA a' | .inr b => PB b) (body a)) :
    ∀ n (t : ITree (BaseE ⊕ₑ E) (A ⊕ B)),
      ITree.NoUnwindWith (fun | .inl a' => PA a' | .inr b => PB b) t →
      ITreeN.NoUnwindAt PB n ((ITree.loopAux body t).approx n)
  | 0, _, _ => trivial
  | n + 1, t, ht => by
    have ht_eq : ITree.fold t.unfold = t := LeanDev.ITree.ITree.fold_unfold t
    rw [← ht_eq] at ht ⊢
    cases htf : t.unfold with
    | ret s =>
      rw [htf, LeanDev.ITree.fold_ret] at ht
      have hs := ht 1
      cases s with
      | inl a' =>
        rw [LeanDev.ITree.fold_ret, LeanDev.ITree.loopAux_ret_inl, LeanDev.ITree.later_approx_succ]
        exact noUnwindAt_loopAux hbody n (body a') (hbody a' hs)
      | inr b =>
        rw [LeanDev.ITree.fold_ret, LeanDev.ITree.loopAux_ret_inr, LeanDev.ITree.ret_approx_succ]
        exact hs
    | later t' =>
      rw [htf, LeanDev.ITree.fold_later] at ht
      rw [LeanDev.ITree.fold_later, LeanDev.ITree.loopAux_later, LeanDev.ITree.later_approx_succ]
      exact noUnwindAt_loopAux hbody n t' (noUnwindWith_later_inv ht)
    | vis i k =>
      rw [htf] at ht
      rcases i with b | e
      · cases b
        · have ht1 := ht 1
          erw [LeanDev.ITree.fold_vis, LeanDev.ITree.vis_approx_succ] at ht1
          exact False.elim (Bool.noConfusion ht1.1)
        · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.loopAux_vis, LeanDev.ITree.vis_approx_succ]
          exact ⟨rfl, fun o => PEmpty.elim o⟩
        · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.loopAux_vis, LeanDev.ITree.vis_approx_succ]
          exact ⟨rfl, fun o => PEmpty.elim o⟩
      · erw [LeanDev.ITree.fold_vis] at ht
        erw [LeanDev.ITree.fold_vis, LeanDev.ITree.loopAux_vis, LeanDev.ITree.vis_approx_succ]
        exact ⟨rfl, fun o => noUnwindAt_loopAux hbody n (k o) (noUnwindWith_vis_inr_inv ht o)⟩

theorem noUnwindWith_loop {E : Effect} {A B : Type}
    {PA : A → Prop} {PB : B → Prop}
    {body : A → ITree (BaseE ⊕ₑ E) (A ⊕ B)} {a₀ : A}
    (ha₀ : PA a₀)
    (hbody : ∀ a, PA a → ITree.NoUnwindWith (fun | .inl a' => PA a' | .inr b => PB b) (body a)) :
    ITree.NoUnwindWith PB (ITree.loop body a₀) :=
  fun n => noUnwindAt_loopAux hbody n (body a₀) (hbody a₀ ha₀)

/-! ### `NoUnwindWith`-Guarded `bind` & `catchUnwind` Commutation -/

theorem bind_congr_of_noUnwindWith {E : Effect} {A B : Type} {P : A → Prop}
    {u : ITree (BaseE ⊕ₑ E) A}
    {k₁ k₂ : A → ITree (BaseE ⊕ₑ E) B}
    (hu : ITree.NoUnwindWith P u)
    (hk : ∀ a, P a → k₁ a = k₂ a) :
    ITree.bind u k₁ = ITree.bind u k₂ := by
  ext n
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    have hu_eq : ITree.fold u.unfold = u := LeanDev.ITree.ITree.fold_unfold u
    rw [← hu_eq] at hu ⊢
    cases huf : u.unfold with
    | ret a =>
      rw [huf, LeanDev.ITree.fold_ret] at hu
      have ha : P a := hu 1
      simp only [LeanDev.ITree.fold_ret, LeanDev.ITree.bind_ret, hk a ha]
    | later u' =>
      rw [huf, LeanDev.ITree.fold_later] at hu
      simp only [LeanDev.ITree.fold_later, LeanDev.ITree.bind_later,
        LeanDev.ITree.later_approx_succ, ih (noUnwindWith_later_inv hu)]
    | vis i k' =>
      rw [huf] at hu
      rcases i with b | e
      · cases b
        · have hu1 := hu 1
          erw [LeanDev.ITree.fold_vis, LeanDev.ITree.vis_approx_succ] at hu1
          exact False.elim (Bool.noConfusion hu1.1)
        · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.bind_vis, LeanDev.ITree.bind_vis,
            LeanDev.ITree.vis_approx_succ, LeanDev.ITree.vis_approx_succ]
          congr 1; funext o; exact PEmpty.elim o
        · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.bind_vis, LeanDev.ITree.bind_vis,
            LeanDev.ITree.vis_approx_succ, LeanDev.ITree.vis_approx_succ]
          congr 1; funext o; exact PEmpty.elim o
      · erw [LeanDev.ITree.fold_vis] at hu
        erw [LeanDev.ITree.fold_vis, LeanDev.ITree.bind_vis, LeanDev.ITree.bind_vis,
          LeanDev.ITree.vis_approx_succ, LeanDev.ITree.vis_approx_succ]
        congr 1; funext o; exact ih (noUnwindWith_vis_inr_inv hu o)

theorem bind_catchUnwind_of_noUnwindWith {E : Effect} {A B : Type} {P : A → Prop}
    {u : ITree (BaseE ⊕ₑ E) A}
    (hu : ITree.NoUnwindWith P u)
    (k_sum : A ⊕ PUnit → ITree (BaseE ⊕ₑ E) B) :
    ITree.bind u.catchUnwind k_sum = ITree.bind u (fun a => k_sum (.inl a)) := by
  ext n
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    have hu_eq : ITree.fold u.unfold = u := LeanDev.ITree.ITree.fold_unfold u
    rw [← hu_eq] at hu ⊢
    cases huf : u.unfold with
    | ret a => simp
    | later u' =>
      rw [huf, LeanDev.ITree.fold_later] at hu
      simp [LeanDev.ITree.fold_later, LeanDev.ITree.catchUnwind_later, LeanDev.ITree.bind_later,
        LeanDev.ITree.later_approx_succ, ih (noUnwindWith_later_inv hu)]
    | vis i k' =>
      rw [huf] at hu
      rcases i with b | e
      · cases b
        · have hu1 := hu 1
          erw [LeanDev.ITree.fold_vis, LeanDev.ITree.vis_approx_succ] at hu1
          exact False.elim (Bool.noConfusion hu1.1)
        · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.catchUnwind_vis_abort,
            LeanDev.ITree.bind_abort, LeanDev.ITree.bind_vis, LeanDev.ITree.abort_sumE]
          have hEq : ITree.vis (E := BaseE ⊕ₑ E) (Sum.inl BaseE.I.abort) PEmpty.elim =
              ITree.vis (E := BaseE ⊕ₑ E) (Sum.inl BaseE.I.abort) (fun o => ITree.bind (k' o) fun a => k_sum (.inl a)) :=
            congrArg _ (funext fun o => PEmpty.elim o)
          exact congrArg (fun x => x.approx (n + 1)) hEq
        · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.catchUnwind_vis_ub,
            LeanDev.ITree.bind_ub, LeanDev.ITree.bind_vis, LeanDev.ITree.ub_sumE]
          have hEq : ITree.vis (E := BaseE ⊕ₑ E) (Sum.inl BaseE.I.ub) PEmpty.elim =
              ITree.vis (E := BaseE ⊕ₑ E) (Sum.inl BaseE.I.ub) (fun o => ITree.bind (k' o) fun a => k_sum (.inl a)) :=
            congrArg _ (funext fun o => PEmpty.elim o)
          exact congrArg (fun x => x.approx (n + 1)) hEq
      · erw [LeanDev.ITree.fold_vis] at hu
        erw [LeanDev.ITree.fold_vis, LeanDev.ITree.catchUnwind_vis_inr,
          LeanDev.ITree.bind_vis, LeanDev.ITree.bind_vis,
          LeanDev.ITree.vis_approx_succ, LeanDev.ITree.vis_approx_succ]
        congr 1; funext o; exact ih (noUnwindWith_vis_inr_inv hu o)

theorem catchUnwind_bind_of_noUnwindWith {E : Effect} {A B : Type} {P : A → Prop}
    {u : ITree (BaseE ⊕ₑ E) A}
    {k_clean : A → ITree (BaseE ⊕ₑ E) B}
    {k_sum : A → ITree (BaseE ⊕ₑ E) (B ⊕ PUnit)}
    (hu : ITree.NoUnwindWith P u)
    (hk : ∀ a, P a → (k_clean a).catchUnwind = k_sum a) :
    (ITree.bind u k_clean).catchUnwind = ITree.bind u k_sum := by
  rw [catchUnwind_bind, bind_catchUnwind_of_noUnwindWith hu]
  exact bind_congr_of_noUnwindWith hu hk

theorem catchUnwind_unwrap_sum {E : Effect} {R : Type}
    {t_sum : ITree (BaseE ⊕ₑ E) (R ⊕ PUnit)}
    (ht : ITree.NoUnwind t_sum) :
    (ITree.bind t_sum (fun
      | .inl r => ITree.ret r
      | .inr _ => ITree.unwind)).catchUnwind = t_sum := by
  rw [catchUnwind_bind_of_noUnwindWith ht (k_sum := ITree.ret)]
  · exact LeanDev.ITree.bind_ret_right t_sum
  · intro s _
    cases s with
    | inl r => exact LeanDev.ITree.catchUnwind_ret r
    | inr u => cases u; exact LeanDev.ITree.catchUnwind_unwind

/-! ### `ITree.mrec` (`CallE`) Unwind/Abort & `NoUnwindCallWith` Lifting -/

@[simp]
theorem mrec_unwind' {F : Type} {Args Ret : F → Type} {E : Effect}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) (Ret fn))
    {R : Type} :
    ITree.mrec D (ITree.unwind : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R) = ITree.unwind := by
  have hu : (ITree.unwind : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R) =
      ITree.vis (Sum.inr (Sum.inl BaseE.I.unwind)) PEmpty.elim := rfl
  erw [hu, LeanDev.ITree.mrec_vis_inr]
  rw [LeanDev.ITree.unwind_sumE]
  exact congrArg (ITree.vis (E := BaseE ⊕ₑ E) (Sum.inl BaseE.I.unwind)) (funext fun o => PEmpty.elim o)

@[simp]
theorem mrec_abort' {F : Type} {Args Ret : F → Type} {E : Effect}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) (Ret fn))
    {R : Type} :
    ITree.mrec D (ITree.abort : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R) = ITree.abort := by
  have ha : (ITree.abort : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R) =
      ITree.vis (Sum.inr (Sum.inl BaseE.I.abort)) PEmpty.elim := rfl
  erw [ha, LeanDev.ITree.mrec_vis_inr]
  rw [LeanDev.ITree.abort_sumE]
  exact congrArg (ITree.vis (E := BaseE ⊕ₑ E) (Sum.inl BaseE.I.abort)) (funext fun o => PEmpty.elim o)

def ITreeN.NoUnwindCallAt {F : Type} {Args Ret : F → Type} {E : Effect} {R : Type}
    (Q : (fn : F) → Ret fn → Prop) (P : R → Prop) :
    ∀ (n : Nat), ITreeN (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R n → Prop
  | 0, _ => True
  | _ + 1, .ret r => P r
  | n + 1, .later t => ITreeN.NoUnwindCallAt Q P n t
  | n + 1, .vis (.inl ⟨fn, _⟩) k => ∀ o, Q fn o → ITreeN.NoUnwindCallAt Q P n (k o)
  | _ + 1, .vis (.inr (.inl .unwind)) _ => False
  | _ + 1, .vis (.inr (.inl .abort)) _ => True
  | _ + 1, .vis (.inr (.inl .ub)) _ => True
  | n + 1, .vis (.inr (.inr _)) k => ∀ o, ITreeN.NoUnwindCallAt Q P n (k o)

def ITree.NoUnwindCallWith {F : Type} {Args Ret : F → Type} {E : Effect} {R : Type}
    (Q : (fn : F) → Ret fn → Prop) (P : R → Prop)
    (t : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R) : Prop :=
  ∀ n, ITreeN.NoUnwindCallAt Q P n (t.approx n)

private theorem noUnwindCallWith_bind_at {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} :
    ∀ (n : Nat) {A B : Type} {PA : A → Prop} {PB : B → Prop}
      (u : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) A)
      (k : A → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) B),
      (∀ m ≤ n, ITreeN.NoUnwindCallAt Q PA m (u.approx m)) →
      (∀ a, PA a → ∀ m ≤ n, ITreeN.NoUnwindCallAt Q PB m ((k a).approx m)) →
      ITreeN.NoUnwindCallAt Q PB n ((ITree.bind u k).approx n)
  | 0, _, _, _, _, _, _, _, _ => trivial
  | n + 1, _, _, _, _, u, k, hu, hk => by
    have hu_eq : ITree.fold u.unfold = u := LeanDev.ITree.ITree.fold_unfold u
    rw [← hu_eq] at hu ⊢
    cases huf : u.unfold with
    | ret a =>
      rw [huf, LeanDev.ITree.fold_ret] at hu
      have ha := hu 1 (Nat.succ_le_succ (Nat.zero_le _))
      rw [LeanDev.ITree.fold_ret, LeanDev.ITree.bind_ret]
      exact hk a ha (n + 1) (Nat.le_refl _)
    | later u' =>
      rw [huf, LeanDev.ITree.fold_later] at hu
      rw [LeanDev.ITree.fold_later, LeanDev.ITree.bind_later, LeanDev.ITree.later_approx_succ]
      refine noUnwindCallWith_bind_at n u' k
        (fun m hm => hu (m + 1) (Nat.succ_le_succ hm))
        (fun a ha m hm => hk a ha m (Nat.le_succ_of_le hm))
    | vis i k' =>
      rw [huf] at hu
      rcases i with ⟨fn, x⟩ | i₂
      · erw [LeanDev.ITree.fold_vis] at hu
        erw [LeanDev.ITree.fold_vis, LeanDev.ITree.bind_vis, LeanDev.ITree.vis_approx_succ]
        intro o ho
        refine noUnwindCallWith_bind_at n (k' o) k
          (fun m hm => (hu (m + 1) (Nat.succ_le_succ hm)) o ho)
          (fun a ha m hm => hk a ha m (Nat.le_succ_of_le hm))
      · rcases i₂ with b | e
        · cases b
          · have hu1 := hu 1 (Nat.succ_le_succ (Nat.zero_le _))
            erw [LeanDev.ITree.fold_vis, LeanDev.ITree.vis_approx_succ] at hu1
            exact False.elim hu1
          · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.bind_vis, LeanDev.ITree.vis_approx_succ]
            trivial
          · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.bind_vis, LeanDev.ITree.vis_approx_succ]
            trivial
        · erw [LeanDev.ITree.fold_vis] at hu
          erw [LeanDev.ITree.fold_vis, LeanDev.ITree.bind_vis, LeanDev.ITree.vis_approx_succ]
          intro o
          refine noUnwindCallWith_bind_at n (k' o) k
            (fun m hm => (hu (m + 1) (Nat.succ_le_succ hm)) o)
            (fun a ha m hm => hk a ha m (Nat.le_succ_of_le hm))

private theorem noUnwindAt_mrec_aux {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop}
    {D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) (Ret fn)}
    (hD : ∀ fn x, ITree.NoUnwindCallWith Q (Q fn) (D fn x)) :
    ∀ (n : Nat) {R : Type} {P : R → Prop}
      (t : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R),
      (∀ m ≤ n, ITreeN.NoUnwindCallAt Q P m (t.approx m)) →
      ITreeN.NoUnwindAt P n ((ITree.mrec D t).approx n)
  | 0, _, _, _, _ => trivial
  | n + 1, _, _, t, ht => by
    have ht_eq : ITree.fold t.unfold = t := LeanDev.ITree.ITree.fold_unfold t
    rw [← ht_eq] at ht ⊢
    cases htf : t.unfold with
    | ret r =>
      rw [htf, LeanDev.ITree.fold_ret] at ht
      have hr := ht 1 (Nat.succ_le_succ (Nat.zero_le _))
      rw [LeanDev.ITree.fold_ret, LeanDev.ITree.mrec_ret, LeanDev.ITree.ret_approx_succ]
      exact hr
    | later t' =>
      rw [htf, LeanDev.ITree.fold_later] at ht
      rw [LeanDev.ITree.fold_later, LeanDev.ITree.mrec_later, LeanDev.ITree.later_approx_succ]
      exact noUnwindAt_mrec_aux hD n t' (fun m hm => ht (m + 1) (Nat.succ_le_succ hm))
    | vis i k =>
      rw [htf] at ht
      rcases i with ⟨fn, x⟩ | i₂
      · erw [LeanDev.ITree.fold_vis] at ht
        erw [LeanDev.ITree.fold_vis, LeanDev.ITree.mrec_vis_inl, LeanDev.ITree.later_approx_succ]
        refine noUnwindAt_mrec_aux hD n (ITree.bind (D fn x) k) (fun m hm => ?_)
        exact noUnwindCallWith_bind_at m (D fn x) k
          (fun l _ => hD fn x l)
          (fun o ho l hl => (ht (l + 1) (Nat.succ_le_succ (Nat.le_trans hl hm))) o ho)
      · rcases i₂ with b | e
        · cases b
          · have ht1 := ht 1 (Nat.succ_le_succ (Nat.zero_le _))
            erw [LeanDev.ITree.fold_vis, LeanDev.ITree.vis_approx_succ] at ht1
            exact False.elim ht1
          · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.mrec_vis_inr, LeanDev.ITree.vis_approx_succ]
            exact ⟨rfl, fun o => PEmpty.elim o⟩
          · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.mrec_vis_inr, LeanDev.ITree.vis_approx_succ]
            exact ⟨rfl, fun o => PEmpty.elim o⟩
        · erw [LeanDev.ITree.fold_vis] at ht
          erw [LeanDev.ITree.fold_vis, LeanDev.ITree.mrec_vis_inr, LeanDev.ITree.vis_approx_succ]
          exact ⟨rfl, fun o => noUnwindAt_mrec_aux hD n (k o)
            (fun m hm => (ht (m + 1) (Nat.succ_le_succ hm)) o)⟩

theorem noUnwindWith_mrec {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop}
    {D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) (Ret fn)}
    (hD : ∀ fn x, ITree.NoUnwindCallWith Q (Q fn) (D fn x))
    {R : Type} {P : R → Prop}
    {t : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    (ht : ITree.NoUnwindCallWith Q P t) :
    ITree.NoUnwindWith P (ITree.mrec D t) :=
  fun n => noUnwindAt_mrec_aux hD n t (fun m _ => ht m)

theorem noUnwindCallWith_ret {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} {R : Type} {P : R → Prop} {r : R} (hr : P r) :
    ITree.NoUnwindCallWith (Args := Args) (E := E) Q P (ITree.ret r) := by
  intro n; cases n with | zero => trivial | succ n => exact hr

theorem noUnwindCallWith_ub {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} {R : Type} {P : R → Prop} :
    ITree.NoUnwindCallWith Q P (ITree.ub : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R) := by
  intro n; cases n with | zero => trivial | succ n => trivial

theorem noUnwindCallWith_abort {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} {R : Type} {P : R → Prop} :
    ITree.NoUnwindCallWith Q P (ITree.abort : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R) := by
  intro n; cases n with | zero => trivial | succ n => trivial

theorem noUnwindCallWith_later {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} {R : Type} {P : R → Prop}
    {t : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    (ht : ITree.NoUnwindCallWith Q P t) :
    ITree.NoUnwindCallWith Q P (ITree.later t) := by
  intro n; cases n with | zero => trivial | succ n => exact ht n

theorem noUnwindCallWith_call {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} (fn : F) (x : Args fn) :
    ITree.NoUnwindCallWith (E := E) Q (Q fn) (ITree.call fn x) := by
  intro n; cases n with
  | zero => trivial
  | succ n =>
    dsimp [ITree.call]
    erw [LeanDev.ITree.vis_approx_succ]
    intro o ho
    cases n with | zero => trivial | succ m => exact ho

theorem noUnwindCallWith_bind {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} {A B : Type} {PA : A → Prop} {PB : B → Prop}
    {u : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) A}
    {k : A → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) B}
    (hu : ITree.NoUnwindCallWith Q PA u)
    (hk : ∀ a, PA a → ITree.NoUnwindCallWith Q PB (k a)) :
    ITree.NoUnwindCallWith Q PB (ITree.bind u k) :=
  fun n => noUnwindCallWith_bind_at n u k (fun m _ => hu m) (fun a ha m _ => hk a ha m)

theorem noUnwindCallWith_translate_inr {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} {R : Type} {P : R → Prop}
    {t : ITree (BaseE ⊕ₑ E) R} (ht : ITree.NoUnwindWith P t) :
    ITree.NoUnwindCallWith Q P
      (ITree.translate (inferInstance : (BaseE ⊕ₑ E) -< (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E))) t) := by
  intro n
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    have ht_eq : ITree.fold t.unfold = t := LeanDev.ITree.ITree.fold_unfold t
    rw [← ht_eq] at ht ⊢
    cases htf : t.unfold with
    | ret r =>
      rw [htf, LeanDev.ITree.fold_ret] at ht
      have hr : P r := ht 1
      rw [LeanDev.ITree.fold_ret, LeanDev.ITree.translate_ret, LeanDev.ITree.ret_approx_succ]
      exact hr
    | later t' =>
      rw [htf, LeanDev.ITree.fold_later] at ht
      rw [LeanDev.ITree.fold_later, LeanDev.ITree.translate_later, LeanDev.ITree.later_approx_succ]
      exact ih (noUnwindWith_later_inv ht)
    | vis i k =>
      rw [htf] at ht
      rcases i with b | e
      · cases b
        · have ht1 := ht 1
          erw [LeanDev.ITree.fold_vis, LeanDev.ITree.vis_approx_succ] at ht1
          exact False.elim (Bool.noConfusion ht1.1)
        · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.translate_vis, LeanDev.ITree.vis_approx_succ]
          trivial
        · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.translate_vis, LeanDev.ITree.vis_approx_succ]
          trivial
      · erw [LeanDev.ITree.fold_vis] at ht
        erw [LeanDev.ITree.fold_vis, LeanDev.ITree.translate_vis, LeanDev.ITree.vis_approx_succ]
        exact fun o => ih (noUnwindWith_vis_inr_inv ht o)

theorem noUnwindCallWith_ite {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} {R : Type} {P : R → Prop}
    (c : Prop) [Decidable c]
    {t f : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    (ht : ITree.NoUnwindCallWith Q P t) (hf : ITree.NoUnwindCallWith Q P f) :
    ITree.NoUnwindCallWith Q P (if c then t else f) := by
  split <;> assumption

theorem noUnwindCallWith_dite {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} {R : Type} {P : R → Prop}
    (c : Prop) [Decidable c]
    {t : c → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    {f : ¬c → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    (ht : ∀ h, ITree.NoUnwindCallWith Q P (t h))
    (hf : ∀ h, ITree.NoUnwindCallWith Q P (f h)) :
    ITree.NoUnwindCallWith Q P (if h : c then t h else f h) := by
  split
  · rename_i h; exact ht h
  · rename_i h; exact hf h

theorem noUnwindCallWith_cond {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} {R : Type} {P : R → Prop}
    (c : Bool)
    {t f : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    (ht : ITree.NoUnwindCallWith Q P t) (hf : ITree.NoUnwindCallWith Q P f) :
    ITree.NoUnwindCallWith Q P (cond c t f) := by
  cases c <;> assumption

theorem noUnwindCallWith_bool_casesOn {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} {R : Type} {P : R → Prop}
    (c : Bool)
    {f t : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    (hf : ITree.NoUnwindCallWith Q P f) (ht : ITree.NoUnwindCallWith Q P t) :
    ITree.NoUnwindCallWith Q P
      (Bool.casesOn (motive := fun _ => ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R) c f t) := by
  cases c <;> assumption

theorem noUnwindCallWith_sum_casesOn {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} {A B R : Type}
    {PA : A → Prop} {PB : B → Prop} {PR : R → Prop}
    {x : A ⊕ B} (hx : Sum.casesOn x PA PB)
    {fl : A → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    {fr : B → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    (hfl : ∀ a, PA a → ITree.NoUnwindCallWith Q PR (fl a))
    (hfr : ∀ b, PB b → ITree.NoUnwindCallWith Q PR (fr b)) :
    ITree.NoUnwindCallWith Q PR
      (Sum.casesOn (motive := fun _ => ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R) x fl fr) := by
  cases x with
  | inl a => exact hfl a hx
  | inr b => exact hfr b hx

theorem noUnwindCallWith_prod_casesOn {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} {A B R : Type}
    {PA : A → Prop} {PB : B → Prop} {PR : R → Prop}
    {x : A × B} (hx : PA x.1 ∧ PB x.2)
    {f : A → B → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    (hf : ∀ a b, PA a → PB b → ITree.NoUnwindCallWith Q PR (f a b)) :
    ITree.NoUnwindCallWith Q PR
      (Prod.casesOn (motive := fun _ => ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R) x f) := by
  rcases x with ⟨a, b⟩
  exact hf a b hx.1 hx.2

theorem noUnwindCallWith_option_casesOn {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} {A R : Type}
    {PA : A → Prop} {PR : R → Prop}
    {x : Option A} (hx : Option.casesOn x True PA)
    {fn : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    {fs : A → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    (hfn : ITree.NoUnwindCallWith Q PR fn)
    (hfs : ∀ a, PA a → ITree.NoUnwindCallWith Q PR (fs a)) :
    ITree.NoUnwindCallWith Q PR
      (Option.casesOn (motive := fun _ => ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R) x fn fs) := by
  cases x with
  | none => exact hfn
  | some a => exact hfs a hx

private theorem noUnwindCallAt_loopAux {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} {A B : Type}
    {PA : A → Prop} {PB : B → Prop}
    {body : A → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) (A ⊕ B)}
    (hbody : ∀ a, PA a →
      ITree.NoUnwindCallWith Q (fun | .inl a' => PA a' | .inr b => PB b) (body a)) :
    ∀ n (t : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) (A ⊕ B)),
      (∀ m ≤ n, ITreeN.NoUnwindCallAt Q (fun | .inl a' => PA a' | .inr b => PB b) m (t.approx m)) →
      ITreeN.NoUnwindCallAt Q PB n ((ITree.loopAux body t).approx n)
  | 0, _, _ => trivial
  | n + 1, t, ht => by
    have ht_eq : ITree.fold t.unfold = t := LeanDev.ITree.ITree.fold_unfold t
    rw [← ht_eq] at ht ⊢
    cases htf : t.unfold with
    | ret s =>
      rw [htf, LeanDev.ITree.fold_ret] at ht
      have hs := ht 1 (Nat.succ_le_succ (Nat.zero_le _))
      cases s with
      | inl a' =>
        rw [LeanDev.ITree.fold_ret, LeanDev.ITree.loopAux_ret_inl, LeanDev.ITree.later_approx_succ]
        exact noUnwindCallAt_loopAux hbody n (body a') (fun m _ => hbody a' hs m)
      | inr b =>
        rw [LeanDev.ITree.fold_ret, LeanDev.ITree.loopAux_ret_inr, LeanDev.ITree.ret_approx_succ]
        exact hs
    | later t' =>
      rw [htf, LeanDev.ITree.fold_later] at ht
      rw [LeanDev.ITree.fold_later, LeanDev.ITree.loopAux_later, LeanDev.ITree.later_approx_succ]
      exact noUnwindCallAt_loopAux hbody n t' (fun m hm => ht (m + 1) (Nat.succ_le_succ hm))
    | vis i k =>
      rw [htf] at ht
      rcases i with ⟨fn, x⟩ | i₂
      · erw [LeanDev.ITree.fold_vis] at ht
        erw [LeanDev.ITree.fold_vis, LeanDev.ITree.loopAux_vis, LeanDev.ITree.vis_approx_succ]
        intro o ho
        exact noUnwindCallAt_loopAux hbody n (k o)
          (fun m hm => (ht (m + 1) (Nat.succ_le_succ hm)) o ho)
      · rcases i₂ with b | e
        · cases b
          · have ht1 := ht 1 (Nat.succ_le_succ (Nat.zero_le _))
            erw [LeanDev.ITree.fold_vis, LeanDev.ITree.vis_approx_succ] at ht1
            exact False.elim ht1
          · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.loopAux_vis, LeanDev.ITree.vis_approx_succ]
            trivial
          · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.loopAux_vis, LeanDev.ITree.vis_approx_succ]
            trivial
        · erw [LeanDev.ITree.fold_vis] at ht
          erw [LeanDev.ITree.fold_vis, LeanDev.ITree.loopAux_vis, LeanDev.ITree.vis_approx_succ]
          intro o
          exact noUnwindCallAt_loopAux hbody n (k o)
            (fun m hm => (ht (m + 1) (Nat.succ_le_succ hm)) o)

theorem noUnwindCallWith_loop {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} {A B : Type}
    {PA : A → Prop} {PB : B → Prop}
    {body : A → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) (A ⊕ B)} {a₀ : A}
    (ha₀ : PA a₀)
    (hbody : ∀ a, PA a →
      ITree.NoUnwindCallWith Q (fun | .inl a' => PA a' | .inr b => PB b) (body a)) :
    ITree.NoUnwindCallWith Q PB (ITree.loop body a₀) :=
  fun n => noUnwindCallAt_loopAux hbody n (body a₀) (fun m _ => hbody a₀ ha₀ m)

/-! ## Tier-3 `wrapPanicReturnData*` & `wrapPanicBackTuple*` Raw Unfolding Lemmas -/

theorem wrapPanicReturnData_pure_raw {E : Effect} (fd : FunDecl)
    (hmut : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.false)
    (p : ErasePanicReturn E fd) :
    wrapPanicReturnData (E := E) fd p = [] := by
  simp [wrapPanicReturnData, hmut]

theorem wrapPanicReturnData_mut_raw {E : Effect} (fd : FunDecl)
    (hmut : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.true)
    (p : ErasePanicReturn E fd) (p' : ErasePanicBackTuple E fd fd.regions) (hp : HEq p p') :
    wrapPanicReturnData (E := E) fd p = wrapPanicBackTuple fd fd.regions p' := by
  simp only [wrapPanicReturnData, hmut, dite_true]
  have heq : cast (by simp [ErasePanicReturn, hmut]) p = p' := eq_of_heq ((cast_heq _ p).trans hp)
  rw [heq]

theorem wrapPanicReturnDataNested_pure_raw {E : Effect} (fd : FunDecl)
    (hmut : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.false)
    (p : ErasePanicReturnNested E fd) :
    wrapPanicReturnDataNested (E := E) fd p = [] := by
  simp [wrapPanicReturnDataNested, hmut]

theorem wrapPanicReturnDataNested_mut_raw {E : Effect} (fd : FunDecl)
    (hmut : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.true)
    (p : ErasePanicReturnNested E fd) (p' : ErasePanicBackTupleNested E fd fd.regions)
    (hp : HEq p p') :
    wrapPanicReturnDataNested (E := E) fd p = wrapPanicBackTupleNested fd fd.regions p' := by
  simp only [wrapPanicReturnDataNested, hmut, dite_true]
  have heq : cast (by simp [ErasePanicReturnNested, hmut]) p = p' :=
    eq_of_heq ((cast_heq _ p).trans hp)
  rw [heq]

theorem wrapPanicBackTupleNested_single_inner {E : Effect} (fd : FunDecl) (ρ : RegionVar)
    (h : isNestedInnerRegion fd.params fd.retTy ρ = Bool.true)
    (r : ErasePanicBackTupleNested E fd [ρ])
    (bp : EraseBackClosure E (fd.pipeInDataTysPanicAt ρ) (fd.pipeOutDataTysPanicAt ρ))
    (bm : EraseBackClosure E (fd.mainInDataTysPanicAt ρ) (fd.mainOutDataTysAt ρ))
    (hr : HEq r (bp, bm))
    (b0 b1 : BackClosure E)
    (hp : wrapBackClosure (fd.pipeInDataTysPanicAt ρ) (fd.pipeOutDataTysPanicAt ρ) bp = b0)
    (hm : wrapBackClosure (fd.mainInDataTysPanicAt ρ) (fd.mainOutDataTysAt ρ) bm = b1) :
    wrapPanicBackTupleNested fd [ρ] r = [b0, b1] := by
  simp only [wrapPanicBackTupleNested, h, ↓reduceDIte]
  have heq : cast (by simp only [ErasePanicBackTupleNested, ErasePanicBackRegionNested, h, ↓reduceIte]) r = (bp, bm) :=
    eq_of_heq ((cast_heq _ r).trans hr)
  rw [heq, hp, hm]

theorem wrapPanicBackTupleNested_single_outer {E : Effect} (fd : FunDecl) (ρ : RegionVar)
    (h : isNestedInnerRegion fd.params fd.retTy ρ = Bool.false)
    (r : ErasePanicBackTupleNested E fd [ρ])
    (bm : EraseBackClosure E [] (fd.outerBackOutDataTysPanicAt ρ))
    (hr : HEq r bm)
    (b0 : BackClosure E)
    (hm : wrapBackClosure [] (fd.outerBackOutDataTysPanicAt ρ) bm = b0) :
    wrapPanicBackTupleNested fd [ρ] r = [b0] := by
  simp only [wrapPanicBackTupleNested, h, Bool.false_eq_true, ↓reduceDIte]
  have heq : cast (by simp only [ErasePanicBackTupleNested, ErasePanicBackRegionNested, h, Bool.false_eq_true, ↓reduceIte]) r = bm :=
    eq_of_heq ((cast_heq _ r).trans hr)
  rw [heq, hm]

theorem wrapPanicBackTupleNested_cons_inner {E : Effect} (fd : FunDecl) (ρ ρ₁ : RegionVar)
    (rs : List RegionVar)
    (h : isNestedInnerRegion fd.params fd.retTy ρ = Bool.true)
    (r : ErasePanicBackTupleNested E fd (ρ :: ρ₁ :: rs))
    (bp : EraseBackClosure E (fd.pipeInDataTysPanicAt ρ) (fd.pipeOutDataTysPanicAt ρ))
    (bm : EraseBackClosure E (fd.mainInDataTysPanicAt ρ) (fd.mainOutDataTysAt ρ))
    (btl : ErasePanicBackTupleNested E fd (ρ₁ :: rs))
    (hr : HEq r ((bp, bm), btl))
    (b0 b1 : BackClosure E) (btlRaw : List (BackClosure E))
    (hp : wrapBackClosure (fd.pipeInDataTysPanicAt ρ) (fd.pipeOutDataTysPanicAt ρ) bp = b0)
    (hm : wrapBackClosure (fd.mainInDataTysPanicAt ρ) (fd.mainOutDataTysAt ρ) bm = b1)
    (htl : wrapPanicBackTupleNested fd (ρ₁ :: rs) btl = btlRaw) :
    wrapPanicBackTupleNested fd (ρ :: ρ₁ :: rs) r = b0 :: b1 :: btlRaw := by
  have heq : r = cast (by simp only [ErasePanicBackTupleNested, ErasePanicBackRegionNested, h, ↓reduceIte]) ((bp, bm), btl) :=
    eq_of_heq (hr.trans (cast_heq _ _).symm)
  subst heq
  simp only [wrapPanicBackTupleNested, h, ↓reduceDIte]
  have hα : ErasePanicBackRegionNested E fd ρ =
      (EraseBackClosure E (fd.pipeInDataTysPanicAt ρ) (fd.pipeOutDataTysPanicAt ρ) ×
       EraseBackClosure E (fd.mainInDataTysPanicAt ρ) (fd.mainOutDataTysAt ρ)) := by
    simp only [ErasePanicBackRegionNested, h, ↓reduceIte]
  have hcast : ∀ {α₁ α₂ β : Type} (e : α₁ = α₂) (eprod : (α₁ × β) = (α₂ × β)) (a : α₂) (b : β),
      cast e (cast eprod.symm (a, b)).1 = a ∧ (cast eprod.symm (a, b)).2 = b := by
    intro _ _ _ e eprod a b; cases e; simp only [cast_eq]; exact ⟨trivial, trivial⟩
  obtain ⟨h1, h2⟩ := hcast hα (congrArg (fun Z => Z × ErasePanicBackTupleNested E fd (ρ₁ :: rs)) hα) (bp, bm) btl
  rw [h1, h2, hp, hm, htl]; rfl

theorem wrapPanicBackTupleNested_cons_outer {E : Effect} (fd : FunDecl) (ρ ρ₁ : RegionVar)
    (rs : List RegionVar)
    (h : isNestedInnerRegion fd.params fd.retTy ρ = Bool.false)
    (r : ErasePanicBackTupleNested E fd (ρ :: ρ₁ :: rs))
    (bm : EraseBackClosure E [] (fd.outerBackOutDataTysPanicAt ρ))
    (btl : ErasePanicBackTupleNested E fd (ρ₁ :: rs))
    (hr : HEq r (bm, btl))
    (b0 : BackClosure E) (btlRaw : List (BackClosure E))
    (hm : wrapBackClosure [] (fd.outerBackOutDataTysPanicAt ρ) bm = b0)
    (htl : wrapPanicBackTupleNested fd (ρ₁ :: rs) btl = btlRaw) :
    wrapPanicBackTupleNested fd (ρ :: ρ₁ :: rs) r = b0 :: btlRaw := by
  have heq : r = cast (by simp only [ErasePanicBackTupleNested, ErasePanicBackRegionNested, h, Bool.false_eq_true, ↓reduceIte]) (bm, btl) :=
    eq_of_heq (hr.trans (cast_heq _ _).symm)
  subst heq
  simp only [wrapPanicBackTupleNested, h, Bool.false_eq_true, ↓reduceDIte]
  have hα : ErasePanicBackRegionNested E fd ρ =
      EraseBackClosure E [] (fd.outerBackOutDataTysPanicAt ρ) := by
    simp only [ErasePanicBackRegionNested, h, Bool.false_eq_true, ↓reduceIte]
  have hcast : ∀ {α₁ α₂ β : Type} (e : α₁ = α₂) (eprod : (α₁ × β) = (α₂ × β)) (a : α₂) (b : β),
      cast e (cast eprod.symm (a, b)).1 = a ∧ (cast eprod.symm (a, b)).2 = b := by
    intro _ _ _ e eprod a b; cases e; simp only [cast_eq]; exact ⟨trivial, trivial⟩
  obtain ⟨h1, h2⟩ := hcast hα (congrArg (fun Z => Z × ErasePanicBackTupleNested E fd (ρ₁ :: rs)) hα) bm btl
  rw [h1, h2, hm, htl]; rfl

theorem wrapPanicReturnDataDag_pure_raw {E : Effect} (fd : FunDecl)
    (hmut : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.false)
    (p : ErasePanicReturnDag E fd) :
    wrapPanicReturnDataDag (E := E) fd p = [] := by
  simp [wrapPanicReturnDataDag, hmut]

theorem wrapPanicReturnDataDag_mut_raw {E : Effect} (fd : FunDecl)
    (hmut : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.true)
    (p : ErasePanicReturnDag E fd) (p' : ErasePanicBackTupleDag E fd fd.regions)
    (hp : HEq p p') :
    wrapPanicReturnDataDag (E := E) fd p = wrapPanicBackTupleDag fd fd.regions p' := by
  simp only [wrapPanicReturnDataDag, hmut, dite_true]
  have heq : cast (by simp [ErasePanicReturnDag, hmut]) p = p' :=
    eq_of_heq ((cast_heq _ p).trans hp)
  rw [heq]

theorem wrapPanicBackTupleDag_single_inner {E : Effect} (fd : FunDecl) (ρ : RegionVar)
    (h : fd.nestedInnerRegionsDag.contains ρ = Bool.true)
    (r : ErasePanicBackTupleDag E fd [ρ])
    (bp : EraseBackClosure E (fd.pipeInDataTysDagPanicAt ρ) (fd.pipeOutDataTysDagPanicAt ρ))
    (bm : EraseBackClosure E (fd.mainInDataTysDagPanicAt ρ) (fd.mainOutDataTysDagPanicAt ρ))
    (hr : HEq r (bp, bm))
    (b0 b1 : BackClosure E)
    (hp : wrapBackClosure (fd.pipeInDataTysDagPanicAt ρ) (fd.pipeOutDataTysDagPanicAt ρ) bp = b0)
    (hm : wrapBackClosure (fd.mainInDataTysDagPanicAt ρ) (fd.mainOutDataTysDagPanicAt ρ) bm = b1) :
    wrapPanicBackTupleDag fd [ρ] r = [b0, b1] := by
  simp only [wrapPanicBackTupleDag, h, ↓reduceDIte]
  have heq : cast (by simp only [ErasePanicBackTupleDag, ErasePanicBackRegionDag, h, ↓reduceIte]) r = (bp, bm) :=
    eq_of_heq ((cast_heq _ r).trans hr)
  rw [heq, hp, hm]

theorem wrapPanicBackTupleDag_single_outer {E : Effect} (fd : FunDecl) (ρ : RegionVar)
    (h : fd.nestedInnerRegionsDag.contains ρ = Bool.false)
    (r : ErasePanicBackTupleDag E fd [ρ])
    (bm : EraseBackClosure E (fd.mainInDataTysDagPanicAt ρ) (fd.mainOutDataTysDagPanicAt ρ))
    (hr : HEq r bm)
    (b0 : BackClosure E)
    (hm : wrapBackClosure (fd.mainInDataTysDagPanicAt ρ) (fd.mainOutDataTysDagPanicAt ρ) bm = b0) :
    wrapPanicBackTupleDag fd [ρ] r = [b0] := by
  simp only [wrapPanicBackTupleDag, h, Bool.false_eq_true, ↓reduceDIte]
  have heq : cast (by simp only [ErasePanicBackTupleDag, ErasePanicBackRegionDag, h, Bool.false_eq_true, ↓reduceIte]) r = bm :=
    eq_of_heq ((cast_heq _ r).trans hr)
  rw [heq, hm]

theorem wrapPanicBackTupleDag_cons_inner {E : Effect} (fd : FunDecl) (ρ ρ₁ : RegionVar)
    (rs : List RegionVar)
    (h : fd.nestedInnerRegionsDag.contains ρ = Bool.true)
    (r : ErasePanicBackTupleDag E fd (ρ :: ρ₁ :: rs))
    (bp : EraseBackClosure E (fd.pipeInDataTysDagPanicAt ρ) (fd.pipeOutDataTysDagPanicAt ρ))
    (bm : EraseBackClosure E (fd.mainInDataTysDagPanicAt ρ) (fd.mainOutDataTysDagPanicAt ρ))
    (btl : ErasePanicBackTupleDag E fd (ρ₁ :: rs))
    (hr : HEq r ((bp, bm), btl))
    (b0 b1 : BackClosure E) (btlRaw : List (BackClosure E))
    (hp : wrapBackClosure (fd.pipeInDataTysDagPanicAt ρ) (fd.pipeOutDataTysDagPanicAt ρ) bp = b0)
    (hm : wrapBackClosure (fd.mainInDataTysDagPanicAt ρ) (fd.mainOutDataTysDagPanicAt ρ) bm = b1)
    (htl : wrapPanicBackTupleDag fd (ρ₁ :: rs) btl = btlRaw) :
    wrapPanicBackTupleDag fd (ρ :: ρ₁ :: rs) r = b0 :: b1 :: btlRaw := by
  have heq : r = cast (by simp only [ErasePanicBackTupleDag, ErasePanicBackRegionDag, h, ↓reduceIte]) ((bp, bm), btl) :=
    eq_of_heq (hr.trans (cast_heq _ _).symm)
  subst heq
  simp only [wrapPanicBackTupleDag, h, ↓reduceDIte]
  have hα : ErasePanicBackRegionDag E fd ρ =
      (EraseBackClosure E (fd.pipeInDataTysDagPanicAt ρ) (fd.pipeOutDataTysDagPanicAt ρ) ×
       EraseBackClosure E (fd.mainInDataTysDagPanicAt ρ) (fd.mainOutDataTysDagPanicAt ρ)) := by
    simp only [ErasePanicBackRegionDag, h, ↓reduceIte]
  have hcast : ∀ {α₁ α₂ β : Type} (e : α₁ = α₂) (eprod : (α₁ × β) = (α₂ × β)) (a : α₂) (b : β),
      cast e (cast eprod.symm (a, b)).1 = a ∧ (cast eprod.symm (a, b)).2 = b := by
    intro _ _ _ e eprod a b; cases e; simp only [cast_eq]; exact ⟨trivial, trivial⟩
  obtain ⟨h1, h2⟩ := hcast hα (congrArg (fun Z => Z × ErasePanicBackTupleDag E fd (ρ₁ :: rs)) hα) (bp, bm) btl
  rw [h1, h2, hp, hm, htl]; rfl

theorem wrapPanicBackTupleDag_cons_outer {E : Effect} (fd : FunDecl) (ρ ρ₁ : RegionVar)
    (rs : List RegionVar)
    (h : fd.nestedInnerRegionsDag.contains ρ = Bool.false)
    (r : ErasePanicBackTupleDag E fd (ρ :: ρ₁ :: rs))
    (bm : EraseBackClosure E (fd.mainInDataTysDagPanicAt ρ) (fd.mainOutDataTysDagPanicAt ρ))
    (btl : ErasePanicBackTupleDag E fd (ρ₁ :: rs))
    (hr : HEq r (bm, btl))
    (b0 : BackClosure E) (btlRaw : List (BackClosure E))
    (hm : wrapBackClosure (fd.mainInDataTysDagPanicAt ρ) (fd.mainOutDataTysDagPanicAt ρ) bm = b0)
    (htl : wrapPanicBackTupleDag fd (ρ₁ :: rs) btl = btlRaw) :
    wrapPanicBackTupleDag fd (ρ :: ρ₁ :: rs) r = b0 :: btlRaw := by
  have heq : r = cast (by simp only [ErasePanicBackTupleDag, ErasePanicBackRegionDag, h, Bool.false_eq_true, ↓reduceIte]) (bm, btl) :=
    eq_of_heq (hr.trans (cast_heq _ _).symm)
  subst heq
  simp only [wrapPanicBackTupleDag, h, Bool.false_eq_true, ↓reduceDIte]
  have hα : ErasePanicBackRegionDag E fd ρ =
      EraseBackClosure E (fd.mainInDataTysDagPanicAt ρ) (fd.mainOutDataTysDagPanicAt ρ) := by
    simp only [ErasePanicBackRegionDag, h, Bool.false_eq_true, ↓reduceIte]
  have hcast : ∀ {α₁ α₂ β : Type} (e : α₁ = α₂) (eprod : (α₁ × β) = (α₂ × β)) (a : α₂) (b : β),
      cast e (cast eprod.symm (a, b)).1 = a ∧ (cast eprod.symm (a, b)).2 = b := by
    intro _ _ _ e eprod a b; cases e; simp only [cast_eq]; exact ⟨trivial, trivial⟩
  obtain ⟨h1, h2⟩ := hcast hα (congrArg (fun Z => Z × ErasePanicBackTupleDag E fd (ρ₁ :: rs)) hα) bm btl
  rw [h1, h2, hm, htl]; rfl

/-! ## Flat-to-Nested `finalContPanicITree` Lifting Lemma -/

private theorem nestedBackInDataTysPanicList_eq_of_noNested (fd : FunDecl)
    (hno : fd.nestedInnerRegions = []) :
    fd.nestedBackInDataTysPanicList = fd.regions.map (fun _ => ([] : List DataTy)) := by
  have hmem : ∀ ρ ∈ fd.regions, isNestedInnerRegion fd.params fd.retTy ρ = Bool.false := by
    intro ρ hρ
    cases hc : isNestedInnerRegion fd.params fd.retTy ρ with
    | false => rfl
    | true =>
      exfalso
      have hmem_filt : ρ ∈ fd.nestedInnerRegions := List.mem_filter.mpr ⟨hρ, hc⟩
      rw [hno] at hmem_filt
      cases hmem_filt
  unfold FunDecl.nestedBackInDataTysPanicList
  generalize fd.regions = rs at hmem
  induction rs with
  | nil => rfl
  | cons ρ rs ih =>
    have hρ := hmem ρ List.mem_cons_self
    have hrs := ih (fun r hr => hmem r (List.mem_cons_of_mem _ hr))
    rw [List.flatMap_cons, List.map_cons, hρ]
    simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, hrs]

theorem normalizeFinalBacksNestedPanic_eq_of_noNested {E : Effect} (fd : FunDecl)
    (hno : fd.nestedInnerRegions = []) (backs : List (BackClosure E)) :
    normalizeFinalBacksNestedPanic fd backs = normalizeFinalBacksPanic fd backs := by
  unfold normalizeFinalBacksNestedPanic normalizeFinalBacksPanic
  rw [nestedBackInDataTysPanicList_eq_of_noNested fd hno]
  dsimp only
  rw [List.length_map]
  split
  · have haux : ∀ (rs : List RegionVar) (bs : List (BackClosure E)),
        bs.length = rs.length →
        ((rs.map (fun _ => ([] : List DataTy))).zip bs).map
          (fun (inTys, b) => normalizeBackIn inTys b) =
        bs.map (normalizeBackIn []) := by
      intro rs
      induction rs with
      | nil =>
        intro bs hlen
        cases bs with | nil => rfl | cons _ _ => simp at hlen
      | cons r rs ih =>
        intro bs hlen
        cases bs with
        | nil => simp at hlen
        | cons b bs =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp [ih bs hlen]
    exact haux fd.regions backs ‹_›
  · rfl

theorem finalContNestedPanicITree_eq_of_noNested {E : Effect} (fd : FunDecl)
    (hno : fd.nestedInnerRegions = []) (absIds : List AbsId) (Ω₁_p : State) :
    @finalContNestedPanicITree E fd absIds Ω₁_p = @finalContPanicITree E fd absIds := by
  funext ρ
  simp only [finalContNestedPanicITree, finalContPanicITree]
  split <;> try rfl
  split <;> try rfl
  simp [adaptFinalBacksNestedPanic, hno, normalizeFinalBacksNestedPanic_eq_of_noNested fd hno]

/-! ## `PureDeepNoUnwind`, `deepNoUnwind` Combinators, & 3-Tier `wrapFnToSem*` Bridges -/

/-- Types containing no `ITree` computations satisfy `HasDeepNoUnwind.deepNoUnwind` for all values. -/
class PureDeepNoUnwind (α : Type) [HasDeepNoUnwind α] : Prop where
  all_deep : ∀ x : α, HasDeepNoUnwind.deepNoUnwind x

instance (priority := low) instPureDeepNoUnwindDefault {α : Type} :
    @PureDeepNoUnwind α instHasDeepNoUnwindDefault := ⟨fun _ => trivial⟩

instance instPureDeepNoUnwindProd {A B : Type} [HasDeepNoUnwind A] [HasDeepNoUnwind B]
    [PureDeepNoUnwind A] [PureDeepNoUnwind B] : PureDeepNoUnwind (A × B) :=
  ⟨fun p => ⟨PureDeepNoUnwind.all_deep p.1, PureDeepNoUnwind.all_deep p.2⟩⟩

instance instPureDeepNoUnwindSum {A B : Type} [HasDeepNoUnwind A] [HasDeepNoUnwind B]
    [PureDeepNoUnwind A] [PureDeepNoUnwind B] : PureDeepNoUnwind (A ⊕ B) :=
  ⟨fun | .inl a => PureDeepNoUnwind.all_deep a | .inr b => PureDeepNoUnwind.all_deep b⟩

instance instPureDeepNoUnwindOption {A : Type} [HasDeepNoUnwind A]
    [PureDeepNoUnwind A] : PureDeepNoUnwind (Option A) :=
  ⟨fun | none => trivial | some a => PureDeepNoUnwind.all_deep a⟩

instance instPureDeepNoUnwindArrow {A B : Type} [HasDeepNoUnwind B]
    [PureDeepNoUnwind B] : PureDeepNoUnwind (A → B) :=
  ⟨fun _ _ => PureDeepNoUnwind.all_deep (α := B) _⟩

theorem deepNoUnwind_app {A B : Type} [HasDeepNoUnwind B] {f : A → B}
    (hf : HasDeepNoUnwind.deepNoUnwind f) (a : A) :
    HasDeepNoUnwind.deepNoUnwind (f a) :=
  hf a

theorem deepNoUnwind_lam {A B : Type} [HasDeepNoUnwind B] {f : A → B}
    (hf : ∀ a, HasDeepNoUnwind.deepNoUnwind (f a)) :
    HasDeepNoUnwind.deepNoUnwind f :=
  hf

theorem deepNoUnwind_fst {A B : Type} [HasDeepNoUnwind A] [HasDeepNoUnwind B] {p : A × B}
    (hp : HasDeepNoUnwind.deepNoUnwind p) :
    HasDeepNoUnwind.deepNoUnwind p.1 :=
  hp.1

theorem deepNoUnwind_snd {A B : Type} [HasDeepNoUnwind A] [HasDeepNoUnwind B] {p : A × B}
    (hp : HasDeepNoUnwind.deepNoUnwind p) :
    HasDeepNoUnwind.deepNoUnwind p.2 :=
  hp.2

theorem deepNoUnwind_pair {A B : Type} [HasDeepNoUnwind A] [HasDeepNoUnwind B] {a : A} {b : B}
    (ha : HasDeepNoUnwind.deepNoUnwind a) (hb : HasDeepNoUnwind.deepNoUnwind b) :
    HasDeepNoUnwind.deepNoUnwind (a, b) :=
  ⟨ha, hb⟩

theorem deepNoUnwind_inl {A B : Type} [HasDeepNoUnwind A] [HasDeepNoUnwind B] {a : A}
    (ha : HasDeepNoUnwind.deepNoUnwind a) :
    HasDeepNoUnwind.deepNoUnwind (Sum.inl a : A ⊕ B) :=
  ha

theorem deepNoUnwind_inr {A B : Type} [HasDeepNoUnwind A] [HasDeepNoUnwind B] {b : B}
    (hb : HasDeepNoUnwind.deepNoUnwind b) :
    HasDeepNoUnwind.deepNoUnwind (Sum.inr b : A ⊕ B) :=
  hb

theorem deepNoUnwind_none {A : Type} [HasDeepNoUnwind A] :
    HasDeepNoUnwind.deepNoUnwind (none : Option A) :=
  trivial

theorem deepNoUnwind_some {A : Type} [HasDeepNoUnwind A] {a : A}
    (ha : HasDeepNoUnwind.deepNoUnwind a) :
    HasDeepNoUnwind.deepNoUnwind (some a) :=
  ha

theorem deepNoUnwind_empty {α : Type} [HasDeepNoUnwind α] (e : Empty) :
    HasDeepNoUnwind.deepNoUnwind (Empty.elim e : α) :=
  Empty.elim e

theorem deepNoUnwind_ite {α : Type} [HasDeepNoUnwind α] (c : Prop) [Decidable c] {t f : α}
    (ht : HasDeepNoUnwind.deepNoUnwind t) (hf : HasDeepNoUnwind.deepNoUnwind f) :
    HasDeepNoUnwind.deepNoUnwind (if c then t else f) := by
  split <;> assumption

theorem deepNoUnwind_dite {α : Type} [HasDeepNoUnwind α] (c : Prop) [Decidable c]
    {t : c → α} {f : ¬c → α}
    (ht : ∀ h, HasDeepNoUnwind.deepNoUnwind (t h))
    (hf : ∀ h, HasDeepNoUnwind.deepNoUnwind (f h)) :
    HasDeepNoUnwind.deepNoUnwind (if h : c then t h else f h) := by
  split
  · rename_i h; exact ht h
  · rename_i h; exact hf h

theorem deepNoUnwind_cond {α : Type} [HasDeepNoUnwind α] (c : Bool) {t f : α}
    (ht : HasDeepNoUnwind.deepNoUnwind t) (hf : HasDeepNoUnwind.deepNoUnwind f) :
    HasDeepNoUnwind.deepNoUnwind (cond c t f) := by
  cases c <;> assumption

theorem deepNoUnwind_bool_casesOn {α : Type} [HasDeepNoUnwind α] (c : Bool) {f t : α}
    (hf : HasDeepNoUnwind.deepNoUnwind f) (ht : HasDeepNoUnwind.deepNoUnwind t) :
    HasDeepNoUnwind.deepNoUnwind (Bool.casesOn (motive := fun _ => α) c f t) := by
  cases c <;> assumption

theorem deepNoUnwind_sum_casesOn {A B α : Type} [HasDeepNoUnwind A] [HasDeepNoUnwind B]
    [HasDeepNoUnwind α] {x : A ⊕ B} (hx : HasDeepNoUnwind.deepNoUnwind x)
    {fl : A → α} {fr : B → α}
    (hfl : ∀ a, HasDeepNoUnwind.deepNoUnwind a → HasDeepNoUnwind.deepNoUnwind (fl a))
    (hfr : ∀ b, HasDeepNoUnwind.deepNoUnwind b → HasDeepNoUnwind.deepNoUnwind (fr b)) :
    HasDeepNoUnwind.deepNoUnwind (Sum.casesOn (motive := fun _ => α) x fl fr) := by
  cases x with
  | inl a => exact hfl a hx
  | inr b => exact hfr b hx

theorem deepNoUnwind_prod_casesOn {A B α : Type} [HasDeepNoUnwind A] [HasDeepNoUnwind B]
    [HasDeepNoUnwind α] {x : A × B} (hx : HasDeepNoUnwind.deepNoUnwind x)
    {f : A → B → α}
    (hf : ∀ a b, HasDeepNoUnwind.deepNoUnwind a → HasDeepNoUnwind.deepNoUnwind b →
      HasDeepNoUnwind.deepNoUnwind (f a b)) :
    HasDeepNoUnwind.deepNoUnwind (Prod.casesOn (motive := fun _ => α) x f) := by
  rcases x with ⟨a, b⟩
  exact hf a b hx.1 hx.2

theorem deepNoUnwind_option_casesOn {A α : Type} [HasDeepNoUnwind A] [HasDeepNoUnwind α]
    {x : Option A} (hx : HasDeepNoUnwind.deepNoUnwind x)
    {fn : α} {fs : A → α}
    (hfn : HasDeepNoUnwind.deepNoUnwind fn)
    (hfs : ∀ a, HasDeepNoUnwind.deepNoUnwind a → HasDeepNoUnwind.deepNoUnwind (fs a)) :
    HasDeepNoUnwind.deepNoUnwind (Option.casesOn (motive := fun _ => α) x fn fs) := by
  cases x with
  | none => exact hfn
  | some a => exact hfs a hx

theorem catchUnwind_bind_tail_passthru {E : Effect} {R : Type}
    (u₀ : ITree (BaseE ⊕ₑ E) R)
    (k_sum : R ⊕ PUnit → ITree (BaseE ⊕ₑ E) (R ⊕ PUnit))
    (hk_inl : ∀ a, ITree.ret (.inl a) = k_sum (.inl a))
    (hk_inr : ∀ u : PUnit, ITree.ret (.inr u) = k_sum (.inr u)) :
    u₀.catchUnwind = ITree.bind u₀.catchUnwind k_sum := by
  have hk : k_sum = ITree.ret := by
    funext s
    cases s with
    | inl a => exact (hk_inl a).symm
    | inr u => exact (hk_inr u).symm
  rw [hk, LeanDev.ITree.bind_ret_right]

theorem wrapFnToSem_toDataTuple_tier2 {E : Effect} (fd : FunDecl) (f_lean : FnLean E fd)
    (hmutSig : fd.hasNonStaticMutSignature = Bool.true)
    (args : EraseTuple (fd.params.map Prod.snd)) :
    wrapFnToSem fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
      ITree.bind (f_lean args) (fun res => .ret (.inl (wrapReturnData fd res))) := by
  simp [wrapFnToSem_toDataTuple, hmutSig]

theorem wrapFnToSemNested_toDataTuple_tier2 {E : Effect} (fd : FunDecl)
    (f_lean : FnLeanNested E fd) (hmutSig : fd.hasNonStaticMutSignature = Bool.true)
    (args : EraseTuple (fd.params.map Prod.snd)) :
    wrapFnToSemNested fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
      ITree.bind (f_lean args) (fun res => .ret (.inl (wrapReturnDataNested fd res))) := by
  simp [wrapFnToSemNested_toDataTuple, hmutSig]

theorem wrapFnToSemDag_toDataTuple_tier2 {E : Effect} (fd : FunDecl)
    (f_lean : FnLeanDag E fd) (hmutSig : fd.hasNonStaticMutSignature = Bool.true)
    (args : EraseTuple (fd.params.map Prod.snd)) :
    wrapFnToSemDag fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
      ITree.bind (f_lean args) (fun res => .ret (.inl (wrapReturnDataDag fd res))) := by
  simp [wrapFnToSemDag_toDataTuple, hmutSig]

theorem wrapFnToSem_toDataTuple_tier1 {E : Effect} (fd : FunDecl) (f_lean : FnLean E fd)
    (hmutSig : fd.hasNonStaticMutSignature = Bool.false)
    (args : EraseTuple (fd.params.map Prod.snd)) :
    wrapFnToSem fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
      ITree.bind (f_lean args).catchUnwind (fun s =>
        Sum.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) (FnOutcome E)) s
          (fun res => .ret (.inl (wrapReturnData fd res)))
          (fun _ => .ret (.inr []))) := by
  rw [wrapFnToSem_toDataTuple]
  simp only [hmutSig, Bool.false_eq_true, ↓reduceIte]
  congr 1; funext s; cases s with | inl _ => rfl | inr u => cases u; rfl

theorem wrapFnToSemNested_toDataTuple_tier1 {E : Effect} (fd : FunDecl)
    (f_lean : FnLeanNested E fd) (hmutSig : fd.hasNonStaticMutSignature = Bool.false)
    (args : EraseTuple (fd.params.map Prod.snd)) :
    wrapFnToSemNested fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
      ITree.bind (f_lean args).catchUnwind (fun s =>
        Sum.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) (FnOutcome E)) s
          (fun res => .ret (.inl (wrapReturnDataNested fd res)))
          (fun _ => .ret (.inr []))) := by
  rw [wrapFnToSemNested_toDataTuple]
  simp only [hmutSig, Bool.false_eq_true, ↓reduceIte]
  congr 1; funext s; cases s with | inl _ => rfl | inr u => cases u; rfl

theorem wrapFnToSemDag_toDataTuple_tier1 {E : Effect} (fd : FunDecl)
    (f_lean : FnLeanDag E fd) (hmutSig : fd.hasNonStaticMutSignature = Bool.false)
    (args : EraseTuple (fd.params.map Prod.snd)) :
    wrapFnToSemDag fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
      ITree.bind (f_lean args).catchUnwind (fun s =>
        Sum.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) (FnOutcome E)) s
          (fun res => .ret (.inl (wrapReturnDataDag fd res)))
          (fun _ => .ret (.inr []))) := by
  rw [wrapFnToSemDag_toDataTuple]
  simp only [hmutSig, Bool.false_eq_true, ↓reduceIte]
  congr 1; funext s; cases s with | inl _ => rfl | inr u => cases u; rfl

theorem wrapFnToSem_toDataTuple_tier1_noUnwind {E : Effect}
    (fd : FunDecl) (f_lean : FnLean E fd) {P : EraseReturn E fd → Prop}
    (hmutSig : fd.hasNonStaticMutSignature = Bool.false)
    (args : EraseTuple (fd.params.map Prod.snd))
    (hno : ITree.NoUnwindWith P (f_lean args)) :
    wrapFnToSem fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
      ITree.bind (f_lean args) (fun res => .ret (.inl (wrapReturnData fd res))) := by
  rw [wrapFnToSem_toDataTuple_tier1 fd f_lean hmutSig args,
    bind_catchUnwind_of_noUnwindWith hno]

theorem wrapFnToSemNested_toDataTuple_tier1_noUnwind {E : Effect}
    (fd : FunDecl) (f_lean : FnLeanNested E fd) {P : EraseReturnNested E fd → Prop}
    (hmutSig : fd.hasNonStaticMutSignature = Bool.false)
    (args : EraseTuple (fd.params.map Prod.snd))
    (hno : ITree.NoUnwindWith P (f_lean args)) :
    wrapFnToSemNested fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
      ITree.bind (f_lean args) (fun res => .ret (.inl (wrapReturnDataNested fd res))) := by
  rw [wrapFnToSemNested_toDataTuple_tier1 fd f_lean hmutSig args,
    bind_catchUnwind_of_noUnwindWith hno]

theorem wrapFnToSemDag_toDataTuple_tier1_noUnwind {E : Effect}
    (fd : FunDecl) (f_lean : FnLeanDag E fd) {P : EraseReturnDag E fd → Prop}
    (hmutSig : fd.hasNonStaticMutSignature = Bool.false)
    (args : EraseTuple (fd.params.map Prod.snd))
    (hno : ITree.NoUnwindWith P (f_lean args)) :
    wrapFnToSemDag fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
      ITree.bind (f_lean args) (fun res => .ret (.inl (wrapReturnDataDag fd res))) := by
  rw [wrapFnToSemDag_toDataTuple_tier1 fd f_lean hmutSig args,
    bind_catchUnwind_of_noUnwindWith hno]

theorem wrapFnToSemPanic_toDataTuple_sum {E : Effect} (fd : FunDecl) (f_lean : FnLeanPanic E fd)
    (args : EraseTuple (fd.params.map Prod.snd)) :
    wrapFnToSemPanic fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
      ITree.bind (f_lean args) (fun s =>
        Sum.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) (FnOutcome E)) s
          (fun res => .ret (.inl (wrapReturnData fd res)))
          (fun pbs => .ret (.inr (wrapPanicReturnData fd pbs)))) := by
  rw [wrapFnToSemPanic_toDataTuple]
  congr 1; funext s; cases s <;> rfl

theorem wrapFnToSemPanicNested_toDataTuple_sum {E : Effect} (fd : FunDecl)
    (f_lean : FnLeanPanicNested E fd) (args : EraseTuple (fd.params.map Prod.snd)) :
    wrapFnToSemPanicNested fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
      ITree.bind (f_lean args) (fun s =>
        Sum.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) (FnOutcome E)) s
          (fun res => .ret (.inl (wrapReturnDataNested fd res)))
          (fun pbs => .ret (.inr (wrapPanicReturnDataNested fd pbs)))) := by
  rw [wrapFnToSemPanicNested_toDataTuple]
  congr 1; funext s; cases s <;> rfl

theorem wrapFnToSemPanicDag_toDataTuple_sum {E : Effect} (fd : FunDecl)
    (f_lean : FnLeanPanicDag E fd) (args : EraseTuple (fd.params.map Prod.snd)) :
    wrapFnToSemPanicDag fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
      ITree.bind (f_lean args) (fun s =>
        Sum.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) (FnOutcome E)) s
          (fun res => .ret (.inl (wrapReturnDataDag fd res)))
          (fun pbs => .ret (.inr (wrapPanicReturnDataDag fd pbs)))) := by
  rw [wrapFnToSemPanicDag_toDataTuple]
  congr 1; funext s; cases s <;> rfl

end LeanDev.LLBCSharp
