import Lean
import LeanDev.ITree.Delab
import LeanDev.Elab.TranslateITree
import LeanDev.Elab.TranslateITreeDag
import LeanDev.Translation.Syntax
import LeanDev.Translation.InferRemSlots
import LeanDev.LLBCSharp.Basic.CongrFnEnv

namespace LeanDev.LLBCSharp

open LeanDev.ITree (Effect ITree BaseE SumE CallE)

/-! ## Equational Lemmas for Native ITree Extraction -/

theorem buildLoopITree_hom {E : Effect} {R : Type} {A₁ B₁ : Type}
    (g : A₁ → SemEnv E) (h : B₁ → Nat × SemEnv E)
    (body₁ : A₁ → ITree (BaseE ⊕ₑ E) (A₁ ⊕ B₁))
    (e_body : ContITree E (SemEnv E ⊕ (Nat × SemEnv E)))
    (K_exit : List (ContITree E R))
    (hstep : ∀ a, ITree.bind (body₁ a) (fun y => .ret (Sum.map g h y)) = e_body (g a))
    (a₀ : A₁) :
    buildLoopITree e_body K_exit (g a₀) =
      ITree.bind (ITree.loop body₁ a₀) fun b =>
        let (j, ρ_exit) := h b
        match K_exit[j]? with | some k_j => k_j ρ_exit | none => ITree.ub := by
  dsimp only [buildLoopITree]
  rw [← loop_hom_bind g h body₁ e_body hstep a₀, LeanDev.ITree.bind_assoc]
  congr 1; funext b; rw [LeanDev.ITree.bind_ret]; rcases h b with ⟨_, _⟩; rfl

theorem bind_cond_dist {E : Effect} {R S : Type} (c : Bool) (t f : ITree E R)
    (k : R → ITree E S) :
    ITree.bind (cond c t f) k = cond c (ITree.bind t k) (ITree.bind f k) := by
  cases c <;> rfl

theorem bind_bool_casesOn {E : Effect} {R S : Type} (c : Bool)
    (f t : ITree E R) (k : R → ITree E S) :
    ITree.bind (Bool.casesOn (motive := fun _ => ITree E R) c f t) k =
      Bool.casesOn (motive := fun _ => ITree E S) c (ITree.bind f k) (ITree.bind t k) := by
  cases c <;> rfl

theorem bind_ite_dist {E : Effect} {R S : Type} (c : Prop) [Decidable c]
    (t f : ITree E R) (k : R → ITree E S) :
    ITree.bind (if c then t else f) k = if c then ITree.bind t k else ITree.bind f k := by
  split <;> rfl

theorem bind_sum_casesOn {E : Effect} {A B R S : Type} (x : A ⊕ B)
    (fl : A → ITree E R) (fr : B → ITree E R) (k : R → ITree E S) :
    ITree.bind (Sum.casesOn (motive := fun _ => ITree E R) x fl fr) k =
      Sum.casesOn (motive := fun _ => ITree E S) x
        (fun a => ITree.bind (fl a) k) (fun b => ITree.bind (fr b) k) := by
  cases x <;> rfl

theorem bind_prod_casesOn {E : Effect} {A B R S : Type} (x : A × B)
    (f : A → B → ITree E R) (k : R → ITree E S) :
    ITree.bind (Prod.casesOn (motive := fun _ => ITree E R) x f) k =
      Prod.casesOn (motive := fun _ => ITree E S) x (fun a b => ITree.bind (f a b) k) := by
  cases x; rfl

theorem bind_ret_pair {E : Effect} {A B C : Type} (a : A) (b : B) (k : A × B → ITree E C) :
    ITree.bind (ITree.ret (a, b)) k = k (a, b) :=
  LeanDev.ITree.bind_ret (a, b) k

theorem mrec_bool_casesOn {F : Type} {Args Ret : F → Type} {E : Effect}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {R : Type} (c : Bool) (f t : ITree (CallE F Args Ret ⊕ₑ E) R) :
    ITree.mrec D (Bool.casesOn (motive := fun _ => ITree _ R) c f t) =
      Bool.casesOn (motive := fun _ => ITree _ R) c (ITree.mrec D f) (ITree.mrec D t) := by
  cases c <;> rfl

theorem mrec_ite_dist {F : Type} {Args Ret : F → Type} {E : Effect}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {R : Type} (c : Prop) [Decidable c] (t f : ITree (CallE F Args Ret ⊕ₑ E) R) :
    ITree.mrec D (if c then t else f) = if c then ITree.mrec D t else ITree.mrec D f := by
  split <;> rfl

theorem mrec_sum_casesOn {F : Type} {Args Ret : F → Type} {E : Effect}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {A B R : Type} (x : A ⊕ B)
    (fl : A → ITree (CallE F Args Ret ⊕ₑ E) R)
    (fr : B → ITree (CallE F Args Ret ⊕ₑ E) R) :
    ITree.mrec D (Sum.casesOn (motive := fun _ => ITree _ R) x fl fr) =
      Sum.casesOn (motive := fun _ => ITree _ R) x
        (fun a => ITree.mrec D (fl a)) (fun b => ITree.mrec D (fr b)) := by
  cases x <;> rfl

theorem mrec_dite_dist {F : Type} {Args Ret : F → Type} {E : Effect}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {R : Type} (c : Prop) [Decidable c]
    (t : c → ITree (CallE F Args Ret ⊕ₑ E) R) (f : ¬c → ITree (CallE F Args Ret ⊕ₑ E) R) :
    ITree.mrec D (dite c t f) = dite c (fun h => ITree.mrec D (t h)) (fun h => ITree.mrec D (f h)) := by
  split <;> rfl

theorem mrec_cond_dist {F : Type} {Args Ret : F → Type} {E : Effect}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {R : Type} (c : Bool) (t f : ITree (CallE F Args Ret ⊕ₑ E) R) :
    ITree.mrec D (cond c t f) = cond c (ITree.mrec D t) (ITree.mrec D f) := by
  cases c <;> rfl

theorem mrec_prod_casesOn {F : Type} {Args Ret : F → Type} {E : Effect}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {A B R : Type} (x : A × B) (g : A → B → ITree (CallE F Args Ret ⊕ₑ E) R) :
    ITree.mrec D (Prod.casesOn (motive := fun _ => ITree _ R) x g) =
      Prod.casesOn (motive := fun _ => ITree _ R) x (fun a b => ITree.mrec D (g a b)) := by
  cases x; rfl

theorem mrec_option_casesOn {F : Type} {Args Ret : F → Type} {E : Effect}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {A R : Type} (x : Option A)
    (fn : ITree (CallE F Args Ret ⊕ₑ E) R)
    (fs : A → ITree (CallE F Args Ret ⊕ₑ E) R) :
    ITree.mrec D (Option.casesOn (motive := fun _ => ITree _ R) x fn fs) =
      Option.casesOn (motive := fun _ => ITree _ R) x
        (ITree.mrec D fn) (fun a => ITree.mrec D (fs a)) := by
  cases x <;> rfl

theorem deepNoUnwind_loop {E : Effect} {A B : Type} [HasDeepNoUnwind A] [HasDeepNoUnwind B]
    {body : A → ITree (BaseE ⊕ₑ E) (A ⊕ B)} {a₀ : A}
    (ha₀ : HasDeepNoUnwind.deepNoUnwind a₀)
    (hbody : ∀ a, HasDeepNoUnwind.deepNoUnwind a → HasDeepNoUnwind.deepNoUnwind (body a)) :
    HasDeepNoUnwind.deepNoUnwind (ITree.loop body a₀) :=
  noUnwindWith_loop ha₀ fun a ha =>
    noUnwindWith_mono (fun | .inl _ => id | .inr _ => id) (hbody a ha)

theorem noUnwindCallWith_loop_deep {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} {A B : Type}
    [HasDeepNoUnwind A] [HasDeepNoUnwind B]
    {body : A → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) (A ⊕ B)} {a₀ : A}
    (ha₀ : HasDeepNoUnwind.deepNoUnwind a₀)
    (hbody : ∀ a, HasDeepNoUnwind.deepNoUnwind a →
      ITree.NoUnwindCallWith Q HasDeepNoUnwind.deepNoUnwind (body a)) :
    ITree.NoUnwindCallWith Q HasDeepNoUnwind.deepNoUnwind (ITree.loop body a₀) := by
  refine noUnwindCallWith_loop ha₀ fun a ha n => ?_
  have hbn := hbody a ha n
  have hmono : ∀ m (t : LeanDev.ITree.ITreeN (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) (A ⊕ B) m),
      ITreeN.NoUnwindCallAt Q HasDeepNoUnwind.deepNoUnwind m t →
      ITreeN.NoUnwindCallAt Q
        (fun | .inl a' => HasDeepNoUnwind.deepNoUnwind a' | .inr b => HasDeepNoUnwind.deepNoUnwind b) m t := by
    intro m
    induction m with
    | zero => intro _ _; trivial
    | succ m ih =>
      intro t ht
      cases t with
      | ret s => cases s <;> exact ht
      | later t' => exact ih t' ht
      | vis i k =>
        rcases i with ⟨fn, x⟩ | i₂
        · exact fun o ho => ih (k o) (ht o ho)
        · rcases i₂ with b | e
          · cases b
            · exact False.elim ht
            · trivial
            · trivial
          · exact fun o => ih (k o) (ht o)
  exact hmono n _ hbn

theorem deepNoUnwind_mrec_unit {A R : Type} {E : Effect} [HasDeepNoUnwind R]
    (D : Unit → A → ITree (CallE Unit (fun _ => A) (fun _ => R) ⊕ₑ (BaseE ⊕ₑ E)) R)
    (hD : ∀ x : A,
      ITree.NoUnwindCallWith (fun _ => HasDeepNoUnwind.deepNoUnwind)
        HasDeepNoUnwind.deepNoUnwind (D () x)) :
    HasDeepNoUnwind.deepNoUnwind
      (fun args : A => ITree.mrec D (D () args)) :=
  fun args => noUnwindWith_mrec (fun | (), x => hD x) (hD args)

theorem catchUnwind_ret_sum {E : Effect} {R : Type} (v : R ⊕ PUnit) :
    (Sum.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) R) v
      (fun r => ITree.ret r)
      (fun _ => ITree.unwind)).catchUnwind = ITree.ret v := by
  cases v with
  | inl r => exact LeanDev.ITree.catchUnwind_ret r
  | inr u => cases u; exact LeanDev.ITree.catchUnwind_unwind

theorem catchUnwind_sum_casesOn_deep {E : Effect} {A B R : Type}
    [HasDeepNoUnwind A] [HasDeepNoUnwind B]
    {x : A ⊕ B} (hx : HasDeepNoUnwind.deepNoUnwind x)
    {fl_c : A → ITree (BaseE ⊕ₑ E) R} {fr_c : B → ITree (BaseE ⊕ₑ E) R}
    {fl_s : A → ITree (BaseE ⊕ₑ E) (R ⊕ PUnit)} {fr_s : B → ITree (BaseE ⊕ₑ E) (R ⊕ PUnit)}
    (hfl : ∀ a, HasDeepNoUnwind.deepNoUnwind a → (fl_c a).catchUnwind = fl_s a)
    (hfr : ∀ b, HasDeepNoUnwind.deepNoUnwind b → (fr_c b).catchUnwind = fr_s b) :
    (Sum.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) R) x fl_c fr_c).catchUnwind =
      Sum.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) (R ⊕ PUnit)) x fl_s fr_s := by
  cases x with
  | inl a => exact hfl a hx
  | inr b => exact hfr b hx

theorem catchUnwind_prod_casesOn_deep {E : Effect} {A B R : Type}
    [HasDeepNoUnwind A] [HasDeepNoUnwind B]
    {x : A × B} (hx : HasDeepNoUnwind.deepNoUnwind x)
    {f_c : A → B → ITree (BaseE ⊕ₑ E) R}
    {f_s : A → B → ITree (BaseE ⊕ₑ E) (R ⊕ PUnit)}
    (hf : ∀ a b, HasDeepNoUnwind.deepNoUnwind a → HasDeepNoUnwind.deepNoUnwind b →
      (f_c a b).catchUnwind = f_s a b) :
    (Prod.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) R) x f_c).catchUnwind =
      Prod.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) (R ⊕ PUnit)) x f_s := by
  rcases x with ⟨a, b⟩
  exact hf a b hx.1 hx.2

theorem catchUnwind_option_casesOn_deep {E : Effect} {A R : Type}
    [HasDeepNoUnwind A]
    {x : Option A} (hx : HasDeepNoUnwind.deepNoUnwind x)
    {fn_c : ITree (BaseE ⊕ₑ E) R} {fs_c : A → ITree (BaseE ⊕ₑ E) R}
    {fn_s : ITree (BaseE ⊕ₑ E) (R ⊕ PUnit)} {fs_s : A → ITree (BaseE ⊕ₑ E) (R ⊕ PUnit)}
    (hfn : fn_c.catchUnwind = fn_s)
    (hfs : ∀ a, HasDeepNoUnwind.deepNoUnwind a → (fs_c a).catchUnwind = fs_s a) :
    (Option.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) R) x fn_c fs_c).catchUnwind =
      Option.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) (R ⊕ PUnit)) x fn_s fs_s := by
  cases x with
  | none => exact hfn
  | some a => exact hfs a hx

theorem bind_catchUnwind_sum_ret {E : Effect} {A X Y : Type}
    (t : ITree (BaseE ⊕ₑ E) A) (f : A → X) (y₀ : Y) :
    ITree.bind t.catchUnwind (fun s =>
      Sum.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) (X ⊕ Y)) s
        (fun res => .ret (.inl (f res)))
        (fun _ => .ret (.inr y₀))) =
    ITree.bind t.catchUnwind (fun r =>
      .ret (Sum.casesOn (motive := fun _ => X ⊕ Y) r
        (fun res => .inl (f res))
        (fun _ => .inr y₀))) := by
  congr 1; funext s; cases s <;> rfl

theorem bind_tier3_sum_ret {E : Effect} {A B X Y : Type}
    (t : ITree (BaseE ⊕ₑ E) (A ⊕ B)) (f : A → X) (g : B → Y) :
    ITree.bind t (fun s =>
      Sum.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) (X ⊕ Y)) s
        (fun res => .ret (.inl (f res)))
        (fun pbs => .ret (.inr (g pbs)))) =
    ITree.bind t (fun r =>
      .ret (Sum.casesOn (motive := fun _ => X ⊕ Y) r
        (fun res => .inl (f res))
        (fun pbs => .inr (g pbs)))) := by
  congr 1; funext s; cases s <;> rfl

theorem mrec_call_eq {F : Type} {Args Ret : F → Type} {E : Effect}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {fn : F} {f : Args fn → ITree E (Ret fn)} (hf : ∀ y, ITree.mrec D (D fn y) = f y) (x : Args fn) :
    ITree.mrec D (ITree.call fn x) = ITree.later (f x) := by
  rw [LeanDev.ITree.mrec_call, hf x]

theorem mrec_bind_call_later {F : Type} {Args Ret : F → Type} {E : Effect}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {fn : F} {f : Args fn → ITree E (Ret fn)} (hf : ∀ y, ITree.mrec D (D fn y) = f y)
    (x : Args fn) {S : Type} {k' : Ret fn → ITree (CallE F Args Ret ⊕ₑ E) S}
    {k : Ret fn → ITree E S} (hk : ∀ r, ITree.mrec D (k' r) = k r) :
    ITree.mrec D (ITree.bind (ITree.call fn x) k') = ITree.later (ITree.bind (f x) k) := by
  rw [LeanDev.ITree.mrec_bind, mrec_call_eq D hf x, LeanDev.ITree.bind_later]
  congr 2; exact funext hk

theorem mrec_bind_call_bind {F : Type} {Args Ret : F → Type} {E : Effect}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {fn : F} {f : Args fn → ITree E (Ret fn)} (hf : ∀ y, ITree.mrec D (D fn y) = f y)
    (x : Args fn) {S : Type} {k' : Ret fn → ITree (CallE F Args Ret ⊕ₑ E) S}
    {k : Ret fn → ITree E S} (hk : ∀ r, ITree.mrec D (k' r) = k r) :
    ITree.mrec D (ITree.bind (ITree.call fn x) k') = ITree.bind (ITree.later (f x)) k := by
  rw [mrec_bind_call_later D hf x hk, LeanDev.ITree.bind_later]

/-! ## Live-State Schema & `restrictToState` Agreement Helpers -/

def Val.findSymTy? (σ : SymId) : Val → Option DataTy
  | .sym σ' τ | .symB σ' τ => if σ' == σ then some (eraseTyData τ) else none
  | .borrowMut _ v | .loanShr _ v | .left v _ | .right v _ => v.findSymTy? σ
  | .pair v₀ v₁ => (v₀.findSymTy? σ).orElse (fun _ => v₁.findSymTy? σ)
  | _ => none

def State.findSymTy (Ω : State) (σ : SymId) : DataTy :=
  let fromEnv := (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun p => p.2.findSymTy? σ)
  let fromAbs := Ω.abs.findSome? (fun A =>
    (A.vals.findSome? (Val.findSymTy? σ)).orElse fun _ =>
      A.projs.findSome? fun p => if p.symId == σ then some (eraseTyData p.ty) else none)
  (fromEnv.orElse (fun _ => fromAbs)).getD .int

def State.liveIdentSchema (Ω : State) : List (Ident × DataTy) :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).filterMap fun (id, v) =>
    if v.isBot = Bool.false then some (id, eraseTyData (stateValTy Ω v)) else none

def State.liveSymSchema (Ω : State) : List (SymId × DataTy) :=
  Ω.allSymsI.eraseDups.map fun σ => (σ, Ω.findSymTy σ)

theorem restrictToState_eq_of_lists {E : Effect} (Ω : State) (ρ₁ ρ₂ : SemEnv E)
    (ids : List Ident) (syms : List SymId) (absIds staticAbsIds : List AbsId)
    (hids : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).all (fun p =>
      if p.2.isBot = Bool.false then ids.contains p.1 else Bool.true) = Bool.true)
    (hsyms : Ω.allSymsI.all (fun σ => syms.contains σ) = Bool.true)
    (habs : ∀ A ∈ Ω.abs,
      (A.regions = [staticRegion] ∧ A.absId ∈ staticAbsIds) ∨
      (A.isStatic = Bool.false ∧ A.absId ∈ absIds))
    (hagreeIds : ∀ id ∈ ids, ρ₁.getVar (identKey id) = ρ₂.getVar (identKey id))
    (hagreeSyms : ∀ σ ∈ syms, ρ₁.getVar (.sym σ) = ρ₂.getVar (.sym σ))
    (hagreeBacks : ∀ a ∈ absIds, ρ₁.getBack a = ρ₂.getBack a)
    (hagreeStaticBacks : ∀ a ∈ staticAbsIds,
      (ρ₁.getBack a).isSome = (ρ₂.getBack a).isSome) :
    ρ₁.restrictToState Ω = ρ₂.restrictToState Ω := by
  refine SemEnv.restrictToState_eq_of_live_agree Ω ρ₁ ρ₂ ?_ ?_ ?_
  · intro id v hid hnb
    have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hid
    have hall := List.all_eq_true.mp hids (id, v) hmem
    simp only [hnb, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hall
    exact hagreeIds id hall
  · intro σ hsym
    have hmem : σ ∈ Ω.allSymsI := State.containsSym_iff_mem_allSymsI.mp hsym
    have hall := List.all_eq_true.mp hsyms σ hmem
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hall
    exact hagreeSyms σ hall
  · intro A hA
    rcases habs A hA with ⟨hreg, hmemS⟩ | ⟨hns, hmemF⟩
    · rw [(RegionAbs.isStatic_iff A).mpr hreg]
      simp [hagreeStaticBacks A.absId hmemS]
    · rw [hns]
      simp [hagreeBacks A.absId hmemF]

theorem abs_mem_static_or {absIds staticAbsIds : List AbsId} {A : RegionAbs}
    (hreg : A.regions = [staticRegion])
    (hmem : staticAbsIds.contains A.absId = Bool.true) :
    (A.regions = [staticRegion] ∧ A.absId ∈ staticAbsIds) ∨
    (A.isStatic = Bool.false ∧ A.absId ∈ absIds) :=
  Or.inl ⟨hreg, List.contains_iff_mem.mp hmem⟩

theorem abs_mem_nonStatic_or {absIds staticAbsIds : List AbsId} {A : RegionAbs}
    (hns : A.isStatic = Bool.false)
    (hmem : absIds.contains A.absId = Bool.true) :
    (A.regions = [staticRegion] ∧ A.absId ∈ staticAbsIds) ∨
    (A.isStatic = Bool.false ∧ A.absId ∈ absIds) :=
  Or.inr ⟨hns, List.contains_iff_mem.mp hmem⟩

def unitBackClosure {E : Effect} : BackClosure E := fun _ => .ret []

theorem getBack_restrictToState_nonStatic_of_findAbs? {E : Effect} (Ω : State) (ρ : SemEnv E)
    {aId : AbsId} {A : RegionAbs}
    (hfind : Ω.findAbs? aId = some A)
    (hns : A.isStatic = Bool.false) :
    (ρ.restrictToState Ω).getBack aId = ρ.getBack aId := by
  have hfind' : Ω.abs.find? (fun B => B.absId == aId) = some A := hfind
  have hbeq := List.find?_some hfind'
  have hid : A.absId = aId := eq_of_beq hbeq
  rw [← hid] at hfind ⊢
  exact SemEnv.getBack_restrictToState_of_findAbs? Ω ρ hfind hns

theorem getBack_restrictToState_static_some {E : Effect} (Ω : State) (ρ : SemEnv E)
    {aId : AbsId} {A : RegionAbs} {b₀ : BackClosure E}
    (hfind : Ω.findAbs? aId = some A)
    (hreg : A.regions = [staticRegion])
    (hb : ρ.getBack aId = some b₀) :
    (ρ.restrictToState Ω).getBack aId = some unitBackClosure := by
  have hfind' : Ω.abs.find? (fun B => B.absId == aId) = some A := hfind
  have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some hfind'
  have hbeq := List.find?_some hfind'
  have hid : A.absId = aId := eq_of_beq hbeq
  rw [← hid] at hfind hb ⊢
  rw [SemEnv.getBack_restrictToState_eq Ω ρ hA, hb, hfind]
  simp [(RegionAbs.isStatic_iff A).mpr hreg]
  rfl

theorem isSome_eq_of_eq_some {α : Type _} {o₁ o₂ : Option α} {x₁ x₂ : α}
    (h₁ : o₁ = some x₁) (h₂ : o₂ = some x₂) : o₁.isSome = o₂.isSome := by
  rw [h₁, h₂]
  rfl

def mkLoopRawEnv {E : Effect} (vars : List (VarKey × DataTy))
    (xs : EraseTupleD (vars.map Prod.snd)) : SemEnv E :=
  ((vars.map Prod.fst).zip (toDataTupleD (vars.map Prod.snd) xs)).foldl
    (fun acc (k, dv) => acc.setVar k dv) SemEnv.empty

def mkLoopRawEnvBacks {E : Effect} (vars : List (VarKey × DataTy)) (absIds : List AbsId)
    (xs : EraseTupleD (vars.map Prod.snd)) (bs : List (BackClosure E)) : SemEnv E :=
  (absIds.zip bs).foldl (fun acc (a, b) => acc.setBack a b) (mkLoopRawEnv vars xs)

theorem foldl_setBack_getVar {E : Effect} (l : List (AbsId × BackClosure E))
    (ρ : SemEnv E) (k : VarKey) :
    (l.foldl (fun acc (a, b) => acc.setBack a b) ρ).getVar k = ρ.getVar k := by
  induction l generalizing ρ with
  | nil => rfl
  | cons p tl ih => exact ih (ρ.setBack p.1 p.2)

theorem foldl_setVar_getBack {E : Effect} (l : List (VarKey × DataVal))
    (ρ : SemEnv E) (a : AbsId) :
    (l.foldl (fun acc (k, dv) => acc.setVar k dv) ρ).getBack a = ρ.getBack a := by
  induction l generalizing ρ with
  | nil => rfl
  | cons p tl ih => exact ih (ρ.setVar p.1 p.2)

theorem getVar_mkLoopRawEnvBacks {E : Effect} (vars : List (VarKey × DataTy))
    (absIds : List AbsId) (xs : EraseTupleD (vars.map Prod.snd)) (bs : List (BackClosure E))
    (k : VarKey) :
    (mkLoopRawEnvBacks vars absIds xs bs).getVar k = (mkLoopRawEnv (E := E) vars xs).getVar k :=
  foldl_setBack_getVar (absIds.zip bs) (mkLoopRawEnv (E := E) vars xs) k

theorem getBack_mkLoopRawEnv {E : Effect} (vars : List (VarKey × DataTy))
    (xs : EraseTupleD (vars.map Prod.snd)) (a : AbsId) :
    (mkLoopRawEnv (E := E) vars xs).getBack a = none :=
  foldl_setVar_getBack _ SemEnv.empty a

theorem list_forall_mem_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x :=
  fun _ h => absurd h List.not_mem_nil

theorem list_forall_mem_cons {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (hx : P x) (hxs : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy'
  · exact hx
  · exact hxs y hy'

theorem bind_dite_dist {E : Effect} {R S : Type} (c : Prop) [Decidable c]
    (t : c → ITree E R) (f : ¬c → ITree E R) (k : R → ITree E S) :
    ITree.bind (dite c t f) k = dite c (fun h => ITree.bind (t h) k) (fun h => ITree.bind (f h) k) := by
  split <;> rfl

theorem itree_bind_congr {E : Effect} {R S : Type} {t₁ t₂ : ITree E R} {k₁ k₂ : R → ITree E S}
    (ht : t₁ = t₂) (hk : ∀ r, k₁ r = k₂ r) : ITree.bind t₁ k₁ = ITree.bind t₂ k₂ := by
  subst ht; exact congrArg (ITree.bind t₁) (funext hk)

theorem itree_bind_congr_left {E : Effect} {R S : Type} {t₁ t₂ : ITree E R} (k : R → ITree E S)
    (ht : t₁ = t₂) : ITree.bind t₁ k = ITree.bind t₂ k := by
  subst ht; rfl

theorem itree_later_congr {E : Effect} {R : Type} {t₁ t₂ : ITree E R} (ht : t₁ = t₂) :
    ITree.later t₁ = ITree.later t₂ := congrArg ITree.later ht

theorem ite_eq_congr {α : Type _} (c : Prop) [Decidable c] {t₁ t₂ f₁ f₂ : α}
    (ht : t₁ = t₂) (hf : f₁ = f₂) : (if c then t₁ else f₁) = (if c then t₂ else f₂) := by
  subst ht; subst hf; rfl

theorem dite_eq_congr {α : Type _} (c : Prop) [Decidable c] {t₁ t₂ : c → α} {f₁ f₂ : ¬c → α}
    (ht : ∀ h, t₁ h = t₂ h) (hf : ∀ h, f₁ h = f₂ h) : dite c t₁ f₁ = dite c t₂ f₂ := by
  split
  · rename_i h; exact ht h
  · rename_i h; exact hf h

theorem cond_eq_congr {α : Type _} (c : Bool) {t₁ t₂ f₁ f₂ : α}
    (ht : t₁ = t₂) (hf : f₁ = f₂) : cond c t₁ f₁ = cond c t₂ f₂ := by
  subst ht; subst hf; rfl

theorem bool_casesOn_eq_congr {α : Type _} (c : Bool) {f₁ f₂ t₁ t₂ : α}
    (hf : f₁ = f₂) (ht : t₁ = t₂) :
    Bool.casesOn (motive := fun _ => α) c f₁ t₁ = Bool.casesOn (motive := fun _ => α) c f₂ t₂ := by
  subst hf; subst ht; rfl

theorem sum_casesOn_eq_congr {A B α : Type _} (x : A ⊕ B) {fl₁ fl₂ : A → α} {fr₁ fr₂ : B → α}
    (hl : ∀ a, fl₁ a = fl₂ a) (hr : ∀ b, fr₁ b = fr₂ b) :
    Sum.casesOn (motive := fun _ => α) x fl₁ fr₁ = Sum.casesOn (motive := fun _ => α) x fl₂ fr₂ := by
  cases x with | inl a => exact hl a | inr b => exact hr b

theorem prod_casesOn_eq_congr {A B α : Type _} (x : A × B) {f₁ f₂ : A → B → α}
    (hf : ∀ a b, f₁ a b = f₂ a b) :
    Prod.casesOn (motive := fun _ => α) x f₁ = Prod.casesOn (motive := fun _ => α) x f₂ := by
  cases x with | mk a b => exact hf a b

theorem sum_casesOn_apply {A B α : Type _} (x : A ⊕ B) (f : A ⊕ B → α) :
    Sum.casesOn (motive := fun _ => α) x (fun a => f (Sum.inl a)) (fun b => f (Sum.inr b)) = f x := by
  cases x <;> rfl

theorem prod_casesOn_apply {A B α : Type _} (x : A × B) (f : A × B → α) :
    Prod.casesOn (motive := fun _ => α) x (fun a b => f (a, b)) = f x := by
  cases x; rfl

theorem wrapBackClosure_eq_normalizeBackIn {E : Effect}
    (inTys outTys : List DataTy) (b : EraseBackClosure E inTys outTys) (b₀ : BackClosure E)
    (hb : ∀ y : EraseTupleD inTys,
      ITree.bind (b y) (fun out => .ret (toDataTupleD outTys out)) = b₀ (toDataTupleD inTys y)) :
    wrapBackClosure inTys outTys b = normalizeBackIn inTys b₀ := by
  funext inVals; exact hb (fromDataTupleD inTys inVals)

structure TypedBackClosure (E : Effect) (inTys outTys : List DataTy) where
  raw   : BackClosure E
  clean : EraseBackClosure E inTys outTys
  hspec : ∀ args : EraseTupleD inTys,
    ITree.bind (clean args) (fun out => .ret (toDataTupleD outTys out)) =
      raw (toDataTupleD inTys args)

theorem bind_typedBackClosure_toDataTupleD {E : Effect} (inTys outTys : List DataTy)
    (b : TypedBackClosure E inTys outTys) (args : EraseTupleD inTys)
    {R : Type} (k : List DataVal → ITree (BaseE ⊕ₑ E) R) :
    ITree.bind (b.raw (toDataTupleD inTys args)) k =
      ITree.bind (b.clean args) (fun out => k (toDataTupleD outTys out)) := by
  rw [← b.hspec args, LeanDev.ITree.bind_assoc]
  congr 1; funext out; rw [LeanDev.ITree.bind_ret]

theorem bind_loop_hom_proj {E : Effect} {A A' B B' R : Type}
    (g : A → A') (h : B → B')
    (f : A → ITree E (A ⊕ B)) (f' : A' → ITree E (A' ⊕ B'))
    (k : B → ITree E R) (k' : B' → ITree E R)
    (hstep : ∀ a, ITree.bind (f a) (fun y => .ret (Sum.map g h y)) = f' (g a))
    (hk : ∀ b, k b = k' (h b)) (a : A) :
    ITree.bind (ITree.loop f a) k = ITree.bind (ITree.loop f' (g a)) k' := by
  rw [← loop_hom_bind g h f f' hstep a, LeanDev.ITree.bind_assoc]
  congr 1; funext b; simp [LeanDev.ITree.bind_ret, hk]

theorem sum_casesOn_sum_map {A₁ A₂ B₁ B₂ C : Type _}
    (g : A₁ → A₂) (h : B₁ → B₂) (x : A₁ ⊕ B₁) (kl : A₂ → C) (kr : B₂ → C) :
    Sum.casesOn (motive := fun _ => C) x (fun a => kl (g a)) (fun b => kr (h b)) =
      Sum.casesOn (motive := fun _ => C) (Sum.map g h x) kl kr := by
  cases x <;> rfl

deriving instance Lean.ToExpr for LLBC.ModelTy
deriving instance Lean.ToExpr for LLBC.ModelVal
deriving instance Lean.ToExpr for LLBC.AdtFlags
deriving instance Lean.ToExpr for LLBC.DataTy

mutual
  private def llbcTyListToExpr : LLBC.TyList → Lean.Expr
    | .nil => Lean.mkConst ``LLBC.TyList.nil
    | .cons hd tl => Lean.mkApp2 (Lean.mkConst ``LLBC.TyList.cons) (llbcTyToExpr hd) (llbcTyListToExpr tl)

  private def llbcAdtSpecToExpr : LLBC.AdtSpec → Lean.Expr
    | .mk name args szm1 model flags regionArgs regionBackModels =>
      Lean.mkAppN (Lean.mkConst ``LLBC.AdtSpec.mk)
        #[Lean.toExpr name, llbcTyListToExpr args, Lean.toExpr szm1,
          Lean.toExpr model, Lean.toExpr flags,
          Lean.toExpr regionArgs, Lean.toExpr regionBackModels]

  private def llbcTyToExpr : LLBC.Ty → Lean.Expr
    | .bool => Lean.mkConst ``LLBC.Ty.bool
    | .int => Lean.mkConst ``LLBC.Ty.int
    | .unit => Lean.mkConst ``LLBC.Ty.unit
    | .pair τ₀ τ₁ => Lean.mkApp2 (Lean.mkConst ``LLBC.Ty.pair) (llbcTyToExpr τ₀) (llbcTyToExpr τ₁)
    | .sum τ₀ τ₁ => Lean.mkApp2 (Lean.mkConst ``LLBC.Ty.sum) (llbcTyToExpr τ₀) (llbcTyToExpr τ₁)
    | .ref ρ τ => Lean.mkApp2 (Lean.mkConst ``LLBC.Ty.ref) (Lean.toExpr ρ) (llbcTyToExpr τ)
    | .refMut ρ τ => Lean.mkApp2 (Lean.mkConst ``LLBC.Ty.refMut) (Lean.toExpr ρ) (llbcTyToExpr τ)
    | .rawPtr τ => Lean.mkApp (Lean.mkConst ``LLBC.Ty.rawPtr) (llbcTyToExpr τ)
    | .unsafeCell τ => Lean.mkApp (Lean.mkConst ``LLBC.Ty.unsafeCell) (llbcTyToExpr τ)
    | .adt s => Lean.mkApp (Lean.mkConst ``LLBC.Ty.adt) (llbcAdtSpecToExpr s)
end

instance : Lean.ToExpr LLBC.TyList where
  toTypeExpr := Lean.mkConst ``LLBC.TyList
  toExpr := llbcTyListToExpr

instance : Lean.ToExpr LLBC.AdtSpec where
  toTypeExpr := Lean.mkConst ``LLBC.AdtSpec
  toExpr := llbcAdtSpecToExpr

instance : Lean.ToExpr LLBC.Ty where
  toTypeExpr := Lean.mkConst ``LLBC.Ty
  toExpr := llbcTyToExpr

deriving instance Lean.ToExpr for Ident
deriving instance Lean.ToExpr for Lit
deriving instance Lean.ToExpr for Ty
deriving instance Lean.ToExpr for Val
deriving instance Lean.ToExpr for AbsProj
deriving instance Lean.ToExpr for RegionAbs
deriving instance Lean.ToExpr for ValStep
deriving instance Lean.ToExpr for Hole
deriving instance Lean.ToExpr for StateRelStep

def stateFromEntries (entries : List (Ident × Val)) (abs : List RegionAbs) : State :=
  { env := (entries.foldl (fun (acc : State) (p : Ident × Val) => acc.set p.1 p.2) State.empty).env,
    abs := abs }

instance : Lean.ToExpr State where
  toTypeExpr := Lean.mkConst ``State
  toExpr s := Lean.mkApp2 (Lean.mkConst ``stateFromEntries) (Lean.toExpr s.env.toList) (Lean.toExpr s.abs)

deriving instance Lean.ToExpr for JoinCert

theorem wrapReturnData_eq_of_parts {E : Effect} (fd : FunDecl)
    (hmut : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.true)
    {ret_c : eraseTy fd.retTy} {bs_c : EraseBackTuple E fd fd.regions}
    {dv_ret : DataVal} {backs : List (BackClosure E)}
    (hret : toDataVal fd.retTy ret_c = dv_ret)
    (hbs : wrapBackTuple fd fd.regions bs_c = backs) :
    wrapReturnData (E := E) fd (cast (by simp [EraseReturn, hmut]) (ret_c, bs_c)) = (dv_ret, backs) := by
  simp only [wrapReturnData, hmut, dite_true, cast_cast, cast_eq, hret, hbs]

theorem wrapReturnData_pure_eq {E : Effect} (fd : FunDecl)
    (hmut : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.false)
    {ret_c : eraseTy fd.retTy} {dv_ret : DataVal}
    (hret : toDataVal fd.retTy ret_c = dv_ret) :
    wrapReturnData (E := E) fd (cast (by simp [EraseReturn, hmut]) ret_c) = (dv_ret, []) := by
  simp only [wrapReturnData, hmut, Bool.false_eq_true, dite_false, cast_cast, cast_eq, hret]

theorem wrapReturnDataDag_eq_of_parts {E : Effect} (fd : FunDecl)
    (hmut : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.true)
    {ret_c : eraseTy fd.retTy} {bs_c : EraseBackTupleDag E fd fd.regions}
    {dv_ret : DataVal} {backs : List (BackClosure E)}
    (hret : toDataVal fd.retTy ret_c = dv_ret)
    (hbs : wrapBackTupleDag fd fd.regions bs_c = backs) :
    wrapReturnDataDag (E := E) fd (cast (by simp [EraseReturnDag, hmut]) (ret_c, bs_c)) = (dv_ret, backs) := by
  simp only [wrapReturnDataDag, hmut, dite_true, cast_cast, cast_eq, hret, hbs]

theorem wrapReturnDataDag_pure_eq {E : Effect} (fd : FunDecl)
    (hmut : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.false)
    {ret_c : eraseTy fd.retTy} {dv_ret : DataVal}
    (hret : toDataVal fd.retTy ret_c = dv_ret) :
    wrapReturnDataDag (E := E) fd (cast (by simp [EraseReturnDag, hmut]) ret_c) = (dv_ret, []) := by
  simp only [wrapReturnDataDag, hmut, Bool.false_eq_true, dite_false, cast_cast, cast_eq, hret]

theorem map_bool_casesOn {α β : Type _} (f : α → β) (c : Bool) (a b : α) :
    f (Bool.casesOn (motive := fun _ => α) c a b) =
      Bool.casesOn (motive := fun _ => β) c (f a) (f b) := by
  cases c <;> rfl

theorem map_sum_casesOn {A B α β : Type _} (f : α → β) (x : A ⊕ B)
    (fl : A → α) (fr : B → α) :
    f (Sum.casesOn (motive := fun _ => α) x fl fr) =
      Sum.casesOn (motive := fun _ => β) x (fun a => f (fl a)) (fun b => f (fr b)) := by
  cases x <;> rfl

theorem map_prod_casesOn {A B α β : Type _} (f : α → β) (x : A × B) (g : A → B → α) :
    f (Prod.casesOn (motive := fun _ => α) x g) =
      Prod.casesOn (motive := fun _ => β) x (fun a b => f (g a b)) := by
  cases x; rfl

theorem map_cond {α β : Type _} (f : α → β) (c : Bool) (t e : α) :
    f (cond c t e) = cond c (f t) (f e) := by
  cases c <;> rfl

theorem map_ite {α β : Type _} (f : α → β) (c : Prop) [Decidable c] (t e : α) :
    f (if c then t else e) = if c then f t else f e := by
  split <;> rfl

theorem map_ite_bool {α β : Type _} (f : α → β) (c : Bool) (t e : α) :
    f (if c = true then t else e) = Bool.casesOn (motive := fun _ => β) c (f e) (f t) := by
  cases c <;> rfl

theorem bind_option_casesOn {E : Effect} {α R S : Type} (o : Option α)
    (fn : ITree E R) (fs : α → ITree E R) (k : R → ITree E S) :
    ITree.bind (Option.casesOn (motive := fun _ => ITree E R) o fn fs) k =
      Option.casesOn (motive := fun _ => ITree E S) o
        (ITree.bind fn k) (fun a => ITree.bind (fs a) k) := by
  cases o <;> rfl

theorem option_casesOn_eq_congr {α β : Type _} (o : Option α) {fn₁ fn₂ : β} {fs₁ fs₂ : α → β}
    (hn : fn₁ = fn₂) (hs : ∀ a, fs₁ a = fs₂ a) :
    Option.casesOn (motive := fun _ => β) o fn₁ fs₁ =
      Option.casesOn (motive := fun _ => β) o fn₂ fs₂ := by
  cases o <;> simp [hn, hs]

theorem applyAbsBackWrap_nil {E : Effect} (σ : SymId)
    (wrapA : RegionAbs → BackClosure E → BackClosure E) (ρ : SemEnv E) :
    applyAbsBackWrap? σ wrapA [] ρ = some ρ := rfl

theorem applyAbsBackWrap_skip {E : Effect} (σ : SymId)
    (wrapA : RegionAbs → BackClosure E → BackClosure E)
    (A : RegionAbs) (As : List RegionAbs) (ρ : SemEnv E)
    (h : (A.projs.any (fun p => p.isProjLoans && (p.symId == σ))) = Bool.false) :
    applyAbsBackWrap? σ wrapA (A :: As) ρ = applyAbsBackWrap? σ wrapA As ρ := by
  simp [applyAbsBackWrap?, h]

theorem applyAbsBackWrap_hit {E : Effect} (σ : SymId)
    (wrapA : RegionAbs → BackClosure E → BackClosure E)
    (A : RegionAbs) (As : List RegionAbs) (ρ : SemEnv E) (backA : BackClosure E)
    (h : (A.projs.any (fun p => p.isProjLoans && (p.symId == σ))) = Bool.true)
    (hget : ρ.getBack A.absId = some backA) :
    applyAbsBackWrap? σ wrapA (A :: As) ρ =
      applyAbsBackWrap? σ wrapA As (ρ.setBack A.absId (wrapA A backA)) := by
  simp [applyAbsBackWrap?, h, hget]

/-- Computable non-recursor boolean `DataVal` matcher for compiled ITrees. -/
def matchBoolDataVal {α : Type} (dv : DataVal) (t f u : α) : α :=
  match dv with
  | .lit (.bool true) => t
  | .lit (.bool false) => f
  | _ => u

theorem bind_matchBoolDataVal {E : Effect} {R S : Type} (dv : DataVal)
    (t f u : ITree E R) (k : R → ITree E S) :
    ITree.bind (matchBoolDataVal dv t f u) k =
      matchBoolDataVal dv (ITree.bind t k) (ITree.bind f k) (ITree.bind u k) := by
  cases dv with
  | lit l => cases l with | bool b => cases b <;> rfl | int _ => rfl | unit => rfl
  | _ => rfl

theorem matchBoolDataVal_eq_congr {α : Type} (dv : DataVal) {t₁ t₂ f₁ f₂ u₁ u₂ : α}
    (ht : t₁ = t₂) (hf : f₁ = f₂) (hu : u₁ = u₂) :
    matchBoolDataVal dv t₁ f₁ u₁ = matchBoolDataVal dv t₂ f₂ u₂ := by
  subst ht; subst hf; subst hu; rfl

theorem matchBoolDataVal_eq_of {α : Type} (f : DataVal → α) (t f₀ u : α)
    (ht : t = f (.lit (.bool true))) (hf : f₀ = f (.lit (.bool false)))
    (huInt : ∀ n, u = f (.lit (.int n))) (huUnit : u = f (.lit .unit))
    (huPair : ∀ a b, u = f (.pair a b)) (huInl : ∀ a, u = f (.inl a))
    (huInr : ∀ b, u = f (.inr b)) (huPtr : ∀ bi off, u = f (.rawPtr bi off))
    (huCell : ∀ cid, u = f (.cellId cid)) (huAdt : ∀ name mv, u = f (.adt name mv))
    (dv : DataVal) : matchBoolDataVal dv t f₀ u = f dv := by
  cases dv with
  | lit l => cases l with
    | bool b => cases b <;> simp [matchBoolDataVal, ht, hf]
    | int n => exact huInt n
    | unit => exact huUnit
  | pair a b => exact huPair a b
  | inl a => exact huInl a
  | inr b => exact huInr b
  | rawPtr bi off => exact huPtr bi off
  | cellId cid => exact huCell cid
  | adt name mv => exact huAdt name mv

/-- Computable non-recursor sum `DataVal` matcher for compiled ITrees. -/
def matchSumDataVal {α : Type} (dv : DataVal) (fl fr : DataVal → α) (u : α) : α :=
  match dv with
  | .inl a => fl a
  | .inr b => fr b
  | _ => u

theorem bind_matchSumDataVal {E : Effect} {R S : Type} (dv : DataVal)
    (fl fr : DataVal → ITree E R) (u : ITree E R) (k : R → ITree E S) :
    ITree.bind (matchSumDataVal dv fl fr u) k =
      matchSumDataVal dv (fun a => ITree.bind (fl a) k) (fun b => ITree.bind (fr b) k) (ITree.bind u k) := by
  cases dv <;> rfl

theorem matchSumDataVal_eq_congr {α : Type} (dv : DataVal) {fl₁ fl₂ fr₁ fr₂ : DataVal → α} {u₁ u₂ : α}
    (hl : ∀ a, fl₁ a = fl₂ a) (hr : ∀ b, fr₁ b = fr₂ b) (hu : u₁ = u₂) :
    matchSumDataVal dv fl₁ fr₁ u₁ = matchSumDataVal dv fl₂ fr₂ u₂ := by
  cases dv <;> simp [matchSumDataVal, hl, hr, hu]

theorem matchSumDataVal_eq_of {α : Type} (f : DataVal → α) (fl fr : DataVal → α) (u : α)
    (hl : ∀ a, fl a = f (.inl a)) (hr : ∀ b, fr b = f (.inr b))
    (huBoolFalse : u = f (.lit (.bool false))) (huBoolTrue : u = f (.lit (.bool true)))
    (huInt : ∀ n, u = f (.lit (.int n)))
    (huUnit : u = f (.lit .unit)) (huPair : ∀ a b, u = f (.pair a b))
    (huPtr : ∀ bi off, u = f (.rawPtr bi off))
    (huCell : ∀ cid, u = f (.cellId cid)) (huAdt : ∀ name mv, u = f (.adt name mv)) (dv : DataVal) :
    matchSumDataVal dv fl fr u = f dv := by
  cases dv with
  | lit l => cases l with
    | bool b => cases b with | false => exact huBoolFalse | true => exact huBoolTrue
    | int n => exact huInt n
    | unit => exact huUnit
  | pair a b => exact huPair a b
  | inl a => exact hl a
  | inr b => exact hr b
  | rawPtr bi off => exact huPtr bi off
  | cellId cid => exact huCell cid
  | adt name mv => exact huAdt name mv

/-- Computable non-recursor `LLBC.Lit` matcher for compiled ITrees. -/
def matchLitCases {α : Type} (l : LLBC.Lit) (onFalse onTrue : α) (onInt : Int → α) (onUnit : α) : α :=
  match l with
  | .bool false => onFalse
  | .bool true => onTrue
  | .int n => onInt n
  | .unit => onUnit

theorem bind_matchLitCases {E : Effect} {R S : Type} (l : LLBC.Lit)
    (onFalse onTrue : ITree E R) (onInt : Int → ITree E R) (onUnit : ITree E R) (k : R → ITree E S) :
    ITree.bind (matchLitCases l onFalse onTrue onInt onUnit) k =
      matchLitCases l (ITree.bind onFalse k) (ITree.bind onTrue k)
        (fun n => ITree.bind (onInt n) k) (ITree.bind onUnit k) := by
  cases l with
  | bool b => cases b <;> rfl
  | int _ => rfl
  | unit => rfl

theorem matchLitCases_eq_congr {α : Type} (l : LLBC.Lit)
    {of₁ of₂ ot₁ ot₂ : α} {oi₁ oi₂ : Int → α} {ou₁ ou₂ : α}
    (hf : of₁ = of₂) (ht : ot₁ = ot₂) (hi : ∀ n, oi₁ n = oi₂ n) (hu : ou₁ = ou₂) :
    matchLitCases l of₁ ot₁ oi₁ ou₁ = matchLitCases l of₂ ot₂ oi₂ ou₂ := by
  cases l with
  | bool b => cases b <;> simp [matchLitCases, hf, ht]
  | int n => simp [matchLitCases, hi]
  | unit => simp [matchLitCases, hu]

/-- Computable non-recursor general `DataVal` matcher fallback for compiled ITrees. -/
def matchDataValCases {α : Type} (dv : DataVal)
    (onLit : LLBC.Lit → α) (onPair : DataVal → DataVal → α)
    (onInl : DataVal → α) (onInr : DataVal → α) (onPtr : Nat → Nat → α)
    (onCell : LLBC.CellId → α) (onAdt : LLBC.AdtName → LLBC.ModelVal → α) : α :=
  match dv with
  | .lit l => onLit l
  | .pair a b => onPair a b
  | .inl a => onInl a
  | .inr b => onInr b
  | .rawPtr bi off => onPtr bi off
  | .cellId cid => onCell cid
  | .adt name mv => onAdt name mv

theorem bind_matchDataValCases {E : Effect} {R S : Type} (dv : DataVal)
    (onLit : LLBC.Lit → ITree E R) (onPair : DataVal → DataVal → ITree E R)
    (onInl onInr : DataVal → ITree E R) (onPtr : Nat → Nat → ITree E R)
    (onCell : LLBC.CellId → ITree E R) (onAdt : LLBC.AdtName → LLBC.ModelVal → ITree E R)
    (k : R → ITree E S) :
    ITree.bind (matchDataValCases dv onLit onPair onInl onInr onPtr onCell onAdt) k =
      matchDataValCases dv (fun l => ITree.bind (onLit l) k)
        (fun a b => ITree.bind (onPair a b) k) (fun a => ITree.bind (onInl a) k)
        (fun b => ITree.bind (onInr b) k) (fun bi off => ITree.bind (onPtr bi off) k)
        (fun cid => ITree.bind (onCell cid) k) (fun name mv => ITree.bind (onAdt name mv) k) := by
  cases dv <;> rfl

theorem matchDataValCases_eq_congr {α : Type} (dv : DataVal)
    {ol₁ ol₂ : LLBC.Lit → α} {op₁ op₂ : DataVal → DataVal → α}
    {oi₁ oi₂ or₁ or₂ : DataVal → α} {ou₁ ou₂ : Nat → Nat → α}
    {oc₁ oc₂ : LLBC.CellId → α} {oa₁ oa₂ : LLBC.AdtName → LLBC.ModelVal → α}
    (hl : ∀ l, ol₁ l = ol₂ l) (hp : ∀ a b, op₁ a b = op₂ a b)
    (hi : ∀ a, oi₁ a = oi₂ a) (hr : ∀ b, or₁ b = or₂ b) (hu : ∀ bi off, ou₁ bi off = ou₂ bi off)
    (hc : ∀ cid, oc₁ cid = oc₂ cid) (ha : ∀ name mv, oa₁ name mv = oa₂ name mv) :
    matchDataValCases dv ol₁ op₁ oi₁ or₁ ou₁ oc₁ oa₁ =
      matchDataValCases dv ol₂ op₂ oi₂ or₂ ou₂ oc₂ oa₂ := by
  cases dv <;> simp [matchDataValCases, hl, hp, hi, hr, hu, hc, ha]

theorem matchDataValCases_eq_of {α : Type} (f : DataVal → α)
    (onFalse onTrue : α) (onInt : Int → α) (onUnit : α)
    (onPair : DataVal → DataVal → α) (onInl onInr : DataVal → α) (onPtr : Nat → Nat → α)
    (onCell : LLBC.CellId → α) (onAdt : LLBC.AdtName → LLBC.ModelVal → α)
    (hbf : onFalse = f (.lit (.bool false))) (hbt : onTrue = f (.lit (.bool true)))
    (hi : ∀ n, onInt n = f (.lit (.int n))) (hu : onUnit = f (.lit .unit))
    (hp : ∀ a b, onPair a b = f (.pair a b)) (hl : ∀ a, onInl a = f (.inl a))
    (hr : ∀ b, onInr b = f (.inr b)) (hptr : ∀ bi off, onPtr bi off = f (.rawPtr bi off))
    (hcell : ∀ cid, onCell cid = f (.cellId cid))
    (hadt : ∀ name mv, onAdt name mv = f (.adt name mv))
    (dv : DataVal) :
    matchDataValCases dv (fun l => matchLitCases l onFalse onTrue onInt onUnit)
      onPair onInl onInr onPtr onCell onAdt = f dv := by
  cases dv with
  | lit l => cases l with
    | bool b => cases b with | false => exact hbf | true => exact hbt
    | int n => exact hi n
    | unit => exact hu
  | pair a b => exact hp a b
  | inl a => exact hl a
  | inr b => exact hr b
  | rawPtr bi off => exact hptr bi off
  | cellId cid => exact hcell cid
  | adt name mv => exact hadt name mv

theorem bind_matchDataValCases_lit {E : Effect} {R S : Type} (dv : DataVal)
    (onFalse onTrue : ITree E R) (onInt : Int → ITree E R) (onUnit : ITree E R)
    (onPair : DataVal → DataVal → ITree E R) (onInl onInr : DataVal → ITree E R)
    (onPtr : Nat → Nat → ITree E R) (onCell : LLBC.CellId → ITree E R)
    (onAdt : LLBC.AdtName → LLBC.ModelVal → ITree E R) (k : R → ITree E S) :
    ITree.bind (matchDataValCases dv (fun l => matchLitCases l onFalse onTrue onInt onUnit)
      onPair onInl onInr onPtr onCell onAdt) k =
      matchDataValCases dv
        (fun l => matchLitCases l (ITree.bind onFalse k) (ITree.bind onTrue k)
          (fun n => ITree.bind (onInt n) k) (ITree.bind onUnit k))
        (fun a b => ITree.bind (onPair a b) k) (fun a => ITree.bind (onInl a) k)
        (fun b => ITree.bind (onInr b) k) (fun bi off => ITree.bind (onPtr bi off) k)
        (fun cid => ITree.bind (onCell cid) k) (fun name mv => ITree.bind (onAdt name mv) k) := by
  cases dv with
  | lit l => cases l with | bool b => cases b <;> rfl | int _ => rfl | unit => rfl
  | _ => rfl

theorem map_matchBoolDataVal {α β : Type} (g : α → β) (dv : DataVal) (t f u : α) :
    g (matchBoolDataVal dv t f u) = matchBoolDataVal dv (g t) (g f) (g u) := by
  cases dv with
  | lit l => cases l with | bool b => cases b <;> rfl | int _ => rfl | unit => rfl
  | _ => rfl

theorem map_matchSumDataVal {α β : Type} (g : α → β) (dv : DataVal)
    (fl fr : DataVal → α) (u : α) :
    g (matchSumDataVal dv fl fr u) =
      matchSumDataVal dv (fun a => g (fl a)) (fun b => g (fr b)) (g u) := by
  cases dv <;> rfl

theorem map_matchLitCases {α β : Type} (g : α → β) (l : LLBC.Lit)
    (onFalse onTrue : α) (onInt : Int → α) (onUnit : α) :
    g (matchLitCases l onFalse onTrue onInt onUnit) =
      matchLitCases l (g onFalse) (g onTrue) (fun n => g (onInt n)) (g onUnit) := by
  cases l with
  | bool b => cases b <;> rfl
  | int _ => rfl
  | unit => rfl

theorem map_matchDataValCases {α β : Type} (g : α → β) (dv : DataVal)
    (onLit : LLBC.Lit → α) (onPair : DataVal → DataVal → α)
    (onInl onInr : DataVal → α) (onPtr : Nat → Nat → α)
    (onCell : LLBC.CellId → α) (onAdt : LLBC.AdtName → LLBC.ModelVal → α) :
    g (matchDataValCases dv onLit onPair onInl onInr onPtr onCell onAdt) =
      matchDataValCases dv (fun l => g (onLit l))
        (fun a b => g (onPair a b)) (fun a => g (onInl a))
        (fun b => g (onInr b)) (fun bi off => g (onPtr bi off))
        (fun cid => g (onCell cid)) (fun name mv => g (onAdt name mv)) := by
  cases dv <;> rfl

theorem deepNoUnwind_matchBoolDataVal {α : Type} [HasDeepNoUnwind α]
    (dv : DataVal) {t f u : α}
    (ht : HasDeepNoUnwind.deepNoUnwind t)
    (hf : HasDeepNoUnwind.deepNoUnwind f)
    (hu : HasDeepNoUnwind.deepNoUnwind u) :
    HasDeepNoUnwind.deepNoUnwind (matchBoolDataVal dv t f u) := by
  cases dv with
  | lit l => cases l with | bool b => cases b <;> assumption | int _ => exact hu | unit => exact hu
  | _ => exact hu

theorem deepNoUnwind_matchSumDataVal {α : Type} [HasDeepNoUnwind α]
    (dv : DataVal) {fl fr : DataVal → α} {u : α}
    (hfl : ∀ a, HasDeepNoUnwind.deepNoUnwind (fl a))
    (hfr : ∀ b, HasDeepNoUnwind.deepNoUnwind (fr b))
    (hu : HasDeepNoUnwind.deepNoUnwind u) :
    HasDeepNoUnwind.deepNoUnwind (matchSumDataVal dv fl fr u) := by
  cases dv with
  | inl a => exact hfl a
  | inr b => exact hfr b
  | _ => exact hu

theorem deepNoUnwind_matchLitCases {α : Type} [HasDeepNoUnwind α]
    (l : LLBC.Lit) {onFalse onTrue : α} {onInt : Int → α} {onUnit : α}
    (hf : HasDeepNoUnwind.deepNoUnwind onFalse)
    (ht : HasDeepNoUnwind.deepNoUnwind onTrue)
    (hi : ∀ n, HasDeepNoUnwind.deepNoUnwind (onInt n))
    (hu : HasDeepNoUnwind.deepNoUnwind onUnit) :
    HasDeepNoUnwind.deepNoUnwind (matchLitCases l onFalse onTrue onInt onUnit) := by
  cases l with
  | bool b => cases b with | false => exact hf | true => exact ht
  | int n => exact hi n
  | unit => exact hu

theorem deepNoUnwind_matchDataValCases {α : Type} [HasDeepNoUnwind α]
    (dv : DataVal) {onLit : LLBC.Lit → α} {onPair : DataVal → DataVal → α}
    {onInl onInr : DataVal → α} {onPtr : Nat → Nat → α}
    {onCell : LLBC.CellId → α} {onAdt : LLBC.AdtName → LLBC.ModelVal → α}
    (hl : ∀ l, HasDeepNoUnwind.deepNoUnwind (onLit l))
    (hp : ∀ a b, HasDeepNoUnwind.deepNoUnwind (onPair a b))
    (hi : ∀ a, HasDeepNoUnwind.deepNoUnwind (onInl a))
    (hr : ∀ b, HasDeepNoUnwind.deepNoUnwind (onInr b))
    (hu : ∀ bi off, HasDeepNoUnwind.deepNoUnwind (onPtr bi off))
    (hc : ∀ cid, HasDeepNoUnwind.deepNoUnwind (onCell cid))
    (ha : ∀ name mv, HasDeepNoUnwind.deepNoUnwind (onAdt name mv)) :
    HasDeepNoUnwind.deepNoUnwind
      (matchDataValCases dv onLit onPair onInl onInr onPtr onCell onAdt) := by
  cases dv with
  | lit l => exact hl l
  | pair a b => exact hp a b
  | inl a => exact hi a
  | inr b => exact hr b
  | rawPtr bi off => exact hu bi off
  | cellId cid => exact hc cid
  | adt name mv => exact ha name mv

theorem noUnwindCallWith_matchBoolDataVal {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} {R : Type} {P : R → Prop}
    (dv : DataVal) {t f u : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    (ht : ITree.NoUnwindCallWith Q P t)
    (hf : ITree.NoUnwindCallWith Q P f)
    (hu : ITree.NoUnwindCallWith Q P u) :
    ITree.NoUnwindCallWith Q P (matchBoolDataVal dv t f u) := by
  cases dv with
  | lit l => cases l with | bool b => cases b <;> assumption | int _ => exact hu | unit => exact hu
  | _ => exact hu

theorem noUnwindCallWith_matchSumDataVal {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} {R : Type} {P : R → Prop}
    (dv : DataVal) {fl fr : DataVal → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    {u : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    (hfl : ∀ a, ITree.NoUnwindCallWith Q P (fl a))
    (hfr : ∀ b, ITree.NoUnwindCallWith Q P (fr b))
    (hu : ITree.NoUnwindCallWith Q P u) :
    ITree.NoUnwindCallWith Q P (matchSumDataVal dv fl fr u) := by
  cases dv with
  | inl a => exact hfl a
  | inr b => exact hfr b
  | _ => exact hu

theorem noUnwindCallWith_matchLitCases {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} {R : Type} {P : R → Prop}
    (l : LLBC.Lit) {onFalse onTrue : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    {onInt : Int → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    {onUnit : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    (hf : ITree.NoUnwindCallWith Q P onFalse)
    (ht : ITree.NoUnwindCallWith Q P onTrue)
    (hi : ∀ n, ITree.NoUnwindCallWith Q P (onInt n))
    (hu : ITree.NoUnwindCallWith Q P onUnit) :
    ITree.NoUnwindCallWith Q P (matchLitCases l onFalse onTrue onInt onUnit) := by
  cases l with
  | bool b => cases b with | false => exact hf | true => exact ht
  | int n => exact hi n
  | unit => exact hu

theorem noUnwindCallWith_matchDataValCases {F : Type} {Args Ret : F → Type} {E : Effect}
    {Q : (fn : F) → Ret fn → Prop} {R : Type} {P : R → Prop}
    (dv : DataVal) {onLit : LLBC.Lit → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    {onPair : DataVal → DataVal → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    {onInl onInr : DataVal → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    {onPtr : Nat → Nat → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    {onCell : LLBC.CellId → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    {onAdt : LLBC.AdtName → LLBC.ModelVal → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R}
    (hl : ∀ l, ITree.NoUnwindCallWith Q P (onLit l))
    (hp : ∀ a b, ITree.NoUnwindCallWith Q P (onPair a b))
    (hi : ∀ a, ITree.NoUnwindCallWith Q P (onInl a))
    (hr : ∀ b, ITree.NoUnwindCallWith Q P (onInr b))
    (hu : ∀ bi off, ITree.NoUnwindCallWith Q P (onPtr bi off))
    (hc : ∀ cid, ITree.NoUnwindCallWith Q P (onCell cid))
    (ha : ∀ name mv, ITree.NoUnwindCallWith Q P (onAdt name mv)) :
    ITree.NoUnwindCallWith Q P
      (matchDataValCases dv onLit onPair onInl onInr onPtr onCell onAdt) := by
  cases dv with
  | lit l => exact hl l
  | pair a b => exact hp a b
  | inl a => exact hi a
  | inr b => exact hr b
  | rawPtr bi off => exact hu bi off
  | cellId cid => exact hc cid
  | adt name mv => exact ha name mv

namespace Elab

theorem eraseDataTy_eraseTyData (τ : Ty) :
    eraseDataTy (eraseTyData τ) = eraseTy τ := by
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
  | ref _ _ ih | refMut _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ => dsimp [eraseDataTy, eraseTyData]; rw [ih₀, ih₁]
  | sum _ _ ih₀ ih₁ => dsimp [eraseDataTy, eraseTyData]; rw [ih₀, ih₁]

private theorem heq_prod_elim {A A' B B' : Type _} (hA : A = A') (hB : B = B')
    (a : A) (b : B) (a' : A') (b' : B') (h : HEq (a, b) (a', b')) :
    HEq a a' ∧ HEq b b' := by
  subst hA hB; cases h; exact ⟨.rfl, .rfl⟩

private theorem heq_sum_inl_inj {A A' B B' : Type _} (hA : A = A') (hB : B = B')
    (a : A) (a' : A') (h : HEq (Sum.inl a : A ⊕ B) (Sum.inl a' : A' ⊕ B')) :
    HEq a a' := by
  subst hA hB; cases h; rfl

private theorem heq_sum_inr_inj {A A' B B' : Type _} (hA : A = A') (hB : B = B')
    (b : B) (b' : B') (h : HEq (Sum.inr b : A ⊕ B) (Sum.inr b' : A' ⊕ B')) :
    HEq b b' := by
  subst hA hB; cases h; rfl

private theorem heq_sum_inl_inr_absurd {A A' B B' : Type _} (hA : A = A') (hB : B = B')
    (a : A) (b' : B') (h : HEq (Sum.inl a : A ⊕ B) (Sum.inr b' : A' ⊕ B')) : False := by
  subst hA hB; cases h

private theorem heq_sum_inr_inl_absurd {A A' B B' : Type _} (hA : A = A') (hB : B = B')
    (b : B) (a' : A') (h : HEq (Sum.inr b : A ⊕ B) (Sum.inl a' : A' ⊕ B')) : False := by
  subst hA hB; cases h

theorem toDataVal_eq_toDataValD (τ : Ty) (d : DataTy) (hd : eraseTyData τ = d)
    (x : eraseTy τ) (x' : eraseDataTy d) (hx : HEq x x') :
    toDataVal τ x = toDataValD d x' := by
  subst hd
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ =>
    cases hx; rfl
  | ref _ _ ih | refMut _ _ ih => exact ih x x' hx
  | pair τ₀ τ₁ ih₀ ih₁ =>
    rcases x with ⟨a, b⟩; rcases x' with ⟨a', b'⟩
    obtain ⟨ha, hb⟩ := heq_prod_elim (eraseDataTy_eraseTyData τ₀).symm
      (eraseDataTy_eraseTyData τ₁).symm a b a' b' hx
    exact congr (congrArg DataVal.pair (ih₀ a a' ha)) (ih₁ b b' hb)
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases x with
    | inl a =>
      cases x' with
      | inl a' =>
        exact congrArg DataVal.inl (ih₀ a a' (heq_sum_inl_inj
          (eraseDataTy_eraseTyData τ₀).symm (eraseDataTy_eraseTyData τ₁).symm a a' hx))
      | inr b' =>
        exact False.elim (heq_sum_inl_inr_absurd
          (eraseDataTy_eraseTyData τ₀).symm (eraseDataTy_eraseTyData τ₁).symm a b' hx)
    | inr b =>
      cases x' with
      | inl a' =>
        exact False.elim (heq_sum_inr_inl_absurd
          (eraseDataTy_eraseTyData τ₀).symm (eraseDataTy_eraseTyData τ₁).symm b a' hx)
      | inr b' =>
        exact congrArg DataVal.inr (ih₁ b b' (heq_sum_inr_inj
          (eraseDataTy_eraseTyData τ₀).symm (eraseDataTy_eraseTyData τ₁).symm b b' hx))

theorem modelTyToBackDataTy_leanTy (name : LLBC.AdtName) (m : LLBC.ModelTy) :
    eraseDataTy (LLBC.modelTyToBackDataTy name m) = m.LeanTy := by
  induction m with
  | int | bool | unit | nat | list _ => rfl
  | prod _ _ iha ihb => dsimp [eraseDataTy, LLBC.modelTyToBackDataTy]; rw [iha, ihb]
  | sum _ _ iha ihb => dsimp [eraseDataTy, LLBC.modelTyToBackDataTy]; rw [iha, ihb]

theorem modelValToBackDataVal_toModelVal_eq_toDataValD
    (name : LLBC.AdtName) (m : LLBC.ModelTy) (d : DataTy)
    (hd : LLBC.modelTyToBackDataTy name m = d)
    (x : m.LeanTy) (x' : eraseDataTy d) (hx : HEq x x') :
    LLBC.modelValToBackDataVal name (LLBC.toModelVal m x) = toDataValD d x' := by
  subst hd
  induction m with
  | int | bool | unit | nat => cases hx; rfl
  | list _ => cases hx; cases x <;> rfl
  | prod a b iha ihb =>
    rcases x with ⟨x₀, x₁⟩; rcases x' with ⟨x₀', x₁'⟩
    obtain ⟨h₀, h₁⟩ := heq_prod_elim (modelTyToBackDataTy_leanTy name a).symm
      (modelTyToBackDataTy_leanTy name b).symm x₀ x₁ x₀' x₁' hx
    exact congr (congrArg DataVal.pair (iha x₀ x₀' h₀)) (ihb x₁ x₁' h₁)
  | sum a b iha ihb =>
    cases x with
    | inl x₀ =>
      cases x' with
      | inl x₀' =>
        exact congrArg DataVal.inl (iha x₀ x₀' (heq_sum_inl_inj
          (modelTyToBackDataTy_leanTy name a).symm
          (modelTyToBackDataTy_leanTy name b).symm x₀ x₀' hx))
      | inr x₁' =>
        exact False.elim (heq_sum_inl_inr_absurd
          (modelTyToBackDataTy_leanTy name a).symm
          (modelTyToBackDataTy_leanTy name b).symm x₀ x₁' hx)
    | inr x₁ =>
      cases x' with
      | inl x₀' =>
        exact False.elim (heq_sum_inr_inl_absurd
          (modelTyToBackDataTy_leanTy name a).symm
          (modelTyToBackDataTy_leanTy name b).symm x₁ x₀' hx)
      | inr x₁' =>
        exact congrArg DataVal.inr (ihb x₁ x₁' (heq_sum_inr_inj
          (modelTyToBackDataTy_leanTy name a).symm
          (modelTyToBackDataTy_leanTy name b).symm x₁ x₁' hx))

theorem modelValToBackDataVal_toModelVal_eq_toDataVal
    (name : LLBC.AdtName) (m : LLBC.ModelTy) (τ : Ty)
    (hd : LLBC.modelTyToBackDataTy name m = eraseTyData τ)
    (x : m.LeanTy) (x' : eraseTy τ) (hx : HEq x x') :
    LLBC.modelValToBackDataVal name (LLBC.toModelVal m x) = toDataVal τ x' := by
  have hx' : HEq x' (cast (eraseDataTy_eraseTyData τ).symm x') :=
    (cast_heq (eraseDataTy_eraseTyData τ).symm x').symm
  have h1 := modelValToBackDataVal_toModelVal_eq_toDataValD name m (eraseTyData τ) hd
    x (cast (eraseDataTy_eraseTyData τ).symm x') (hx.trans hx')
  have h2 := toDataVal_eq_toDataValD τ (eraseTyData τ) rfl x'
    (cast (eraseDataTy_eraseTyData τ).symm x') hx'
  exact h1.trans h2.symm

theorem toDataVal_eq_of_eraseTyData_eq (τ₁ τ₂ : Ty) (hd : eraseTyData τ₁ = eraseTyData τ₂)
    (x₁ : eraseTy τ₁) (x₂ : eraseTy τ₂) (hx : HEq x₁ x₂) :
    toDataVal τ₁ x₁ = toDataVal τ₂ x₂ := by
  have hx' : HEq x₁ (cast (eraseDataTy_eraseTyData τ₂).symm x₂) :=
    hx.trans (cast_heq (eraseDataTy_eraseTyData τ₂).symm x₂).symm
  have h1 := toDataVal_eq_toDataValD τ₁ (eraseTyData τ₂) hd x₁
    (cast (eraseDataTy_eraseTyData τ₂).symm x₂) hx'
  have h2 := toDataVal_eq_toDataValD τ₂ (eraseTyData τ₂) rfl x₂
    (cast (eraseDataTy_eraseTyData τ₂).symm x₂)
    (cast_heq (eraseDataTy_eraseTyData τ₂).symm x₂).symm
  exact h1.trans h2.symm

open Lean Meta Elab Command

private def stage1OpaqueList : List Name :=
  [ ``LeanDev.ITree.ITree.ret, ``LeanDev.ITree.ITree.later, ``LeanDev.ITree.ITree.vis,
    ``LeanDev.ITree.ITree.bind, ``LeanDev.ITree.ITree.unwind, ``LeanDev.ITree.ITree.abort,
    ``LeanDev.ITree.ITree.ub, ``LeanDev.ITree.ITree.catchUnwind,
    ``LeanDev.ITree.ITree.loop, ``LeanDev.ITree.ITree.loopAux, ``LeanDev.ITree.ITree.mrec,
    ``LeanDev.ITree.ITree.call, ``LeanDev.ITree.ITree.trigger, ``LeanDev.ITree.ITree.translate,
    ``LeanDev.LLBCSharp.buildLoopITree, ``LeanDev.LLBCSharp.SemEnv.restrictToState,
    ``LeanDev.LLBCSharp.wrapFnToSem, ``LeanDev.LLBCSharp.wrapReturnData,
    ``LeanDev.LLBCSharp.wrapFnToSemNested, ``LeanDev.LLBCSharp.wrapReturnDataNested,
    ``LeanDev.LLBCSharp.wrapFnToSemDag, ``LeanDev.LLBCSharp.wrapReturnDataDag,
    ``LeanDev.LLBCSharp.wrapFnToSemPanic, ``LeanDev.LLBCSharp.wrapPanicReturnData,
    ``LeanDev.LLBCSharp.wrapFnToSemPanicNested, ``LeanDev.LLBCSharp.wrapPanicReturnDataNested,
    ``LeanDev.LLBCSharp.wrapFnToSemPanicDag, ``LeanDev.LLBCSharp.wrapPanicReturnDataDag,
    ``LeanDev.LLBCSharp.wrapBackClosure, ``LeanDev.LLBCSharp.normalizeBackIn,
    ``LeanDev.LLBCSharp.applyAbsBackWrap?,
    ``LeanDev.LLBCSharp.SemEnv.getVar, ``LeanDev.LLBCSharp.SemEnv.getBack,
    ``LeanDev.LLBCSharp.SemEnv.setVar, ``LeanDev.LLBCSharp.SemEnv.setBack,
    ``LeanDev.LLBCSharp.matchBoolDataVal, ``LeanDev.LLBCSharp.matchSumDataVal,
    ``LeanDev.LLBCSharp.matchLitCases, ``LeanDev.LLBCSharp.matchDataValCases,
    ``LeanDev.LLBC.toModelVal, ``LeanDev.LLBC.ofModelVal ]

/-- Curried `SemEnv`-taking ITree helpers whose equation patterns only inspect the first `arity - 1`
    arguments. Keeping them irreducible in `llbcOpaqueSet` and unfolding without the trailing
    `SemEnv` avoids Lean's `unfoldDefinition?` traversing large symbolic `SemEnv` terms. -/
private def semEnvCurriedFns : List (Name × Nat) :=
  [ (``LeanDev.LLBCSharp.translateOperandITree, 4),
    (``LeanDev.LLBCSharp.translatePlaceITree, 4),
    (``LeanDev.LLBCSharp.translatePlaceUpdateITree, 5),
    (``LeanDev.LLBCSharp.translateRvalITree, 4),
    (``LeanDev.LLBCSharp.bindValSymsValITree, 5),
    (``LeanDev.LLBCSharp.bindValSymsITree, 6),
    (``LeanDev.LLBCSharp.EvalArgsListITree, 4),
    (``LeanDev.LLBCSharp.applyAssignITree, 10),
    (``LeanDev.LLBCSharp.applyCallSymbolicITree, 14),
    (``LeanDev.LLBCSharp.applyCallSymbolicDagITree, 14),
    (``LeanDev.LLBCSharp.applyCallSymbolicWithPanicITree, 16),
    (``LeanDev.LLBCSharp.applyCallSymbolicDagWithPanicITree, 16),
    (``LeanDev.LLBCSharp.applyReorgEndMutITree, 7),
    (``LeanDev.LLBCSharp.applyReorgEndShrLoanITree, 6),
    (``LeanDev.LLBCSharp.applyReorgExpandPairITree, 8),
    (``LeanDev.LLBCSharp.applyReorgExpandSymPairITree, 11),
    (``LeanDev.LLBCSharp.applyReorgExpandSymRefMutITree, 12),
    (``LeanDev.LLBCSharp.applyReorgExpandSymRefMutNestedITree, 12),
    (``LeanDev.LLBCSharp.applyReorgExpandSymRefITree, 10),
    (``LeanDev.LLBCSharp.applyExpandSymSumITree, 12),
    (``LeanDev.LLBCSharp.applyReorgEndAbsITree, 7),
    (``LeanDev.LLBCSharp.applyReorgEndAbsNestedITree, 10),
    (``LeanDev.LLBCSharp.applyReorgSplitPendingMutITree, 13),
    (``LeanDev.LLBCSharp.applyReorgSplitPendingMultiITree, 10),
    (``LeanDev.LLBCSharp.synthesizeAbsPermITree, 6),
    (``LeanDev.LLBCSharp.synthesizeAbsPermProjsITree, 6),
    (``LeanDev.LLBCSharp.synthesizeToAbsMutBorrowITree, 8),
    (``LeanDev.LLBCSharp.synthesizeToAbsSharedLoanITree, 7),
    (``LeanDev.LLBCSharp.synthesizeToAbsSymBITree, 7),
    (``LeanDev.LLBCSharp.synthesizeToAbsWithBorrowsITree, 11),
    (``LeanDev.LLBCSharp.synthesizeJoinNestedMutBorITree, 14),
    (``LeanDev.LLBCSharp.synthesizeMergeAbsITree, 7),
    (``LeanDev.LLBCSharp.synthesizeMergeAbsWaitsITree, 8),
    (``LeanDev.LLBCSharp.synthesizeMergeParentChildITree, 8),
    (``LeanDev.LLBCSharp.synthesizeSplitProjLoansITree, 14),
    (``LeanDev.LLBCSharp.synthesizeSplitProjBorrowsITree, 14),
    (``LeanDev.LLBCSharp.finalContITree, 4),
    (``LeanDev.LLBCSharp.finalContNestedITree, 5),
    (``LeanDev.LLBCSharp.finalContDagITree, 5),
    (``LeanDev.LLBCSharp.finalContPanicITree, 4),
    (``LeanDev.LLBCSharp.finalContNestedPanicITree, 5),
    (``LeanDev.LLBCSharp.finalContDagPanicITree, 5) ]

private def stage2ExtraOpaqueList : List Name :=
  [ ``Int.add, ``Int.sub, ``Int.mul, ``Int.neg, ``Int.ediv, ``Int.emod,
    ``Int.le, ``Int.lt, ``Int.decEq, ``Int.decLe, ``Int.decLt,
    ``LeanDev.LLBCSharp.mergeGB, ``LeanDev.LLBCSharp.splitGB,
    ``LeanDev.LLBCSharp.collectHelperOutTable ] ++
  semEnvCurriedFns.map (·.1)

def stage1OpaqueSet : NameHashSet :=
  stage1OpaqueList.foldl (fun s n => s.insert n) {}

def llbcOpaqueSet : NameHashSet :=
  (stage1OpaqueList ++ stage2ExtraOpaqueList).foldl (fun s n => s.insert n) {}

def withOpaqueConsts {α : Type} (names : NameHashSet) (x : MetaM α) : MetaM α := do
  let savedCache := (← get).cache
  try
    modify fun s => { s with cache := {} }
    withoutModifyingEnv do
      for n in names.toList do
        if (← getEnv).contains n then
          setReducibilityStatus n .irreducible
      x
  finally
    modify fun s => { s with cache := savedCache }

private def whnfWithMatchers (e : Expr) : MetaM Expr := do
  let mut cur ← withTransparency .default (whnf e)
  for _ in [:96] do
    let some nm := cur.getAppFn.constName? | break
    if let some (_, arity) := semEnvCurriedFns.find? (·.1 == nm) then
      let args := cur.getAppArgs
      if args.size >= arity then
        if let some (.defnInfo dinfo) := (← getEnv).find? nm then
          let prefixArgs := args[:arity - 1].toArray
          let suffixArgs := args[arity - 1:].toArray
          let val := dinfo.value.instantiateLevelParams dinfo.levelParams cur.getAppFn.constLevels!
          let mut rhs ← withTransparency .default (whnf (val.beta prefixArgs))
          for _ in [:8] do
            let some rnm := rhs.getAppFn.constName? | break
            unless ← isMatcher rnm do break
            let some (.defnInfo rinfo) := (← getEnv).find? rnm | break
            let rval := rinfo.value.instantiateLevelParams rinfo.levelParams rhs.getAppFn.constLevels!
            rhs ← withTransparency .default (whnf (rval.beta rhs.getAppArgs))
          cur ← withTransparency .default (whnf (mkAppN rhs suffixArgs).headBeta)
          continue
    unless ← isMatcher nm do break
    let some (.defnInfo dinfo) := (← getEnv).find? nm | break
    let val := dinfo.value.instantiateLevelParams dinfo.levelParams cur.getAppFn.constLevels!
    cur ← withTransparency .default (whnf (val.beta cur.getAppArgs))
  return cur

private def unfoldWithOpaque (opaqueSet : NameHashSet) (e : Expr) : MetaM Expr := do
  if ← isIrreducible ``LeanDev.ITree.ITree.bind then
    whnfWithMatchers e
  else
    withOpaqueConsts opaqueSet (whnfWithMatchers e)

def stage1Whnf (_extra : NameHashSet := {}) (e : Expr) : MetaM Expr :=
  withTransparency .default (whnf e)

def llbcWhnf (extra : NameHashSet := {}) (e : Expr) : MetaM Expr :=
  unfoldWithOpaque (extra.fold (fun s n => s.insert n) llbcOpaqueSet) e

partial def whnfList? (extra : NameHashSet) (e : Expr) : MetaM (Option (List Expr)) := do
  let e ← llbcWhnf extra e
  match_expr e with
  | List.nil _ => return some []
  | List.cons _ hd tl =>
    let some rest ← whnfList? extra tl | return none
    return some (hd :: rest)
  | _ => return none

private partial def stripRefTy (extra : NameHashSet) (ty : Expr) : MetaM Expr := do
  let ty ← stage1Whnf extra ty
  match_expr ty with
  | LeanDev.LLBCSharp.Ty.ref _ τ => stripRefTy extra τ
  | LeanDev.LLBCSharp.Ty.refMut _ τ => stripRefTy extra τ
  | _ => return ty

private def decodeCodecNames (isDataTy : Bool) : Name × Name × Name × Name :=
  if isDataTy then
    (``LeanDev.LLBCSharp.toDataValD, ``LeanDev.LLBCSharp.eraseDataTy,
     ``LeanDev.LLBCSharp.defaultEraseDataVal, ``LeanDev.LLBCSharp.toDataValD_defaultEraseDataVal)
  else
    (``LeanDev.LLBCSharp.toDataVal, ``LeanDev.LLBCSharp.eraseTy,
     ``LeanDev.LLBCSharp.defaultEraseVal, ``LeanDev.LLBCSharp.toDataVal_defaultEraseVal)

private def matchPairTy? (extra : NameHashSet) (isDataTy : Bool) (ty : Expr) :
    MetaM (Option (Expr × Expr)) := do
  if isDataTy then
    let ty ← stage1Whnf extra ty
    match_expr ty with
    | LeanDev.LLBCSharp.DataTy.pair τ₀ τ₁ => return some (τ₀, τ₁)
    | _ => return none
  else
    match_expr ty with
    | LeanDev.LLBCSharp.Ty.pair τ₀ τ₁ => return some (τ₀, τ₁)
    | _ => return none

private def matchSumTy? (extra : NameHashSet) (isDataTy : Bool) (ty : Expr) :
    MetaM (Option (Expr × Expr)) := do
  if isDataTy then
    let ty ← stage1Whnf extra ty
    match_expr ty with
    | LeanDev.LLBCSharp.DataTy.sum τ₀ τ₁ => return some (τ₀, τ₁)
    | _ => return none
  else
    match_expr ty with
    | LeanDev.LLBCSharp.Ty.sum τ₀ τ₁ => return some (τ₀, τ₁)
    | _ => return none

private def asBoolCases? (e : Expr) : Option (Expr × Expr × Expr) :=
  match_expr e with
  | Bool.casesOn _ c f t => some (c, f, t)
  | Bool.rec _ f t c => some (c, f, t)
  | _ => none

private def asSumCases? (e : Expr) : Option (Expr × Expr × Expr) :=
  match_expr e with
  | Sum.casesOn _ _ _ x fl fr => some (x, fl, fr)
  | Sum.rec _ _ _ fl fr x => some (x, fl, fr)
  | _ => none

private def asProdCases? (e : Expr) : Option (Expr × Expr) :=
  match_expr e with
  | Prod.casesOn _ _ _ x g => some (x, g)
  | Prod.rec _ _ _ g x => some (x, g)
  | _ => none

private def asOptionCases? (e : Expr) : Option (Expr × Nat) :=
  match_expr e with
  | Option.casesOn _ _ scrut _ _ => some (scrut, 2)
  | Option.rec _ _ _ _ scrut => some (scrut, 4)
  | _ => none

private def asBoolRecDep? (e : Expr) : Option (Expr × Expr × Expr × Expr × Expr) :=
  if e.isAppOfArity ``Bool.rec 5 then
    let args := e.getAppArgs
    some (args[0]!, args[1]!, args[2]!, args[3]!, args[4]!)
  else none

private def asOptionCasesParts? (e : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let (α, motive, scrut, fn, fs) ← match_expr e with
    | Option.casesOn α motive scrut fn fs => pure (α, motive, scrut, fn, fs)
    | Option.rec α motive fn fs scrut => pure (α, motive, scrut, fn, fs)
    | _ => return none
  let optTy ← inferType scrut
  let mLam ← whnf motive
  if !mLam.isLambda then return none
  let dep ← withLocalDeclD `o optTy fun o => do
    let outTy ← whnf (mLam.bindingBody!.instantiate1 o)
    return outTy.hasAnyFVar (· == o.fvarId!)
  if dep then return none
  return some (α, scrut, fn, fs)

private def asDataValCasesParts? (e : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr)) := do
  let (motive?, dv, onLit, onPair, onInl, onInr, onPtr, onCell, onAdt) ← match_expr e with
    | LeanDev.LLBCSharp.matchDataValCases _ dv onLit onPair onInl onInr onPtr onCell onAdt =>
      return some (dv, onLit, onPair, onInl, onInr, onPtr, onCell, onAdt)
    | LeanDev.LLBC.DataVal.casesOn motive dv onLit onPair onInl onInr onPtr onCell onAdt =>
      pure (some motive, dv, onLit, onPair, onInl, onInr, onPtr, onCell, onAdt)
    | LeanDev.LLBC.DataVal.rec motive onLit onPair onInl onInr onPtr onCell onAdt dv =>
      pure (some motive, dv, onLit, onPair, onInl, onInr, onPtr, onCell, onAdt)
    | _ => return none
  if let some motive := motive? then
    let dvTy := mkConst ``LeanDev.LLBCSharp.DataVal
    let mLam ← whnf motive
    if !mLam.isLambda then return none
    let dep ← withLocalDeclD `d dvTy fun d => do
      let outTy ← whnf (mLam.bindingBody!.instantiate1 d)
      return outTy.hasAnyFVar (· == d.fvarId!)
    if dep then return none
  return some (dv, onLit, onPair, onInl, onInr, onPtr, onCell, onAdt)

private def unfoldDefOrMatcher? (e : Expr) : MetaM (Option Expr) := do
  if let some u ← withTransparency .all (unfoldDefinition? e) then
    return some u
  if let .const cName lvls := e.getAppFn then
    if ← isMatcher cName then
      if let some (.defnInfo dinfo) := (← getEnv).find? cName then
        let val := dinfo.value.instantiateLevelParams dinfo.levelParams lvls
        return some (val.beta e.getAppArgs)
  return none

private def matchAdtModelTy? (extra : NameHashSet) (isDataTy : Bool) (ty : Expr) :
    MetaM Expr := do
  if isDataTy then
    let ty ← stage1Whnf extra ty
    match_expr ty with
    | LeanDev.LLBCSharp.DataTy.adt _ m => return m
    | _ => throwError "decodeValWithProof: expected DataTy.adt, got {ty}"
  else
    match_expr ty with
    | LeanDev.LLBCSharp.Ty.adt s => stage1Whnf extra (← mkAppM ``LeanDev.LLBC.AdtSpec.model #[s])
    | _ => throwError "decodeValWithProof: expected Ty.adt, got {ty}"

private def matchModelProdTy? (extra : NameHashSet) (mExpr : Expr) : MetaM (Option (Expr × Expr)) := do
  let m ← stage1Whnf extra mExpr
  match_expr m with
  | LeanDev.LLBC.ModelTy.prod a b => return some (a, b)
  | _ => return none

private def matchModelSumTy? (extra : NameHashSet) (mExpr : Expr) : MetaM (Option (Expr × Expr)) := do
  let m ← stage1Whnf extra mExpr
  match_expr m with
  | LeanDev.LLBC.ModelTy.sum a b => return some (a, b)
  | _ => return none

private def matchModelListTy? (extra : NameHashSet) (mExpr : Expr) : MetaM (Option Expr) := do
  let m ← stage1Whnf extra mExpr
  match_expr m with
  | LeanDev.LLBC.ModelTy.list a => return some a
  | _ => return none

private partial def inferModelTyFromBackTy? (extra : NameHashSet) (isDataTy : Bool) (ty : Expr) :
    MetaM (Option Expr) := do
  let ty ← if isDataTy then stage1Whnf extra ty else stripRefTy extra ty
  if isDataTy then
    match_expr ty with
    | LeanDev.LLBCSharp.DataTy.adt _ m => return some m
    | LeanDev.LLBCSharp.DataTy.int => return some (mkConst ``LeanDev.LLBC.ModelTy.int)
    | LeanDev.LLBCSharp.DataTy.bool => return some (mkConst ``LeanDev.LLBC.ModelTy.bool)
    | LeanDev.LLBCSharp.DataTy.unit => return some (mkConst ``LeanDev.LLBC.ModelTy.unit)
    | LeanDev.LLBCSharp.DataTy.pair τ₀ τ₁ =>
      let some m₀ ← inferModelTyFromBackTy? extra true τ₀ | return none
      let some m₁ ← inferModelTyFromBackTy? extra true τ₁ | return none
      return some (mkApp2 (mkConst ``LeanDev.LLBC.ModelTy.prod) m₀ m₁)
    | LeanDev.LLBCSharp.DataTy.sum τ₀ τ₁ =>
      let some m₀ ← inferModelTyFromBackTy? extra true τ₀ | return none
      let some m₁ ← inferModelTyFromBackTy? extra true τ₁ | return none
      return some (mkApp2 (mkConst ``LeanDev.LLBC.ModelTy.sum) m₀ m₁)
    | _ => return none
  else
    match_expr ty with
    | LeanDev.LLBCSharp.Ty.adt s =>
      return some (← stage1Whnf extra (← mkAppM ``LeanDev.LLBC.AdtSpec.model #[s]))
    | LeanDev.LLBCSharp.Ty.int => return some (mkConst ``LeanDev.LLBC.ModelTy.int)
    | LeanDev.LLBCSharp.Ty.bool => return some (mkConst ``LeanDev.LLBC.ModelTy.bool)
    | LeanDev.LLBCSharp.Ty.unit => return some (mkConst ``LeanDev.LLBC.ModelTy.unit)
    | LeanDev.LLBCSharp.Ty.pair τ₀ τ₁ =>
      let some m₀ ← inferModelTyFromBackTy? extra false τ₀ | return none
      let some m₁ ← inferModelTyFromBackTy? extra false τ₁ | return none
      return some (mkApp2 (mkConst ``LeanDev.LLBC.ModelTy.prod) m₀ m₁)
    | LeanDev.LLBCSharp.Ty.sum τ₀ τ₁ =>
      let some m₀ ← inferModelTyFromBackTy? extra false τ₀ | return none
      let some m₁ ← inferModelTyFromBackTy? extra false τ₁ | return none
      return some (mkApp2 (mkConst ``LeanDev.LLBC.ModelTy.sum) m₀ m₁)
    | _ => return none

end Elab

theorem toModelVal_nat_eq (n : Nat) : LLBC.toModelVal .nat n = .nat n := rfl
theorem toModelVal_int_eq (i : Int) : LLBC.toModelVal .int i = .int i := rfl
theorem toModelVal_bool_eq (b : Bool) : LLBC.toModelVal .bool b = .bool b := rfl
theorem toModelVal_unit_eq (u : Unit) : LLBC.toModelVal .unit u = .unit := rfl
theorem toModelVal_prod_eq (ma mb : LLBC.ModelTy) (x : ma.LeanTy × mb.LeanTy) :
    LLBC.toModelVal (.prod ma mb) x = .prod (LLBC.toModelVal ma x.1) (LLBC.toModelVal mb x.2) := rfl
theorem toModelVal_sum_inl_eq (ma mb : LLBC.ModelTy) (x : ma.LeanTy) :
    LLBC.toModelVal (.sum ma mb) (.inl x) = .inl (LLBC.toModelVal ma x) := rfl
theorem toModelVal_sum_inr_eq (ma mb : LLBC.ModelTy) (x : mb.LeanTy) :
    LLBC.toModelVal (.sum ma mb) (.inr x) = .inr (LLBC.toModelVal mb x) := rfl

namespace Elab

open Lean Meta Elab Command

partial def decodeModelValWithProof (extra : NameHashSet) (mExpr mvExpr : Expr) :
    MetaM (Expr × Expr) := do
  let mv ← llbcWhnf extra mvExpr
  let toName := ``LeanDev.LLBC.toModelVal
  let leanTyName := ``LeanDev.LLBC.ModelTy.LeanTy
  match_expr mv with
  | LeanDev.LLBC.ModelVal.nat n =>
    return (n, ← mkAppM ``LeanDev.LLBCSharp.toModelVal_nat_eq #[n])
  | LeanDev.LLBC.ModelVal.int i =>
    return (i, ← mkAppM ``LeanDev.LLBCSharp.toModelVal_int_eq #[i])
  | LeanDev.LLBC.ModelVal.bool b =>
    return (b, ← mkAppM ``LeanDev.LLBCSharp.toModelVal_bool_eq #[b])
  | LeanDev.LLBC.ModelVal.unit =>
    return (mkConst ``Unit.unit, ← mkAppM ``LeanDev.LLBCSharp.toModelVal_unit_eq #[mkConst ``Unit.unit])
  | LeanDev.LLBC.ModelVal.prod a b =>
    let some (ma, mb) ← matchModelProdTy? extra mExpr
      | throwError "decodeModelValWithProof: expected prod ModelTy, got {mExpr}"
    let (a', pa) ← decodeModelValWithProof extra ma a
    let (b', pb) ← decodeModelValWithProof extra mb b
    let x ← mkAppM ``Prod.mk #[a', b']
    let pStep ← mkAppM ``LeanDev.LLBCSharp.toModelVal_prod_eq #[ma, mb, x]
    let pCongr ← mkCongr (← mkCongrArg (mkConst ``LeanDev.LLBC.ModelVal.prod) pa) pb
    return (x, ← mkEqTrans pStep pCongr)
  | LeanDev.LLBC.ModelVal.inl a =>
    let some (ma, mb) ← matchModelSumTy? extra mExpr
      | throwError "decodeModelValWithProof: expected sum ModelTy, got {mExpr}"
    let (a', pa) ← decodeModelValWithProof extra ma a
    let tb ← mkAppM leanTyName #[mb]
    let pStep ← mkAppM ``LeanDev.LLBCSharp.toModelVal_sum_inl_eq #[ma, mb, a']
    let pCongr ← mkCongrArg (mkConst ``LeanDev.LLBC.ModelVal.inl) pa
    return (← mkAppOptM ``Sum.inl #[none, some tb, some a'], ← mkEqTrans pStep pCongr)
  | LeanDev.LLBC.ModelVal.inr b =>
    let some (ma, mb) ← matchModelSumTy? extra mExpr
      | throwError "decodeModelValWithProof: expected sum ModelTy, got {mExpr}"
    let (b', pb) ← decodeModelValWithProof extra mb b
    let ta ← mkAppM leanTyName #[ma]
    let pStep ← mkAppM ``LeanDev.LLBCSharp.toModelVal_sum_inr_eq #[ma, mb, b']
    let pCongr ← mkCongrArg (mkConst ``LeanDev.LLBC.ModelVal.inr) pb
    return (← mkAppOptM ``Sum.inr #[some ta, none, some b'], ← mkEqTrans pStep pCongr)
  | LeanDev.LLBC.ModelVal.listNil =>
    let some ma ← matchModelListTy? extra mExpr
      | throwError "decodeModelValWithProof: expected list ModelTy, got {mExpr}"
    let ta ← mkAppM leanTyName #[ma]
    return (← mkAppOptM ``List.nil #[some ta], ← mkAppM ``LeanDev.LLBC.toModelVal_list_nil #[ma])
  | LeanDev.LLBC.ModelVal.listCons hd tl =>
    let some ma ← matchModelListTy? extra mExpr
      | throwError "decodeModelValWithProof: expected list ModelTy, got {mExpr}"
    let (hd', phd) ← decodeModelValWithProof extra ma hd
    let (tl', ptl) ← decodeModelValWithProof extra mExpr tl
    let pStep ← mkAppM ``LeanDev.LLBC.toModelVal_list_cons #[ma, hd', tl']
    let pCongr ← mkCongr (← mkCongrArg (mkConst ``LeanDev.LLBC.ModelVal.listCons) phd) ptl
    return (← mkAppM ``List.cons #[hd', tl'], ← mkEqTrans pStep pCongr)
  | LeanDev.LLBC.toModelVal _ x =>
    if ← isDefEq (← mkAppM toName #[mExpr, x]) mvExpr then return (x, ← mkEqRefl mvExpr)
    throwError "decodeModelValWithProof: mismatched toModelVal {mv}"
  | LeanDev.LLBC.defaultModelVal _ =>
    return (← mkAppM ``LeanDev.LLBC.defaultModelLeanVal #[mExpr],
      ← mkAppM ``LeanDev.LLBC.toModelVal_default #[mExpr])
  | ite _ c inst t f =>
    let (t', pt) ← decodeModelValWithProof extra mExpr t
    let (f', pf) ← decodeModelValWithProof extra mExpr f
    let clean ← mkAppOptM ``ite #[none, some c, some inst, some t', some f']
    let toF ← mkAppM toName #[mExpr]
    let p₁ ← mkAppOptM ``LeanDev.LLBCSharp.map_ite #[none, none, some toF, some c, some inst, some t', some f']
    let p₂ ← mkAppOptM ``LeanDev.LLBCSharp.ite_eq_congr #[none, some c, some inst, none, none, none, none, some pt, some pf]
    return (clean, ← mkEqTrans p₁ p₂)
  | cond _ c t f =>
    let (t', pt) ← decodeModelValWithProof extra mExpr t
    let (f', pf) ← decodeModelValWithProof extra mExpr f
    let p₁ ← mkAppM ``LeanDev.LLBCSharp.map_cond #[← mkAppM toName #[mExpr], c, t', f']
    let p₂ ← mkAppM ``LeanDev.LLBCSharp.cond_eq_congr #[c, pt, pf]
    return (← mkAppM ``cond #[c, t', f'], ← mkEqTrans p₁ p₂)
  | _ =>
    if let some (c, f, t) := asBoolCases? mv then
      let (f', pf) ← decodeModelValWithProof extra mExpr f
      let (t', pt) ← decodeModelValWithProof extra mExpr t
      let boolTy := mkConst ``Bool
      let tt := mkConst ``Bool.true
      let prop ← mkAppOptM ``Eq #[some boolTy, some c, some tt]
      let inst := mkApp2 (mkConst ``instDecidableEqBool) c tt
      let clean ← mkAppOptM ``ite #[none, some prop, some inst, some t', some f']
      let toF ← mkAppM toName #[mExpr]
      let p₁ ← mkAppM ``LeanDev.LLBCSharp.map_ite_bool #[toF, c, t', f']
      let p₂ ← mkAppM ``LeanDev.LLBCSharp.bool_casesOn_eq_congr #[c, pf, pt]
      return (clean, ← mkEqTrans p₁ p₂)
    else if let some (x, fl, fr) := asSumCases? mv then
      let xTy ← inferType x
      let (aTy, bTy) ← match_expr xTy with
        | Sum α β => pure (α, β)
        | _ => throwError "decodeModelValWithProof: Sum.casesOn expected Sum, got {xTy}"
      let (fl', pl) ← withLocalDeclD (← mkFreshUserName `a) aTy fun a => do
        let (e, p) ← decodeModelValWithProof extra mExpr (fl.beta #[a])
        pure (← mkLambdaFVars #[a] e, ← mkLambdaFVars #[a] p)
      let (fr', pr) ← withLocalDeclD (← mkFreshUserName `b) bTy fun b => do
        let (e, p) ← decodeModelValWithProof extra mExpr (fr.beta #[b])
        pure (← mkLambdaFVars #[b] e, ← mkLambdaFVars #[b] p)
      let outTy ← mkAppM leanTyName #[mExpr]
      let motive ← withLocalDeclD (← mkFreshUserName `s) xTy fun s => mkLambdaFVars #[s] outTy
      let clean ← mkAppOptM ``Sum.casesOn #[some aTy, some bTy, some motive, some x, some fl', some fr']
      let p₁ ← mkAppM ``LeanDev.LLBCSharp.map_sum_casesOn #[← mkAppM toName #[mExpr], x, fl', fr']
      let p₂ ← mkAppM ``LeanDev.LLBCSharp.sum_casesOn_eq_congr #[x, pl, pr]
      return (clean, ← mkEqTrans p₁ p₂)
    else throwError "decodeModelValWithProof: unsupported ModelVal {mv}"

partial def decodeValWithProof (extra : NameHashSet) (isDataTy : Bool) (tyExpr dvExpr : Expr) :
    MetaM (Expr × Expr) := do
  let ty ← if isDataTy then stage1Whnf extra tyExpr else stripRefTy extra tyExpr
  let dv ← llbcWhnf extra dvExpr
  let (toName, eraseName, defName, defThm) := decodeCodecNames isDataTy
  match_expr dv with
  | LeanDev.LLBCSharp.DataVal.lit l =>
    let l ← llbcWhnf extra l
    match_expr l with
    | LeanDev.LLBC.Lit.int n => return (n, ← mkEqRefl dvExpr)
    | LeanDev.LLBC.Lit.bool b => return (b, ← mkEqRefl dvExpr)
    | LeanDev.LLBC.Lit.unit => return (mkConst ``Unit.unit, ← mkEqRefl dvExpr)
    | _ => throwError "decodeValWithProof: unexpected Lit {l}"
  | LeanDev.LLBCSharp.DataVal.rawPtr bi off =>
    return (mkApp2 (mkConst ``PL.Addr.mk) bi off, ← mkEqRefl dvExpr)
  | LeanDev.LLBCSharp.DataVal.cellId cid =>
    return (cid, ← mkEqRefl dvExpr)
  | LeanDev.LLBCSharp.DataVal.adt name mv =>
    let mExpr ← matchAdtModelTy? extra isDataTy ty
    let (x, pmv) ← decodeModelValWithProof extra mExpr mv
    let adtFn ← mkAppM ``LeanDev.LLBCSharp.DataVal.adt #[name]
    return (x, ← mkCongrArg adtFn pmv)
  | LeanDev.LLBC.modelValToBackDataVal name mv =>
    let mvWhnf ← llbcWhnf extra mv
    let mExpr ← do
      match_expr mvWhnf with
      | LeanDev.LLBC.toModelVal m _ => pure m
      | _ =>
        match ← inferModelTyFromBackTy? extra isDataTy ty with
        | some m => pure m
        | none => throwError "decodeValWithProof: cannot infer ModelTy for modelValToBackDataVal {dv}"
    let (x, pmv) ← decodeModelValWithProof extra mExpr mv
    let backFn ← mkAppM ``LeanDev.LLBC.modelValToBackDataVal #[name]
    let pCongr ← mkCongrArg backFn pmv
    let xTy ← inferType x
    let outTy ← mkAppM eraseName #[tyExpr]
    if ← isDefEq xTy outTy then
      if isDataTy then
        let backD ← mkAppM ``LeanDev.LLBC.modelTyToBackDataTy #[name, mExpr]
        if ← isDefEq backD tyExpr then
          let pBridge ← mkAppOptM ``LeanDev.LLBCSharp.Elab.modelValToBackDataVal_toModelVal_eq_toDataValD
            #[some name, some mExpr, some tyExpr, some (← mkEqRefl tyExpr), some x, some x,
              some (← mkAppOptM ``HEq.rfl #[some xTy, some x])]
          return (x, ← mkEqTrans (← mkEqTrans (← mkEqSymm pBridge) pCongr) (← mkEqRefl dvExpr))
      else
        let ty_s ← stripRefTy extra tyExpr
        let backD ← mkAppM ``LeanDev.LLBC.modelTyToBackDataTy #[name, mExpr]
        let eTyD ← mkAppM ``LeanDev.LLBCSharp.eraseTyData #[ty_s]
        if ← isDefEq backD eTyD then
          let xS ← mkAppM ``LeanDev.LLBCSharp.eraseTy #[ty_s]
          if ← isDefEq xTy xS then
            let pBridge ← mkAppOptM ``LeanDev.LLBCSharp.Elab.modelValToBackDataVal_toModelVal_eq_toDataVal
              #[some name, some mExpr, some ty_s, some (← mkEqRefl eTyD), some x, some x,
                some (← mkAppOptM ``HEq.rfl #[some xTy, some x])]
            return (x, ← mkEqTrans (← mkEqTrans (← mkEqSymm pBridge) pCongr) (← mkEqRefl dvExpr))
    throwError "decodeValWithProof: mismatched modelValToBackDataVal {dv}"
  | LeanDev.LLBCSharp.DataVal.pair a b =>
    let some (τ₀, τ₁) ← matchPairTy? extra isDataTy ty
      | throwError "decodeValWithProof: expected pair type, got {ty}"
    let (a', pa) ← decodeValWithProof extra isDataTy τ₀ a
    let (b', pb) ← decodeValWithProof extra isDataTy τ₁ b
    let pf ← mkCongr (← mkCongrArg (mkConst ``LeanDev.LLBCSharp.DataVal.pair) pa) pb
    return (← mkAppM ``Prod.mk #[a', b'], pf)
  | LeanDev.LLBCSharp.DataVal.inl a =>
    let some (τ₀, τ₁) ← matchSumTy? extra isDataTy ty
      | throwError "decodeValWithProof: expected sum type, got {ty}"
    let (a', pa) ← decodeValWithProof extra isDataTy τ₀ a
    let t₁ ← mkAppM eraseName #[τ₁]
    return (← mkAppOptM ``Sum.inl #[none, some t₁, some a'],
      ← mkCongrArg (mkConst ``LeanDev.LLBCSharp.DataVal.inl) pa)
  | LeanDev.LLBCSharp.DataVal.inr b =>
    let some (τ₀, τ₁) ← matchSumTy? extra isDataTy ty
      | throwError "decodeValWithProof: expected sum type, got {ty}"
    let (b', pb) ← decodeValWithProof extra isDataTy τ₁ b
    let t₀ ← mkAppM eraseName #[τ₀]
    return (← mkAppOptM ``Sum.inr #[some t₀, none, some b'],
      ← mkCongrArg (mkConst ``LeanDev.LLBCSharp.DataVal.inr) pb)
  | LeanDev.LLBCSharp.toDataVal τ_src x =>
    if ← isDefEq (← mkAppM toName #[tyExpr, x]) dvExpr then return (x, ← mkEqRefl dvExpr)
    if isDataTy then
      if ← isDefEq (← mkAppM ``LeanDev.LLBCSharp.eraseTyData #[τ_src]) tyExpr then
        let xTy ← inferType x
        let xD ← mkAppM ``LeanDev.LLBCSharp.eraseDataTy #[tyExpr]
        if ← isDefEq xTy xD then
          let pf ← mkAppOptM ``LeanDev.LLBCSharp.Elab.toDataVal_eq_toDataValD
            #[some τ_src, some tyExpr, some (← mkEqRefl tyExpr), some x, some x,
              some (← mkAppOptM ``HEq.rfl #[some xTy, some x])]
          let pPre ← mkEqRefl dvExpr
          return (x, ← mkEqTrans (← mkEqSymm pf) pPre)
    else
      let eSrc ← mkAppM ``LeanDev.LLBCSharp.eraseTyData #[τ_src]
      let eDst ← mkAppM ``LeanDev.LLBCSharp.eraseTyData #[tyExpr]
      if ← isDefEq eSrc eDst then
        let xTy ← inferType x
        let xE ← mkAppM ``LeanDev.LLBCSharp.eraseTy #[tyExpr]
        if ← isDefEq xTy xE then
          let pf ← mkAppOptM ``LeanDev.LLBCSharp.Elab.toDataVal_eq_of_eraseTyData_eq
            #[some τ_src, some tyExpr, some (← mkEqRefl eSrc), some x, some x,
              some (← mkAppOptM ``HEq.rfl #[some xTy, some x])]
          let pPre ← mkEqRefl dvExpr
          return (x, ← mkEqTrans (← mkEqSymm pf) pPre)
    throwError "decodeValWithProof: mismatched toDataVal {dv}"
  | LeanDev.LLBCSharp.toDataValD d_src x =>
    if ← isDefEq (← mkAppM toName #[tyExpr, x]) dvExpr then return (x, ← mkEqRefl dvExpr)
    if !isDataTy then
      let ty_s ← stripRefTy extra tyExpr
      if ← isDefEq (← mkAppM ``LeanDev.LLBCSharp.eraseTyData #[ty_s]) d_src then
        let xTy ← inferType x
        let xE ← mkAppM ``LeanDev.LLBCSharp.eraseTy #[ty_s]
        if ← isDefEq xTy xE then
          let pf ← mkAppOptM ``LeanDev.LLBCSharp.Elab.toDataVal_eq_toDataValD
            #[some ty_s, some d_src, some (← mkEqRefl d_src), some x, some x,
              some (← mkAppOptM ``HEq.rfl #[some xTy, some x])]
          let pPre ← mkEqRefl dvExpr
          return (x, ← mkEqTrans pf pPre)
    throwError "decodeValWithProof: mismatched toDataValD {dv}"
  | LeanDev.LLBCSharp.defaultValOfDataTy _ =>
    return (← mkAppM defName #[tyExpr], ← mkAppM defThm #[tyExpr])
  | ite _ c inst t f =>
    let (t', pt) ← decodeValWithProof extra isDataTy tyExpr t
    let (f', pf) ← decodeValWithProof extra isDataTy tyExpr f
    let clean ← mkAppOptM ``ite #[none, some c, some inst, some t', some f']
    let toF ← mkAppM toName #[tyExpr]
    let p₁ ← mkAppOptM ``LeanDev.LLBCSharp.map_ite #[none, none, some toF, some c, some inst, some t', some f']
    let p₂ ← mkAppOptM ``LeanDev.LLBCSharp.ite_eq_congr #[none, some c, some inst, none, none, none, none, some pt, some pf]
    return (clean, ← mkEqTrans p₁ p₂)
  | cond _ c t f =>
    let (t', pt) ← decodeValWithProof extra isDataTy tyExpr t
    let (f', pf) ← decodeValWithProof extra isDataTy tyExpr f
    let p₁ ← mkAppM ``LeanDev.LLBCSharp.map_cond #[← mkAppM toName #[tyExpr], c, t', f']
    let p₂ ← mkAppM ``LeanDev.LLBCSharp.cond_eq_congr #[c, pt, pf]
    return (← mkAppM ``cond #[c, t', f'], ← mkEqTrans p₁ p₂)
  | _ =>
    if let some (c, f, t) := asBoolCases? dv then
      let (f', pf) ← decodeValWithProof extra isDataTy tyExpr f
      let (t', pt) ← decodeValWithProof extra isDataTy tyExpr t
      let boolTy := mkConst ``Bool
      let tt := mkConst ``Bool.true
      let prop ← mkAppOptM ``Eq #[some boolTy, some c, some tt]
      let inst := mkApp2 (mkConst ``instDecidableEqBool) c tt
      let clean ← mkAppOptM ``ite #[none, some prop, some inst, some t', some f']
      let toF ← mkAppM toName #[tyExpr]
      let p₁ ← mkAppM ``LeanDev.LLBCSharp.map_ite_bool #[toF, c, t', f']
      let p₂ ← mkAppM ``LeanDev.LLBCSharp.bool_casesOn_eq_congr #[c, pf, pt]
      return (clean, ← mkEqTrans p₁ p₂)
    else if let some (x, fl, fr) := asSumCases? dv then
      let xTy ← inferType x
      let (aTy, bTy) ← match_expr xTy with
        | Sum α β => pure (α, β)
        | _ => throwError "decodeValWithProof: Sum.casesOn expected Sum, got {xTy}"
      let (fl', pl) ← withLocalDeclD (← mkFreshUserName `a) aTy fun a => do
        let (e, p) ← decodeValWithProof extra isDataTy tyExpr (fl.beta #[a])
        pure (← mkLambdaFVars #[a] e, ← mkLambdaFVars #[a] p)
      let (fr', pr) ← withLocalDeclD (← mkFreshUserName `b) bTy fun b => do
        let (e, p) ← decodeValWithProof extra isDataTy tyExpr (fr.beta #[b])
        pure (← mkLambdaFVars #[b] e, ← mkLambdaFVars #[b] p)
      let outTy ← mkAppM eraseName #[tyExpr]
      let motive ← withLocalDeclD (← mkFreshUserName `s) xTy fun s => mkLambdaFVars #[s] outTy
      let clean ← mkAppOptM ``Sum.casesOn #[some aTy, some bTy, some motive, some x, some fl', some fr']
      let p₁ ← mkAppM ``LeanDev.LLBCSharp.map_sum_casesOn #[← mkAppM toName #[tyExpr], x, fl', fr']
      let p₂ ← mkAppM ``LeanDev.LLBCSharp.sum_casesOn_eq_congr #[x, pl, pr]
      return (clean, ← mkEqTrans p₁ p₂)
    else throwError "decodeValWithProof: unsupported DataVal {dv}"

private def mkTyListExpr (isDataTy : Bool) (tys : List Expr) : MetaM Expr := do
  let elemTy := if isDataTy then mkConst ``LeanDev.LLBCSharp.DataTy else mkConst ``LeanDev.LLBCSharp.Ty
  tys.foldrM (fun hd tl => mkAppM ``List.cons #[hd, tl]) (← mkAppOptM ``List.nil #[some elemTy])

partial def decodeTupleWithProof (extra : NameHashSet) (isDataTy : Bool)
    (tys dvs : List Expr) : MetaM (Expr × Expr) := do
  let dvTy := mkConst ``LeanDev.LLBCSharp.DataVal
  let nilDv ← mkAppOptM ``List.nil #[some dvTy]
  match tys, dvs with
  | [], [] =>
    let pf ← mkEqRefl nilDv
    return (mkConst ``Unit.unit, pf)
  | [τ], [dv] =>
    let (x, px) ← decodeValWithProof extra isDataTy τ dv
    let consOne ← withLocalDeclD (← mkFreshUserName `d) dvTy fun d => do
      mkLambdaFVars #[d] (← mkAppM ``List.cons #[d, nilDv])
    return (x, ← mkCongrArg consOne px)
  | τ :: τ₁ :: τs, dv :: rest =>
    let (x₀, px₀) ← decodeValWithProof extra isDataTy τ dv
    let (xs, pxs) ← decodeTupleWithProof extra isDataTy (τ₁ :: τs) rest
    let consFn ← withLocalDeclD (← mkFreshUserName `d) dvTy fun d => do
      let dsName ← mkFreshUserName `ds
      let listDv ← mkAppM ``List #[dvTy]
      withLocalDeclD dsName listDv fun ds => do
        mkLambdaFVars #[d, ds] (← mkAppM ``List.cons #[d, ds])
    let pf ← mkCongr (← mkCongrArg consFn px₀) pxs
    return (← mkAppM ``Prod.mk #[x₀, xs], pf)
  | _, _ => throwError "decodeTupleWithProof: length mismatch ({tys.length} vs {dvs.length})"

structure RetAdapter where
  targetTy  : Expr
  eff       : Expr
  wrapFn    : Expr
  wrapK     : Expr
  stripLeaf : Expr → MetaM (Expr × Expr)

private def mkBaseE (eff : Expr) : MetaM Expr :=
  mkAppM ``LeanDev.ITree.SumE #[mkConst ``LeanDev.ITree.BaseE [Level.zero], eff]

private def mkBaseRet (eff val : Expr) : MetaM Expr := do
  mkAppOptM ``LeanDev.ITree.ITree.ret #[some (← mkBaseE eff), none, some val]

def mkRetAdapter (eff targetTy wrapFn : Expr) (stripLeaf : Expr → MetaM (Expr × Expr)) :
    MetaM RetAdapter := do
  let wrapK ← withLocalDeclD (← mkFreshUserName `r) targetTy fun r => do
    let e ← mkBaseRet eff (mkApp wrapFn r)
    mkLambdaFVars #[r] e
  return { targetTy, eff, wrapFn, wrapK, stripLeaf }

def wrapCleanTree (ad? : Option RetAdapter) (cleanExpr : Expr) : MetaM Expr := do
  match ad? with
  | none => return cleanExpr
  | some ad => mkAppM ``LeanDev.ITree.ITree.bind #[cleanExpr, ad.wrapK]

private def mkListExpr (elemTy : Expr) (xs : List Expr) : MetaM Expr := do
  let nilE ← mkAppOptM ``List.nil #[some elemTy]
  xs.foldrM (fun hd tl => mkAppM ``List.cons #[hd, tl]) nilE

private def mkForallMemChain (alpha P : Expr) (xs : List Expr) (proofs : List Expr) : MetaM Expr := do
  let nilPf ← mkAppOptM ``LeanDev.LLBCSharp.list_forall_mem_nil #[some alpha, some P]
  (xs.zip proofs).foldrM (fun (x, px) acc =>
    mkAppOptM ``LeanDev.LLBCSharp.list_forall_mem_cons #[some alpha, some P, some x, none, some px, some acc]) nilPf

end Elab

theorem containsSym_of_allSyms_decide {Ω : State} {σ : SymId}
    (h : decide (σ ∈ Ω.allSymsI) = Bool.true) : Ω.containsSym σ :=
  State.containsSym_iff_mem_allSymsI.mpr (of_decide_eq_true h)

theorem containsSym_of_allSyms_contains {Ω : State} {σ : SymId}
    (h : Ω.allSymsI.contains σ = Bool.true) : Ω.containsSym σ :=
  State.containsSym_iff_mem_allSymsI.mpr (List.contains_iff_mem.mp h)

theorem mem_abs_of_findAbs? {Ω : State} {id : AbsId} {A : RegionAbs}
    (h : Ω.findAbs? id = some A) : A ∈ Ω.abs :=
  List.mem_of_find?_eq_some h

theorem state_get_eq_of_eq {Ω : State} {id : Ident} {v : Val} (h : Ω id = some v)
    (hnb : v.isBot = Bool.false) : Ω id = some v ∧ v.isBot = Bool.false :=
  ⟨h, hnb⟩

theorem semEnv_getVar_setVar_self {E : Effect} (ρ : SemEnv E) {k₁ k₂ : VarKey} (dv : DataVal)
    (h : (k₁ == k₂) = Bool.true) : (ρ.setVar k₁ dv).getVar k₂ = some dv := by
  have heq : k₁ = k₂ := eq_of_beq h; subst heq; simp

theorem semEnv_getVar_setVar_ne {E : Effect} (ρ : SemEnv E) {k₁ k₂ : VarKey} (dv : DataVal)
    (h : (k₁ == k₂) = Bool.false) : (ρ.setVar k₁ dv).getVar k₂ = ρ.getVar k₂ := by
  have hne : k₁ ≠ k₂ := fun heq => by subst heq; simp at h
  simp [hne.symm]

theorem semEnv_getVar_setBack {E : Effect} (ρ : SemEnv E) (a : AbsId) (b : BackClosure E)
    (k : VarKey) : (ρ.setBack a b).getVar k = ρ.getVar k := by simp

theorem semEnv_getBack_setVar {E : Effect} (ρ : SemEnv E) (k : VarKey) (dv : DataVal)
    (a : AbsId) : (ρ.setVar k dv).getBack a = ρ.getBack a := by simp

theorem semEnv_getBack_setBack_self {E : Effect} (ρ : SemEnv E) {a₁ a₂ : AbsId} (b : BackClosure E)
    (h : (a₁ == a₂) = Bool.true) : (ρ.setBack a₁ b).getBack a₂ = some b := by
  have heq : a₁ = a₂ := eq_of_beq h; subst heq; simp

theorem semEnv_getBack_setBack_ne {E : Effect} (ρ : SemEnv E) {a₁ a₂ : AbsId} (b : BackClosure E)
    (h : (a₁ == a₂) = Bool.false) : (ρ.setBack a₁ b).getBack a₂ = ρ.getBack a₂ := by
  have hne : a₁ ≠ a₂ := fun heq => by subst heq; simp at h
  simp [hne.symm]

theorem synthesizeMergeAbsITree_eq_some {E : Effect} {R : Type} (A₀ A₁ A : RegionAbs)
    (k : ContITree E R) (ρ : SemEnv E) {back₁ back₀ : BackClosure E}
    (h₁ : ρ.getBack A₁.absId = some back₁) (h₀ : ρ.getBack A₀.absId = some back₀) :
    synthesizeMergeAbsITree A₀ A₁ A k ρ =
      k (ρ.setBack A.absId (fun inVals =>
        let inTable := A.inSlotData.zip inVals
        let argsFor₁ := A₁.inSlotData.map (lookupSlotDataVal inTable)
        ITree.bind (back₁ argsFor₁) fun outVals₁ =>
          let outTable₁ := A₁.outSlotData.zip outVals₁
          let argsFor₀ := A₀.inSlotData.map
            (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable))
          ITree.bind (back₀ argsFor₀) fun outVals₀ =>
            let outTable₀ := A₀.outSlotData.zip outVals₀
            let mergedOutVals := A.outSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁))
            .ret mergedOutVals)) := by
  simp [synthesizeMergeAbsITree, h₁, h₀]

theorem synthesizeMergeAbsITree_congr {E : Effect} {R : Type}
    {A₀ A₀' A₁ A₁' A A' : RegionAbs} {k : ContITree E R} {ρ : SemEnv E}
    (h₀ : A₀ = A₀') (h₁ : A₁ = A₁') (hA : A = A') :
    synthesizeMergeAbsITree A₀ A₁ A k ρ = synthesizeMergeAbsITree A₀' A₁' A' k ρ := by
  subst h₀; subst h₁; subst hA; rfl

theorem synthesizeSplitProjLoansITree_eq_some {E : Effect} {R : Type}
    (A : RegionAbs) (σ : SymId)
    (τ₁ : Ty) (R₁ : List RegionVar)
    (τ₂ : Ty) (R₂ : List RegionVar)
    (τ : Ty) (Rs : List RegionVar)
    (pre suf : List AbsProj)
    (k : ContITree E R) (ρ : SemEnv E) {backA : BackClosure E}
    (hget : ρ.getBack A.absId = some backA) :
    synthesizeSplitProjLoansITree A σ τ₁ R₁ τ₂ R₂ τ Rs pre suf k ρ =
      k (ρ.setBack A.absId (fun inVals' =>
        let A' : RegionAbs := { A with projs := pre ++ [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂] ++ suf }
        let inSlots := A.inSlotData ++ A.pendingProjLoansData
        let inSlots' := A'.inSlotData ++ A'.pendingProjLoansData
        let inTable' := inSlots'.zip inVals'
        let d₁ : DataVal :=
          match giveBackDataTy? R₁ τ₁ with
          | some dty₁ => lookupSlotDataVal inTable' (.symProj σ R₁, dty₁)
          | none => .lit .unit
        let d₂ : DataVal :=
          match giveBackDataTy? R₂ τ₂ with
          | some dty₂ => lookupSlotDataVal inTable' (.symProj σ R₂, dty₂)
          | none => .lit .unit
        let mergeRes : Option (List ((SlotKey × DataTy) × DataVal)) :=
          match giveBackDataTy? Rs τ with
          | none => some []
          | some dty =>
            (mergeGB R₁ R₂ τ₁ τ₂ τ d₁ d₂).map fun d => [((SlotKey.symProj σ Rs, dty), d)]
        match mergeRes with
        | none => ITree.ub
        | some extraIn =>
          let argsForA := inSlots.map (lookupSlotDataVal (extraIn ++ inTable')) ++ inVals'.drop inSlots'.length
          backA argsForA)) := by
  simp only [synthesizeSplitProjLoansITree, hget]; rfl

theorem synthesizeSplitProjLoansITree_congr {E : Effect} {R : Type}
    {A A' : RegionAbs} {σ : SymId}
    {τ₁ τ₁' : Ty} {R₁ R₁' : List RegionVar}
    {τ₂ τ₂' : Ty} {R₂ R₂' : List RegionVar}
    {τ τ' : Ty} {Rs Rs' : List RegionVar}
    {pre pre' suf suf' : List AbsProj}
    {k : ContITree E R} {ρ : SemEnv E}
    (hA : A = A') (hτ₁ : τ₁ = τ₁') (hR₁ : R₁ = R₁')
    (hτ₂ : τ₂ = τ₂') (hR₂ : R₂ = R₂') (hτ : τ = τ') (hRs : Rs = Rs')
    (hpre : pre = pre') (hsuf : suf = suf') :
    synthesizeSplitProjLoansITree A σ τ₁ R₁ τ₂ R₂ τ Rs pre suf k ρ =
      synthesizeSplitProjLoansITree A' σ τ₁' R₁' τ₂' R₂' τ' Rs' pre' suf' k ρ := by
  subst hA; subst hτ₁; subst hR₁; subst hτ₂; subst hR₂; subst hτ; subst hRs; subst hpre; subst hsuf; rfl

theorem synthesizeSplitProjBorrowsITree_eq_some {E : Effect} {R : Type}
    (A : RegionAbs) (σ : SymId)
    (τ₁ : Ty) (R₁ : List RegionVar)
    (τ₂ : Ty) (R₂ : List RegionVar)
    (τ : Ty) (Rs : List RegionVar)
    (pre suf : List AbsProj)
    (k : ContITree E R) (ρ : SemEnv E) {backA : BackClosure E}
    (hget : ρ.getBack A.absId = some backA) :
    synthesizeSplitProjBorrowsITree A σ τ₁ R₁ τ₂ R₂ τ Rs pre suf k ρ =
      k (ρ.setBack A.absId (fun inVals =>
        let A' : RegionAbs := { A with projs := pre ++ [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂] ++ suf }
        let outSlots := A.outSlotData ++ A.pendingProjBorrowsData
        let outSlots' := A'.outSlotData ++ A'.pendingProjBorrowsData
        ITree.bind (backA inVals) fun outVals =>
          let outTable := outSlots.zip outVals
          let splitRes : Option (List ((SlotKey × DataTy) × DataVal)) :=
            match giveBackDataTy? Rs τ with
            | none => some []
            | some dty =>
              let d := lookupSlotDataVal outTable (.symProj σ Rs, dty)
              (splitGB R₁ R₂ τ₁ τ₂ τ d).map fun (d₁, d₂) =>
                let t₁ := match giveBackDataTy? R₁ τ₁ with
                  | some dty₁ => [((SlotKey.symProj σ R₁, dty₁), d₁)]
                  | none => []
                let t₂ := match giveBackDataTy? R₂ τ₂ with
                  | some dty₂ => [((SlotKey.symProj σ R₂, dty₂), d₂)]
                  | none => []
                t₁ ++ t₂
          match splitRes with
          | none => ITree.ub
          | some extraOut =>
            let outVals' := outSlots'.map (lookupSlotDataVal (extraOut ++ outTable)) ++ outVals.drop outSlots.length
            .ret outVals')) := by
  simp only [synthesizeSplitProjBorrowsITree, hget]; rfl

theorem synthesizeSplitProjBorrowsITree_congr {E : Effect} {R : Type}
    {A A' : RegionAbs} {σ : SymId}
    {τ₁ τ₁' : Ty} {R₁ R₁' : List RegionVar}
    {τ₂ τ₂' : Ty} {R₂ R₂' : List RegionVar}
    {τ τ' : Ty} {Rs Rs' : List RegionVar}
    {pre pre' suf suf' : List AbsProj}
    {k : ContITree E R} {ρ : SemEnv E}
    (hA : A = A') (hτ₁ : τ₁ = τ₁') (hR₁ : R₁ = R₁')
    (hτ₂ : τ₂ = τ₂') (hR₂ : R₂ = R₂') (hτ : τ = τ') (hRs : Rs = Rs')
    (hpre : pre = pre') (hsuf : suf = suf') :
    synthesizeSplitProjBorrowsITree A σ τ₁ R₁ τ₂ R₂ τ Rs pre suf k ρ =
      synthesizeSplitProjBorrowsITree A' σ τ₁' R₁' τ₂' R₂' τ' Rs' pre' suf' k ρ := by
  subst hA; subst hτ₁; subst hR₁; subst hτ₂; subst hR₂; subst hτ; subst hRs; subst hpre; subst hsuf; rfl

theorem itree_bind_wrap_congr {E : Effect} {R₁ R₂ S : Type} (hR : R₁ = R₂)
    {t₁ : ITree E R₁} {t₂ : ITree E R₂} (ht : HEq t₁ t₂)
    {k₁ : R₁ → ITree E S} {k₂ : R₂ → ITree E S} (hk : HEq k₁ k₂) :
    ITree.bind t₁ k₁ = ITree.bind t₂ k₂ := by
  subst hR; cases ht; cases hk; rfl

theorem option_rec_dep_some {α β : Type _} {P : Option α → Sort _}
    {x : Option α} {v : α} (h : x = some v) (pf : P x)
    {fn : P none → β} {fs : (a : α) → P (some a) → β} :
    Option.rec (motive := fun t => P t → β) fn fs x pf = fs v (h ▸ pf) := by
  subst h; rfl

theorem option_rec_dep_none {α β : Type _} {P : Option α → Sort _}
    {x : Option α} (h : x = none) (pf : P x)
    {fn : P none → β} {fs : (a : α) → P (some a) → β} :
    Option.rec (motive := fun t => P t → β) fn fs x pf = fn (h ▸ pf) := by
  subst h; rfl

theorem lookupBacksITree_nil_eq {E : Effect} (ρ : SemEnv E) {ids : List AbsId} (h : ids = []) :
    lookupBacksITree ρ ids = some [] := by
  subst h; rfl

theorem lookupBacksITree_cons_some {E : Effect} (ρ : SemEnv E) {ids : List AbsId}
    (id : AbsId) (rest : List AbsId) (hids : ids = id :: rest)
    {b : BackClosure E} {bs : List (BackClosure E)}
    (hb : ρ.getBack id = some b) (hbs : lookupBacksITree ρ rest = some bs) :
    lookupBacksITree ρ ids = some (b :: bs) := by
  subst hids; simp [lookupBacksITree, hb, hbs]

theorem toDataVal_bool_eq (b : Bool) : toDataVal .bool b = .lit (.bool b) := rfl
theorem toDataVal_int_eq (n : Int) : toDataVal .int n = .lit (.int n) := rfl
theorem toDataVal_unit_eq (u : Unit) : toDataVal .unit u = .lit .unit := rfl
theorem toDataVal_pair_eq (τ₀ τ₁ : Ty) (x : eraseTy τ₀ × eraseTy τ₁) :
    toDataVal (.pair τ₀ τ₁) x = .pair (toDataVal τ₀ x.1) (toDataVal τ₁ x.2) := rfl
theorem toDataVal_sum_eq (τ₀ τ₁ : Ty) (x : eraseTy τ₀ ⊕ eraseTy τ₁) :
    toDataVal (.sum τ₀ τ₁) x =
      Sum.casesOn (motive := fun _ => DataVal) x (fun a => .inl (toDataVal τ₀ a)) (fun b => .inr (toDataVal τ₁ b)) := by
  cases x <;> rfl
theorem toDataVal_ref_eq (ρ : RegionVar) (τ : Ty) (x : eraseTy τ) :
    toDataVal (.ref ρ τ) x = toDataVal τ x := rfl
theorem toDataVal_refMut_eq (ρ : RegionVar) (τ : Ty) (x : eraseTy τ) :
    toDataVal (.refMut ρ τ) x = toDataVal τ x := rfl
theorem toDataVal_rawPtr_eq (τ : Ty) (a : PL.Addr) :
    toDataVal (.rawPtr τ) a = .rawPtr a.blockId a.offset := rfl

theorem toDataValD_bool_eq (b : Bool) : toDataValD .bool b = .lit (.bool b) := rfl
theorem toDataValD_int_eq (n : Int) : toDataValD .int n = .lit (.int n) := rfl
theorem toDataValD_unit_eq (u : Unit) : toDataValD .unit u = .lit .unit := rfl
theorem toDataValD_pair_eq (τ₀ τ₁ : DataTy) (x : eraseDataTy τ₀ × eraseDataTy τ₁) :
    toDataValD (.pair τ₀ τ₁) x = .pair (toDataValD τ₀ x.1) (toDataValD τ₁ x.2) := rfl
theorem toDataValD_sum_eq (τ₀ τ₁ : DataTy) (x : eraseDataTy τ₀ ⊕ eraseDataTy τ₁) :
    toDataValD (.sum τ₀ τ₁) x =
      Sum.casesOn (motive := fun _ => DataVal) x (fun a => .inl (toDataValD τ₀ a)) (fun b => .inr (toDataValD τ₁ b)) := by
  cases x <;> rfl
theorem toDataValD_ptr_eq (a : PL.Addr) :
    toDataValD .ptr a = .rawPtr a.blockId a.offset := rfl

theorem apply_sum_casesOn {α γ : Type _} {β : Sort _} (f : DataVal → β) (s : α ⊕ γ)
    (fl : α → DataVal) (fr : γ → DataVal) :
    f (Sum.casesOn (motive := fun _ => DataVal) s fl fr) =
      Sum.casesOn (motive := fun _ => β) s (fun a => f (fl a)) (fun b => f (fr b)) := by
  cases s <;> rfl

theorem apply_bool_casesOn {β : Sort _} (f : DataVal → β) (c : Bool) (ff ft : DataVal) :
    f (Bool.casesOn (motive := fun _ => DataVal) c ff ft) =
      Bool.casesOn (motive := fun _ => β) c (f ff) (f ft) := by
  cases c <;> rfl

theorem apply_ite_dataVal {β : Sort _} (f : DataVal → β) (P : Prop) [Decidable P] (t e : DataVal) :
    f (if P then t else e) = if P then f t else f e := by
  split <;> rfl

namespace Elab

open Lean Meta

private def extractSemEnvEff (ρ : Expr) : MetaM (Option Expr) := do
  let ty ← whnfCore (← inferType ρ)
  match_expr ty with
  | LeanDev.LLBCSharp.SemEnv eff => return some eff
  | _ =>
    let some ty' ← unfoldDefinition? ty | return none
    match_expr ← whnfCore ty' with
    | LeanDev.LLBCSharp.SemEnv eff => return some eff
    | _ => return none

private def unwrapSemEnvProj (extra : NameHashSet) (fieldIdx : Nat) (projName : Name) (envExpr : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let e' ← llbcWhnf extra envExpr
  if e'.getAppFn.constName? == some projName && e'.getAppNumArgs == 2 then
    return some (e'.getArg! 0, e'.getArg! 1)
  if let .proj _ idx ρ := e' then
    if idx == fieldIdx then
      if let some eff ← extractSemEnvEff ρ then
        return some (eff, ρ)
  return none

private def mkDefEqProofOf (u : Level) (α a b : Expr) : Expr :=
  if a == b then mkApp2 (mkConst ``Eq.refl [u]) α a
  else mkAppN (mkConst ``id [Level.zero])
    #[mkApp3 (mkConst ``Eq [u]) α a b, mkApp2 (mkConst ``Eq.refl [u]) α a]

private def mkEqTransFast (h₁ h₂ : Expr) : MetaM Expr := do
  let t₁ ← whnfCore (← inferType h₁).consumeMData
  let t₂ ← whnfCore (← inferType h₂).consumeMData
  match t₁.eq?, t₂.eq? with
  | some (α, a, b₁), some (β, b₂, c) =>
    if α == β && b₁ == b₂ then
      let u ← getLevel α
      return mkAppN (mkConst ``Eq.trans [u]) #[α, a, b₁, c, h₁, h₂]
    else if α == β then
      let u ← getLevel α
      let hBridge := mkDefEqProofOf u α b₁ b₂
      let h₁' := mkAppN (mkConst ``Eq.trans [u]) #[α, a, b₁, b₂, h₁, hBridge]
      return mkAppN (mkConst ``Eq.trans [u]) #[α, a, b₂, c, h₁', h₂]
    else mkEqTrans h₁ h₂
  | _, _ => mkEqTrans h₁ h₂

private def mkCongrArgFast (f h : Expr) : MetaM Expr := mkCongrArg f h

private def mkAppMFast (n : Name) (xs : Array Expr) : MetaM Expr := mkAppM n xs

private def mkAppOptMFast (n : Name) (xs : Array (Option Expr)) : MetaM Expr := mkAppOptM n xs

private def mkDefEqProof (a b : Expr) : MetaM Expr := do
  if a == b then mkEqRefl a
  else return mkAppN (mkConst ``id [Level.zero]) #[← mkEq a b, ← mkEqRefl a]

private def matchGetVarAppCore? (extra : NameHashSet) (t : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  match_expr t with
  | LeanDev.LLBCSharp.SemEnv.getVar eff ρ k => return some (eff, ρ, k)
  | LeanDev.LLBCSharp.DataEnv.lookup? varsExpr k =>
    if let some (eff, ρ) ← unwrapSemEnvProj extra 0 ``LeanDev.LLBCSharp.SemEnv.vars varsExpr then
      return some (eff, ρ, k)
    return none
  | _ => return none

private def matchGetBackAppCore? (extra : NameHashSet) (t : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  match_expr t with
  | LeanDev.LLBCSharp.SemEnv.getBack eff ρ aId => return some (eff, ρ, aId)
  | LeanDev.LLBCSharp.BackEnv.lookup? _ backsExpr aId =>
    if let some (eff, ρ) ← unwrapSemEnvProj extra 1 ``LeanDev.LLBCSharp.SemEnv.backs backsExpr then
      return some (eff, ρ, aId)
    return none
  | _ => return none

private def matchGetVarApp? (extra : NameHashSet) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  if let some res ← matchGetVarAppCore? extra e then return some res
  matchGetVarAppCore? extra (← llbcWhnf extra e)

private def matchGetBackApp? (extra : NameHashSet) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  if let some res ← matchGetBackAppCore? extra e then return some res
  matchGetBackAppCore? extra (← llbcWhnf extra e)

private def mkCongrArgSafe (f a b ps : Expr) : MetaM Expr := do
  let fTy ← whnfForall (← inferType f)
  if fTy.isArrow then
    mkCongrArgFast f ps
  else
    let outTy ← whnf fTy.bindingBody!
    mkAppOptMFast ``congrArg #[some fTy.bindingDomain!, some outTy, some a, some b, some f, some ps]

private def normNatList (extra : NameHashSet) (rs : Expr) : MetaM Expr := do
  match ← whnfList? extra rs with
  | some xs => mkListExpr (mkConst ``Nat) (← xs.mapM (stage1Whnf extra))
  | none => stage1Whnf extra rs

mutual
private partial def normTyList (extra : NameHashSet) (ts : Expr) : MetaM Expr := do
  let w ← stage1Whnf extra ts
  match_expr w with
  | LeanDev.LLBC.TyList.nil => return w
  | LeanDev.LLBC.TyList.cons hd tl =>
    return mkApp2 (mkConst ``LeanDev.LLBC.TyList.cons) (← normTy extra hd) (← normTyList extra tl)
  | _ => return w

private partial def normTy (extra : NameHashSet) (τ : Expr) : MetaM Expr := do
  let w ← stage1Whnf extra τ
  match_expr w with
  | LeanDev.LLBCSharp.Ty.pair a b =>
    return mkApp2 (mkConst ``LeanDev.LLBCSharp.Ty.pair) (← normTy extra a) (← normTy extra b)
  | LeanDev.LLBCSharp.Ty.sum a b =>
    return mkApp2 (mkConst ``LeanDev.LLBCSharp.Ty.sum) (← normTy extra a) (← normTy extra b)
  | LeanDev.LLBCSharp.Ty.ref ρ a =>
    return mkApp2 (mkConst ``LeanDev.LLBCSharp.Ty.ref) (← stage1Whnf extra ρ) (← normTy extra a)
  | LeanDev.LLBCSharp.Ty.refMut ρ a =>
    return mkApp2 (mkConst ``LeanDev.LLBCSharp.Ty.refMut) (← stage1Whnf extra ρ) (← normTy extra a)
  | LeanDev.LLBCSharp.Ty.rawPtr a =>
    return mkApp (mkConst ``LeanDev.LLBCSharp.Ty.rawPtr) (← normTy extra a)
  | LeanDev.LLBCSharp.Ty.unsafeCell a =>
    return mkApp (mkConst ``LeanDev.LLBCSharp.Ty.unsafeCell) (← normTy extra a)
  | LeanDev.LLBCSharp.Ty.adt s =>
    let sW ← stage1Whnf extra s
    match_expr sW with
    | LeanDev.LLBC.AdtSpec.mk name typeArgs szm1 model flags regionArgs regionBackModels =>
      let s' := mkAppN (mkConst ``LeanDev.LLBC.AdtSpec.mk)
        #[← stage1Whnf extra name, ← normTyList extra typeArgs, ← stage1Whnf extra szm1,
          ← stage1Whnf extra model, ← stage1Whnf extra flags,
          ← normNatList extra regionArgs, ← stage1Whnf extra regionBackModels]
      return mkApp (mkConst ``LeanDev.LLBCSharp.Ty.adt) s'
    | _ => return mkApp (mkConst ``LeanDev.LLBCSharp.Ty.adt) sW
  | _ => return w
end

private def normAbsProj (extra : NameHashSet) (p : Expr) : MetaM Expr := do
  let pW ← stage1Whnf extra p
  match_expr pW with
  | LeanDev.LLBCSharp.AbsProj.projLoans σ τ R =>
    return mkAppN (mkConst ``LeanDev.LLBCSharp.AbsProj.projLoans)
      #[← stage1Whnf extra σ, ← normTy extra τ, ← normNatList extra R]
  | LeanDev.LLBCSharp.AbsProj.projBorrows σ τ R =>
    return mkAppN (mkConst ``LeanDev.LLBCSharp.AbsProj.projBorrows)
      #[← stage1Whnf extra σ, ← normTy extra τ, ← normNatList extra R]
  | _ => return pW

private def normRegionAbs (extra : NameHashSet) (a : Expr) : MetaM Expr := do
  let aW ← stage1Whnf extra a
  match_expr aW with
  | LeanDev.LLBCSharp.RegionAbs.mk id regs vals projs waits edgeOutTys noPureShr =>
    let id' ← stage1Whnf extra id
    let regs' ← normNatList extra regs
    let vals' ← match ← whnfList? extra vals with
      | some vs => mkListExpr (mkConst ``LeanDev.LLBCSharp.Val) (← vs.mapM (stage1Whnf extra))
      | none => pure vals
    let projs' ← match ← whnfList? extra projs with
      | some ps => mkListExpr (mkConst ``LeanDev.LLBCSharp.AbsProj) (← ps.mapM (normAbsProj extra))
      | none => pure projs
    let waits' ← stage1Whnf extra waits
    let edgeOutTys' ← stage1Whnf extra edgeOutTys
    let noPureShr' ← stage1Whnf extra noPureShr
    return mkAppN (mkConst ``LeanDev.LLBCSharp.RegionAbs.mk)
      #[id', regs', vals', projs', waits', edgeOutTys', noPureShr']
  | _ => return aW

private def isCtrlHeadExpr (e : Expr) : Bool :=
  e.isAppOf ``ite || e.isAppOf ``cond ||
  (asBoolCases? e).isSome || (asSumCases? e).isSome || (asProdCases? e).isSome

private def liftCtrlExpr? (f scrut : Expr) : MetaM (Option (Expr × Expr)) := do
  match_expr scrut with
  | ite _ c inst t e =>
    let pf ← mkAppOptMFast ``LeanDev.LLBCSharp.map_ite #[none, none, some f, some c, some inst, some t, some e]
    let some (_, _, rhs) := (← inferType pf).eq? | return none
    return some (rhs, pf)
  | cond _ c t e =>
    let pf ← mkAppMFast ``LeanDev.LLBCSharp.map_cond #[f, c, t, e]
    let some (_, _, rhs) := (← inferType pf).eq? | return none
    return some (rhs, pf)
  | _ =>
    if let some (c, a, b) := asBoolCases? scrut then
      let pf ← mkAppMFast ``LeanDev.LLBCSharp.map_bool_casesOn #[f, c, a, b]
      let some (_, _, rhs) := (← inferType pf).eq? | return none
      return some (rhs, pf)
    if let some (x, fl, fr) := asSumCases? scrut then
      let pf ← mkAppMFast ``LeanDev.LLBCSharp.map_sum_casesOn #[f, x, fl, fr]
      let some (_, _, rhs) := (← inferType pf).eq? | return none
      return some (rhs, pf)
    if let some (x, g) := asProdCases? scrut then
      let pf ← mkAppMFast ``LeanDev.LLBCSharp.map_prod_casesOn #[f, x, g]
      let some (_, _, rhs) := (← inferType pf).eq? | return none
      return some (rhs, pf)
    return none

private def normCtrlBranches? (rec : Expr → MetaM (Expr × Expr)) (e : Expr) :
    MetaM (Option (Expr × Expr)) := do
  match_expr e with
  | ite α c inst t f =>
    let (t', pt) ← rec t
    let (f', pf) ← rec f
    let res ← mkAppOptMFast ``ite #[some α, some c, some inst, some t', some f']
    let pC ← mkAppOptMFast ``LeanDev.LLBCSharp.ite_eq_congr
      #[some α, some c, some inst, some t, some t', some f, some f', some pt, some pf]
    return some (res, pC)
  | cond α c t f =>
    let (t', pt) ← rec t
    let (f', pf) ← rec f
    let res ← mkAppOptMFast ``cond #[some α, some c, some t', some f']
    let pC ← mkAppOptMFast ``LeanDev.LLBCSharp.cond_eq_congr
      #[some α, some c, some t, some t', some f, some f', some pt, some pf]
    return some (res, pC)
  | _ =>
    if let some (c, a, b) := asBoolCases? e then
      let (a', pa) ← rec a
      let (b', pb) ← rec b
      let res ← mkAppOptMFast ``Bool.casesOn
        #[some (mkLambda `b .default (mkConst ``Bool) (← inferType a')), some c, some a', some b']
      let pC ← mkAppMFast ``LeanDev.LLBCSharp.bool_casesOn_eq_congr #[c, pa, pb]
      return some (res, pC)
    if let some (x, fl, fr) := asSumCases? e then
      let (aTy, bTy) ← match_expr (← whnf (← inferType x)) with
        | Sum α β => pure (α, β) | _ => return none
      let (fl', pl) ← withLocalDeclD `a aTy fun a => do
        let (e', p) ← rec (fl.beta #[a]); pure (← mkLambdaFVars #[a] e', ← mkLambdaFVars #[a] p)
      let (fr', pr) ← withLocalDeclD `b bTy fun b => do
        let (e', p) ← rec (fr.beta #[b]); pure (← mkLambdaFVars #[b] e', ← mkLambdaFVars #[b] p)
      let outTy ← withLocalDeclD `a aTy fun a => inferType (fl'.beta #[a])
      let motive ← withLocalDeclD `s (← whnf (← inferType x)) fun s => mkLambdaFVars #[s] outTy
      let res ← mkAppOptMFast ``Sum.casesOn #[some aTy, some bTy, some motive, some x, some fl', some fr']
      let pC ← mkAppMFast ``LeanDev.LLBCSharp.sum_casesOn_eq_congr #[x, pl, pr]
      return some (res, pC)
    if let some (x, g) := asProdCases? e then
      let (aTy, bTy) ← match_expr (← whnf (← inferType x)) with
        | Prod α β => pure (α, β) | _ => return none
      let (g', pg) ← withLocalDeclD `a aTy fun a => withLocalDeclD `b bTy fun b => do
        let (e', p) ← rec (g.beta #[a, b]); pure (← mkLambdaFVars #[a, b] e', ← mkLambdaFVars #[a, b] p)
      let outTy ← withLocalDeclD `a aTy fun a => withLocalDeclD `b bTy fun b => inferType (g'.beta #[a, b])
      let motive ← withLocalDeclD `p (← whnf (← inferType x)) fun p => mkLambdaFVars #[p] outTy
      let res ← mkAppOptMFast ``Prod.casesOn #[some aTy, some bTy, some motive, some x, some g']
      let pC ← mkAppMFast ``LeanDev.LLBCSharp.prod_casesOn_eq_congr #[x, pg]
      return some (res, pC)
    return none

private def isDataValScrutReduced (e : Expr) : Bool :=
  e.isAppOf ``LeanDev.LLBCSharp.DataVal.lit ||
  e.isAppOf ``LeanDev.LLBCSharp.DataVal.pair ||
  e.isAppOf ``LeanDev.LLBCSharp.DataVal.inl ||
  e.isAppOf ``LeanDev.LLBCSharp.DataVal.inr ||
  e.isAppOf ``LeanDev.LLBCSharp.DataVal.rawPtr ||
  e.isAppOf ``LeanDev.LLBCSharp.DataVal.cellId ||
  e.isAppOf ``LeanDev.LLBCSharp.DataVal.adt ||
  e.isAppOfArity ``Sum.casesOn 6 ||
  e.isAppOfArity ``Bool.casesOn 4 ||
  e.isAppOfArity ``ite 5

mutual

private partial def resolveGetVarRestrict (extra : NameHashSet) (e : Expr)
    (w? : Option Expr := none) : MetaM (Option (Expr × Expr)) := do
  let opt ← match ← matchGetVarAppCore? extra e with
    | some r => pure (some r)
    | none => match w? with
      | some w => matchGetVarAppCore? extra w
      | none => matchGetVarApp? extra e
  let some (eff, ρ, k) := opt | return none
  let peelVarStep := fun (next : Expr) (pf₁ : Expr) => do
    if let some (res, pf₂) ← resolveGetVarRestrict extra next then
      return some (res, ← mkEqTransFast pf₁ pf₂)
    let nextW ← llbcWhnf extra next
    return some (nextW, ← mkEqTransFast pf₁ (← mkDefEqProof next nextW))
  let rec tryRho (ρCur : Expr) (triedWhnf : Bool) : MetaM (Option (Expr × Expr)) := do
    match_expr ρCur with
    | LeanDev.LLBCSharp.SemEnv.empty _ =>
      let noneE ← mkAppOptM ``Option.none #[some (mkConst ``LeanDev.LLBCSharp.DataVal)]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.SemEnv.getVar_empty #[some eff, some k]
      return some (noneE, pf)
    | LeanDev.LLBCSharp.SemEnv.setVar _ ρ₀ k₁ dv =>
      let eqB ← stage1Whnf extra (← mkAppM ``BEq.beq #[k₁, k])
      if eqB.isAppOf ``Bool.true then
        let someE ← mkAppOptM ``Option.some #[some (mkConst ``LeanDev.LLBCSharp.DataVal), some dv]
        let pf := mkAppN (mkConst ``LeanDev.LLBCSharp.semEnv_getVar_setVar_self)
          #[eff, ρ₀, k₁, k, dv, (← mkEqRefl (mkConst ``Bool.true))]
        return some (someE, pf)
      else if eqB.isAppOf ``Bool.false then
        let pf₁ := mkAppN (mkConst ``LeanDev.LLBCSharp.semEnv_getVar_setVar_ne)
          #[eff, ρ₀, k₁, k, dv, (← mkEqRefl (mkConst ``Bool.false))]
        peelVarStep (mkApp3 (mkConst ``LeanDev.LLBCSharp.SemEnv.getVar) eff ρ₀ k) pf₁
      else return none
    | LeanDev.LLBCSharp.SemEnv.setBack _ ρ₀ a b =>
      let pf₁ := mkAppN (mkConst ``LeanDev.LLBCSharp.semEnv_getVar_setBack)
        #[eff, ρ₀, a, b, k]
      peelVarStep (mkApp3 (mkConst ``LeanDev.LLBCSharp.SemEnv.getVar) eff ρ₀ k) pf₁
    | LeanDev.LLBCSharp.SemEnv.restrictToState _ ω ρ₀ =>
      let k' ← stage1Whnf extra k
      let idOpt? : Option Expr := match_expr k' with
        | LeanDev.LLBCSharp.identKey id => some id
        | LeanDev.LLBCSharp.VarKey.prog x => some (mkApp (mkConst ``LeanDev.LLBCSharp.Ident.var) x)
        | LeanDev.LLBCSharp.VarKey.anon u => some (mkApp (mkConst ``LeanDev.LLBCSharp.Ident.unnamed) u)
        | _ => none
      if let some id := idOpt? then
        let optV ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.State.get? #[ω, id])
        match_expr optV with
        | Option.some _ v =>
          let hid ← mkEqRefl optV
          let hnb ← mkEqRefl (mkConst ``Bool.false)
          let pf₁ ← mkAppOptM ``LeanDev.LLBCSharp.SemEnv.getVar_restrictToState_ident
            #[some eff, some ω, some ρ₀, some id, some v, some hid, some hnb]
          peelVarStep (← mkAppM ``LeanDev.LLBCSharp.SemEnv.getVar #[ρ₀, k]) pf₁
        | _ => return none
      else match_expr k' with
      | LeanDev.LLBCSharp.VarKey.sym σ =>
        let symsE ← mkAppM ``LeanDev.LLBCSharp.State.allSymsI #[ω]
        let elemE ← mkAppM ``List.contains #[symsE, σ]
        let elemB ← stage1Whnf extra elemE
        unless elemB.isAppOf ``Bool.true do return none
        let hsym ← mkAppOptM ``LeanDev.LLBCSharp.containsSym_of_allSyms_contains
          #[some ω, some σ, some (← mkEqRefl (mkConst ``Bool.true))]
        let pf₁ ← mkAppOptM ``LeanDev.LLBCSharp.SemEnv.getVar_restrictToState_sym
          #[some eff, some ω, some ρ₀, some σ, some hsym]
        peelVarStep (← mkAppM ``LeanDev.LLBCSharp.SemEnv.getVar #[ρ₀, k]) pf₁
      | _ => return none
    | _ =>
      if triedWhnf then
        let (ρUnstuck, pfRho) ← llbcWhnfUnstuck extra ρCur
        if ρUnstuck != ρCur then
          let semTy ← mkAppM ``LeanDev.LLBCSharp.SemEnv #[eff]
          let getFn ← withLocalDeclD `r semTy fun r => do
            mkLambdaFVars #[r] (mkApp3 (mkConst ``LeanDev.LLBCSharp.SemEnv.getVar) eff r k)
          let pStep ← mkCongrArgSafe getFn ρCur ρUnstuck pfRho
          peelVarStep (mkApp3 (mkConst ``LeanDev.LLBCSharp.SemEnv.getVar) eff ρUnstuck k) pStep
        else return none
      else
        tryRho (← llbcWhnf extra ρCur) true
  let some (res, pf) ← tryRho (← whnfCore ρ) false | return none
  let some (_, lhs, _) := (← inferType pf).eq? | return some (res, pf)
  if lhs == e then return some (res, pf)
  return some (res, ← mkEqTransFast (← mkDefEqProof e lhs) pf)

private partial def resolveGetBackRestrict (extra : NameHashSet) (e : Expr)
    (w? : Option Expr := none) : MetaM (Option (Expr × Expr)) := do
  let opt ← match ← matchGetBackAppCore? extra e with
    | some r => pure (some r)
    | none => match w? with
      | some w => matchGetBackAppCore? extra w
      | none => matchGetBackApp? extra e
  let some (eff, ρ, aId) := opt | return none
  let peelBackStep := fun (next : Expr) (pf₁ : Expr) => do
    if let some (res, pf₂) ← resolveGetBackRestrict extra next then
      return some (res, ← mkEqTransFast pf₁ pf₂)
    let nextW ← llbcWhnf extra next
    return some (nextW, ← mkEqTransFast pf₁ (← mkDefEqProof next nextW))
  let rec tryRho (ρCur : Expr) (triedWhnf : Bool) : MetaM (Option (Expr × Expr)) := do
    match_expr ρCur with
    | LeanDev.LLBCSharp.SemEnv.empty _ =>
      let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
      let noneE ← mkAppOptM ``Option.none #[some bcTy]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.SemEnv.getBack_empty #[some eff, some aId]
      return some (noneE, pf)
    | LeanDev.LLBCSharp.SemEnv.setVar _ ρ₀ k dv =>
      let pf₁ := mkAppN (mkConst ``LeanDev.LLBCSharp.semEnv_getBack_setVar)
        #[eff, ρ₀, k, dv, aId]
      peelBackStep (mkApp3 (mkConst ``LeanDev.LLBCSharp.SemEnv.getBack) eff ρ₀ aId) pf₁
    | LeanDev.LLBCSharp.SemEnv.setBack _ ρ₀ a₁ b =>
      let eqB ← stage1Whnf extra (← mkAppM ``BEq.beq #[a₁, aId])
      if eqB.isAppOf ``Bool.true then
        let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
        let someE ← mkAppOptM ``Option.some #[some bcTy, some b]
        let pf := mkAppN (mkConst ``LeanDev.LLBCSharp.semEnv_getBack_setBack_self)
          #[eff, ρ₀, a₁, aId, b, (← mkEqRefl (mkConst ``Bool.true))]
        return some (someE, pf)
      else if eqB.isAppOf ``Bool.false then
        let pf₁ := mkAppN (mkConst ``LeanDev.LLBCSharp.semEnv_getBack_setBack_ne)
          #[eff, ρ₀, a₁, aId, b, (← mkEqRefl (mkConst ``Bool.false))]
        peelBackStep (mkApp3 (mkConst ``LeanDev.LLBCSharp.SemEnv.getBack) eff ρ₀ aId) pf₁
      else return none
    | LeanDev.LLBCSharp.SemEnv.restrictToState _ ω ρ₀ =>
      let optA ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.State.findAbs? #[ω, aId])
      match_expr optA with
      | Option.some _ aStruct =>
        let findExpr ← mkAppM ``LeanDev.LLBCSharp.State.findAbs? #[ω, aId]
        let hFind := mkAppN (mkConst ``id [Level.zero]) #[← mkEq findExpr optA, ← mkEqRefl optA]
        let regsRaw ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.RegionAbs.regions #[aStruct])
        let isStat ← match ← whnfList? extra regsRaw with
          | some [rExpr] =>
            pure ((← Meta.evalNat (← stage1Whnf extra rExpr) |>.run) == some 0xFFFFFFFF)
          | _ => pure false
        if isStat then
          let subGet ← mkAppM ``LeanDev.LLBCSharp.SemEnv.getBack #[ρ₀, aId]
          let some (resSub, pfSub) ← resolveGetBackRestrict extra subGet (some subGet) | return none
          match_expr resSub with
          | Option.some _ b₀ =>
            let staticRegList ← mkListExpr (mkConst ``LeanDev.LLBCSharp.RegionVar)
              [mkConst ``LeanDev.LLBCSharp.staticRegion]
            let hReg ← mkEqRefl staticRegList
            let unitBc ← mkAppOptM ``LeanDev.LLBCSharp.unitBackClosure #[some eff]
            let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
            let someUnit ← mkAppOptM ``Option.some #[some bcTy, some unitBc]
            let pf ← mkAppOptM ``LeanDev.LLBCSharp.getBack_restrictToState_static_some
              #[some eff, some ω, some ρ₀, some aId, some aStruct, some b₀, some hFind, some hReg, some pfSub]
            return some (someUnit, pf)
          | _ => return none
        else
          let hns ← mkEqRefl (mkConst ``Bool.false)
          let pf₁ ← mkAppOptM ``LeanDev.LLBCSharp.getBack_restrictToState_nonStatic_of_findAbs?
            #[some eff, some ω, some ρ₀, some aId, some aStruct, some hFind, some hns]
          peelBackStep (← mkAppM ``LeanDev.LLBCSharp.SemEnv.getBack #[ρ₀, aId]) pf₁
      | _ => return none
    | _ =>
      if triedWhnf then
        let (ρUnstuck, pfRho) ← llbcWhnfUnstuck extra ρCur
        if ρUnstuck != ρCur then
          let semTy ← mkAppM ``LeanDev.LLBCSharp.SemEnv #[eff]
          let getFn ← withLocalDeclD `r semTy fun r => do
            mkLambdaFVars #[r] (mkApp3 (mkConst ``LeanDev.LLBCSharp.SemEnv.getBack) eff r aId)
          let pStep ← mkCongrArgSafe getFn ρCur ρUnstuck pfRho
          peelBackStep (mkApp3 (mkConst ``LeanDev.LLBCSharp.SemEnv.getBack) eff ρUnstuck aId) pStep
        else return none
      else
        tryRho (← llbcWhnf extra ρCur) true
  let some (res, pf) ← tryRho (← whnfCore ρ) false | return none
  let some (_, lhs, _) := (← inferType pf).eq? | return some (res, pf)
  if lhs == e then return some (res, pf)
  return some (res, ← mkEqTransFast (← mkDefEqProof e lhs) pf)

private partial def resolveLookupBacks? (extra : NameHashSet) (scrut : Expr) :
    MetaM (Option (Expr × Expr)) := do
  match_expr scrut with
  | LeanDev.LLBCSharp.lookupBacksITree eff ρ ids =>
    let some idExprs ← whnfList? extra ids | return none
    let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
    let listBcTy ← mkAppM ``List #[bcTy]
    let rec go (idsOrig hids : Expr) : List Expr → MetaM (Option (Expr × Expr))
      | [] => do
        let nilE ← mkAppOptM ``List.nil #[some bcTy]
        let someE ← mkAppOptM ``Option.some #[some listBcTy, some nilE]
        let pf ← mkAppOptM ``LeanDev.LLBCSharp.lookupBacksITree_nil_eq
          #[some eff, some ρ, some idsOrig, some hids]
        return some (someE, pf)
      | id :: rest => do
        let getE ← mkAppM ``LeanDev.LLBCSharp.SemEnv.getBack #[ρ, id]
        let some (bOpt, hb) ← resolveGetBackRestrict extra getE (some getE) | return none
        match_expr bOpt with
        | Option.some _ b =>
          let restE ← mkListExpr (mkConst ``Nat) rest
          let some (bsOpt, hbs) ← go restE (← mkEqRefl restE) rest | return none
          match_expr bsOpt with
          | Option.some _ bs =>
            let consE ← mkAppM ``List.cons #[b, bs]
            let someE ← mkAppOptM ``Option.some #[some listBcTy, some consE]
            let pf ← mkAppOptM ``LeanDev.LLBCSharp.lookupBacksITree_cons_some
              #[some eff, some ρ, some idsOrig, some id, some restE, some hids,
                some b, some bs, some hb, some hbs]
            return some (someE, pf)
          | _ => return none
        | _ => return none
    let idsCons ← mkListExpr (mkConst ``Nat) idExprs
    go ids (← mkDefEqProof ids idsCons) idExprs
  | _ => return none

private partial def resolveApplyAbsBackWrap? (extra : NameHashSet) (scrut : Expr) :
    MetaM (Option (Expr × Expr)) := do
  match_expr scrut with
  | LeanDev.LLBCSharp.applyAbsBackWrap? eff σ wrapA asExpr ρ =>
    let some absList ← whnfList? extra asExpr | return none
    let regAbsTy := mkConst ``LeanDev.LLBCSharp.RegionAbs
    let semTy ← mkAppM ``LeanDev.LLBCSharp.SemEnv #[eff]
    let optSemTy ← mkAppM ``Option #[semTy]
    let pred ← withLocalDeclD `p (mkConst ``LeanDev.LLBCSharp.AbsProj) fun p => do
      let b1 ← mkAppM ``LeanDev.LLBCSharp.AbsProj.isProjLoans #[p]
      let b2 ← mkAppM ``BEq.beq #[← mkAppM ``LeanDev.LLBCSharp.AbsProj.symId #[p], σ]
      mkLambdaFVars #[p] (← mkAppM ``Bool.and #[b1, b2])
    let rec go (ρCur : Expr) : List Expr → MetaM (Option (Expr × Expr))
      | [] => do
        let someE ← mkAppOptM ``Option.some #[some semTy, some ρCur]
        let pf ← mkAppOptM ``LeanDev.LLBCSharp.applyAbsBackWrap_nil #[some eff, some σ, some wrapA, some ρCur]
        return some (someE, pf)
      | A :: rest => do
        let condExpr ← mkAppM ``List.any #[← mkAppM ``LeanDev.LLBCSharp.RegionAbs.projs #[A], pred]
        let condB ← stage1Whnf extra condExpr
        let restE ← mkListExpr regAbsTy rest
        if condB.isAppOf ``Bool.false then
          let pf₁ ← mkAppOptM ``LeanDev.LLBCSharp.applyAbsBackWrap_skip
            #[some eff, some σ, some wrapA, some A, some restE, some ρCur, some (← mkEqRefl (mkConst ``Bool.false))]
          let some (res, pf₂) ← go ρCur rest | return none
          return some (res, ← mkEqTransFast pf₁ pf₂)
        else if condB.isAppOf ``Bool.true then
          let getE ← mkAppM ``LeanDev.LLBCSharp.SemEnv.getBack #[ρCur, ← mkAppM ``LeanDev.LLBCSharp.RegionAbs.absId #[A]]
          let some (bOpt, hget) ← resolveGetBackRestrict extra getE (some getE) | return none
          match_expr bOpt with
          | Option.some _ backA =>
            let pf₁ ← mkAppOptM ``LeanDev.LLBCSharp.applyAbsBackWrap_hit
              #[some eff, some σ, some wrapA, some A, some restE, some ρCur, some backA,
                some (← mkEqRefl (mkConst ``Bool.true)), some hget]
            let newBack ← mkAppM ``LeanDev.LLBCSharp.SemEnv.setBack
              #[ρCur, ← mkAppM ``LeanDev.LLBCSharp.RegionAbs.absId #[A], mkApp2 wrapA A backA]
            let some (res, pf₂) ← go newBack rest | return none
            return some (res, ← mkEqTransFast pf₁ pf₂)
          | _ => return none
        else return none
    let asCons ← mkListExpr regAbsTy absList
    let some (res, pfBody) ← go ρ absList | return none
    if asExpr == asCons then
      return some (res, pfBody)
    let wrapFn ← withLocalDeclD `l (← mkAppM ``List #[regAbsTy]) fun l => do
      mkLambdaFVars #[l] (← mkAppOptM ``LeanDev.LLBCSharp.applyAbsBackWrap?
        #[some eff, some σ, some wrapA, some l, some ρ])
    let pPre ← mkCongrArgSafe wrapFn asExpr asCons (← mkDefEqProof asExpr asCons)
    let _ := optSemTy
    return some (res, ← mkEqTransFast pPre pfBody)
  | _ => return none

private partial def resolveSynthesizeMergeAbs? (extra : NameHashSet) (e : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let eCore ← whnfCore e
  match_expr eCore with
  | LeanDev.LLBCSharp.synthesizeMergeAbsITree eff retTy a0 a1 aNew k rho =>
    let a0' ← normRegionAbs extra a0
    let a1' ← normRegionAbs extra a1
    let aNew' ← normRegionAbs extra aNew
    let get1 ← mkAppM ``LeanDev.LLBCSharp.SemEnv.getBack #[rho, ← mkAppM ``LeanDev.LLBCSharp.RegionAbs.absId #[a1']]
    let get0 ← mkAppM ``LeanDev.LLBCSharp.SemEnv.getBack #[rho, ← mkAppM ``LeanDev.LLBCSharp.RegionAbs.absId #[a0']]
    let some (opt1, h1) ← resolveGetBackRestrict extra get1 (some get1) | return none
    let some (opt0, h0) ← resolveGetBackRestrict extra get0 (some get0) | return none
    match_expr opt1 with
    | Option.some _ back1 =>
      match_expr opt0 with
      | Option.some _ back0 =>
        let pMerge ← mkAppOptM ``LeanDev.LLBCSharp.synthesizeMergeAbsITree_eq_some
          #[some eff, some retTy, some a0', some a1', some aNew', some k, some rho, some back1, some back0, some h1, some h0]
        let some (_, _, rhs) := (← inferType pMerge).eq? | return none
        let pPre ← if a0 == a0' && a1 == a1' && aNew == aNew' then
            mkDefEqProof e (mkAppN (mkConst ``LeanDev.LLBCSharp.synthesizeMergeAbsITree eCore.getAppFn.constLevels!) #[eff, retTy, a0', a1', aNew', k, rho])
          else
            let h0eq ← mkDefEqProof a0 a0'
            let h1eq ← mkDefEqProof a1 a1'
            let hNeweq ← mkDefEqProof aNew aNew'
            let pCongr ← mkAppOptM ``LeanDev.LLBCSharp.synthesizeMergeAbsITree_congr
              #[some eff, some retTy, some a0, some a0', some a1, some a1', some aNew, some aNew', some k, some rho,
                some h0eq, some h1eq, some hNeweq]
            let some (_, lhsC, _) := (← inferType pCongr).eq? | return none
            mkEqTransFast (← mkDefEqProof e lhsC) pCongr
        return some (rhs, ← mkEqTransFast pPre pMerge)
      | _ => return none
    | _ => return none
  | _ => return none

private partial def resolveSynthesizeSplitProj? (extra : NameHashSet) (e : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let eCore ← whnfCore e
  let runOne := fun (fnName eqSomeThm congrThm : Name)
      (eff retTy a σ τ1 r1 τ2 r2 τ rs pre suf k rho : Expr) => do
    let normProjs (l : Expr) : MetaM Expr := do
      match ← whnfList? extra l with
      | some ps => mkListExpr (mkConst ``LeanDev.LLBCSharp.AbsProj) (← ps.mapM (normAbsProj extra))
      | none => stage1Whnf extra l
    let a' ← normRegionAbs extra a
    let τ1' ← normTy extra τ1
    let r1' ← normNatList extra r1
    let τ2' ← normTy extra τ2
    let r2' ← normNatList extra r2
    let τ' ← normTy extra τ
    let rs' ← normNatList extra rs
    let pre' ← normProjs pre
    let suf' ← normProjs suf
    let getE ← mkAppM ``LeanDev.LLBCSharp.SemEnv.getBack #[rho, ← mkAppM ``LeanDev.LLBCSharp.RegionAbs.absId #[a']]
    let some (optB, hget) ← resolveGetBackRestrict extra getE (some getE) | return none
    match_expr optB with
    | Option.some _ backA =>
      let pSplit ← mkAppOptM eqSomeThm
        #[some eff, some retTy, some a', some σ, some τ1', some r1', some τ2', some r2',
          some τ', some rs', some pre', some suf', some k, some rho, some backA, some hget]
      let some (_, _, rhs) := (← inferType pSplit).eq? | return none
      let pPre ←
        if a == a' && τ1 == τ1' && r1 == r1' && τ2 == τ2' && r2 == r2' &&
           τ == τ' && rs == rs' && pre == pre' && suf == suf' then
          mkDefEqProof e (mkAppN (mkConst fnName eCore.getAppFn.constLevels!)
            #[eff, retTy, a', σ, τ1', r1', τ2', r2', τ', rs', pre', suf', k, rho])
        else
          let pCongr ← mkAppOptM congrThm
            #[some eff, some retTy, some a, some a', some σ,
              some τ1, some τ1', some r1, some r1',
              some τ2, some τ2', some r2, some r2',
              some τ, some τ', some rs, some rs',
              some pre, some pre', some suf, some suf',
              some k, some rho,
              some (← mkDefEqProof a a'), some (← mkDefEqProof τ1 τ1'), some (← mkDefEqProof r1 r1'),
              some (← mkDefEqProof τ2 τ2'), some (← mkDefEqProof r2 r2'),
              some (← mkDefEqProof τ τ'), some (← mkDefEqProof rs rs'),
              some (← mkDefEqProof pre pre'), some (← mkDefEqProof suf suf')]
          let some (_, lhsC, _) := (← inferType pCongr).eq? | return none
          mkEqTransFast (← mkDefEqProof e lhsC) pCongr
      return some (rhs, ← mkEqTransFast pPre pSplit)
    | _ => return none
  match_expr eCore with
  | LeanDev.LLBCSharp.synthesizeSplitProjLoansITree eff retTy a σ τ1 r1 τ2 r2 τ rs pre suf k rho =>
    runOne ``LeanDev.LLBCSharp.synthesizeSplitProjLoansITree
      ``LeanDev.LLBCSharp.synthesizeSplitProjLoansITree_eq_some
      ``LeanDev.LLBCSharp.synthesizeSplitProjLoansITree_congr
      eff retTy a σ τ1 r1 τ2 r2 τ rs pre suf k rho
  | LeanDev.LLBCSharp.synthesizeSplitProjBorrowsITree eff retTy a σ τ1 r1 τ2 r2 τ rs pre suf k rho =>
    runOne ``LeanDev.LLBCSharp.synthesizeSplitProjBorrowsITree
      ``LeanDev.LLBCSharp.synthesizeSplitProjBorrowsITree_eq_some
      ``LeanDev.LLBCSharp.synthesizeSplitProjBorrowsITree_congr
      eff retTy a σ τ1 r1 τ2 r2 τ rs pre suf k rho
  | _ => return none

private partial def reduceDataValScrut? (extra : NameHashSet) (scrut : Expr) (depth : Nat := 0) :
    MetaM (Option (Expr × Expr)) := do
  if isDataValScrutReduced scrut then
    return some (scrut, ← mkEqRefl scrut)
  let (wS, pPre) ← llbcWhnfUnstuck extra scrut (depth + 1)
  if isDataValScrutReduced wS then
    return some (wS, pPre)
  let stepTo := fun (thm : Name) (optArgs : Array (Option Expr)) (recStep : Bool) => do
    let pStep ← mkAppOptM thm optArgs
    let some (_, lhs', rhs) := (← inferType pStep).eq? | return none
    let p1 ← mkDefEqProof wS lhs'
    let pf ← mkEqTransFast pPre (← mkEqTransFast p1 pStep)
    if recStep then
      if let some (res, pRec) ← reduceDataValScrut? extra rhs (depth + 1) then
        return some (res, ← mkEqTransFast pf pRec)
    return some (rhs, pf)
  match_expr wS with
  | LeanDev.LLBCSharp.toDataVal τ x =>
    let τW ← stage1Whnf extra τ
    match_expr τW with
    | LeanDev.LLBCSharp.Ty.ref ρ τ₀ => stepTo ``LeanDev.LLBCSharp.toDataVal_ref_eq #[some ρ, some τ₀, some x] true
    | LeanDev.LLBCSharp.Ty.refMut ρ τ₀ => stepTo ``LeanDev.LLBCSharp.toDataVal_refMut_eq #[some ρ, some τ₀, some x] true
    | LeanDev.LLBCSharp.Ty.sum τ₀ τ₁ => stepTo ``LeanDev.LLBCSharp.toDataVal_sum_eq #[some τ₀, some τ₁, some x] false
    | LeanDev.LLBCSharp.Ty.pair τ₀ τ₁ => stepTo ``LeanDev.LLBCSharp.toDataVal_pair_eq #[some τ₀, some τ₁, some x] false
    | LeanDev.LLBCSharp.Ty.bool => stepTo ``LeanDev.LLBCSharp.toDataVal_bool_eq #[some x] false
    | LeanDev.LLBCSharp.Ty.int => stepTo ``LeanDev.LLBCSharp.toDataVal_int_eq #[some x] false
    | LeanDev.LLBCSharp.Ty.unit => stepTo ``LeanDev.LLBCSharp.toDataVal_unit_eq #[some x] false
    | LeanDev.LLBCSharp.Ty.rawPtr τ₀ => stepTo ``LeanDev.LLBCSharp.toDataVal_rawPtr_eq #[some τ₀, some x] false
    | LeanDev.LLBCSharp.Ty.unsafeCell τ₀ => stepTo ``LeanDev.LLBCSharp.toDataVal_unsafeCell_eq #[some τ₀, some x] true
    | LeanDev.LLBCSharp.Ty.adt s => stepTo ``LeanDev.LLBCSharp.toDataVal_adt_eq #[some s, some x] false
    | _ => return none
  | LeanDev.LLBCSharp.toDataValD τ x =>
    let τW ← stage1Whnf extra τ
    match_expr τW with
    | LeanDev.LLBCSharp.DataTy.sum τ₀ τ₁ => stepTo ``LeanDev.LLBCSharp.toDataValD_sum_eq #[some τ₀, some τ₁, some x] false
    | LeanDev.LLBCSharp.DataTy.pair τ₀ τ₁ => stepTo ``LeanDev.LLBCSharp.toDataValD_pair_eq #[some τ₀, some τ₁, some x] false
    | LeanDev.LLBCSharp.DataTy.bool => stepTo ``LeanDev.LLBCSharp.toDataValD_bool_eq #[some x] false
    | LeanDev.LLBCSharp.DataTy.int => stepTo ``LeanDev.LLBCSharp.toDataValD_int_eq #[some x] false
    | LeanDev.LLBCSharp.DataTy.unit => stepTo ``LeanDev.LLBCSharp.toDataValD_unit_eq #[some x] false
    | LeanDev.LLBCSharp.DataTy.ptr => stepTo ``LeanDev.LLBCSharp.toDataValD_ptr_eq #[some x] false
    | LeanDev.LLBCSharp.DataTy.cellId => stepTo ``LeanDev.LLBCSharp.toDataValD_cellId_eq #[some x] false
    | LeanDev.LLBCSharp.DataTy.adt n m => stepTo ``LeanDev.LLBCSharp.toDataValD_adt_eq #[some n, some m, some x] false
    | _ => return none
  | _ => return none

private partial def resolveMergeSplitGB? (extra : NameHashSet) (e : Expr) (depth : Nat := 0) :
    MetaM (Option (Expr × Expr)) := do
  if depth > 64 then
    throwError "resolveMergeSplitGB? depth>64 at:\n{← Meta.ppExpr e}"
  let reduceDV (dv : Expr) : MetaM (Expr × Expr) := do
    match ← reduceDataValScrut? extra dv (depth + 1) with
    | some r => pure r
    | none => llbcWhnfUnstuck extra dv (depth + 1)
  let eCore ← whnfCore e
  match_expr eCore with
  | LeanDev.LLBCSharp.mergeGB r1 r2 τ1 τ2 τ d1 d2 =>
    let r1' ← normNatList extra r1
    let r2' ← normNatList extra r2
    let τ1' ← normTy extra τ1
    let τ2' ← normTy extra τ2
    let τ' ← normTy extra τ
    let (d1', pd1) ← reduceDV d1
    let (d2', pd2) ← reduceDV d2
    let fn1 := mkAppN (mkConst ``LeanDev.LLBCSharp.mergeGB) #[r1', r2', τ1', τ2', τ']
    let p0 ← mkDefEqProof e (mkApp2 fn1 d1 d2)
    let p1 ← mkCongrFun (← mkCongrArgFast fn1 pd1) d2
    let p2 ← mkCongrArgFast (mkApp fn1 d1') pd2
    let pArg ← mkEqTransFast p0 (← mkEqTransFast p1 p2)
    if isCtrlHeadExpr d1' then
      let dvTy := mkConst ``LeanDev.LLBCSharp.DataVal
      let f ← withLocalDeclD `x dvTy fun x => mkLambdaFVars #[x] (mkApp2 fn1 x d2')
      if let some (lifted, pLift) ← liftCtrlExpr? f d1' then
        let (res, pRec) ← match ← normCtrlBranches? (fun x => llbcWhnfUnstuck extra x (depth + 1)) lifted with
          | some r => pure r
          | none => llbcWhnfUnstuck extra lifted (depth + 1)
        return some (res, ← mkEqTransFast pArg (← mkEqTransFast pLift pRec))
    if isCtrlHeadExpr d2' then
      let dvTy := mkConst ``LeanDev.LLBCSharp.DataVal
      let f ← withLocalDeclD `y dvTy fun y => mkLambdaFVars #[y] (mkApp2 fn1 d1' y)
      if let some (lifted, pLift) ← liftCtrlExpr? f d2' then
        let (res, pRec) ← match ← normCtrlBranches? (fun x => llbcWhnfUnstuck extra x (depth + 1)) lifted with
          | some r => pure r
          | none => llbcWhnfUnstuck extra lifted (depth + 1)
        return some (res, ← mkEqTransFast pArg (← mkEqTransFast pLift pRec))
    let pDef ← mkAppM ``LeanDev.LLBCSharp.mergeGB.eq_def #[r1', r2', τ1', τ2', τ', d1', d2']
    let some (_, _, rhs) := (← inferType pDef).eq? | return none
    let (res, pRec) ← llbcWhnfUnstuck extra rhs (depth + 1)
    return some (res, ← mkEqTransFast pArg (← mkEqTransFast pDef pRec))
  | LeanDev.LLBCSharp.splitGB r1 r2 τ1 τ2 τ d =>
    let r1' ← normNatList extra r1
    let r2' ← normNatList extra r2
    let τ1' ← normTy extra τ1
    let τ2' ← normTy extra τ2
    let τ' ← normTy extra τ
    let (d', pd) ← reduceDV d
    let fn1 := mkAppN (mkConst ``LeanDev.LLBCSharp.splitGB) #[r1', r2', τ1', τ2', τ']
    let p0 ← mkDefEqProof e (mkApp fn1 d)
    let p1 ← mkCongrArgFast fn1 pd
    let pArg ← mkEqTransFast p0 p1
    if isCtrlHeadExpr d' then
      if let some (lifted, pLift) ← liftCtrlExpr? fn1 d' then
        let (res, pRec) ← match ← normCtrlBranches? (fun x => llbcWhnfUnstuck extra x (depth + 1)) lifted with
          | some r => pure r
          | none => llbcWhnfUnstuck extra lifted (depth + 1)
        return some (res, ← mkEqTransFast pArg (← mkEqTransFast pLift pRec))
    let pDef ← mkAppM ``LeanDev.LLBCSharp.splitGB.eq_def #[r1', r2', τ1', τ2', τ', d']
    let some (_, _, rhs) := (← inferType pDef).eq? | return none
    let (res, pRec) ← llbcWhnfUnstuck extra rhs (depth + 1)
    return some (res, ← mkEqTransFast pArg (← mkEqTransFast pDef pRec))
  | LeanDev.LLBCSharp.collectHelperOutTable regVals v τ =>
    let some pairExprs ← whnfList? extra regVals | return none
    let regVarTy := mkConst ``LeanDev.LLBC.RegionVar
    let dvTy := mkConst ``LeanDev.LLBCSharp.DataVal
    let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) regVarTy dvTy
    let pairFn := mkApp2 (mkConst ``Prod.mk [Level.zero, Level.zero]) regVarTy dvTy
    let consFn := mkApp (mkConst ``List.cons [Level.zero]) pairTy
    let nilE ← mkAppOptM ``List.nil #[some pairTy]
    let v' ← stage1Whnf extra v
    let τ' ← normTy extra τ
    let mut items : Array (Expr × Expr × Expr × Expr × Expr) := #[]
    for origP in pairExprs do
      let pW ← stage1Whnf extra origP
      let (r, dv) ← match_expr pW with
        | Prod.mk _ _ r dv => pure (r, dv)
        | _ => return none
      let r' ← stage1Whnf extra r
      let (dv', pdv) ← reduceDV dv
      let pHead ← mkEqTransFast (← mkDefEqProof origP (mkApp2 pairFn r' dv)) (← mkCongrArgFast (mkApp pairFn r') pdv)
      let newP := mkApp2 pairFn r' dv'
      items := items.push (origP, r', dv', newP, pHead)
    let mut origList := nilE
    let mut newList := nilE
    let mut pList ← mkEqRefl nilE
    for (origP, _, _, newP, pHead) in items.reverse do
      let pStep1 ← mkCongrFun (← mkCongrArgFast consFn pHead) origList
      let pStep2 ← mkCongrArgFast (mkApp consFn newP) pList
      pList ← mkEqTransFast pStep1 pStep2
      origList := mkApp2 consFn origP origList
      newList := mkApp2 consFn newP newList
    let pReg ← mkEqTransFast (← mkDefEqProof regVals origList) pList
    let fnHead := mkConst ``LeanDev.LLBCSharp.collectHelperOutTable
    let pArg ← mkEqTransFast (← mkDefEqProof e (mkApp3 fnHead regVals v' τ'))
      (← mkCongrFun (← mkCongrFun (← mkCongrArgFast fnHead pReg) v') τ')
    for idx in [:items.size] do
      let (_, r', dv', _, _) := items[idx]!
      if isCtrlHeadExpr dv' then
        let f ← withLocalDeclD `x dvTy fun x => do
          let mut xsList := nilE
          for j in [:items.size] do
            let jRev := items.size - 1 - j
            let (_, _, _, newPj, _) := items[jRev]!
            let elem := if jRev == idx then mkApp2 pairFn r' x else newPj
            xsList := mkApp2 consFn elem xsList
          mkLambdaFVars #[x] (mkApp3 fnHead xsList v' τ')
        if let some (lifted, pLift) ← liftCtrlExpr? f dv' then
          let (res, pRec) ← match ← normCtrlBranches? (fun x => llbcWhnfUnstuck extra x (depth + 1)) lifted with
            | some r => pure r
            | none => llbcWhnfUnstuck extra lifted (depth + 1)
          return some (res, ← mkEqTransFast pArg (← mkEqTransFast pLift pRec))
    let pDef ← mkAppM ``LeanDev.LLBCSharp.collectHelperOutTable.eq_def #[newList, v', τ']
    let some (_, _, rhs) := (← inferType pDef).eq? | return none
    let (res, pRec) ← llbcWhnfUnstuck extra rhs (depth + 1)
    return some (res, ← mkEqTransFast pArg (← mkEqTransFast pDef pRec))
  | _ => return none

partial def llbcWhnfUnstuck (extra : NameHashSet) (e : Expr) (depth : Nat := 0) : MetaM (Expr × Expr) := do
  if depth > 64 then
    throwError "llbcWhnfUnstuck depth>64 at:\n{← Meta.ppExpr e}"
  if (← matchGetVarAppCore? extra e).isSome then
    if let some (res, pf) ← resolveGetVarRestrict extra e (some e) then return (res, pf)
  else if (← matchGetBackAppCore? extra e).isSome then
    if let some (res, pf) ← resolveGetBackRestrict extra e (some e) then return (res, pf)
  if let some (rhs, pf₁) ← resolveSynthesizeMergeAbs? extra e then
    let (res, pf₂) ← llbcWhnfUnstuck extra rhs (depth + 1)
    return (res, ← mkEqTransFast pf₁ pf₂)
  if let some (rhs, pf₁) ← resolveSynthesizeSplitProj? extra e then
    let (res, pf₂) ← llbcWhnfUnstuck extra rhs (depth + 1)
    return (res, ← mkEqTransFast pf₁ pf₂)
  if let some (res, pf) ← resolveMergeSplitGB? extra e depth then
    return (res, pf)
  let w0 ← llbcWhnf extra e
  let w := w0.headBeta
  if (← matchGetVarAppCore? extra w0).isSome then
    if let some (res, pf) ← resolveGetVarRestrict extra e (some w0) then return (res, pf)
  else if (← matchGetBackAppCore? extra w0).isSome then
    if let some (res, pf) ← resolveGetBackRestrict extra e (some w0) then return (res, pf)
  let resolveScrut (scrut : Expr) : MetaM (Option (Expr × Expr)) := do
    if (← matchGetVarAppCore? extra scrut).isSome then resolveGetVarRestrict extra scrut (some scrut)
    else if (← matchGetBackAppCore? extra scrut).isSome then resolveGetBackRestrict extra scrut (some scrut)
    else if let some r ← resolveLookupBacks? extra scrut then return some r
    else if let some r ← resolveApplyAbsBackWrap? extra scrut then return some r
    else if let some (res, pw) ← resolveMergeSplitGB? extra scrut (depth + 1) then
      if res.isAppOf ``Option.some || res.isAppOf ``Option.none || isCtrlHeadExpr res then
        return some (res, pw)
      else pure none
    else
      let scrutW ← llbcWhnf extra scrut
      if (← matchGetVarAppCore? extra scrutW).isSome then resolveGetVarRestrict extra scrut (some scrutW)
      else if (← matchGetBackAppCore? extra scrutW).isSome then resolveGetBackRestrict extra scrut (some scrutW)
      else if let some (res, pw) ← resolveLookupBacks? extra scrutW then
        return some (res, ← mkEqTransFast (← mkDefEqProof scrut scrutW) pw)
      else if let some (res, pw) ← resolveApplyAbsBackWrap? extra scrutW then
        return some (res, ← mkEqTransFast (← mkDefEqProof scrut scrutW) pw)
      else if scrutW.isAppOf ``Option.some || scrutW.isAppOf ``Option.none || isCtrlHeadExpr scrutW then
        return some (scrutW, ← mkDefEqProof scrut scrutW)
      else if (asOptionCases? scrutW).isSome || (scrutW.isAppOf ``Option.rec && scrutW.getAppNumArgs >= 6) then
        let (res, pw) ← llbcWhnfUnstuck extra scrutW (depth + 1)
        if res.isAppOf ``Option.some || res.isAppOf ``Option.none || isCtrlHeadExpr res then
          return some (res, ← mkEqTransFast (← mkDefEqProof scrut scrutW) pw)
        else pure none
      else pure none
  if w.isAppOf ``Option.casesOn && w.getAppNumArgs > 5 then
    let a := w.getAppArgs
    let base5 := mkAppN w.getAppFn a[:5]
    let (res5, pf5) ← llbcWhnfUnstuck extra base5 (depth + 1)
    if res5 != base5 then
      let mut pfAll := pf5
      for extraArg in a[5:] do
        pfAll ← mkCongrFun pfAll extraArg
      let rhs := mkAppN res5 a[5:]
      let (res, pf2) ← llbcWhnfUnstuck extra rhs (depth + 1)
      return (res, ← mkEqTransFast (← mkDefEqProof e w) (← mkEqTransFast pfAll pf2))
  if let some (scrut, idx) := asOptionCases? w then
    if let some (s', ps) ← resolveScrut scrut then
      let optTy ← inferType scrut
      let f ← withLocalDeclD (← mkFreshUserName `o) optTy fun o => do
        mkLambdaFVars #[o] (mkAppN w.getAppFn (w.getAppArgs.set! idx o))
      let (res, pf₂) ←
        if isCtrlHeadExpr s' then
          if let some (lifted, pLift) ← liftCtrlExpr? f s' then
            let (r', pRec) ← match ← normCtrlBranches? (fun x => llbcWhnfUnstuck extra x (depth + 1)) lifted with
              | some r => pure r
              | none => llbcWhnfUnstuck extra lifted (depth + 1)
            pure (r', ← mkEqTransFast pLift pRec)
          else llbcWhnfUnstuck extra (f.beta #[s']) (depth + 1)
        else llbcWhnfUnstuck extra (f.beta #[s']) (depth + 1)
      let fastOpt? : Option (Expr × Expr × Level × Level) ←
        if w.isAppOfArity ``Option.casesOn 5 && idx == 2 then
          let mLam ← whnfCore (w.getArg! 1)
          if mLam.isLambda && !mLam.bindingBody!.hasLooseBVars then
            let outTy := mLam.bindingBody!
            let u1 ← getLevel optTy
            let u2 ← getLevel outTy
            pure (some (outTy, mLam, u1, u2))
          else pure none
        else pure none
      if let some (outTy, _, u1, u2) := fastOpt? then
        let p₀ := mkDefEqProofOf u2 outTy e (mkApp f scrut)
        let p₁ := mkAppN (mkConst ``congrArg [u1, u2]) #[optTy, outTy, scrut, s', f, ps]
        let p₂ := mkDefEqProofOf u2 outTy (mkApp f s') (f.beta #[s'])
        return (res, ← mkEqTransFast p₀ (← mkEqTransFast p₁ (← mkEqTransFast p₂ pf₂)))
      else
        let p₀ ← mkDefEqProof e (mkApp f scrut)
        let p₁ ← mkCongrArgSafe f scrut s' ps
        let p₂ ← mkDefEqProof (mkApp f s') (f.beta #[s'])
        return (res, ← mkEqTransFast p₀ (← mkEqTransFast p₁ (← mkEqTransFast p₂ pf₂)))
  if w.isAppOf ``Option.rec && w.getAppNumArgs > 6 then
    let a := w.getAppArgs
    let base6 := mkAppN w.getAppFn a[:6]
    let (res6, pf6) ← llbcWhnfUnstuck extra base6
    if res6 != base6 then
      let mut pfAll := pf6
      for extraArg in a[6:] do
        pfAll ← mkCongrFun pfAll extraArg
      let rhs := mkAppN res6 a[6:]
      let (res, pf2) ← llbcWhnfUnstuck extra rhs
      return (res, ← mkEqTransFast (← mkDefEqProof e w) (← mkEqTransFast pfAll pf2))
  if w.isAppOfArity ``Option.rec 6 then
    let a := w.getAppArgs
    let (α, motive, fn, fs, scrut, pfArg) := (a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!)
    if let some (s', ps) ← resolveScrut scrut then
      let mLam ← whnf motive
      let optTy ← inferType scrut
      let (pFn, β, depOk) ← withLocalDeclD (← mkFreshUserName `t) optTy fun t => do
        let b ← whnfForall (mLam.bindingBody!.instantiate1 t)
        let outTy ← whnf (b.bindingBody!.instantiate1 t)
        pure (← mkLambdaFVars #[t] b.bindingDomain!, outTy, !outTy.hasAnyFVar (· == t.fvarId!))
      if depOk then
        let p₁? ← match_expr s' with
          | Option.some _ v =>
            pure (some (← mkAppOptM ``LeanDev.LLBCSharp.option_rec_dep_some
              #[some α, some β, some pFn, some scrut, some v, some ps, some pfArg, some fn, some fs]))
          | Option.none _ =>
            pure (some (← mkAppOptM ``LeanDev.LLBCSharp.option_rec_dep_none
              #[some α, some β, some pFn, some scrut, some ps, some pfArg, some fn, some fs]))
          | _ => pure none
        if let some p₁ := p₁? then
          let rhs := (← inferType p₁).eq?.get!.2.2
          let (res, pf₂) ← llbcWhnfUnstuck extra rhs
          return (res, ← mkEqTransFast (← mkDefEqProof e w) (← mkEqTransFast p₁ pf₂))
  return (w, ← mkDefEqProof e w)

end

private def abstractDataValRec? (w : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  if !w.isAppOf ``LeanDev.LLBCSharp.DataVal.rec then return none
  let fn := w.getAppFn
  let args := w.getAppArgs
  if args.size < 9 then return none
  let scrut := args[8]!
  let opaqueSet := llbcOpaqueSet.insert ``LeanDev.ITree.ITree
  let motive ← withOpaqueConsts opaqueSet (whnf args[0]!)
  if let .lam _ _ mBody _ := motive then
    if !mBody.hasLooseBVar 0 then
      let mut ty := mBody
      let mut ok := true
      for _ in [9:args.size] do
        ty ← withOpaqueConsts opaqueSet (whnf ty)
        if let .forallE _ _ b _ := ty then
          if b.hasLooseBVar 0 then ok := false; break
          ty := b
        else ok := false; break
      if ok then
        let betaTy ← withOpaqueConsts opaqueSet (whnf ty)
        if !betaTy.hasLooseBVars then
          let fBody := mkAppN fn (args.set! 8 (mkBVar 0))
          let f := Lean.mkLambda `d .default (mkConst ``LeanDev.LLBCSharp.DataVal) fBody
          let p0 ← mkDefEqProof w (mkApp f scrut)
          return some (scrut, f, betaTy, p0)
  -- Dependent `DataVal.rec`: abstract `scrut` only from `motive` (`args[0]`) and trailing args (`args[9:]`),
  -- avoiding `kabstract` traversal over all 7 recursive branches (`args[1..7]`).
  let a0' ← kabstract args[0]! scrut
  let mut newArgs := args.set! 0 a0'
  newArgs := newArgs.set! 8 (mkBVar 0)
  for i in [9:args.size] do
    newArgs := newArgs.set! i (← kabstract args[i]! scrut)
  let fFast := Lean.mkLambda `d .default (mkConst ``LeanDev.LLBCSharp.DataVal) (mkAppN fn newArgs)
  if (← isTypeCorrect fFast) then
    let fTy ← whnf (← inferType fFast)
    if fTy.isForall then
      let betaTy ← withOpaqueConsts opaqueSet (whnf fTy.bindingBody!)
      if !betaTy.hasLooseBVars then
        let p0 ← mkDefEqProof w (mkApp fFast scrut)
        return some (scrut, fFast, betaTy, p0)
  let absBody ← kabstract w scrut
  if !absBody.hasLooseBVars then return none
  let f := Lean.mkLambda `d .default (mkConst ``LeanDev.LLBCSharp.DataVal) absBody
  if !(← isTypeCorrect f) then return none
  let fTy ← whnf (← inferType f)
  if !fTy.isForall then return none
  let betaTy ← withOpaqueConsts opaqueSet (whnf fTy.bindingBody!)
  if betaTy.hasLooseBVars then return none
  let p0 ← mkDefEqProof w (mkApp f scrut)
  return some (scrut, f, betaTy, p0)

private def normalizeDataValRec? (extra : NameHashSet) (w : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let some (scrut, f, betaTy, p0) ← abstractDataValRec? w | return none
  let some (scrut', ps) ← reduceDataValScrut? extra scrut | return none
  let p1 ← mkCongrArgSafe f scrut scrut' ps
  let applyWrap := fun (pDist : Expr) => do
    let rhs := (← inferType pDist).eq?.get!.2.2
    return some (rhs, ← mkEqTransFast p0 (← mkEqTransFast p1 pDist))
  match_expr scrut' with
  | Sum.casesOn α γ _ s fl fr =>
    applyWrap (← mkAppOptM ``LeanDev.LLBCSharp.apply_sum_casesOn
      #[some α, some γ, some betaTy, some f, some s, some fl, some fr])
  | Bool.casesOn _ c ff ft =>
    applyWrap (← mkAppOptM ``LeanDev.LLBCSharp.apply_bool_casesOn
      #[some betaTy, some f, some c, some ff, some ft])
  | ite _ prop inst t fBr =>
    applyWrap (← mkAppOptM ``LeanDev.LLBCSharp.apply_ite_dataVal
      #[some betaTy, some f, some prop, some inst, some t, some fBr])
  | _ =>
    if scrut'.isAppOf ``LeanDev.LLBCSharp.DataVal.lit ||
       scrut'.isAppOf ``LeanDev.LLBCSharp.DataVal.pair ||
       scrut'.isAppOf ``LeanDev.LLBCSharp.DataVal.inl ||
       scrut'.isAppOf ``LeanDev.LLBCSharp.DataVal.inr ||
       scrut'.isAppOf ``LeanDev.LLBCSharp.DataVal.rawPtr ||
       scrut'.isAppOf ``LeanDev.LLBCSharp.DataVal.cellId ||
       scrut'.isAppOf ``LeanDev.LLBCSharp.DataVal.adt then
      let rhs ← llbcWhnf extra (f.beta #[scrut'])
      if rhs == w || (rhs.isAppOf ``LeanDev.LLBCSharp.DataVal.rec && rhs.getAppArgs.size ≥ 9 && rhs.getAppArgs[8]! == scrut') then
        return none
      let p2 ← mkDefEqProof (mkApp f scrut') rhs
      return some (rhs, ← mkEqTransFast p0 (← mkEqTransFast p1 p2))
    return none

private def constLamEq1? (ad? : Option RetAdapter) (fn pfn u : Expr) : MetaM (Option Expr) := do
  let .lam _ ty body _ := fn | return none
  if body.hasLooseBVar 0 then return none
  if body != u && !(← isDefEq body u) then return none
  let wu ← wrapCleanTree ad? u
  withLocalDeclD `x ty fun x => do
    let pEq ← mkDefEqProof wu (← wrapCleanTree ad? (fn.beta #[x]))
    return some (← mkLambdaFVars #[x] (← mkEqTransFast pEq (pfn.beta #[x])))

private def constLamEq2? (ad? : Option RetAdapter) (fn pfn u : Expr) : MetaM (Option Expr) := do
  let .lam _ ty₁ (.lam _ ty₂ body _) _ := fn | return none
  if body.hasLooseBVar 0 || body.hasLooseBVar 1 then return none
  if body != u && !(← isDefEq body u) then return none
  let wu ← wrapCleanTree ad? u
  withLocalDeclD `x ty₁ fun x => withLocalDeclD `y ty₂ fun y => do
    let pEq ← mkDefEqProof wu (← wrapCleanTree ad? (fn.beta #[x, y]))
    return some (← mkLambdaFVars #[x, y] (← mkEqTransFast pEq (pfn.beta #[x, y])))

private def normalizeDataValUnreduced?
    (normRec : Option RetAdapter → Expr → MetaM (Expr × Expr))
    (ad? : Option RetAdapter) (w pw : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (scrut, f, rTreeTy, p0) ← abstractDataValRec? w | return none
  match_expr rTreeTy with | LeanDev.ITree.ITree _ _ => pure () | _ => return none
  let dvTy := mkConst ``LeanDev.LLBCSharp.DataVal
  let intTy := mkConst ``Int; let natTy := mkConst ``Nat
  let cidTy := mkConst ``LeanDev.LLBC.CellId
  let adtNameTy := mkConst ``LeanDev.LLBC.AdtName
  let mvTy := mkConst ``LeanDev.LLBC.ModelVal
  let mkLit (c : Name) (args : Array Expr) :=
    mkApp (mkConst ``LeanDev.LLBCSharp.DataVal.lit) (mkAppN (mkConst c) args)
  let norm0 (arg : Expr) := normRec ad? (f.beta #[arg])
  let norm1 (nm : Name) (ty : Expr) (mkArg : Expr → Expr) :=
    withLocalDeclD nm ty fun x => do
      let (c, p) ← normRec ad? (f.beta #[mkArg x])
      pure (← mkLambdaFVars #[x] c, ← mkLambdaFVars #[x] p)
  let norm2 (nm₁ nm₂ : Name) (ty₁ ty₂ : Expr) (mkArg : Expr → Expr → Expr) :=
    withLocalDeclD nm₁ ty₁ fun x => withLocalDeclD nm₂ ty₂ fun y => do
      let (c, p) ← normRec ad? (f.beta #[mkArg x y])
      pure (← mkLambdaFVars #[x, y] c, ← mkLambdaFVars #[x, y] p)
  let wrap1 (nm : Name) (ty fn : Expr) : MetaM Expr := match ad? with
    | none => pure fn
    | some ad => withLocalDeclD nm ty fun x => do
        mkLambdaFVars #[x] (← mkAppM ``LeanDev.ITree.ITree.bind #[fn.beta #[x], ad.wrapK])
  let wrap2 (nm₁ nm₂ : Name) (ty₁ ty₂ fn : Expr) : MetaM Expr := match ad? with
    | none => pure fn
    | some ad => withLocalDeclD nm₁ ty₁ fun x => withLocalDeclD nm₂ ty₂ fun y => do
        mkLambdaFVars #[x, y] (← mkAppM ``LeanDev.ITree.ITree.bind #[fn.beta #[x, y], ad.wrapK])
  let (bT, pbT) ← norm0 (mkLit ``LeanDev.LLBC.Lit.bool #[mkConst ``Bool.true])
  let (bF, pbF) ← norm0 (mkLit ``LeanDev.LLBC.Lit.bool #[mkConst ``Bool.false])
  let (uUnit, puUnit) ← norm0 (mkLit ``LeanDev.LLBC.Lit.unit #[])
  let (fInt, pfInt) ← norm1 `n intTy (fun n => mkLit ``LeanDev.LLBC.Lit.int #[n])
  let (fPair, pfPair) ← norm2 `a `b dvTy dvTy (fun a b => mkApp2 (mkConst ``LeanDev.LLBCSharp.DataVal.pair) a b)
  let (fInl, pfInl) ← norm1 `a dvTy (mkApp (mkConst ``LeanDev.LLBCSharp.DataVal.inl))
  let (fInr, pfInr) ← norm1 `b dvTy (mkApp (mkConst ``LeanDev.LLBCSharp.DataVal.inr))
  let (fPtr, pfPtr) ← norm2 `bi `off natTy natTy (fun bi off => mkApp2 (mkConst ``LeanDev.LLBCSharp.DataVal.rawPtr) bi off)
  let (fCell, pfCell) ← norm1 `cid cidTy (mkApp (mkConst ``LeanDev.LLBCSharp.DataVal.cellId))
  let (fAdt, pfAdt) ← norm2 `name `mv adtNameTy mvTy (fun name mv => mkApp2 (mkConst ``LeanDev.LLBCSharp.DataVal.adt) name mv)
  let finish (clean pMid : Expr) := do
    return some (clean, ← mkEqTransFast pMid (← mkEqTransFast (← mkEqSymm p0) (← mkEqSymm pw)))
  let wbT ← wrapCleanTree ad? bT; let wbF ← wrapCleanTree ad? bF; let wu ← wrapCleanTree ad? uUnit
  if let (some puInt, some puPair, some puInl, some puInr, some puPtr, some puCell, some puAdt) :=
      (← constLamEq1? ad? fInt pfInt uUnit, ← constLamEq2? ad? fPair pfPair uUnit,
       ← constLamEq1? ad? fInl pfInl uUnit, ← constLamEq1? ad? fInr pfInr uUnit,
       ← constLamEq2? ad? fPtr pfPtr uUnit, ← constLamEq1? ad? fCell pfCell uUnit,
       ← constLamEq2? ad? fAdt pfAdt uUnit) then
    let clean ← mkAppM ``LeanDev.LLBCSharp.matchBoolDataVal #[scrut, bT, bF, uUnit]
    let pMatch ← mkAppOptM ``LeanDev.LLBCSharp.matchBoolDataVal_eq_of
      #[some rTreeTy, some f, some wbT, some wbF, some wu,
        some pbT, some pbF, some puInt, some puUnit, some puPair, some puInl, some puInr, some puPtr, some puCell, some puAdt, some scrut]
    let pMid ← match ad? with
      | none => pure pMatch
      | some ad => mkEqTransFast (← mkAppM ``LeanDev.LLBCSharp.bind_matchBoolDataVal #[scrut, bT, bF, uUnit, ad.wrapK]) pMatch
    return ← finish clean pMid
  let wInl ← wrap1 `a dvTy fInl; let wInr ← wrap1 `b dvTy fInr
  if (← isDefEq bT uUnit) && (← isDefEq bF uUnit) then
    if let (some puInt, some puPair, some puPtr, some puCell, some puAdt) :=
        (← constLamEq1? ad? fInt pfInt uUnit, ← constLamEq2? ad? fPair pfPair uUnit,
         ← constLamEq2? ad? fPtr pfPtr uUnit, ← constLamEq1? ad? fCell pfCell uUnit,
         ← constLamEq2? ad? fAdt pfAdt uUnit) then
      let puBF ← mkEqTransFast (← mkDefEqProof wu wbF) pbF
      let puBT ← mkEqTransFast (← mkDefEqProof wu wbT) pbT
      let clean ← mkAppM ``LeanDev.LLBCSharp.matchSumDataVal #[scrut, fInl, fInr, uUnit]
      let pMatch ← mkAppOptM ``LeanDev.LLBCSharp.matchSumDataVal_eq_of
        #[some rTreeTy, some f, some wInl, some wInr, some wu,
          some pfInl, some pfInr, some puBF, some puBT, some puInt, some puUnit, some puPair, some puPtr, some puCell, some puAdt, some scrut]
      let pMid ← match ad? with
        | none => pure pMatch
        | some ad => mkEqTransFast (← mkAppM ``LeanDev.LLBCSharp.bind_matchSumDataVal #[scrut, fInl, fInr, uUnit, ad.wrapK]) pMatch
      return ← finish clean pMid
  let litFn ← withLocalDeclD `l (mkConst ``LeanDev.LLBC.Lit) fun l => do
    mkLambdaFVars #[l] (← mkAppM ``LeanDev.LLBCSharp.matchLitCases #[l, bF, bT, fInt, uUnit])
  let wCell ← wrap1 `cid cidTy fCell
  let wAdt ← wrap2 `name `mv adtNameTy mvTy fAdt
  let clean ← mkAppM ``LeanDev.LLBCSharp.matchDataValCases #[scrut, litFn, fPair, fInl, fInr, fPtr, fCell, fAdt]
  let pMatch ← mkAppOptM ``LeanDev.LLBCSharp.matchDataValCases_eq_of
    #[some rTreeTy, some f, some wbF, some wbT, some (← wrap1 `n intTy fInt), some wu,
      some (← wrap2 `a `b dvTy dvTy fPair), some wInl, some wInr, some (← wrap2 `bi `off natTy natTy fPtr), some wCell, some wAdt,
      some pbF, some pbT, some pfInt, some puUnit, some pfPair, some pfInl, some pfInr, some pfPtr, some pfCell, some pfAdt, some scrut]
  let pMid ← match ad? with
    | none => pure pMatch
    | some ad => do
      let pBind ← mkAppM ``LeanDev.LLBCSharp.bind_matchDataValCases_lit
        #[scrut, bF, bT, fInt, uUnit, fPair, fInl, fInr, fPtr, fCell, fAdt, ad.wrapK]
      mkEqTransFast pBind pMatch
  return ← finish clean pMid

structure LoopSchemaInfo where
  eff           : Expr
  omega         : Expr
  rawAbsList    : List Expr := []
  identPairs    : List (Expr × Expr)
  symPairs      : List (Expr × Expr)
  allSyms       : List Expr
  absInfos      : List (Expr × Expr × Expr)
  absIds        : List Expr
  staticAbsIds  : List Expr := []
  varsExpr      : Expr
  idsExpr       : Expr
  symsExpr      : Expr
  absExpr       : Expr
  staticAbsExpr : Expr
  stateTy       : Expr
  typedBacks    : Bool := false

private def mkProdExpr (xs : List Expr) : MetaM Expr := do
  match xs with
  | [] => return mkConst ``Unit.unit
  | [x] => return x
  | x :: rest => mkAppM ``Prod.mk #[x, ← mkProdExpr rest]

private def mkOneBackTy (eff : Expr) (typedBacks : Bool) (info : Expr × Expr × Expr) : MetaM Expr :=
  if typedBacks then
    mkAppM ``LeanDev.LLBCSharp.TypedBackClosure #[eff, info.2.1, info.2.2]
  else
    mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]

private def mkBackTupleTy (eff : Expr) (typedBacks : Bool) : List (Expr × Expr × Expr) → MetaM Expr
  | [] => return mkConst ``Unit
  | [info] => mkOneBackTy eff typedBacks info
  | info :: i₁ :: rest => do
    let hd ← mkOneBackTy eff typedBacks info
    let tl ← mkBackTupleTy eff typedBacks (i₁ :: rest)
    mkAppM ``Prod #[hd, tl]

private def mkBackExprListFromExpr (_eff : Expr) (typedBacks : Bool)
    (absInfos : List (Expr × Expr × Expr)) (b : Expr) : MetaM (List Expr) := do
  let unwrap (x : Expr) : MetaM Expr :=
    if typedBacks then mkAppM ``LeanDev.LLBCSharp.TypedBackClosure.raw #[x] else pure x
  let rec go (xs : List (Expr × Expr × Expr)) (e : Expr) : MetaM (List Expr) := do
    match xs with
    | [] => return []
    | [_] => return [← unwrap e]
    | _ :: y :: ys =>
      let hd ← unwrap (← mkAppM ``Prod.fst #[e])
      let tl ← go (y :: ys) (← mkAppM ``Prod.snd #[e])
      return hd :: tl
  go absInfos b

private def mkBackListFromExpr (eff : Expr) (typedBacks : Bool)
    (absInfos : List (Expr × Expr × Expr)) (b : Expr) : MetaM Expr := do
  let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
  mkListExpr bcTy (← mkBackExprListFromExpr eff typedBacks absInfos b)

private partial def normalizeNativeTy (ty : Expr) : MetaM Expr := do
  let w ← withOpaqueConsts (llbcOpaqueSet.insert ``LeanDev.ITree.ITree)
    (withTransparency .default (whnf ty))
  match_expr w with
  | Prod α β => mkAppM ``Prod #[← normalizeNativeTy α, ← normalizeNativeTy β]
  | Sum α β => mkAppM ``Sum #[← normalizeNativeTy α, ← normalizeNativeTy β]
  | LeanDev.ITree.ITree eff r => mkAppM ``LeanDev.ITree.ITree #[eff, ← normalizeNativeTy r]
  | _ =>
    if w.isArrow then
      mkArrow (← normalizeNativeTy w.bindingDomain!) (← normalizeNativeTy w.bindingBody!)
    else return w

private partial def normModelTy (extra : NameHashSet) (e : Expr) : MetaM Expr := do
  let w ← stage1Whnf extra e
  match_expr w with
  | LeanDev.LLBC.ModelTy.prod a b =>
    mkAppM ``LeanDev.LLBC.ModelTy.prod #[← normModelTy extra a, ← normModelTy extra b]
  | LeanDev.LLBC.ModelTy.sum a b =>
    mkAppM ``LeanDev.LLBC.ModelTy.sum #[← normModelTy extra a, ← normModelTy extra b]
  | LeanDev.LLBC.ModelTy.list a =>
    mkAppM ``LeanDev.LLBC.ModelTy.list #[← normModelTy extra a]
  | _ => return w

private partial def normDataTy (extra : NameHashSet) (e : Expr) : MetaM Expr := do
  let w ← stage1Whnf extra e
  match_expr w with
  | LeanDev.LLBCSharp.DataTy.pair a b =>
    mkAppM ``LeanDev.LLBCSharp.DataTy.pair #[← normDataTy extra a, ← normDataTy extra b]
  | LeanDev.LLBCSharp.DataTy.sum a b =>
    mkAppM ``LeanDev.LLBCSharp.DataTy.sum #[← normDataTy extra a, ← normDataTy extra b]
  | LeanDev.LLBCSharp.DataTy.adt name model =>
    mkAppM ``LeanDev.LLBCSharp.DataTy.adt #[← stage1Whnf extra name, ← normModelTy extra model]
  | _ => return w

private def normIdent (extra : NameHashSet) (e : Expr) : MetaM Expr := do
  let w ← stage1Whnf extra e
  match_expr w with
  | LeanDev.LLBCSharp.Ident.var s => return mkApp (mkConst ``LeanDev.LLBCSharp.Ident.var) (← stage1Whnf extra s)
  | LeanDev.LLBCSharp.Ident.unnamed i =>
    let iv ← stage1Whnf extra i
    let i' := match ← Meta.evalNat iv |>.run with | some n => mkNatLit n | none => iv
    return mkApp (mkConst ``LeanDev.LLBCSharp.Ident.unnamed) i'
  | _ => return w

private def normNatExpr (extra : NameHashSet) (e : Expr) : MetaM Expr := do
  let w ← stage1Whnf extra e
  match ← Meta.evalNat w |>.run with | some n => return mkNatLit n | none => return w

private def boundSymsInEnv (extra : NameHashSet) (omega rho : Expr) : MetaM (List Nat) := do
  let symsRaw ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.State.allSymsI #[omega])
  let some symExprs ← whnfList? extra symsRaw | return []
  let mut out : List Nat := []
  for σE in symExprs do
    let σVal ← stage1Whnf extra σE
    if let some σNat ← Meta.evalNat σVal |>.run then
      if !out.contains σNat then
        let (opt, _) ← llbcWhnfUnstuck extra
          (← mkAppM ``LeanDev.LLBCSharp.SemEnv.getVar #[rho, ← mkAppM ``LeanDev.LLBCSharp.VarKey.sym #[mkNatLit σNat]])
        if opt.isAppOf ``Option.some then
          out := out ++ [σNat]
  return out

private def isStaticRegionAbsExpr (extra : NameHashSet) (aExpr : Expr) : MetaM Bool := do
  let regsRaw ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.RegionAbs.regions #[aExpr])
  match ← whnfList? extra regsRaw with
  | some [rExpr] =>
    return (← Meta.evalNat (← stage1Whnf extra rExpr) |>.run) == some 0xFFFFFFFF
  | _ => return false

def mkLoopSchemaInfo (extra : NameHashSet) (eff omega : Expr) (typedBacks : Bool := false)
    (boundSyms? : Option (List Nat) := none) :
    MetaM LoopSchemaInfo := do
  let idList ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.State.liveIdentSchema #[omega])
  let some rawIds ← whnfList? extra idList | throwError "mkLoopSchemaInfo: failed liveIdentSchema"
  let identPairs ← rawIds.mapM fun p => do
    let p ← llbcWhnf extra p
    match_expr p with
    | Prod.mk _ _ a b => pure (← normIdent extra a, ← normDataTy extra b)
    | _ => throwError "mkLoopSchemaInfo: expected Ident pair {p}"
  let symList ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.State.liveSymSchema #[omega])
  let some rawSyms ← whnfList? extra symList | throwError "mkLoopSchemaInfo: failed liveSymSchema"
  let allSymPairs ← rawSyms.mapM fun p => do
    let p ← llbcWhnf extra p
    match_expr p with
    | Prod.mk _ _ a b => pure (← normNatExpr extra a, ← normDataTy extra b)
    | _ => throwError "mkLoopSchemaInfo: expected Sym pair {p}"
  let allSyms := allSymPairs.map Prod.fst
  let symPairs ← match boundSyms? with
    | none => pure allSymPairs
    | some bs => allSymPairs.filterM fun (σE, _) => do
      match ← Meta.evalNat σE |>.run with
      | some n => pure (bs.contains n)
      | none => pure true
  let absRaw ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.State.abs #[omega])
  let some rawAbsList ← whnfList? extra absRaw | throwError "mkLoopSchemaInfo: failed abs"
  let nilData ← mkAppOptM ``List.nil #[some (mkConst ``LeanDev.LLBCSharp.DataTy)]
  let mut absInfos : List (Expr × Expr × Expr) := []
  let mut staticAbsIds : List Expr := []
  for aExpr in rawAbsList do
    let aId ← normNatExpr extra (← mkAppM ``LeanDev.LLBCSharp.RegionAbs.absId #[aExpr])
    if ← isStaticRegionAbsExpr extra aExpr then
      staticAbsIds := staticAbsIds ++ [aId]
    else if typedBacks then
      let inRaw ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.RegionAbs.loanMutDataTys #[aExpr])
      let some inList ← whnfList? extra inRaw | throwError "mkLoopSchemaInfo: failed loanMutDataTys"
      let inTys ← mkListExpr (mkConst ``LeanDev.LLBCSharp.DataTy) (← inList.mapM (normDataTy extra))
      let outRaw ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.RegionAbs.borrowMutDataTys #[aExpr])
      let some outList ← whnfList? extra outRaw | throwError "mkLoopSchemaInfo: failed borrowMutDataTys"
      let outTys ← mkListExpr (mkConst ``LeanDev.LLBCSharp.DataTy) (← outList.mapM (normDataTy extra))
      absInfos := absInfos ++ [(aId, inTys, outTys)]
    else
      absInfos := absInfos ++ [(aId, nilData, nilData)]
  let absIds := absInfos.map Prod.fst
  let varPairs ← (identPairs.mapM fun (id, τ) => do pure (← mkAppM ``LeanDev.LLBCSharp.identKey #[id], τ))
  let symVarPairs ← (symPairs.mapM fun (σ, τ) => do pure (← mkAppM ``LeanDev.LLBCSharp.VarKey.sym #[σ], τ))
  let allPairs := varPairs ++ symVarPairs
  let pairExprs ← allPairs.mapM fun (k, τ) => mkAppM ``Prod.mk #[k, τ]
  let pairTy ← mkAppM ``Prod #[mkConst ``LeanDev.LLBCSharp.VarKey, mkConst ``LeanDev.LLBCSharp.DataTy]
  let varsExpr ← mkListExpr pairTy pairExprs
  let dataTysExpr ← mkListExpr (mkConst ``LeanDev.LLBCSharp.DataTy) (allPairs.map Prod.snd)
  let tupTy ← normalizeNativeTy (← mkAppM ``LeanDev.LLBCSharp.EraseTupleD #[dataTysExpr])
  let idsExpr ← mkListExpr (mkConst ``LeanDev.LLBCSharp.Ident) (identPairs.map Prod.fst)
  let symsExpr ← mkListExpr (mkConst ``Nat) allSyms
  let absExpr ← mkListExpr (mkConst ``Nat) absIds
  let staticAbsExpr ← mkListExpr (mkConst ``Nat) staticAbsIds
  let stateTy ← if absInfos.isEmpty then pure tupTy
    else mkAppM ``Prod #[tupTy, ← mkBackTupleTy eff typedBacks absInfos]
  return { eff, omega, rawAbsList, identPairs, symPairs, allSyms, absInfos, absIds, staticAbsIds,
           varsExpr, idsExpr, symsExpr, absExpr, staticAbsExpr, stateTy, typedBacks }

def LoopSchemaInfo.mkRawEnv (s : LoopSchemaInfo) (a : Expr) : MetaM Expr := do
  if s.absIds.isEmpty && s.staticAbsIds.isEmpty then
    mkAppOptM ``LeanDev.LLBCSharp.mkLoopRawEnv #[some s.eff, some s.varsExpr, some a]
  else
    let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[s.eff]
    let unitBc ← mkAppOptM ``LeanDev.LLBCSharp.unitBackClosure #[some s.eff]
    let staticBs := s.staticAbsIds.map (fun _ => unitBc)
    let (tup, allIdsExpr, bsList) ← if s.absIds.isEmpty then
      pure (a, s.staticAbsExpr, staticBs)
    else do
      let tup ← mkAppM ``Prod.fst #[a]
      let finBs ← mkBackExprListFromExpr s.eff s.typedBacks s.absInfos (← mkAppM ``Prod.snd #[a])
      let allIds ← if s.staticAbsIds.isEmpty then pure s.absExpr
        else mkListExpr (mkConst ``Nat) (s.absIds ++ s.staticAbsIds)
      pure (tup, allIds, finBs ++ staticBs)
    let bs ← mkListExpr bcTy bsList
    mkAppOptM ``LeanDev.LLBCSharp.mkLoopRawEnvBacks
      #[some s.eff, some s.varsExpr, some allIdsExpr, some tup, some bs]

def LoopSchemaInfo.mkEncFn (s : LoopSchemaInfo) : MetaM Expr := do
  withLocalDeclD (← mkFreshUserName `a) s.stateTy fun a => do
    let raw ← s.mkRawEnv a
    mkLambdaFVars #[a] (← mkAppOptM ``LeanDev.LLBCSharp.SemEnv.restrictToState #[some s.eff, some s.omega, some raw])

private partial def normBackWithSplit
    (normRec : Option RetAdapter → Expr → MetaM (Expr × Expr))
    (extra : NameHashSet) (bAd : RetAdapter)
    (arg : Expr) (mkTarget : Expr → MetaM Expr)
    (k : Expr → MetaM (Expr × Expr)) : MetaM (Expr × Expr) := do
  let argTy ← stage1Whnf extra (← inferType arg)
  match_expr argTy with
  | Prod aTy bTy =>
    withLocalDeclD `a aTy fun a => withLocalDeclD `b bTy fun b => do
      let (body, pf) ← normBackWithSplit normRec extra bAd a
        (fun a' => do mkTarget (← mkAppOptM ``Prod.mk #[some aTy, some bTy, some a', some b]))
        (fun aVal => normBackWithSplit normRec extra bAd b
          (fun b' => do mkTarget (← mkAppOptM ``Prod.mk #[some aTy, some bTy, some aVal, some b']))
          (fun bVal => do k (← mkAppOptM ``Prod.mk #[some aTy, some bTy, some aVal, some bVal])))
      let bodyLam ← mkLambdaFVars #[a, b] body
      let cleanTy ← inferType body
      let motive ← withLocalDeclD `p argTy fun p => mkLambdaFVars #[p] cleanTy
      let clean ← mkAppOptMFast ``Prod.casesOn #[some aTy, some bTy, some motive, some arg, some bodyLam]
      let p1 ← mkAppMFast ``LeanDev.LLBCSharp.bind_prod_casesOn #[arg, bodyLam, bAd.wrapK]
      let pfLam ← mkLambdaFVars #[a, b] pf
      let p2 ← mkAppMFast ``LeanDev.LLBCSharp.prod_casesOn_eq_congr #[arg, pfLam]
      let targetFn ← withLocalDeclD `z argTy fun z => do mkLambdaFVars #[z] (← mkTarget z)
      let p3 ← mkAppMFast ``LeanDev.LLBCSharp.prod_casesOn_apply #[arg, targetFn]
      return (clean, ← mkEqTransFast p1 (← mkEqTransFast p2 p3))
  | Sum aTy bTy =>
    let (bodyL, pfL) ← withLocalDeclD `a aTy fun a => do
      let (bl, pl) ← normBackWithSplit normRec extra bAd a
        (fun a' => do mkTarget (← mkAppOptM ``Sum.inl #[some aTy, some bTy, some a']))
        (fun aVal => do k (← mkAppOptM ``Sum.inl #[some aTy, some bTy, some aVal]))
      pure (← mkLambdaFVars #[a] bl, ← mkLambdaFVars #[a] pl)
    let (bodyR, pfR) ← withLocalDeclD `b bTy fun b => do
      let (br, pr) ← normBackWithSplit normRec extra bAd b
        (fun b' => do mkTarget (← mkAppOptM ``Sum.inr #[some aTy, some bTy, some b']))
        (fun bVal => do k (← mkAppOptM ``Sum.inr #[some aTy, some bTy, some bVal]))
      pure (← mkLambdaFVars #[b] br, ← mkLambdaFVars #[b] pr)
    let cleanTy ← withLocalDeclD `a aTy fun a => inferType (bodyL.beta #[a])
    let motive ← withLocalDeclD `s argTy fun s => mkLambdaFVars #[s] cleanTy
    let clean ← mkAppOptMFast ``Sum.casesOn #[some aTy, some bTy, some motive, some arg, some bodyL, some bodyR]
    let p1 ← mkAppMFast ``LeanDev.LLBCSharp.bind_sum_casesOn #[arg, bodyL, bodyR, bAd.wrapK]
    let p2 ← mkAppMFast ``LeanDev.LLBCSharp.sum_casesOn_eq_congr #[arg, pfL, pfR]
    let targetFn ← withLocalDeclD `z argTy fun z => do mkLambdaFVars #[z] (← mkTarget z)
    let p3 ← mkAppMFast ``LeanDev.LLBCSharp.sum_casesOn_apply #[arg, targetFn]
    return (clean, ← mkEqTransFast p1 (← mkEqTransFast p2 p3))
  | _ => k arg

def LoopSchemaInfo.extractStateAndProof (s : LoopSchemaInfo) (extra : NameHashSet) (rho : Expr)
    (normRec? : Option (Option RetAdapter → Expr → MetaM (Expr × Expr)) := none) :
    MetaM (Expr × Expr) := do
  let dvTy := mkConst ``LeanDev.LLBCSharp.DataVal
  let someDvFn ← withLocalDeclD `d dvTy fun d => do
    mkLambdaFVars #[d] (← mkAppOptM ``Option.some #[some dvTy, some d])
  let readVar := fun (k τ : Expr) => do
    let (opt, pGet) ← llbcWhnfUnstuck extra (← mkAppM ``LeanDev.LLBCSharp.SemEnv.getVar #[rho, k])
    match_expr opt with
    | Option.some _ dv =>
      let (clean, pDec) ← decodeValWithProof extra true τ dv
      let pEq ← mkEqTrans pGet (← mkCongrArg someDvFn (← mkEqSymm pDec))
      return (clean, pEq)
    | _ => throwError "LoopSchemaInfo.extractStateAndProof: unbound var {k} in {rho}"
  let mut cleans : List Expr := []
  let mut idPfs : List Expr := []
  for (id, τ) in s.identPairs do
    let (c, pf) ← readVar (← mkAppM ``LeanDev.LLBCSharp.identKey #[id]) τ
    cleans := cleans ++ [c]; idPfs := idPfs ++ [pf]
  let mut symPfs : List Expr := []
  for (σ, τ) in s.symPairs do
    let (c, pf) ← readVar (← mkAppM ``LeanDev.LLBCSharp.VarKey.sym #[σ]) τ
    cleans := cleans ++ [c]; symPfs := symPfs ++ [pf]
  let mut backs : List Expr := []
  let mut backRaws : List Expr := []
  let mut backPfs : List Expr := []
  for (aId, inTysExpr, outTysExpr) in s.absInfos do
    let (opt, pGet) ← llbcWhnfUnstuck extra (← mkAppM ``LeanDev.LLBCSharp.SemEnv.getBack #[rho, aId])
    match_expr opt with
    | Option.some _ b =>
      let bObj ← if s.typedBacks then
        let some normRec := normRec? | throwError "extractStateAndProof: missing normRec"
        let some outTys ← whnfList? extra outTysExpr | throwError "extractStateAndProof: outTys"
        let yTy ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.EraseTupleD #[inTysExpr])
        let outCleanTy ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.EraseTupleD #[outTysExpr])
        let toTupleFn ← mkAppM ``LeanDev.LLBCSharp.toDataTupleD #[outTysExpr]
        let bAd ← mkRetAdapter s.eff outCleanTy toTupleFn fun dvListExpr => do
          let some dvList ← whnfList? extra dvListExpr | throwError "extractStateAndProof: expected List DataVal"
          decodeTupleWithProof extra true outTys dvList
        let (bClean, hb) ← withLocalDeclD `y yTy fun y => do
          let mkTarget := fun z => do
            return mkApp b (← mkAppM ``LeanDev.LLBCSharp.toDataTupleD #[inTysExpr, z])
          let (bc, pb) ← normBackWithSplit normRec extra bAd y mkTarget fun yLeaf => do
            normRec (some bAd) (← mkTarget yLeaf)
          pure (← mkLambdaFVars #[y] bc, ← mkLambdaFVars #[y] pb)
        mkAppOptM ``LeanDev.LLBCSharp.TypedBackClosure.mk
          #[some s.eff, some inTysExpr, some outTysExpr, some b, some bClean, some hb]
      else pure b
      backs := backs ++ [bObj]; backRaws := backRaws ++ [b]; backPfs := backPfs ++ [pGet]
    | _ => throwError "LoopSchemaInfo.extractStateAndProof: unbound back {aId}"
  let mut staticBackRaws : List Expr := []
  let mut staticBackPfs : List Expr := []
  for aId in s.staticAbsIds do
    let (opt, pGet) ← llbcWhnfUnstuck extra (← mkAppM ``LeanDev.LLBCSharp.SemEnv.getBack #[rho, aId])
    match_expr opt with
    | Option.some _ b =>
      staticBackRaws := staticBackRaws ++ [b]; staticBackPfs := staticBackPfs ++ [pGet]
    | _ => throwError "LoopSchemaInfo.extractStateAndProof: unbound static back {aId}"
  let tupClean ← mkProdExpr cleans
  let cleanState ← if s.absIds.isEmpty then pure tupClean else mkAppM ``Prod.mk #[tupClean, ← mkProdExpr backs]
  let rawEnv ← s.mkRawEnv cleanState
  let tupOrFst ← if s.absIds.isEmpty then pure tupClean else mkAppM ``Prod.fst #[cleanState]
  let varRawEnv ← mkAppOptM ``LeanDev.LLBCSharp.mkLoopRawEnv #[some s.eff, some s.varsExpr, some tupOrFst]
  let emptyEnv ← mkAppOptM ``LeanDev.LLBCSharp.SemEnv.empty #[some s.eff]
  let mut varChain := emptyEnv
  for ((id, τ), c) in s.identPairs.zip (cleans.take s.identPairs.length) do
    let k ← mkAppM ``LeanDev.LLBCSharp.identKey #[id]
    let dv ← mkAppM ``LeanDev.LLBCSharp.toDataValD #[τ, c]
    varChain ← mkAppM ``LeanDev.LLBCSharp.SemEnv.setVar #[varChain, k, dv]
  for ((σ, τ), c) in s.symPairs.zip (cleans.drop s.identPairs.length) do
    let k ← mkAppM ``LeanDev.LLBCSharp.VarKey.sym #[σ]
    let dv ← mkAppM ``LeanDev.LLBCSharp.toDataValD #[τ, c]
    varChain ← mkAppM ``LeanDev.LLBCSharp.SemEnv.setVar #[varChain, k, dv]
  let hVarChain ← mkDefEqProof varRawEnv varChain
  let semTy ← mkAppM ``LeanDev.LLBCSharp.SemEnv #[s.eff]
  let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[s.eff]
  let unitBc ← mkAppOptM ``LeanDev.LLBCSharp.unitBackClosure #[some s.eff]
  let allBacksInfo? : Option (Expr × Expr) ←
    if s.absIds.isEmpty && s.staticAbsIds.isEmpty then pure none
    else if s.absIds.isEmpty then
      let bsE ← mkListExpr bcTy (s.staticAbsIds.map (fun _ => unitBc))
      pure (some (s.staticAbsExpr, bsE))
    else do
      let finBs ← mkBackExprListFromExpr s.eff s.typedBacks s.absInfos (← mkAppM ``Prod.snd #[cleanState])
      let allIds ← if s.staticAbsIds.isEmpty then pure s.absExpr
        else mkListExpr (mkConst ``Nat) (s.absIds ++ s.staticAbsIds)
      let allBs ← mkListExpr bcTy (finBs ++ s.staticAbsIds.map (fun _ => unitBc))
      pure (some (allIds, allBs))
  let proveVarAgree := fun (kExpr pf : Expr) => do
    let getChainE ← mkAppM ``LeanDev.LLBCSharp.SemEnv.getVar #[varChain, kExpr]
    let some (resC, pfChain) ← resolveGetVarRestrict extra getChainE (some getChainE) | do
      let t := (← inferType pf).eq?.get!.2.2
      let rhs ← mkAppM ``LeanDev.LLBCSharp.SemEnv.getVar #[rawEnv, kExpr]
      return ← mkEqTransFast pf (← mkDefEqProof t rhs)
    let t := (← inferType pf).eq?.get!.2.2
    let pfEq ← if t == resC then pure pf else mkEqTransFast pf (← mkDefEqProof t resC)
    let getFn ← withLocalDeclD `r semTy fun r => do
      mkLambdaFVars #[r] (← mkAppM ``LeanDev.LLBCSharp.SemEnv.getVar #[r, kExpr])
    let pChainToVarRaw ← mkCongrArgFast getFn (← mkEqSymm hVarChain)
    let pStep ← mkEqTransFast pfEq (← mkEqTransFast (← mkEqSymm pfChain) pChainToVarRaw)
    match allBacksInfo? with
    | none => return pStep
    | some (allIdsE, bsExpr) =>
      let pBacks ← mkAppOptM ``LeanDev.LLBCSharp.getVar_mkLoopRawEnvBacks
        #[some s.eff, some s.varsExpr, some allIdsE, some tupOrFst, some bsExpr, some kExpr]
      mkEqTransFast pStep (← mkEqSymm pBacks)
  idPfs ← (idPfs.zip (s.identPairs.map Prod.fst)).mapM fun (pf, id) => do
    proveVarAgree (← mkAppM ``LeanDev.LLBCSharp.identKey #[id]) pf
  symPfs ← (symPfs.zip (s.symPairs.map Prod.fst)).mapM fun (pf, σ) => do
    proveVarAgree (← mkAppM ``LeanDev.LLBCSharp.VarKey.sym #[σ]) pf
  let boundSyms := s.symPairs.map Prod.fst
  let allSymPfs ← s.allSyms.mapM fun σ => do
    match (boundSyms.zip symPfs).find? (fun p => p.1 == σ) with
    | some (_, pf) => pure pf
    | none =>
      let kExpr ← mkAppM ``LeanDev.LLBCSharp.VarKey.sym #[σ]
      let (opt, pGet) ← llbcWhnfUnstuck extra
        (← mkAppM ``LeanDev.LLBCSharp.SemEnv.getVar #[rho, kExpr])
      unless opt.isAppOf ``Option.none do
        throwError "LoopSchemaInfo.extractStateAndProof: unexpected bound sym {σ} not in schema"
      proveVarAgree kExpr pGet
  let mut staticAgreePfs : List Expr := []
  if !s.absIds.isEmpty || !s.staticAbsIds.isEmpty then
    let mut backChain := varRawEnv
    for (aId, bRaw) in s.absIds.zip backRaws do
      backChain ← mkAppM ``LeanDev.LLBCSharp.SemEnv.setBack #[backChain, aId, bRaw]
    for aId in s.staticAbsIds do
      backChain ← mkAppM ``LeanDev.LLBCSharp.SemEnv.setBack #[backChain, aId, unitBc]
    let hBackChain ← mkDefEqProof rawEnv backChain
    backPfs ← (backPfs.zip s.absIds).mapM fun (pf, aId) => do
      let getChainE ← mkAppM ``LeanDev.LLBCSharp.SemEnv.getBack #[backChain, aId]
      let some (resC, pfChain) ← resolveGetBackRestrict extra getChainE (some getChainE) | do
        let t := (← inferType pf).eq?.get!.2.2
        let rhs ← mkAppM ``LeanDev.LLBCSharp.SemEnv.getBack #[rawEnv, aId]
        return ← mkEqTransFast pf (← mkDefEqProof t rhs)
      let t := (← inferType pf).eq?.get!.2.2
      let pfEq ← if t == resC then pure pf else mkEqTransFast pf (← mkDefEqProof t resC)
      let getFn ← withLocalDeclD `r semTy fun r => do
        mkLambdaFVars #[r] (← mkAppM ``LeanDev.LLBCSharp.SemEnv.getBack #[r, aId])
      let pChainToRaw ← mkCongrArgFast getFn (← mkEqSymm hBackChain)
      mkEqTransFast pfEq (← mkEqTransFast (← mkEqSymm pfChain) pChainToRaw)
    staticAgreePfs ← ((staticBackPfs.zip staticBackRaws).zip s.staticAbsIds).mapM fun ((pfRho, bRho), aId) => do
      let getChainE ← mkAppM ``LeanDev.LLBCSharp.SemEnv.getBack #[backChain, aId]
      let some (resC, pfChain) ← resolveGetBackRestrict extra getChainE (some getChainE)
        | throwError "extractStateAndProof: failed to resolve static back {aId} in rawEnv"
      let bRawC ← match_expr resC with
        | Option.some _ x => pure x
        | _ => throwError "extractStateAndProof: expected some for static back {aId} in rawEnv"
      let getFn ← withLocalDeclD `r semTy fun r => do
        mkLambdaFVars #[r] (← mkAppM ``LeanDev.LLBCSharp.SemEnv.getBack #[r, aId])
      let pRawToChain ← mkCongrArgFast getFn hBackChain
      let pfRaw ← mkEqTransFast pRawToChain pfChain
      mkAppOptM ``LeanDev.LLBCSharp.isSome_eq_of_eq_some
        #[some bcTy, some (← mkAppM ``LeanDev.LLBCSharp.SemEnv.getBack #[rho, aId]),
          some (← mkAppM ``LeanDev.LLBCSharp.SemEnv.getBack #[rawEnv, aId]),
          some bRho, some bRawC, some pfRho, some pfRaw]
  let pIdPred ← withLocalDeclD `id (mkConst ``LeanDev.LLBCSharp.Ident) fun id => do
    mkLambdaFVars #[id] (← mkEq (← mkAppM ``LeanDev.LLBCSharp.SemEnv.getVar #[rho, ← mkAppM ``LeanDev.LLBCSharp.identKey #[id]])
      (← mkAppM ``LeanDev.LLBCSharp.SemEnv.getVar #[rawEnv, ← mkAppM ``LeanDev.LLBCSharp.identKey #[id]]))
  let pSymPred ← withLocalDeclD `σ (mkConst ``Nat) fun σ => do
    mkLambdaFVars #[σ] (← mkEq (← mkAppM ``LeanDev.LLBCSharp.SemEnv.getVar #[rho, ← mkAppM ``LeanDev.LLBCSharp.VarKey.sym #[σ]])
      (← mkAppM ``LeanDev.LLBCSharp.SemEnv.getVar #[rawEnv, ← mkAppM ``LeanDev.LLBCSharp.VarKey.sym #[σ]]))
  let pBackPred ← withLocalDeclD `a (mkConst ``Nat) fun a => do
    mkLambdaFVars #[a] (← mkEq (← mkAppM ``LeanDev.LLBCSharp.SemEnv.getBack #[rho, a])
      (← mkAppM ``LeanDev.LLBCSharp.SemEnv.getBack #[rawEnv, a]))
  let pStaticBackPred ← withLocalDeclD `a (mkConst ``Nat) fun a => do
    mkLambdaFVars #[a] (← mkEq
      (← mkAppM ``Option.isSome #[← mkAppM ``LeanDev.LLBCSharp.SemEnv.getBack #[rho, a]])
      (← mkAppM ``Option.isSome #[← mkAppM ``LeanDev.LLBCSharp.SemEnv.getBack #[rawEnv, a]]))
  let staticRegList ← mkListExpr (mkConst ``LeanDev.LLBCSharp.RegionVar)
    [mkConst ``LeanDev.LLBCSharp.staticRegion]
  let pAbsMemPred ← withLocalDeclD `A (mkConst ``LeanDev.LLBCSharp.RegionAbs) fun aVar => do
    let aRegs ← mkAppM ``LeanDev.LLBCSharp.RegionAbs.regions #[aVar]
    let aIdE ← mkAppM ``LeanDev.LLBCSharp.RegionAbs.absId #[aVar]
    let aIsStat ← mkAppM ``LeanDev.LLBCSharp.RegionAbs.isStatic #[aVar]
    let leftConj ← mkAppM ``And #[← mkEq aRegs staticRegList, ← mkAppM ``Membership.mem #[s.staticAbsExpr, aIdE]]
    let rightConj ← mkAppM ``And #[← mkEq aIsStat (mkConst ``Bool.false), ← mkAppM ``Membership.mem #[s.absExpr, aIdE]]
    mkLambdaFVars #[aVar] (← mkAppM ``Or #[leftConj, rightConj])
  let bt ← mkEqRefl (mkConst ``Bool.true)
  let bf ← mkEqRefl (mkConst ``Bool.false)
  let hRegRefl ← mkEqRefl staticRegList
  let absMemPfs ← s.rawAbsList.mapM fun aExpr => do
    if ← isStaticRegionAbsExpr extra aExpr then
      mkAppOptM ``LeanDev.LLBCSharp.abs_mem_static_or
        #[some s.absExpr, some s.staticAbsExpr, some aExpr, some hRegRefl, some bt]
    else
      mkAppOptM ``LeanDev.LLBCSharp.abs_mem_nonStatic_or
        #[some s.absExpr, some s.staticAbsExpr, some aExpr, some bf, some bt]
  let hAbsRaw ← mkForallMemChain (mkConst ``LeanDev.LLBCSharp.RegionAbs) pAbsMemPred s.rawAbsList absMemPfs
  let omegaAbsE ← mkAppM ``LeanDev.LLBCSharp.State.abs #[s.omega]
  let rawAbsListE ← mkListExpr (mkConst ``LeanDev.LLBCSharp.RegionAbs) s.rawAbsList
  let hAbs ← if omegaAbsE == rawAbsListE then pure hAbsRaw
    else do
      let listFn ← withLocalDeclD `xs (← mkAppM ``List #[mkConst ``LeanDev.LLBCSharp.RegionAbs]) fun xs => do
        let body ← withLocalDeclD `A (mkConst ``LeanDev.LLBCSharp.RegionAbs) fun aVar => do
          mkForallFVars #[aVar] (← mkArrow (← mkAppM ``Membership.mem #[xs, aVar]) (pAbsMemPred.beta #[aVar]))
        mkLambdaFVars #[xs] body
      let pTypeEq ← mkCongrArg listFn (← mkDefEqProof rawAbsListE omegaAbsE)
      mkAppOptM ``Eq.mp #[none, none, some pTypeEq, some hAbsRaw]
  let hAgreeId ← mkForallMemChain (mkConst ``LeanDev.LLBCSharp.Ident) pIdPred (s.identPairs.map Prod.fst) idPfs
  let hAgreeSym ← mkForallMemChain (mkConst ``Nat) pSymPred s.allSyms allSymPfs
  let hAgreeBack ← mkForallMemChain (mkConst ``Nat) pBackPred s.absIds backPfs
  let hAgreeStaticBack ← mkForallMemChain (mkConst ``Nat) pStaticBackPred s.staticAbsIds staticAgreePfs
  let pf ← mkAppOptM ``LeanDev.LLBCSharp.restrictToState_eq_of_lists
    #[some s.eff, some s.omega, some rho, some rawEnv, some s.idsExpr, some s.symsExpr,
      some s.absExpr, some s.staticAbsExpr,
      some bt, some bt, some hAbs, some hAgreeId, some hAgreeSym, some hAgreeBack, some hAgreeStaticBack]
  return (cleanState, pf)

end Elab

theorem ite_bool_eq_casesOn {α : Type _} (c : Bool) (t f : α) :
    (if c = true then t else f) = Bool.casesOn (motive := fun _ => α) c f t := by
  cases c <;> rfl

theorem ite_bool_decide_eq_casesOn {α : Type _} (p : Prop) [Decidable p] (t f : α) :
    (if p then t else f) = Bool.casesOn (motive := fun _ => α) (decide p) f t := by
  by_cases h : p <;> simp [h]

theorem bool_rec_dep_eq_ite {α : Type _} {P : Bool → Prop} (b : Bool) (pf : P b)
    {f : P false → α} {t : P true → α} {f₀ t₀ : α}
    (hf : ∀ h, f h = f₀) (ht : ∀ h, t h = t₀) :
    (if b = true then t₀ else f₀) = Bool.rec (motive := fun x => P x → α) f t b pf := by
  cases b <;> simp [hf, ht]

theorem bool_rec_dep_decide_eq_ite {α : Type _} {P : Bool → Prop} (p : Prop) [Decidable p]
    (pf : P (decide p)) {f : P false → α} {t : P true → α} {f₀ t₀ : α}
    (hf : ∀ h, f h = f₀) (ht : ∀ h, t h = t₀) :
    (if p then t₀ else f₀) = Bool.rec (motive := fun x => P x → α) f t (decide p) pf := by
  by_cases h : p
  · have hb : decide p = true := decide_eq_true h
    revert pf; rw [hb]; intro pf; simp [h, ht]
  · have hb : decide p = false := decide_eq_false h
    revert pf; rw [hb]; intro pf; simp [h, hf]

theorem eq_symm_apply {α : Type _} {x y : α} (h : x = y) : y = x := h.symm

theorem wrapReturnData_pure_raw {E : Effect} (fd : FunDecl)
    (hmut : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.false)
    (r : EraseReturn E fd) (r' : eraseTy fd.retTy) (hr : HEq r r') :
    wrapReturnData (E := E) fd r = (toDataVal fd.retTy r', []) := by
  simp only [wrapReturnData, hmut, Bool.false_eq_true, dite_false]
  exact Prod.ext (congrArg (toDataVal fd.retTy) (eq_of_heq ((cast_heq _ r).trans hr))) rfl

theorem wrapReturnData_mut_raw {E : Effect} (fd : FunDecl)
    (hmut : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.true)
    (r : EraseReturn E fd) (r' : eraseTy fd.retTy × EraseBackTuple E fd fd.regions) (hr : HEq r r') :
    wrapReturnData (E := E) fd r =
      (toDataVal fd.retTy r'.1, wrapBackTuple fd fd.regions r'.2) := by
  simp only [wrapReturnData, hmut, dite_true]
  have heq : cast (by simp [EraseReturn, hmut]) r = r' := eq_of_heq ((cast_heq _ r).trans hr)
  rw [heq]

theorem wrapReturnDataNested_pure_raw {E : Effect} (fd : FunDecl)
    (hmut : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.false)
    (r : EraseReturnNested E fd) (r' : eraseTy fd.retTy) (hr : HEq r r') :
    wrapReturnDataNested (E := E) fd r = (toDataVal fd.retTy r', []) := by
  simp only [wrapReturnDataNested, hmut, Bool.false_eq_true, dite_false]
  exact Prod.ext (congrArg (toDataVal fd.retTy) (eq_of_heq ((cast_heq _ r).trans hr))) rfl

theorem wrapReturnDataNested_mut_raw {E : Effect} (fd : FunDecl)
    (hmut : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.true)
    (r : EraseReturnNested E fd) (r' : eraseTy fd.retTy × EraseBackTupleNested E fd fd.regions) (hr : HEq r r') :
    wrapReturnDataNested (E := E) fd r =
      (toDataVal fd.retTy r'.1, wrapBackTupleNested fd fd.regions r'.2) := by
  simp only [wrapReturnDataNested, hmut, dite_true]
  have heq : cast (by simp [EraseReturnNested, hmut]) r = r' := eq_of_heq ((cast_heq _ r).trans hr)
  rw [heq]

theorem wrapBackTupleNested_single_inner {E : Effect} (fd : FunDecl) (ρ : RegionVar)
    (h : isNestedInnerRegion fd.params fd.retTy ρ = Bool.true)
    (r : EraseBackTupleNested E fd [ρ])
    (bp : EraseBackClosure E (fd.pipeInDataTysAt ρ) (fd.pipeOutDataTysAt ρ))
    (bm : EraseBackClosure E (fd.mainInDataTysAt ρ) (fd.mainOutDataTysAt ρ))
    (hr : HEq r (bp, bm))
    (b0 b1 : BackClosure E)
    (hp : wrapBackClosure (fd.pipeInDataTysAt ρ) (fd.pipeOutDataTysAt ρ) bp = b0)
    (hm : wrapBackClosure (fd.mainInDataTysAt ρ) (fd.mainOutDataTysAt ρ) bm = b1) :
    wrapBackTupleNested fd [ρ] r = [b0, b1] := by
  simp only [wrapBackTupleNested, h, ↓reduceDIte]
  have heq : cast (by simp only [EraseBackTupleNested, EraseBackRegionNested, h, ↓reduceIte]) r = (bp, bm) :=
    eq_of_heq ((cast_heq _ r).trans hr)
  rw [heq, hp, hm]

theorem wrapBackTupleNested_single_outer {E : Effect} (fd : FunDecl) (ρ : RegionVar)
    (h : isNestedInnerRegion fd.params fd.retTy ρ = Bool.false)
    (r : EraseBackTupleNested E fd [ρ])
    (bm : EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ) (fd.outerBackOutDataTysAt ρ))
    (hr : HEq r bm)
    (b0 : BackClosure E)
    (hm : wrapBackClosure (fd.retTy.mutBorrowDataTysAt ρ) (fd.outerBackOutDataTysAt ρ) bm = b0) :
    wrapBackTupleNested fd [ρ] r = [b0] := by
  simp only [wrapBackTupleNested, h, Bool.false_eq_true, ↓reduceDIte]
  have heq : cast (by simp only [EraseBackTupleNested, EraseBackRegionNested, h, Bool.false_eq_true, ↓reduceIte]) r = bm :=
    eq_of_heq ((cast_heq _ r).trans hr)
  rw [heq, hm]

theorem wrapBackTupleNested_cons_inner {E : Effect} (fd : FunDecl) (ρ ρ₁ : RegionVar) (rs : List RegionVar)
    (h : isNestedInnerRegion fd.params fd.retTy ρ = Bool.true)
    (r : EraseBackTupleNested E fd (ρ :: ρ₁ :: rs))
    (bp : EraseBackClosure E (fd.pipeInDataTysAt ρ) (fd.pipeOutDataTysAt ρ))
    (bm : EraseBackClosure E (fd.mainInDataTysAt ρ) (fd.mainOutDataTysAt ρ))
    (btl : EraseBackTupleNested E fd (ρ₁ :: rs))
    (hr : HEq r ((bp, bm), btl))
    (b0 b1 : BackClosure E) (btlRaw : List (BackClosure E))
    (hp : wrapBackClosure (fd.pipeInDataTysAt ρ) (fd.pipeOutDataTysAt ρ) bp = b0)
    (hm : wrapBackClosure (fd.mainInDataTysAt ρ) (fd.mainOutDataTysAt ρ) bm = b1)
    (htl : wrapBackTupleNested fd (ρ₁ :: rs) btl = btlRaw) :
    wrapBackTupleNested fd (ρ :: ρ₁ :: rs) r = b0 :: b1 :: btlRaw := by
  have heq : r = cast (by simp only [EraseBackTupleNested, EraseBackRegionNested, h, ↓reduceIte]) ((bp, bm), btl) :=
    eq_of_heq (hr.trans (cast_heq _ _).symm)
  subst heq
  simp only [wrapBackTupleNested, h, ↓reduceDIte]
  have hα : EraseBackRegionNested E fd ρ =
      (EraseBackClosure E (fd.pipeInDataTysAt ρ) (fd.pipeOutDataTysAt ρ) ×
       EraseBackClosure E (fd.mainInDataTysAt ρ) (fd.mainOutDataTysAt ρ)) := by
    simp only [EraseBackRegionNested, h, ↓reduceIte]
  have hcast : ∀ {α₁ α₂ β : Type} (e : α₁ = α₂) (eprod : (α₁ × β) = (α₂ × β)) (a : α₂) (b : β),
      cast e (cast eprod.symm (a, b)).1 = a ∧ (cast eprod.symm (a, b)).2 = b := by
    intro _ _ _ e eprod a b; cases e; simp only [cast_eq]; exact ⟨trivial, trivial⟩
  obtain ⟨h1, h2⟩ := hcast hα (congrArg (fun Z => Z × EraseBackTupleNested E fd (ρ₁ :: rs)) hα) (bp, bm) btl
  rw [h1, h2, hp, hm, htl]; rfl

theorem wrapBackTupleNested_cons_outer {E : Effect} (fd : FunDecl) (ρ ρ₁ : RegionVar) (rs : List RegionVar)
    (h : isNestedInnerRegion fd.params fd.retTy ρ = Bool.false)
    (r : EraseBackTupleNested E fd (ρ :: ρ₁ :: rs))
    (bm : EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ) (fd.outerBackOutDataTysAt ρ))
    (btl : EraseBackTupleNested E fd (ρ₁ :: rs))
    (hr : HEq r (bm, btl))
    (b0 : BackClosure E) (btlRaw : List (BackClosure E))
    (hm : wrapBackClosure (fd.retTy.mutBorrowDataTysAt ρ) (fd.outerBackOutDataTysAt ρ) bm = b0)
    (htl : wrapBackTupleNested fd (ρ₁ :: rs) btl = btlRaw) :
    wrapBackTupleNested fd (ρ :: ρ₁ :: rs) r = b0 :: btlRaw := by
  have heq : r = cast (by simp only [EraseBackTupleNested, EraseBackRegionNested, h, Bool.false_eq_true, ↓reduceIte]) (bm, btl) :=
    eq_of_heq (hr.trans (cast_heq _ _).symm)
  subst heq
  simp only [wrapBackTupleNested, h, Bool.false_eq_true, ↓reduceDIte]
  have hα : EraseBackRegionNested E fd ρ =
      EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ) (fd.outerBackOutDataTysAt ρ) := by
    simp only [EraseBackRegionNested, h, Bool.false_eq_true, ↓reduceIte]
  have hcast : ∀ {α₁ α₂ β : Type} (e : α₁ = α₂) (eprod : (α₁ × β) = (α₂ × β)) (a : α₂) (b : β),
      cast e (cast eprod.symm (a, b)).1 = a ∧ (cast eprod.symm (a, b)).2 = b := by
    intro _ _ _ e eprod a b; cases e; simp only [cast_eq]; exact ⟨trivial, trivial⟩
  obtain ⟨h1, h2⟩ := hcast hα (congrArg (fun Z => Z × EraseBackTupleNested E fd (ρ₁ :: rs)) hα) bm btl
  rw [h1, h2, hm, htl]; rfl

theorem wrapReturnDataDag_pure_raw {E : Effect} (fd : FunDecl)
    (hmut : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.false)
    (r : EraseReturnDag E fd) (r' : eraseTy fd.retTy) (hr : HEq r r') :
    wrapReturnDataDag (E := E) fd r = (toDataVal fd.retTy r', []) := by
  simp only [wrapReturnDataDag, hmut, Bool.false_eq_true, dite_false]
  exact Prod.ext (congrArg (toDataVal fd.retTy) (eq_of_heq ((cast_heq _ r).trans hr))) rfl

theorem wrapReturnDataDag_mut_raw {E : Effect} (fd : FunDecl)
    (hmut : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.true)
    (r : EraseReturnDag E fd) (r' : eraseTy fd.retTy × EraseBackTupleDag E fd fd.regions) (hr : HEq r r') :
    wrapReturnDataDag (E := E) fd r =
      (toDataVal fd.retTy r'.1, wrapBackTupleDag fd fd.regions r'.2) := by
  simp only [wrapReturnDataDag, hmut, dite_true]
  have heq : cast (by simp [EraseReturnDag, hmut]) r = r' := eq_of_heq ((cast_heq _ r).trans hr)
  rw [heq]

theorem wrapBackTupleDag_single_inner {E : Effect} (fd : FunDecl) (ρ : RegionVar)
    (h : fd.nestedInnerRegionsDag.contains ρ = Bool.true)
    (r : EraseBackTupleDag E fd [ρ])
    (bp : EraseBackClosure E (fd.pipeInDataTysDagAt ρ) (fd.pipeOutDataTysDagAt ρ))
    (bm : EraseBackClosure E (fd.mainInDataTysDagAt ρ) (fd.mainOutDataTysDagAt ρ))
    (hr : HEq r (bp, bm))
    (b0 b1 : BackClosure E)
    (hp : wrapBackClosure (fd.pipeInDataTysDagAt ρ) (fd.pipeOutDataTysDagAt ρ) bp = b0)
    (hm : wrapBackClosure (fd.mainInDataTysDagAt ρ) (fd.mainOutDataTysDagAt ρ) bm = b1) :
    wrapBackTupleDag fd [ρ] r = [b0, b1] := by
  simp only [wrapBackTupleDag, h, ↓reduceDIte]
  have heq : cast (by simp only [EraseBackTupleDag, EraseBackRegionDag, h, ↓reduceIte]) r = (bp, bm) :=
    eq_of_heq ((cast_heq _ r).trans hr)
  rw [heq, hp, hm]

theorem wrapBackTupleDag_single_outer {E : Effect} (fd : FunDecl) (ρ : RegionVar)
    (h : fd.nestedInnerRegionsDag.contains ρ = Bool.false)
    (r : EraseBackTupleDag E fd [ρ])
    (bm : EraseBackClosure E (fd.mainInDataTysDagAt ρ) (fd.mainOutDataTysDagAt ρ))
    (hr : HEq r bm)
    (b0 : BackClosure E)
    (hm : wrapBackClosure (fd.mainInDataTysDagAt ρ) (fd.mainOutDataTysDagAt ρ) bm = b0) :
    wrapBackTupleDag fd [ρ] r = [b0] := by
  simp only [wrapBackTupleDag, h, Bool.false_eq_true, ↓reduceDIte]
  have heq : cast (by simp only [EraseBackTupleDag, EraseBackRegionDag, h, Bool.false_eq_true, ↓reduceIte]) r = bm :=
    eq_of_heq ((cast_heq _ r).trans hr)
  rw [heq, hm]

theorem wrapBackTupleDag_cons_inner {E : Effect} (fd : FunDecl) (ρ ρ₁ : RegionVar) (rs : List RegionVar)
    (h : fd.nestedInnerRegionsDag.contains ρ = Bool.true)
    (r : EraseBackTupleDag E fd (ρ :: ρ₁ :: rs))
    (bp : EraseBackClosure E (fd.pipeInDataTysDagAt ρ) (fd.pipeOutDataTysDagAt ρ))
    (bm : EraseBackClosure E (fd.mainInDataTysDagAt ρ) (fd.mainOutDataTysDagAt ρ))
    (btl : EraseBackTupleDag E fd (ρ₁ :: rs))
    (hr : HEq r ((bp, bm), btl))
    (b0 b1 : BackClosure E) (btlRaw : List (BackClosure E))
    (hp : wrapBackClosure (fd.pipeInDataTysDagAt ρ) (fd.pipeOutDataTysDagAt ρ) bp = b0)
    (hm : wrapBackClosure (fd.mainInDataTysDagAt ρ) (fd.mainOutDataTysDagAt ρ) bm = b1)
    (htl : wrapBackTupleDag fd (ρ₁ :: rs) btl = btlRaw) :
    wrapBackTupleDag fd (ρ :: ρ₁ :: rs) r = b0 :: b1 :: btlRaw := by
  have heq : r = cast (by simp only [EraseBackTupleDag, EraseBackRegionDag, h, ↓reduceIte]) ((bp, bm), btl) :=
    eq_of_heq (hr.trans (cast_heq _ _).symm)
  subst heq
  simp only [wrapBackTupleDag, h, ↓reduceDIte]
  have hα : EraseBackRegionDag E fd ρ =
      (EraseBackClosure E (fd.pipeInDataTysDagAt ρ) (fd.pipeOutDataTysDagAt ρ) ×
       EraseBackClosure E (fd.mainInDataTysDagAt ρ) (fd.mainOutDataTysDagAt ρ)) := by
    simp only [EraseBackRegionDag, h, ↓reduceIte]
  have hcast : ∀ {α₁ α₂ β : Type} (e : α₁ = α₂) (eprod : (α₁ × β) = (α₂ × β)) (a : α₂) (b : β),
      cast e (cast eprod.symm (a, b)).1 = a ∧ (cast eprod.symm (a, b)).2 = b := by
    intro _ _ _ e eprod a b; cases e; simp only [cast_eq]; exact ⟨trivial, trivial⟩
  obtain ⟨h1, h2⟩ := hcast hα (congrArg (fun Z => Z × EraseBackTupleDag E fd (ρ₁ :: rs)) hα) (bp, bm) btl
  rw [h1, h2, hp, hm, htl]; rfl

theorem wrapBackTupleDag_cons_outer {E : Effect} (fd : FunDecl) (ρ ρ₁ : RegionVar) (rs : List RegionVar)
    (h : fd.nestedInnerRegionsDag.contains ρ = Bool.false)
    (r : EraseBackTupleDag E fd (ρ :: ρ₁ :: rs))
    (bm : EraseBackClosure E (fd.mainInDataTysDagAt ρ) (fd.mainOutDataTysDagAt ρ))
    (btl : EraseBackTupleDag E fd (ρ₁ :: rs))
    (hr : HEq r (bm, btl))
    (b0 : BackClosure E) (btlRaw : List (BackClosure E))
    (hm : wrapBackClosure (fd.mainInDataTysDagAt ρ) (fd.mainOutDataTysDagAt ρ) bm = b0)
    (htl : wrapBackTupleDag fd (ρ₁ :: rs) btl = btlRaw) :
    wrapBackTupleDag fd (ρ :: ρ₁ :: rs) r = b0 :: btlRaw := by
  have heq : r = cast (by simp only [EraseBackTupleDag, EraseBackRegionDag, h, Bool.false_eq_true, ↓reduceIte]) (bm, btl) :=
    eq_of_heq (hr.trans (cast_heq _ _).symm)
  subst heq
  simp only [wrapBackTupleDag, h, Bool.false_eq_true, ↓reduceDIte]
  have hα : EraseBackRegionDag E fd ρ =
      EraseBackClosure E (fd.mainInDataTysDagAt ρ) (fd.mainOutDataTysDagAt ρ) := by
    simp only [EraseBackRegionDag, h, Bool.false_eq_true, ↓reduceIte]
  have hcast : ∀ {α₁ α₂ β : Type} (e : α₁ = α₂) (eprod : (α₁ × β) = (α₂ × β)) (a : α₂) (b : β),
      cast e (cast eprod.symm (a, b)).1 = a ∧ (cast eprod.symm (a, b)).2 = b := by
    intro _ _ _ e eprod a b; cases e; simp only [cast_eq]; exact ⟨trivial, trivial⟩
  obtain ⟨h1, h2⟩ := hcast hα (congrArg (fun Z => Z × EraseBackTupleDag E fd (ρ₁ :: rs)) hα) bm btl
  rw [h1, h2, hm, htl]; rfl

namespace Elab

open Lean Meta

private inductive SigMode
  | flat | nested | dag
  deriving BEq, Inhabited

private def classifySigMode (extra : NameHashSet) (fd : Expr) : MetaM SigMode := do
  let nestedRegs ← mkAppM ``LeanDev.LLBCSharp.FunDecl.nestedInnerRegions #[fd]
  let nestedDagRegs ← mkAppM ``LeanDev.LLBCSharp.FunDecl.nestedInnerRegionsDag #[fd]
  let outlExpr ← mkAppM ``LeanDev.LLBCSharp.FunDecl.outlives #[fd]
  let isFlatExpr ← mkAppM ``Bool.and
    #[← mkAppM ``List.isEmpty #[nestedRegs],
      ← mkAppM ``Bool.and #[← mkAppM ``List.isEmpty #[nestedDagRegs], ← mkAppM ``List.isEmpty #[outlExpr]]]
  let isFlatB ← stage1Whnf extra isFlatExpr
  if isFlatB.isAppOf ``Bool.true then
    return .flat
  let regsExpr ← mkAppM ``LeanDev.LLBCSharp.FunDecl.regions #[fd]
  let sndFn ← mkAppOptM ``Prod.snd #[some (mkConst ``LeanDev.LLBCSharp.Var), some (mkConst ``LeanDev.LLBCSharp.Ty)]
  let paramTysExpr ← mkAppM ``List.map #[sndFn, ← mkAppM ``LeanDev.LLBCSharp.FunDecl.params #[fd]]
  let retTyExpr ← mkAppM ``LeanDev.LLBCSharp.FunDecl.retTy #[fd]
  let ws2Expr ← mkAppM ``LeanDev.LLBCSharp.wellShapedNested2Sig #[regsExpr, paramTysExpr, retTyExpr]
  let sameNiExpr ← mkAppM ``BEq.beq #[nestedDagRegs, nestedRegs]
  let isNestedExpr ← mkAppM ``Bool.and
    #[← mkAppM ``Bool.not #[← mkAppM ``List.isEmpty #[nestedRegs]],
      ← mkAppM ``Bool.and #[← mkAppM ``List.isEmpty #[outlExpr],
        ← mkAppM ``Bool.and #[ws2Expr, sameNiExpr]]]
  let isNestedB ← stage1Whnf extra isNestedExpr
  if isNestedB.isAppOf ``Bool.true then
    return .nested
  return .dag

private def getITreeRetTy (e : Expr) : MetaM Expr := do
  let mut ty ← whnfCore (← inferType e)
  let matchRet? (ty : Expr) : Option Expr :=
    match_expr ty with
    | LeanDev.ITree.ITree _ r => some r
    | LeanDev.ITree.CoInd f _ =>
      match_expr f with
      | LeanDev.ITree.ITreeF _ r => some r
      | _ => none
    | _ => none
  for _ in [:8] do
    if let some r := matchRet? ty then return r
    let some ty' ← unfoldDefinition? ty | break
    ty ← whnfCore ty'
  if let some r := matchRet? ty then return r
  throwError "getITreeRetTy: expected ITree, got {ty}"

private partial def collectLoopExits (extra : NameHashSet) (e : Expr) :
    MetaM (List (Nat × Expr × List Nat)) := do
  let w ← llbcWhnf extra e
  match_expr w with
  | LeanDev.ITree.ITree.ret _ _ v =>
    let v ← llbcWhnf extra v
    match_expr v with
    | Sum.inr _ _ p =>
      let p ← llbcWhnf extra p
      match_expr p with
      | Prod.mk _ _ jExpr rhoExpr =>
        let jVal ← stage1Whnf extra jExpr
        let some jNat ← Meta.evalNat jVal |>.run | throwError "collectLoopExits: non-literal exit index {jVal}"
        let rho' ← llbcWhnf extra rhoExpr
        match_expr rho' with
        | LeanDev.LLBCSharp.SemEnv.restrictToState _ ω rhoInner =>
          let bs ← boundSymsInEnv extra ω rhoInner
          return [(jNat, ω, bs)]
        | _ => throwError "collectLoopExits: expected restrictToState at exit {rho'}"
      | _ => return []
    | _ => return []
  | LeanDev.ITree.ITree.later _ _ t => collectLoopExits extra t
  | LeanDev.ITree.ITree.bind _ _ _ t k =>
    let l₁ ← collectLoopExits extra t
    let xTy ← getITreeRetTy t
    let l₂ ← withLocalDeclD (← mkFreshUserName `x) xTy fun x => collectLoopExits extra (k.beta #[x])
    return l₁ ++ l₂
  | ite _ _ _ t f => return (← collectLoopExits extra t) ++ (← collectLoopExits extra f)
  | dite _ _ _ t f =>
    let tTy ← whnf (← inferType t)
    let fTy ← whnf (← inferType f)
    let p₁ ← withLocalDeclD `h tTy.bindingDomain! fun h => collectLoopExits extra (t.beta #[h])
    let p₂ ← withLocalDeclD `h fTy.bindingDomain! fun h => collectLoopExits extra (f.beta #[h])
    return p₁ ++ p₂
  | cond _ _ t f => return (← collectLoopExits extra t) ++ (← collectLoopExits extra f)
  | _ =>
    if let some (_, f, t) := asBoolCases? w then
      return (← collectLoopExits extra f) ++ (← collectLoopExits extra t)
    else if let some (_, fLam, tLam, _, _) := asBoolRecDep? w then
      let fTy ← whnfForall (← inferType fLam); let tTy ← whnfForall (← inferType tLam)
      let l₁ ← withLocalDeclD `h fTy.bindingDomain! fun h => collectLoopExits extra (fLam.beta #[h])
      let l₂ ← withLocalDeclD `h tTy.bindingDomain! fun h => collectLoopExits extra (tLam.beta #[h])
      return l₁ ++ l₂
    else if let some (x, fl, fr) := asSumCases? w then
      let (aTy, bTy) ← match_expr (← whnf (← inferType x)) with
        | Sum α β => pure (α, β) | _ => throwError "collectLoopExits: Sum expected"
      let l₁ ← withLocalDeclD `a aTy fun a => collectLoopExits extra (fl.beta #[a])
      let l₂ ← withLocalDeclD `b bTy fun b => collectLoopExits extra (fr.beta #[b])
      return l₁ ++ l₂
    else if let some (x, g) := asProdCases? w then
      let (aTy, bTy) ← match_expr (← whnf (← inferType x)) with
        | Prod α β => pure (α, β) | _ => throwError "collectLoopExits: Prod expected"
      withLocalDeclD `a aTy fun a => withLocalDeclD `b bTy fun b =>
        collectLoopExits extra (g.beta #[a, b])
    else return []

private def mkBoolEqTrueIte (c t' f' : Expr) : MetaM (Expr × Expr × Expr) := do
  let tt := mkConst ``Bool.true
  let prop ← mkAppOptM ``Eq #[some (mkConst ``Bool), some c, some tt]
  let inst := mkApp2 (mkConst ``instDecidableEqBool) c tt
  let clean ← mkAppOptM ``ite #[none, some prop, some inst, some t', some f']
  return (prop, inst, clean)

private def mkBoolIteAndEq (c t' f' : Expr) : MetaM (Expr × Expr) := do
  match_expr c with
  | decide p inst =>
    let clean ← mkAppOptM ``ite #[none, some p, some inst, some t', some f']
    let pIte ← mkAppOptM ``LeanDev.LLBCSharp.ite_bool_decide_eq_casesOn
      #[none, some p, some inst, some t', some f']
    return (clean, pIte)
  | _ =>
    let (_, _, clean) ← mkBoolEqTrueIte c t' f'
    let pIte ← mkAppM ``LeanDev.LLBCSharp.ite_bool_eq_casesOn #[c, t', f']
    return (clean, pIte)

private def extractBoolRecPred (motive : Expr) : MetaM Expr := do
  let mLam ← whnf motive
  withLocalDeclD `x (mkConst ``Bool) fun x => do
    let b ← whnfForall (mLam.bindingBody!.instantiate1 x)
    mkLambdaFVars #[x] b.bindingDomain!

private def normBoolRecDep (motive fLam tLam c pfArg : Expr)
    (normBranch : Expr → MetaM (Expr × Expr))
    (wrapOut : Expr → MetaM Expr)
    (mkDist : Expr → Expr → Expr → Expr → MetaM (Option Expr)) :
    MetaM (Expr × Expr) := do
  let pFn ← extractBoolRecPred motive
  let fTy0 ← inferType fLam; let tTy0 ← inferType tLam
  let fTy ← if fTy0.isForall then pure fTy0 else whnfForall fTy0
  let tTy ← if tTy0.isForall then pure tTy0 else whnfForall tTy0
  let (f₀, pfF) ← withLocalDeclD `h fTy.bindingDomain! fun h => do
    let (e, p) ← normBranch (fLam.beta #[h])
    if e.hasAnyFVar (· == h.fvarId!) then throwError "normBoolRecDep: branch depends on proof"
    let pApp ← mkEqTransFast (← mkDefEqProof (mkApp fLam h) (fLam.beta #[h])) (← mkEqSymm p)
    pure (e, ← mkLambdaFVars #[h] pApp)
  let (t₀, pfT) ← withLocalDeclD `h tTy.bindingDomain! fun h => do
    let (e, p) ← normBranch (tLam.beta #[h])
    if e.hasAnyFVar (· == h.fvarId!) then throwError "normBoolRecDep: branch depends on proof"
    let pApp ← mkEqTransFast (← mkDefEqProof (mkApp tLam h) (tLam.beta #[h])) (← mkEqSymm p)
    pure (e, ← mkLambdaFVars #[h] pApp)
  let outF ← wrapOut f₀; let outT ← wrapOut t₀
  let α ← inferType outF
  match_expr c with
  | decide prop inst =>
    let clean ← mkAppOptM ``ite #[none, some prop, some inst, some t₀, some f₀]
    let pRec ← mkAppOptM ``LeanDev.LLBCSharp.bool_rec_dep_decide_eq_ite
      #[some α, some pFn, some prop, some inst, some pfArg, some fLam, some tLam,
        some outF, some outT, some pfF, some pfT]
    let p ← match ← mkDist prop inst t₀ f₀ with
      | some pD => mkEqTransFast pD pRec | none => pure pRec
    return (clean, p)
  | _ =>
    let (prop, inst, clean) ← mkBoolEqTrueIte c t₀ f₀
    let pRec ← mkAppOptM ``LeanDev.LLBCSharp.bool_rec_dep_eq_ite
      #[some α, some pFn, some c, some pfArg, some fLam, some tLam,
        some outF, some outT, some pfF, some pfT]
    let p ← match ← mkDist prop inst t₀ f₀ with
      | some pD => mkEqTransFast pD pRec | none => pure pRec
    return (clean, p)

private def finishWrapProof (ad? : Option RetAdapter) (distPf? : Option Expr)
    (congrPf pw : Expr) : MetaM Expr := do
  let pf₁ ← match distPf? with | some d => mkEqTransFast d congrPf | none => pure congrPf
  let _ := ad?
  mkEqTransFast pf₁ (← mkEqSymm pw)

private def normalizeCtrl? (normRec : Option RetAdapter → Expr → MetaM (Expr × Expr))
    (ad? : Option RetAdapter) (w pw : Expr) : MetaM (Option (Expr × Expr)) := do
  let wrapHead? (t : Expr) : MetaM Expr := do
    match ad? with
    | none => return t
    | some ad => withLocalDeclD `z (← inferType t) fun z => do
        mkLambdaFVars #[z] (← wrapCleanTree (some ad) z)
  let norm1 (nm : Name) (ty fn : Expr) : MetaM (Expr × Expr) :=
    withLocalDeclD nm ty fun x => do
      let (e, p) ← normRec ad? (fn.beta #[x]); pure (← mkLambdaFVars #[x] e, ← mkLambdaFVars #[x] p)
  let norm2 (nm₁ nm₂ : Name) (ty₁ ty₂ fn : Expr) : MetaM (Expr × Expr) :=
    withLocalDeclD nm₁ ty₁ fun x => withLocalDeclD nm₂ ty₂ fun y => do
      let (e, p) ← normRec ad? (fn.beta #[x, y]); pure (← mkLambdaFVars #[x, y] e, ← mkLambdaFVars #[x, y] p)
  let dvTy := mkConst ``LeanDev.LLBCSharp.DataVal
  let intTy := mkConst ``Int; let natTy := mkConst ``Nat
  let cidTy := mkConst ``LeanDev.LLBC.CellId
  let adtNameTy := mkConst ``LeanDev.LLBC.AdtName
  let mvTy := mkConst ``LeanDev.LLBC.ModelVal
  match_expr w with
  | ite _ c inst t f =>
    let (t', pt) ← normRec ad? t; let (f', pf) ← normRec ad? f
    let clean ← mkAppOptMFast ``ite #[none, some c, some inst, some t', some f']
    let dist? ← ad?.mapM fun ad => mkAppOptMFast ``LeanDev.LLBCSharp.bind_ite_dist
      #[none, none, none, some c, some inst, some t', some f', some ad.wrapK]
    let pC ← mkAppOptMFast ``LeanDev.LLBCSharp.ite_eq_congr
      #[none, some c, some inst, none, none, none, none, some pt, some pf]
    return some (clean, ← finishWrapProof ad? dist? pC pw)
  | dite _ c inst t f =>
    let tTy ← whnf (← inferType t); let fTy ← whnf (← inferType f)
    let (t', pt) ← withLocalDeclD `h tTy.bindingDomain! fun h => do
      let (e, p) ← normRec ad? (t.beta #[h]); pure (← mkLambdaFVars #[h] e, ← mkLambdaFVars #[h] p)
    let (f', pf) ← withLocalDeclD `h fTy.bindingDomain! fun h => do
      let (e, p) ← normRec ad? (f.beta #[h]); pure (← mkLambdaFVars #[h] e, ← mkLambdaFVars #[h] p)
    let clean ← mkAppOptMFast ``dite #[none, some c, some inst, some t', some f']
    let dist? ← ad?.mapM fun ad => mkAppOptMFast ``LeanDev.LLBCSharp.bind_dite_dist
      #[none, none, none, some c, some inst, some t', some f', some ad.wrapK]
    let pC ← mkAppOptMFast ``LeanDev.LLBCSharp.dite_eq_congr
      #[none, some c, some inst, none, none, none, none, some pt, some pf]
    return some (clean, ← finishWrapProof ad? dist? pC pw)
  | cond _ c t f =>
    let (t', pt) ← normRec ad? t; let (f', pf) ← normRec ad? f
    let clean ← mkAppMFast ``cond #[c, t', f']
    let dist? ← ad?.mapM fun ad => mkAppMFast ``LeanDev.LLBCSharp.bind_cond_dist #[c, t', f', ad.wrapK]
    let pC ← mkAppMFast ``LeanDev.LLBCSharp.cond_eq_congr #[c, pt, pf]
    return some (clean, ← finishWrapProof ad? dist? pC pw)
  | LeanDev.LLBCSharp.matchBoolDataVal _ dv t f u =>
    let (t', pt) ← normRec ad? t; let (f', pf) ← normRec ad? f; let (u', pu) ← normRec ad? u
    let clean ← mkAppMFast ``LeanDev.LLBCSharp.matchBoolDataVal #[dv, t', f', u']
    let dist? ← ad?.mapM fun ad => mkAppMFast ``LeanDev.LLBCSharp.bind_matchBoolDataVal #[dv, t', f', u', ad.wrapK]
    let pC ← mkAppMFast ``LeanDev.LLBCSharp.matchBoolDataVal_eq_congr #[dv, pt, pf, pu]
    return some (clean, ← finishWrapProof ad? dist? pC pw)
  | LeanDev.LLBCSharp.matchSumDataVal _ dv fl fr u =>
    let (fl', pl) ← norm1 `a dvTy fl; let (fr', pr) ← norm1 `b dvTy fr; let (u', pu) ← normRec ad? u
    let clean ← mkAppMFast ``LeanDev.LLBCSharp.matchSumDataVal #[dv, fl', fr', u']
    let dist? ← ad?.mapM fun ad => mkAppMFast ``LeanDev.LLBCSharp.bind_matchSumDataVal #[dv, fl', fr', u', ad.wrapK]
    let pC ← mkAppMFast ``LeanDev.LLBCSharp.matchSumDataVal_eq_congr #[dv, pl, pr, pu]
    return some (clean, ← finishWrapProof ad? dist? pC pw)
  | LeanDev.LLBCSharp.matchLitCases _ l bF bT fInt u =>
    let (bF', pf) ← normRec ad? bF; let (bT', pt) ← normRec ad? bT
    let (fInt', pi) ← norm1 `n intTy fInt; let (u', pu) ← normRec ad? u
    let clean ← mkAppMFast ``LeanDev.LLBCSharp.matchLitCases #[l, bF', bT', fInt', u']
    let dist? ← ad?.mapM fun ad => mkAppMFast ``LeanDev.LLBCSharp.bind_matchLitCases #[l, bF', bT', fInt', u', ad.wrapK]
    let pC ← mkAppMFast ``LeanDev.LLBCSharp.matchLitCases_eq_congr #[l, pf, pt, pi, pu]
    return some (clean, ← finishWrapProof ad? dist? pC pw)
  | LeanDev.LLBCSharp.matchDataValCases _ dv onLit onPair onInl onInr onPtr onCell onAdt =>
    let (onLit', pl) ← norm1 `l (mkConst ``LeanDev.LLBC.Lit) onLit
    let (onPair', pp) ← norm2 `a `b dvTy dvTy onPair
    let (onInl', pi) ← norm1 `a dvTy onInl; let (onInr', pr) ← norm1 `b dvTy onInr
    let (onPtr', pu) ← norm2 `bi `off natTy natTy onPtr
    let (onCell', pc) ← norm1 `cid cidTy onCell
    let (onAdt', pa) ← norm2 `name `mv adtNameTy mvTy onAdt
    let clean ← mkAppMFast ``LeanDev.LLBCSharp.matchDataValCases #[dv, onLit', onPair', onInl', onInr', onPtr', onCell', onAdt']
    let dist? ← ad?.mapM fun ad => mkAppMFast ``LeanDev.LLBCSharp.bind_matchDataValCases
      #[dv, onLit', onPair', onInl', onInr', onPtr', onCell', onAdt', ad.wrapK]
    let pC ← mkAppMFast ``LeanDev.LLBCSharp.matchDataValCases_eq_congr #[dv, pl, pp, pi, pr, pu, pc, pa]
    return some (clean, ← finishWrapProof ad? dist? pC pw)
  | _ =>
    if let some (c, f, t) := asBoolCases? w then
      let (f', pf) ← normRec ad? f; let (t', pt) ← normRec ad? t
      let (clean, pIte) ← mkBoolIteAndEq c t' f'
      let p₀ ← if ad?.isSome then mkCongrArgFast (← wrapHead? clean) pIte else pure pIte
      let dist? ← ad?.mapM fun ad => mkAppMFast ``LeanDev.LLBCSharp.bind_bool_casesOn #[c, f', t', ad.wrapK]
      let pC ← mkAppMFast ``LeanDev.LLBCSharp.bool_casesOn_eq_congr #[c, pf, pt]
      let pfMid ← match dist? with | some d => mkEqTransFast d pC | none => pure pC
      return some (clean, ← mkEqTransFast (← mkEqTransFast p₀ pfMid) (← mkEqSymm pw))
    else if let some (motive, fLam, tLam, c, pfArg) := asBoolRecDep? w then
      let (clean, p) ← normBoolRecDep motive fLam tLam c pfArg (normRec ad?) (wrapCleanTree ad?)
        fun prop inst t₀ f₀ => ad?.mapM fun ad =>
          mkAppOptMFast ``LeanDev.LLBCSharp.bind_ite_dist
            #[none, none, none, some prop, some inst, some t₀, some f₀, some ad.wrapK]
      return some (clean, ← mkEqTransFast p (← mkEqSymm pw))
    else if let some (x, fl, fr) := asSumCases? w then
      let (aTy, bTy) ← match_expr (← whnf (← inferType x)) with
        | Sum α β => pure (α, β) | _ => throwError "normalizeCtrl?: Sum expected"
      let (fl', pl) ← withLocalDeclD `a aTy fun a => do
        let (e, p) ← normRec ad? (fl.beta #[a]); pure (← mkLambdaFVars #[a] e, ← mkLambdaFVars #[a] p)
      let (fr', pr) ← withLocalDeclD `b bTy fun b => do
        let (e, p) ← normRec ad? (fr.beta #[b]); pure (← mkLambdaFVars #[b] e, ← mkLambdaFVars #[b] p)
      let outTy ← withLocalDeclD `a aTy fun a => inferType (fl'.beta #[a])
      let motive ← withLocalDeclD `s (← whnf (← inferType x)) fun s => mkLambdaFVars #[s] outTy
      let clean ← mkAppOptMFast ``Sum.casesOn #[some aTy, some bTy, some motive, some x, some fl', some fr']
      let dist? ← ad?.mapM fun ad => mkAppMFast ``LeanDev.LLBCSharp.bind_sum_casesOn #[x, fl', fr', ad.wrapK]
      let pC ← mkAppMFast ``LeanDev.LLBCSharp.sum_casesOn_eq_congr #[x, pl, pr]
      return some (clean, ← finishWrapProof ad? dist? pC pw)
    else if let some (x, g) := asProdCases? w then
      let (aTy, bTy) ← match_expr (← whnf (← inferType x)) with
        | Prod α β => pure (α, β) | _ => throwError "normalizeCtrl?: Prod expected"
      let (g', pg) ← withLocalDeclD `a aTy fun a => withLocalDeclD `b bTy fun b => do
        let (e, p) ← normRec ad? (g.beta #[a, b])
        pure (← mkLambdaFVars #[a, b] e, ← mkLambdaFVars #[a, b] p)
      let outTy ← withLocalDeclD `a aTy fun a => withLocalDeclD `b bTy fun b => inferType (g'.beta #[a, b])
      let motive ← withLocalDeclD `p (← whnf (← inferType x)) fun p => mkLambdaFVars #[p] outTy
      let clean ← mkAppOptMFast ``Prod.casesOn #[some aTy, some bTy, some motive, some x, some g']
      let dist? ← ad?.mapM fun ad => mkAppMFast ``LeanDev.LLBCSharp.bind_prod_casesOn #[x, g', ad.wrapK]
      let pC ← mkAppMFast ``LeanDev.LLBCSharp.prod_casesOn_eq_congr #[x, pg]
      return some (clean, ← finishWrapProof ad? dist? pC pw)
    else if let some (α, scrut, fn, fs) ← asOptionCasesParts? w then
      let (fn', pn) ← normRec ad? fn
      let (fs', ps) ← norm1 `a α fs
      let outTy ← inferType fn'
      let motive ← withLocalDeclD `o (← inferType scrut) fun o => mkLambdaFVars #[o] outTy
      let clean ← mkAppOptMFast ``Option.casesOn #[some α, some motive, some scrut, some fn', some fs']
      let dist? ← ad?.mapM fun ad => mkAppMFast ``LeanDev.LLBCSharp.bind_option_casesOn #[scrut, fn', fs', ad.wrapK]
      let pC ← mkAppMFast ``LeanDev.LLBCSharp.option_casesOn_eq_congr #[scrut, pn, ps]
      return some (clean, ← finishWrapProof ad? dist? pC pw)
    else return none

private structure LoopExitPack where
  bTy        : Expr
  hFn        : Expr
  stripExit  : Expr → MetaM (Expr × Expr)
  mkPostCont : Option RetAdapter → Expr → MetaM (Expr × Expr)

private partial def buildLoopExitPack (normRec : Option RetAdapter → Expr → MetaM (Expr × Expr))
    (extra : NameHashSet) (eff rRawTy kExitListExpr : Expr) (kExits : List Expr)
    (exits : List (Nat × LoopSchemaInfo)) : MetaM LoopExitPack := do
  let semTy ← mkAppM ``LeanDev.LLBCSharp.SemEnv #[eff]
  let pairTy ← mkAppM ``Prod #[mkConst ``Nat, semTy]
  let baseE ← mkBaseE eff
  let iTreeTy ← mkAppM ``LeanDev.ITree.ITree #[baseE, rRawTy]
  let contTy ← mkArrow semTy iTreeTy
  let baseSub ← synthInstance (← mkAppM ``LeanDev.ITree.Subeffect #[mkConst ``LeanDev.ITree.BaseE [Level.zero], baseE])
  let dispatchOn := fun (p : Expr) => do
    let j ← mkAppM ``Prod.fst #[p]; let rho ← mkAppM ``Prod.snd #[p]
    let optK ← mkAppOptM ``GetElem?.getElem? #[none, none, none, none, none, some kExitListExpr, some j]
    let optTy ← inferType optK
    let motive ← withLocalDeclD `o optTy fun o => mkLambdaFVars #[o] iTreeTy
    let panicE ← mkAppOptM ``LeanDev.ITree.ITree.ub #[some baseE, some baseSub, some rRawTy]
    let someF ← withLocalDeclD `k contTy fun k => mkLambdaFVars #[k] (mkApp k rho)
    mkAppOptM ``Option.casesOn #[some contTy, some motive, some optK, some panicE, some someF]
  let dispatchAt := fun (jNat : Nat) (rho : Expr) =>
    if h : jNat < kExits.length then pure (mkApp kExits[jNat] rho)
    else throwError "buildLoopExitPack: exit {jNat} out of bounds"
  match exits with
  | [] =>
    let bTy := mkConst ``Empty
    let hFn ← withLocalDeclD `b bTy fun b => do
      mkLambdaFVars #[b] (← mkAppOptM ``Empty.elim #[some pairTy, some b])
    let stripExit := fun (_ : Expr) => throwError "buildLoopExitPack: unreachable empty exit"
    let mkPostCont := fun (ad? : Option RetAdapter) (_ : Expr) => do
      let outTy := match ad? with | some ad => ad.targetTy | none => rRawTy
      let iTy ← mkAppM ``LeanDev.ITree.ITree #[← mkAppM ``LeanDev.ITree.SumE #[mkConst ``LeanDev.ITree.BaseE [Level.zero], eff], outTy]
      let kPost ← withLocalDeclD `b bTy fun b => do mkLambdaFVars #[b] (← mkAppOptM ``Empty.elim #[some iTy, some b])
      let pPost ← withLocalDeclD `b bTy fun b => do
        let eqT ← mkEq (← wrapCleanTree ad? (mkApp kPost b)) (← dispatchOn (mkApp hFn b))
        mkLambdaFVars #[b] (← mkAppOptM ``Empty.elim #[some eqT, some b])
      return (kPost, pPost)
    return { bTy, hFn, stripExit, mkPostCont }
  | [(j₀, s₀)] =>
    let bTy := s₀.stateTy; let enc₀ ← s₀.mkEncFn; let jExpr := mkNatLit j₀
    let hFn ← withLocalDeclD `b bTy fun b => do mkLambdaFVars #[b] (← mkAppM ``Prod.mk #[jExpr, mkApp enc₀ b])
    let stripExit := fun (pExpr : Expr) => do
      match_expr (← llbcWhnf extra pExpr) with
      | Prod.mk _ _ jE rhoE =>
        match_expr (← llbcWhnf extra rhoE) with
        | LeanDev.LLBCSharp.SemEnv.restrictToState _ _ rhoB =>
          let (bClean, pEnv) ← s₀.extractStateAndProof extra rhoB (some normRec)
          let prodFn ← withLocalDeclD `r semTy fun r => do mkLambdaFVars #[r] (← mkAppM ``Prod.mk #[jE, r])
          return (bClean, ← mkCongrArg prodFn (← mkEqSymm pEnv))
        | _ => throwError "stripExit: expected restrictToState"
      | _ => throwError "stripExit: expected pair"
    let mkPostCont := fun (ad? : Option RetAdapter) (_ : Expr) => do
      withLocalDeclD `b bTy fun b => do
        let (cleanB, pB) ← normRec ad? (← dispatchAt j₀ (mkApp enc₀ b))
        return (← mkLambdaFVars #[b] cleanB, ← mkLambdaFVars #[b] pB)
    return { bTy, hFn, stripExit, mkPostCont }
  | (j₀, s₀) :: rest =>
    let restPack ← buildLoopExitPack normRec extra eff rRawTy kExitListExpr kExits rest
    let bTy ← mkAppM ``Sum #[s₀.stateTy, restPack.bTy]
    let enc₀ ← s₀.mkEncFn; let jExpr := mkNatLit j₀
    let motive ← withLocalDeclD `s bTy fun s => mkLambdaFVars #[s] pairTy
    let lFn ← withLocalDeclD `b₀ s₀.stateTy fun b₀ => do mkLambdaFVars #[b₀] (← mkAppM ``Prod.mk #[jExpr, mkApp enc₀ b₀])
    let hFn ← withLocalDeclD `s bTy fun s => do
      mkLambdaFVars #[s] (← mkAppOptM ``Sum.casesOn #[some s₀.stateTy, some restPack.bTy, some motive, some s, some lFn, some restPack.hFn])
    let stripExit := fun (pExpr : Expr) => do
      match_expr (← llbcWhnf extra pExpr) with
      | Prod.mk _ _ jE rhoE =>
        let some jVal ← Meta.evalNat (← stage1Whnf extra jE) |>.run | throwError "stripExit: non-nat"
        if jVal == j₀ then
          match_expr (← llbcWhnf extra rhoE) with
          | LeanDev.LLBCSharp.SemEnv.restrictToState _ _ rhoB =>
            let (bClean, pEnv) ← s₀.extractStateAndProof extra rhoB (some normRec)
            let inlE ← mkAppOptM ``Sum.inl #[some s₀.stateTy, some restPack.bTy, some bClean]
            let prodFn ← withLocalDeclD `r semTy fun r => do mkLambdaFVars #[r] (← mkAppM ``Prod.mk #[jExpr, r])
            return (inlE, ← mkCongrArg prodFn (← mkEqSymm pEnv))
          | _ => throwError "stripExit: expected restrictToState"
        else
          let (rClean, pR) ← restPack.stripExit pExpr
          return (← mkAppOptM ``Sum.inr #[some s₀.stateTy, some restPack.bTy, some rClean], pR)
      | _ => throwError "stripExit: expected pair"
    let mkPostCont := fun (ad? : Option RetAdapter) (dispFn : Expr) => do
      let (kl, pl) ← withLocalDeclD `b₀ s₀.stateTy fun b₀ => do
        let (e, p) ← normRec ad? (← dispatchAt j₀ (mkApp enc₀ b₀))
        pure (← mkLambdaFVars #[b₀] e, ← mkLambdaFVars #[b₀] p)
      let (kr, pr) ← restPack.mkPostCont ad? dispFn
      let outTy ← withLocalDeclD `b₀ s₀.stateTy fun b₀ => inferType (kl.beta #[b₀])
      let mOut ← withLocalDeclD `s bTy fun s => mkLambdaFVars #[s] outTy
      let kPost ← withLocalDeclD `s bTy fun s => do
        mkLambdaFVars #[s] (← mkAppOptM ``Sum.casesOn #[some s₀.stateTy, some restPack.bTy, some mOut, some s, some kl, some kr])
      let pPost ← withLocalDeclD `s bTy fun s => do
        let pL? ← ad?.mapM fun ad => mkAppM ``LeanDev.LLBCSharp.bind_sum_casesOn #[s, kl, kr, ad.wrapK]
        let pMid ← mkAppM ``LeanDev.LLBCSharp.sum_casesOn_eq_congr #[s, pl, pr]
        let pR ← mkAppM ``LeanDev.LLBCSharp.map_sum_casesOn #[dispFn, s, lFn, restPack.hFn]
        let pf₀ ← match pL? with | some pl' => mkEqTrans pl' pMid | none => pure pMid
        mkLambdaFVars #[s] (← mkEqTrans pf₀ (← mkEqSymm pR))
      return (kPost, pPost)
    return { bTy, hFn, stripExit, mkPostCont }

private partial def extractProdProjPath? (e : Expr) : Option (FVarId × List Bool) :=
  match e with
  | .fvar fv => some (fv, [])
  | .mdata _ inner => extractProdProjPath? inner
  | .proj ``Prod 0 inner => (extractProdProjPath? inner).map fun (fv, p) => (fv, p ++ [false])
  | .proj ``Prod 1 inner => (extractProdProjPath? inner).map fun (fv, p) => (fv, p ++ [true])
  | _ =>
    if e.isAppOfArity ``Prod.fst 3 then
      (extractProdProjPath? e.appArg!).map fun (fv, p) => (fv, p ++ [false])
    else if e.isAppOfArity ``Prod.snd 3 then
      (extractProdProjPath? e.appArg!).map fun (fv, p) => (fv, p ++ [true])
    else none

private def mkProjFromPath (root : Expr) (path : List Bool) : MetaM Expr :=
  path.foldlM (fun acc isSnd => mkAppM (if isSnd then ``Prod.snd else ``Prod.fst) #[acc]) root

private partial def mkCleanOneBackTy (eff : Expr) (info : Expr × Expr × Expr) : MetaM Expr := do
  normalizeNativeTy (← mkAppM ``LeanDev.LLBCSharp.EraseBackClosure #[eff, info.2.1, info.2.2])

private partial def mkCleanBackTupleTy (eff : Expr) : List (Expr × Expr × Expr) → MetaM Expr
  | [] => return mkConst ``Unit
  | [info] => mkCleanOneBackTy eff info
  | info :: i₁ :: rest => do
    mkAppM ``Prod #[← mkCleanOneBackTy eff info, ← mkCleanBackTupleTy eff (i₁ :: rest)]

private partial def mkProjBackTuple : List (Expr × Expr × Expr) → Expr → MetaM Expr
  | [], _ => return mkConst ``Unit.unit
  | [_], b => mkAppM ``LeanDev.LLBCSharp.TypedBackClosure.clean #[b]
  | _ :: i₁ :: rest, b => do
    let hd ← mkAppM ``LeanDev.LLBCSharp.TypedBackClosure.clean #[← mkAppM ``Prod.fst #[b]]
    let tl ← mkProjBackTuple (i₁ :: rest) (← mkAppM ``Prod.snd #[b])
    mkAppM ``Prod.mk #[hd, tl]

private structure CleanSchemaSpec where
  cleanTy : Expr
  projFn  : Expr

private def mkCleanSchemaSpec (s : LoopSchemaInfo) : MetaM CleanSchemaSpec := do
  if s.absInfos.isEmpty then
    return { cleanTy := s.stateTy, projFn := ← mkAppOptM ``id #[some s.stateTy] }
  let tupTy ← match_expr s.stateTy with
    | Prod α _ => pure α
    | _ => throwError "mkCleanSchemaSpec: expected Prod stateTy"
  let cleanBackTy ← mkCleanBackTupleTy s.eff s.absInfos
  let cleanTy ← mkAppM ``Prod #[tupTy, cleanBackTy]
  let projFn ← withLocalDeclD (← mkFreshUserName `x) s.stateTy fun x => do
    let fstE ← mkAppM ``Prod.fst #[x]
    let sndE ← mkProjBackTuple s.absInfos (← mkAppM ``Prod.snd #[x])
    mkLambdaFVars #[x] (← mkAppM ``Prod.mk #[fstE, sndE])
  return { cleanTy, projFn }

private partial def stripTypedBacksExpr (varMap : List (FVarId × Expr)) (e : Expr) : MetaM Expr := do
  if e.isAppOfArity ``LeanDev.LLBCSharp.TypedBackClosure.mk 6 then
    return ← stripTypedBacksExpr varMap (e.getArg! 4)
  if e.isAppOfArity ``LeanDev.LLBCSharp.TypedBackClosure.clean 4 then
    let arg := e.getArg! 3
    if let some (fv, path) := extractProdProjPath? arg then
      if let some (_, cleanRoot) := varMap.find? (fun p => p.1 == fv) then
        return ← mkProjFromPath cleanRoot path
    let arg' ← stripTypedBacksExpr varMap arg
    if arg' != arg then return arg'
    return e
  match e with
  | .mdata md inner => return .mdata md (← stripTypedBacksExpr varMap inner)
  | .fvar fv =>
    if let some (_, cleanRoot) := varMap.find? (fun p => p.1 == fv) then
      return cleanRoot
    return e
  | .proj ``LeanDev.LLBCSharp.TypedBackClosure 1 arg =>
    if let some (fv, path) := extractProdProjPath? arg then
      if let some (_, cleanRoot) := varMap.find? (fun p => p.1 == fv) then
        return ← mkProjFromPath cleanRoot path
    let arg' ← stripTypedBacksExpr varMap arg
    if arg' != arg then return arg'
    return e
  | .proj ``Prod idx arg =>
    let arg' ← stripTypedBacksExpr varMap arg
    if arg' != arg then
      let c := if idx == 0 then ``Prod.fst else ``Prod.snd
      return ← mkAppM c #[arg']
    return e
  | .lam n d b bi =>
    let d' ← stripTypedBacksExpr varMap d
    withLocalDecl n bi d' fun x => do
      let b' ← stripTypedBacksExpr varMap (b.instantiate1 x)
      mkLambdaFVars #[x] b'
  | .letE n t v b _ =>
    let t' ← stripTypedBacksExpr varMap t
    let v' ← stripTypedBacksExpr varMap v
    withLetDecl n t' v' fun x => do
      let b' ← stripTypedBacksExpr varMap (b.instantiate1 x)
      mkLetFVars #[x] b'
  | .app .. =>
    if e.isAppOfArity ``Prod.fst 3 then
      let arg := e.appArg!; let arg' ← stripTypedBacksExpr varMap arg
      if arg' != arg then return ← mkAppM ``Prod.fst #[arg']
      return e
    if e.isAppOfArity ``Prod.snd 3 then
      let arg := e.appArg!; let arg' ← stripTypedBacksExpr varMap arg
      if arg' != arg then return ← mkAppM ``Prod.snd #[arg']
      return e
    if e.isAppOfArity ``Prod.mk 4 then
      let args := e.getAppArgs
      let a' ← stripTypedBacksExpr varMap args[2]!
      let b' ← stripTypedBacksExpr varMap args[3]!
      if a' != args[2]! || b' != args[3]! then return ← mkAppM ``Prod.mk #[a', b']
      return e
    let fn := e.getAppFn
    let args := e.getAppArgs
    let fn' ← stripTypedBacksExpr varMap fn
    let args' ← args.mapM (stripTypedBacksExpr varMap)
    if fn' != fn || args' != args then return mkAppN fn' args'
    return e
  | _ => return e

private partial def mkCleanExitAndKPost (extra : NameHashSet) (eff outTy : Expr)
    (exits : List (Nat × LoopSchemaInfo)) (kPost : Expr) :
    MetaM (Expr × Expr × Expr × Expr × Expr) := do
  let baseE ← mkBaseE eff
  let retTreeTy ← mkAppM ``LeanDev.ITree.ITree #[baseE, outTy]
  match exits with
  | [] =>
    let bTy := mkConst ``Empty
    let idFn ← mkAppOptM ``id #[some bTy]
    let hk ← withLocalDeclD `b bTy fun b => do
      let eqT ← mkEq (kPost.beta #[b]) (kPost.beta #[b])
      mkLambdaFVars #[b] (← mkAppOptM ``Empty.elim #[some eqT, some b])
    return (bTy, bTy, idFn, kPost, hk)
  | [(_, s₀)] =>
    let spec ← mkCleanSchemaSpec s₀
    let kClean ← withLocalDeclD `bClean spec.cleanTy fun bClean => do
      let body ← withLocalDeclD `b s₀.stateTy fun b =>
        stripTypedBacksExpr [(b.fvarId!, bClean)] (kPost.beta #[b])
      mkLambdaFVars #[bClean] body
    let hk ← withLocalDeclD `b s₀.stateTy fun b => do
      let pf ← mkDefEqProof (kPost.beta #[b]) (kClean.beta #[mkApp spec.projFn b])
      mkLambdaFVars #[b] pf
    return (s₀.stateTy, spec.cleanTy, spec.projFn, kClean, hk)
  | (_, s₀) :: rest =>
    let spec₀ ← mkCleanSchemaSpec s₀
    let (kl, kr) ← withLocalDeclD `s (← whnf (← inferType kPost)).bindingDomain! fun s => do
      let body ← llbcWhnf extra (kPost.beta #[s])
      let some (_, fl, fr) := asSumCases? body | throwError "mkCleanExitAndKPost: expected Sum.casesOn"
      return (fl, fr)
    let (restRawTy, restCleanTy, hRest, krClean, pKr) ← mkCleanExitAndKPost extra eff outTy rest kr
    let rawTy ← mkAppM ``Sum #[s₀.stateTy, restRawTy]
    let cleanTy ← mkAppM ``Sum #[spec₀.cleanTy, restCleanTy]
    let hFn ← mkAppOptM ``Sum.map
      #[some s₀.stateTy, some spec₀.cleanTy, some restRawTy, some restCleanTy, some spec₀.projFn, some hRest]
    let klClean ← withLocalDeclD `b₀ spec₀.cleanTy fun b₀Clean => do
      let body ← withLocalDeclD `b₀ s₀.stateTy fun b₀ =>
        stripTypedBacksExpr [(b₀.fvarId!, b₀Clean)] (kl.beta #[b₀])
      mkLambdaFVars #[b₀Clean] body
    let pKl ← withLocalDeclD `b₀ s₀.stateTy fun b₀ => do
      let pf ← mkDefEqProof (kl.beta #[b₀]) (klClean.beta #[mkApp spec₀.projFn b₀])
      mkLambdaFVars #[b₀] pf
    let motive ← withLocalDeclD `s cleanTy fun s => mkLambdaFVars #[s] retTreeTy
    let kClean ← withLocalDeclD `s cleanTy fun s => do
      mkLambdaFVars #[s] (← mkAppOptM ``Sum.casesOn #[some spec₀.cleanTy, some restCleanTy, some motive, some s, some klClean, some krClean])
    let hk ← withLocalDeclD `s rawTy fun s => do
      let pC ← mkAppM ``LeanDev.LLBCSharp.sum_casesOn_eq_congr #[s, pKl, pKr]
      let pM ← mkAppM ``LeanDev.LLBCSharp.sum_casesOn_sum_map #[spec₀.projFn, hRest, s, klClean, krClean]
      mkLambdaFVars #[s] (← mkEqTrans pC pM)
    return (rawTy, cleanTy, hFn, kClean, hk)

private partial def mkCleanSumTy : List Expr → MetaM Expr
  | [] => return mkConst ``Empty
  | [c] => return c
  | c :: cs => do mkAppM ``Sum #[c, ← mkCleanSumTy cs]

private partial def projectExitValue (cleanExits : List Expr) (varMap : List (FVarId × Expr))
    (e : Expr) : MetaM Expr := do
  match cleanExits with
  | [] => throwError "projectExitValue: unreachable empty exit"
  | [_] => stripTypedBacksExpr varMap e
  | hdTy :: ctTl =>
    let tlTy ← mkCleanSumTy ctTl
    match_expr e with
    | Sum.inl _ _ x => mkAppOptM ``Sum.inl #[some hdTy, some tlTy, some (← stripTypedBacksExpr varMap x)]
    | Sum.inr _ _ x => mkAppOptM ``Sum.inr #[some hdTy, some tlTy, some (← projectExitValue ctTl varMap x)]
    | _ => throwError "projectExitValue: expected Sum.inl/inr"

private partial def proveBindHomProj (eff sumRawTy cleanInvTy cleanExitTy sumCleanTy kProj : Expr)
    (aClean gFnApp : Expr) (cleanExits : List Expr) (varMap : List (FVarId × Expr))
    (t : Expr) : MetaM (Expr × Expr) := do
  let strip := stripTypedBacksExpr varMap
  let go := proveBindHomProj eff sumRawTy cleanInvTy cleanExitTy sumCleanTy kProj aClean gFnApp cleanExits varMap
  let baseE ← mkBaseE eff
  let baseSub ← synthInstance (← mkAppM ``LeanDev.ITree.Subeffect #[mkConst ``LeanDev.ITree.BaseE [Level.zero], baseE])
  let go1 (nm : Name) (ty fn : Expr) := withLocalDeclD nm ty fun x => do
    let (c, p) ← go (fn.beta #[x]); pure (← mkLambdaFVars #[x] c, ← mkLambdaFVars #[x] p)
  let go2 (nm₁ nm₂ : Name) (ty₁ ty₂ fn : Expr) :=
    withLocalDeclD nm₁ ty₁ fun x => withLocalDeclD nm₂ ty₂ fun y => do
      let (c, p) ← go (fn.beta #[x, y]); pure (← mkLambdaFVars #[x, y] c, ← mkLambdaFVars #[x, y] p)
  let dvTy := mkConst ``LeanDev.LLBCSharp.DataVal; let intTy := mkConst ``Int; let natTy := mkConst ``Nat
  let cidTy := mkConst ``LeanDev.LLBC.CellId
  let adtNameTy := mkConst ``LeanDev.LLBC.AdtName
  let mvTy := mkConst ``LeanDev.LLBC.ModelVal
  match_expr t with
  | LeanDev.ITree.ITree.ret _ _ v =>
    let vClean ← match_expr v with
      | Sum.inl _ _ st => mkAppOptM ``Sum.inl #[some cleanInvTy, some cleanExitTy, some (← strip st)]
      | Sum.inr _ _ ex => mkAppOptM ``Sum.inr #[some cleanInvTy, some cleanExitTy, some (← projectExitValue cleanExits varMap ex)]
      | _ => throwError "proveBindHomProj: unexpected ret leaf {v}"
    let clean ← mkAppOptM ``LeanDev.ITree.ITree.ret #[some baseE, some sumCleanTy, some vClean]
    let pRet ← mkAppM ``LeanDev.ITree.bind_ret #[v, kProj]
    let pDefEq ← mkDefEqProof (kProj.beta #[v]) (clean.replaceFVar aClean gFnApp)
    return (clean, ← mkEqTransFast pRet pDefEq)
  | LeanDev.ITree.ITree.unwind _ _ _ =>
    return (← mkAppOptM ``LeanDev.ITree.ITree.unwind #[some baseE, some baseSub, some sumCleanTy],
      ← mkAppOptM ``LeanDev.ITree.bind_unwind
        #[some baseE, some baseSub, some sumRawTy, some sumCleanTy, some kProj])
  | LeanDev.ITree.ITree.abort _ _ _ =>
    return (← mkAppOptM ``LeanDev.ITree.ITree.abort #[some baseE, some baseSub, some sumCleanTy],
      ← mkAppOptM ``LeanDev.ITree.bind_abort
        #[some baseE, some baseSub, some sumRawTy, some sumCleanTy, some kProj])
  | LeanDev.ITree.ITree.ub _ _ _ =>
    return (← mkAppOptM ``LeanDev.ITree.ITree.ub #[some baseE, some baseSub, some sumCleanTy],
      ← mkAppOptM ``LeanDev.ITree.bind_ub
        #[some baseE, some baseSub, some sumRawTy, some sumCleanTy, some kProj])
  | LeanDev.ITree.ITree.later _ _ u =>
    let (u', pu) ← go u
    let p₁ ← mkAppM ``LeanDev.ITree.bind_later #[u, kProj]
    let p₂ ← mkAppM ``LeanDev.LLBCSharp.itree_later_congr #[pu]
    return (← mkAppM ``LeanDev.ITree.ITree.later #[u'], ← mkEqTransFast p₁ p₂)
  | LeanDev.ITree.ITree.bind _ _ _ u cont =>
    let u' ← strip u
    let u'RetTy ← getITreeRetTy u'
    let (cont', pCont) ← go1 `x u'RetTy cont
    let p₁ ← mkAppM ``LeanDev.ITree.bind_assoc #[u, cont, kProj]
    let p₂ ← withTransparency .default do
      mkAppOptM ``LeanDev.LLBCSharp.itree_bind_congr
        #[some baseE, some u'RetTy, some sumCleanTy, some u, some u, none, none, some (← mkEqRefl u), some pCont]
    return (← mkAppM ``LeanDev.ITree.ITree.bind #[u', cont'], ← mkEqTransFast p₁ p₂)
  | ite _ c inst t₀ f₀ =>
    let (t', pt) ← go t₀; let (f', pf) ← go f₀
    let clean ← mkAppOptMFast ``ite #[none, some (← strip c), some (← strip inst), some t', some f']
    let p₁ ← mkAppOptMFast ``LeanDev.LLBCSharp.bind_ite_dist #[none, none, none, some c, some inst, some t₀, some f₀, some kProj]
    let p₂ ← mkAppOptMFast ``LeanDev.LLBCSharp.ite_eq_congr #[none, some c, some inst, none, none, none, none, some pt, some pf]
    return (clean, ← mkEqTransFast p₁ p₂)
  | dite _ c inst t₀ f₀ =>
    let tTy ← whnf (← inferType t₀); let fTy ← whnf (← inferType f₀)
    let (t', pt) ← go1 `h tTy.bindingDomain! t₀; let (f', pf) ← go1 `h fTy.bindingDomain! f₀
    let clean ← mkAppOptMFast ``dite #[none, some (← strip c), some (← strip inst), some t', some f']
    let p₁ ← mkAppOptMFast ``LeanDev.LLBCSharp.bind_dite_dist #[none, none, none, some c, some inst, some t₀, some f₀, some kProj]
    let p₂ ← mkAppOptMFast ``LeanDev.LLBCSharp.dite_eq_congr #[none, some c, some inst, none, none, none, none, some pt, some pf]
    return (clean, ← mkEqTransFast p₁ p₂)
  | cond _ c t₀ f₀ =>
    let (t', pt) ← go t₀; let (f', pf) ← go f₀
    let clean ← mkAppMFast ``cond #[← strip c, t', f']
    let p₁ ← mkAppMFast ``LeanDev.LLBCSharp.bind_cond_dist #[c, t₀, f₀, kProj]
    let p₂ ← mkAppMFast ``LeanDev.LLBCSharp.cond_eq_congr #[c, pt, pf]
    return (clean, ← mkEqTransFast p₁ p₂)
  | LeanDev.LLBCSharp.matchBoolDataVal _ dv t₀ f₀ u₀ =>
    let (t', pt) ← go t₀; let (f', pf) ← go f₀; let (u', pu) ← go u₀
    let clean ← mkAppMFast ``LeanDev.LLBCSharp.matchBoolDataVal #[← strip dv, t', f', u']
    let p₁ ← mkAppMFast ``LeanDev.LLBCSharp.bind_matchBoolDataVal #[dv, t₀, f₀, u₀, kProj]
    let p₂ ← mkAppMFast ``LeanDev.LLBCSharp.matchBoolDataVal_eq_congr #[dv, pt, pf, pu]
    return (clean, ← mkEqTransFast p₁ p₂)
  | LeanDev.LLBCSharp.matchSumDataVal _ dv fl fr u₀ =>
    let (fl', pl) ← go1 `a dvTy fl; let (fr', pr) ← go1 `b dvTy fr; let (u', pu) ← go u₀
    let clean ← mkAppMFast ``LeanDev.LLBCSharp.matchSumDataVal #[← strip dv, fl', fr', u']
    let p₁ ← mkAppMFast ``LeanDev.LLBCSharp.bind_matchSumDataVal #[dv, fl, fr, u₀, kProj]
    let p₂ ← mkAppMFast ``LeanDev.LLBCSharp.matchSumDataVal_eq_congr #[dv, pl, pr, pu]
    return (clean, ← mkEqTransFast p₁ p₂)
  | LeanDev.LLBCSharp.matchLitCases _ l bF bT fInt u₀ =>
    let (bF', pf) ← go bF; let (bT', pt) ← go bT; let (fInt', pi) ← go1 `n intTy fInt; let (u', pu) ← go u₀
    let clean ← mkAppMFast ``LeanDev.LLBCSharp.matchLitCases #[← strip l, bF', bT', fInt', u']
    let p₁ ← mkAppMFast ``LeanDev.LLBCSharp.bind_matchLitCases #[l, bF, bT, fInt, u₀, kProj]
    let p₂ ← mkAppMFast ``LeanDev.LLBCSharp.matchLitCases_eq_congr #[l, pf, pt, pi, pu]
    return (clean, ← mkEqTransFast p₁ p₂)
  | LeanDev.LLBCSharp.matchDataValCases _ dv onLit onPair onInl onInr onPtr onCell onAdt =>
    let (onLit', pl) ← go1 `l (mkConst ``LeanDev.LLBC.Lit) onLit; let (onPair', pp) ← go2 `a `b dvTy dvTy onPair
    let (onInl', pi) ← go1 `a dvTy onInl; let (onInr', pr) ← go1 `b dvTy onInr
    let (onPtr', pu) ← go2 `bi `off natTy natTy onPtr
    let (onCell', pc) ← go1 `cid cidTy onCell; let (onAdt', pa) ← go2 `name `mv adtNameTy mvTy onAdt
    let clean ← mkAppMFast ``LeanDev.LLBCSharp.matchDataValCases #[← strip dv, onLit', onPair', onInl', onInr', onPtr', onCell', onAdt']
    let p₁ ← mkAppMFast ``LeanDev.LLBCSharp.bind_matchDataValCases #[dv, onLit, onPair, onInl, onInr, onPtr, onCell, onAdt, kProj]
    let p₂ ← mkAppMFast ``LeanDev.LLBCSharp.matchDataValCases_eq_congr #[dv, pl, pp, pi, pr, pu, pc, pa]
    return (clean, ← mkEqTransFast p₁ p₂)
  | _ =>
    let outCleanTy ← mkAppM ``LeanDev.ITree.ITree #[baseE, sumCleanTy]
    if let some (c, f, tr) := asBoolCases? t then
      let (f', pf) ← go f; let (tr', ptr) ← go tr
      let motive ← withLocalDeclD `b (mkConst ``Bool) fun b => mkLambdaFVars #[b] outCleanTy
      let clean ← mkAppOptMFast ``Bool.casesOn #[some motive, some (← strip c), some f', some tr']
      let p₁ ← mkAppMFast ``LeanDev.LLBCSharp.bind_bool_casesOn #[c, f, tr, kProj]
      let p₂ ← mkAppMFast ``LeanDev.LLBCSharp.bool_casesOn_eq_congr #[c, pf, ptr]
      return (clean, ← mkEqTransFast p₁ p₂)
    else if let some (x, fl, fr) := asSumCases? t then
      let (aTy, bTy) ← match_expr (← whnf (← inferType x)) with
        | Sum α β => pure (α, β) | _ => throwError "proveBindHomProj: Sum expected"
      let (fl', pl) ← go1 `a aTy fl; let (fr', pr) ← go1 `b bTy fr
      let motive ← withLocalDeclD `s (← whnf (← inferType x)) fun s => mkLambdaFVars #[s] outCleanTy
      let clean ← mkAppOptMFast ``Sum.casesOn #[some aTy, some bTy, some motive, some (← strip x), some fl', some fr']
      let p₁ ← mkAppMFast ``LeanDev.LLBCSharp.bind_sum_casesOn #[x, fl, fr, kProj]
      let p₂ ← mkAppMFast ``LeanDev.LLBCSharp.sum_casesOn_eq_congr #[x, pl, pr]
      return (clean, ← mkEqTransFast p₁ p₂)
    else if let some (x, g) := asProdCases? t then
      let (aTy, bTy) ← match_expr (← whnf (← inferType x)) with
        | Prod α β => pure (α, β) | _ => throwError "proveBindHomProj: Prod expected"
      let (g', pg) ← go2 `a `b aTy bTy g
      let motive ← withLocalDeclD `p (← whnf (← inferType x)) fun p => mkLambdaFVars #[p] outCleanTy
      let clean ← mkAppOptMFast ``Prod.casesOn #[some aTy, some bTy, some motive, some (← strip x), some g']
      let p₁ ← mkAppMFast ``LeanDev.LLBCSharp.bind_prod_casesOn #[x, g, kProj]
      let p₂ ← mkAppMFast ``LeanDev.LLBCSharp.prod_casesOn_eq_congr #[x, pg]
      return (clean, ← mkEqTransFast p₁ p₂)
    else if let some (α, scrut, fn, fs) ← asOptionCasesParts? t then
      let (fn', pn) ← go fn; let (fs', ps) ← go1 `a α fs
      let motive ← withLocalDeclD `o (← inferType scrut) fun o => mkLambdaFVars #[o] outCleanTy
      let clean ← mkAppOptMFast ``Option.casesOn #[some α, some motive, some (← strip scrut), some fn', some fs']
      let p₁ ← mkAppMFast ``LeanDev.LLBCSharp.bind_option_casesOn #[scrut, fn, fs, kProj]
      let p₂ ← mkAppMFast ``LeanDev.LLBCSharp.option_casesOn_eq_congr #[scrut, pn, ps]
      return (clean, ← mkEqTransFast p₁ p₂)
    else throwError "proveBindHomProj: unsupported term {t}"

private def projectLoopTypedBacks (extra : NameHashSet) (eff outTy : Expr)
    (invSchema : LoopSchemaInfo) (exitSchemas : List (Nat × LoopSchemaInfo))
    (a₀ bodyNat kPost : Expr) : MetaM (Option (Expr × Expr)) := do
  let invSpec ← mkCleanSchemaSpec invSchema
  let exitCleanSpecs ← exitSchemas.mapM (fun (_, s) => mkCleanSchemaSpec s)
  let cleanExits := exitCleanSpecs.map (·.cleanTy)
  let (rawExitTy, cleanExitTy, hFn, kPostClean, hk) ← mkCleanExitAndKPost extra eff outTy exitSchemas kPost
  let sumRawTy ← mkAppM ``Sum #[invSchema.stateTy, rawExitTy]
  let sumCleanTy ← mkAppM ``Sum #[invSpec.cleanTy, cleanExitTy]
  let sumMapFn ← mkAppOptM ``Sum.map
    #[some invSchema.stateTy, some invSpec.cleanTy, some rawExitTy, some cleanExitTy, some invSpec.projFn, some hFn]
  let kProj ← withLocalDeclD `y sumRawTy fun y => do
    mkLambdaFVars #[y] (← mkBaseRet eff (mkApp sumMapFn y))
  let a₀Clean ← stripTypedBacksExpr [] a₀
  let pInitProj ← mkDefEqProof (mkApp invSpec.projFn a₀) a₀Clean
  let (bodyClean, hstep) ← withLocalDeclD `a invSchema.stateTy fun a =>
    withLocalDeclD `aClean invSpec.cleanTy fun aClean => do
      let gFnApp := mkApp invSpec.projFn a
      let (bCleanBody, pBody) ← proveBindHomProj eff sumRawTy invSpec.cleanTy cleanExitTy sumCleanTy kProj
        aClean gFnApp cleanExits [(a.fvarId!, aClean)] (bodyNat.beta #[a])
      if bCleanBody.hasAnyFVar (· == a.fvarId!) then
        throwError "projectLoopTypedBacks: stray raw invariant fvar in clean body"
      return (← mkLambdaFVars #[aClean] bCleanBody, ← mkLambdaFVars #[a] pBody)
  let cleanLoop ← mkAppM ``LeanDev.ITree.ITree.loop #[bodyClean, a₀Clean]
  let cleanBind ← mkAppM ``LeanDev.ITree.ITree.bind #[cleanLoop, kPostClean]
  let baseE ← mkBaseE eff
  let pHom ← mkAppOptM ``LeanDev.LLBCSharp.bind_loop_hom_proj
    #[some baseE, some invSchema.stateTy, some invSpec.cleanTy, some rawExitTy, some cleanExitTy, some outTy,
      some invSpec.projFn, some hFn, some bodyNat, some bodyClean, some kPost, some kPostClean,
      some hstep, some hk, some a₀]
  let replF ← withLocalDeclD `x invSpec.cleanTy fun x => do
    mkLambdaFVars #[x] (← mkAppM ``LeanDev.ITree.ITree.bind
      #[← mkAppM ``LeanDev.ITree.ITree.loop #[bodyClean, x], kPostClean])
  let pRepl ← mkCongrArg replF pInitProj
  return some (cleanBind, ← mkEqTransFast pHom pRepl)

private def normalizeLoopCore (normRec : Option RetAdapter → Expr → MetaM (Expr × Expr))
    (extra : NameHashSet) (eff : Expr) (ad? : Option RetAdapter) (w pw : Expr)
    (typedBacks : Bool) :
    MetaM (Option (Expr × Expr)) := do
  match_expr w with
  | LeanDev.LLBCSharp.buildLoopITree _ rRawTy kBody kExitList rhoInit =>
    let rhoInit' ← llbcWhnf extra rhoInit
    match_expr rhoInit' with
    | LeanDev.LLBCSharp.SemEnv.restrictToState _ ωInv ρBefore =>
      let invBoundSyms ← boundSymsInEnv extra ωInv ρBefore
      let invSchema ← mkLoopSchemaInfo extra eff ωInv typedBacks (some invBoundSyms)
      let gFn ← invSchema.mkEncFn
      let (a₀, pInit) ← invSchema.extractStateAndProof extra ρBefore (some normRec)
      let some kExits ← whnfList? extra kExitList | throwError "normalizeLoop: expected list K_exit"
      let (rawBodyLam, pRawLam, rawExits) ← withLocalDeclD `a invSchema.stateTy fun a => do
        let (rawB, pB) ← normRec none (mkApp kBody (mkApp gFn a))
        let ex ← collectLoopExits extra rawB
        return (← mkLambdaFVars #[a] rawB, ← mkLambdaFVars #[a] pB, ex)
      let mut uniqExits : List (Nat × Expr × List Nat) := []
      for (j, ω, bs) in rawExits do
        if !uniqExits.any (fun p => p.1 == j) then uniqExits := uniqExits ++ [(j, ω, bs)]
      let exitSchemas ← uniqExits.mapM fun (j, ω, bs) => do
        pure (j, ← mkLoopSchemaInfo extra eff ω typedBacks (some bs))
      let exitPack ← buildLoopExitPack normRec extra eff rRawTy kExitList kExits exitSchemas
      let semTy ← mkAppM ``LeanDev.LLBCSharp.SemEnv #[eff]
      let natSemTy ← mkAppM ``Prod #[mkConst ``Nat, semTy]
      let sumMapFn ← mkAppOptM ``Sum.map
        #[some invSchema.stateTy, some semTy, some exitPack.bTy, some natSemTy, some gFn, some exitPack.hFn]
      let bodyTarget ← mkAppM ``Sum #[invSchema.stateTy, exitPack.bTy]
      let bodyAd ← mkRetAdapter eff bodyTarget sumMapFn fun vExpr => do
        match_expr (← llbcWhnf extra vExpr) with
        | Sum.inl _ _ rhoE =>
          match_expr (← llbcWhnf extra rhoE) with
          | LeanDev.LLBCSharp.SemEnv.restrictToState _ _ rhoN =>
            let (aClean, pA) ← invSchema.extractStateAndProof extra rhoN (some normRec)
            let inlF ← withLocalDeclD `r semTy fun r => do
              mkLambdaFVars #[r] (← mkAppOptM ``Sum.inl #[some semTy, some natSemTy, some r])
            return (← mkAppOptM ``Sum.inl #[some invSchema.stateTy, some exitPack.bTy, some aClean],
              ← mkCongrArg inlF (← mkEqSymm pA))
          | _ => throwError "normalizeLoop: expected restrictToState at inl"
        | Sum.inr _ _ pExpr =>
          let (bClean, pB) ← exitPack.stripExit pExpr
          let inrF ← withLocalDeclD `r natSemTy fun r => do
            mkLambdaFVars #[r] (← mkAppOptM ``Sum.inr #[some semTy, some natSemTy, some r])
          return (← mkAppOptM ``Sum.inr #[some invSchema.stateTy, some exitPack.bTy, some bClean],
            ← mkCongrArg inrF pB)
        | _ => throwError "normalizeLoop: unexpected body leaf"
      let (bodyNat, hstep) ← withLocalDeclD `a invSchema.stateTy fun a => do
        let (bN, pB) ← normRec (some bodyAd) (rawBodyLam.beta #[a])
        let pStep ← mkEqTransFast pB (pRawLam.beta #[a])
        return (← mkLambdaFVars #[a] bN, ← mkLambdaFVars #[a] pStep)
      let baseE ← mkBaseE eff
      let iTreeTy ← mkAppM ``LeanDev.ITree.ITree #[baseE, rRawTy]
      let contTy ← mkArrow semTy iTreeTy
      let baseSub ← synthInstance (← mkAppM ``LeanDev.ITree.Subeffect #[mkConst ``LeanDev.ITree.BaseE [Level.zero], baseE])
      let dispFn ← withLocalDeclD `p natSemTy fun p => do
        let j ← mkAppM ``Prod.fst #[p]; let rho ← mkAppM ``Prod.snd #[p]
        let optK ← mkAppOptM ``GetElem?.getElem? #[none, none, none, none, none, some kExitList, some j]
        let motive ← withLocalDeclD `o (← inferType optK) fun o => mkLambdaFVars #[o] iTreeTy
        let panicE ← mkAppOptM ``LeanDev.ITree.ITree.ub #[some baseE, some baseSub, some rRawTy]
        let someF ← withLocalDeclD `k contTy fun k => mkLambdaFVars #[k] (mkApp k rho)
        mkLambdaFVars #[p] (← mkAppOptM ``Option.casesOn #[some contTy, some motive, some optK, some panicE, some someF])
      let pHom ← mkAppOptM ``LeanDev.LLBCSharp.buildLoopITree_hom
        #[some eff, some rRawTy, some invSchema.stateTy, some exitPack.bTy, some gFn, some exitPack.hFn,
          some bodyNat, some kBody, some kExitList, some hstep, some a₀]
      let buildF ← withLocalDeclD `r semTy fun r => do
        mkLambdaFVars #[r] (← mkAppOptM ``LeanDev.LLBCSharp.buildLoopITree
          #[some eff, some rRawTy, some kBody, some kExitList, some r])
      let pLoop ← mkEqTransFast (← mkCongrArgFast buildF pInit) pHom
      let loopTree ← mkAppM ``LeanDev.ITree.ITree.loop #[bodyNat, a₀]
      let (kPost, pPost) ← exitPack.mkPostCont ad? dispFn
      let clean ← mkAppM ``LeanDev.ITree.ITree.bind #[loopTree, kPost]
      let pBind ← match ad? with
        | none =>
          mkAppOptM ``LeanDev.LLBCSharp.itree_bind_congr #[none, none, none, some loopTree, some loopTree,
            some kPost, none, some (← mkEqRefl loopTree), some pPost]
        | some ad =>
          let pAssoc ← mkAppM ``LeanDev.ITree.bind_assoc #[loopTree, kPost, ad.wrapK]
          let pCongr ← mkAppOptM ``LeanDev.LLBCSharp.itree_bind_congr #[none, none, none, some loopTree, some loopTree,
            none, none, some (← mkEqRefl loopTree), some pPost]
          mkEqTransFast pAssoc pCongr
      let pCleanToOrig ← mkEqTransFast (← mkEqTransFast pBind (← mkEqSymm pLoop)) (← mkEqSymm pw)
      if typedBacks && (!invSchema.absInfos.isEmpty || exitSchemas.any (!·.2.absInfos.isEmpty)) then
        let outTy := match ad? with | some ad => ad.targetTy | none => rRawTy
        if let some (clean', pProj) ← projectLoopTypedBacks extra eff outTy invSchema exitSchemas a₀ bodyNat kPost then
          let pWrap ← match ad? with
            | none => mkEqSymm pProj
            | some ad =>
              let treeTy ← mkAppM ``LeanDev.ITree.ITree #[baseE, ad.targetTy]
              let bindF ← withLocalDeclD `t treeTy fun t => do
                mkLambdaFVars #[t] (← mkAppM ``LeanDev.ITree.ITree.bind #[t, ad.wrapK])
              mkCongrArgFast bindF (← mkEqSymm pProj)
          return some (clean', ← mkEqTransFast pWrap pCleanToOrig)
      return some (clean, pCleanToOrig)
    | _ => return none
  | _ => return none

private partial def dataTyNeedsSplit (extra : NameHashSet) (ty : Expr) : MetaM Bool := do
  let w ← stage1Whnf extra ty
  match_expr w with
  | LeanDev.LLBCSharp.DataTy.sum _ _ => return true
  | LeanDev.LLBCSharp.DataTy.pair _ _ => return true
  | _ => return false

private def loopNeedsTypedBacks (extra : NameHashSet) (w : Expr) : MetaM Bool := do
  match_expr w with
  | LeanDev.LLBCSharp.buildLoopITree _ _ _ _ rhoInit =>
    let rhoInit' ← llbcWhnf extra rhoInit
    match_expr rhoInit' with
    | LeanDev.LLBCSharp.SemEnv.restrictToState _ ωInv _ =>
      let absRaw ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.State.abs #[ωInv])
      let some rawAbsList ← whnfList? extra absRaw | return false
      for aExpr in rawAbsList do
        unless ← isStaticRegionAbsExpr extra aExpr do
          let inRaw ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.RegionAbs.loanMutDataTys #[aExpr])
          if let some inList ← whnfList? extra inRaw then
            if ← inList.anyM (dataTyNeedsSplit extra) then return true
          let outRaw ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.RegionAbs.borrowMutDataTys #[aExpr])
          if let some outList ← whnfList? extra outRaw then
            if ← outList.anyM (dataTyNeedsSplit extra) then return true
      return false
    | _ => return false
  | _ => return false

private def normalizeLoop (normRec : Option RetAdapter → Expr → MetaM (Expr × Expr))
    (extra : NameHashSet) (eff : Expr) (ad? : Option RetAdapter) (w pw : Expr) :
    MetaM (Option (Expr × Expr)) := do
  match_expr w with
  | LeanDev.LLBCSharp.buildLoopITree _ _ _ _ _ =>
    if ← loopNeedsTypedBacks extra w then
      normalizeLoopCore normRec extra eff ad? w pw true
    else
      try
        normalizeLoopCore normRec extra eff ad? w pw false
      catch _ =>
        normalizeLoopCore normRec extra eff ad? w pw true
  | _ => return none

private def mkBaseSignal (c : Name) (eff rTy : Expr) : MetaM Expr := do
  let sumE ← mkAppM ``LeanDev.ITree.SumE #[mkConst ``LeanDev.ITree.BaseE [Level.zero], eff]
  let baseSub ← synthInstance (← mkAppM ``LeanDev.ITree.Subeffect #[mkConst ``LeanDev.ITree.BaseE [Level.zero], sumE])
  mkAppOptM c #[some sumE, some baseSub, some rTy]

private def distributeBindCtrl? (u' k : Expr) : MetaM (Option (Expr × Expr)) := do
  let bind1 (nm : Name) (ty fn : Expr) : MetaM Expr :=
    withLocalDeclD nm ty fun x => do
      mkLambdaFVars #[x] (← mkAppMFast ``LeanDev.ITree.ITree.bind #[fn.beta #[x], k])
  let bind2 (nm₁ nm₂ : Name) (ty₁ ty₂ fn : Expr) : MetaM Expr :=
    withLocalDeclD nm₁ ty₁ fun x => withLocalDeclD nm₂ ty₂ fun y => do
      mkLambdaFVars #[x, y] (← mkAppMFast ``LeanDev.ITree.ITree.bind #[fn.beta #[x, y], k])
  let dvTy := mkConst ``LeanDev.LLBCSharp.DataVal
  let intTy := mkConst ``Int; let natTy := mkConst ``Nat
  let cidTy := mkConst ``LeanDev.LLBC.CellId
  let adtNameTy := mkConst ``LeanDev.LLBC.AdtName
  let mvTy := mkConst ``LeanDev.LLBC.ModelVal
  match_expr u' with
  | ite _ c inst t f =>
    let t' ← mkAppMFast ``LeanDev.ITree.ITree.bind #[t, k]; let f' ← mkAppMFast ``LeanDev.ITree.ITree.bind #[f, k]
    let rhs ← mkAppOptMFast ``ite #[none, some c, some inst, some t', some f']
    return some (rhs, ← mkAppOptMFast ``LeanDev.LLBCSharp.bind_ite_dist
      #[none, none, none, some c, some inst, some t, some f, some k])
  | dite _ c inst t f =>
    let tTy ← whnf (← inferType t); let fTy ← whnf (← inferType f)
    let t' ← withLocalDeclD `h tTy.bindingDomain! fun h => do mkLambdaFVars #[h] (← mkAppMFast ``LeanDev.ITree.ITree.bind #[t.beta #[h], k])
    let f' ← withLocalDeclD `h fTy.bindingDomain! fun h => do mkLambdaFVars #[h] (← mkAppMFast ``LeanDev.ITree.ITree.bind #[f.beta #[h], k])
    let rhs ← mkAppOptMFast ``dite #[none, some c, some inst, some t', some f']
    return some (rhs, ← mkAppOptMFast ``LeanDev.LLBCSharp.bind_dite_dist
      #[none, none, none, some c, some inst, some t, some f, some k])
  | cond _ c t f =>
    let rhs ← mkAppMFast ``cond #[c, ← mkAppMFast ``LeanDev.ITree.ITree.bind #[t, k], ← mkAppMFast ``LeanDev.ITree.ITree.bind #[f, k]]
    return some (rhs, ← mkAppMFast ``LeanDev.LLBCSharp.bind_cond_dist #[c, t, f, k])
  | LeanDev.LLBCSharp.matchBoolDataVal _ dv t f u =>
    let t' ← mkAppMFast ``LeanDev.ITree.ITree.bind #[t, k]
    let f' ← mkAppMFast ``LeanDev.ITree.ITree.bind #[f, k]
    let u₀ ← mkAppMFast ``LeanDev.ITree.ITree.bind #[u, k]
    let rhs ← mkAppMFast ``LeanDev.LLBCSharp.matchBoolDataVal #[dv, t', f', u₀]
    return some (rhs, ← mkAppMFast ``LeanDev.LLBCSharp.bind_matchBoolDataVal #[dv, t, f, u, k])
  | LeanDev.LLBCSharp.matchSumDataVal _ dv fl fr u =>
    let fl' ← bind1 `a dvTy fl; let fr' ← bind1 `b dvTy fr
    let u₀ ← mkAppMFast ``LeanDev.ITree.ITree.bind #[u, k]
    let rhs ← mkAppMFast ``LeanDev.LLBCSharp.matchSumDataVal #[dv, fl', fr', u₀]
    return some (rhs, ← mkAppMFast ``LeanDev.LLBCSharp.bind_matchSumDataVal #[dv, fl, fr, u, k])
  | LeanDev.LLBCSharp.matchLitCases _ l bF bT fInt u =>
    let bF' ← mkAppMFast ``LeanDev.ITree.ITree.bind #[bF, k]
    let bT' ← mkAppMFast ``LeanDev.ITree.ITree.bind #[bT, k]
    let fInt' ← bind1 `n intTy fInt
    let u₀ ← mkAppMFast ``LeanDev.ITree.ITree.bind #[u, k]
    let rhs ← mkAppMFast ``LeanDev.LLBCSharp.matchLitCases #[l, bF', bT', fInt', u₀]
    return some (rhs, ← mkAppMFast ``LeanDev.LLBCSharp.bind_matchLitCases #[l, bF, bT, fInt, u, k])
  | LeanDev.LLBCSharp.matchDataValCases _ dv onLit onPair onInl onInr onPtr onCell onAdt =>
    let onLit' ← bind1 `l (mkConst ``LeanDev.LLBC.Lit) onLit
    let onPair' ← bind2 `a `b dvTy dvTy onPair
    let onInl' ← bind1 `a dvTy onInl; let onInr' ← bind1 `b dvTy onInr
    let onPtr' ← bind2 `bi `off natTy natTy onPtr
    let onCell' ← bind1 `cid cidTy onCell
    let onAdt' ← bind2 `name `mv adtNameTy mvTy onAdt
    let rhs ← mkAppMFast ``LeanDev.LLBCSharp.matchDataValCases #[dv, onLit', onPair', onInl', onInr', onPtr', onCell', onAdt']
    return some (rhs, ← mkAppMFast ``LeanDev.LLBCSharp.bind_matchDataValCases #[dv, onLit, onPair, onInl, onInr, onPtr, onCell, onAdt, k])
  | _ =>
    if let some (c, f, t) := asBoolCases? u' then
      let f' ← mkAppMFast ``LeanDev.ITree.ITree.bind #[f, k]; let t' ← mkAppMFast ``LeanDev.ITree.ITree.bind #[t, k]
      let m ← withLocalDeclD `b (mkConst ``Bool) fun b => do mkLambdaFVars #[b] (← inferType f')
      let rhs ← mkAppOptMFast ``Bool.casesOn #[some m, some c, some f', some t']
      return some (rhs, ← mkAppMFast ``LeanDev.LLBCSharp.bind_bool_casesOn #[c, f, t, k])
    else if let some (x, fl, fr) := asSumCases? u' then
      let (aTy, bTy) ← match_expr (← whnf (← inferType x)) with
        | Sum α β => pure (α, β) | _ => throwError "distributeBindCtrl?: Sum expected"
      let fl' ← withLocalDeclD `a aTy fun a => do mkLambdaFVars #[a] (← mkAppMFast ``LeanDev.ITree.ITree.bind #[fl.beta #[a], k])
      let fr' ← withLocalDeclD `b bTy fun b => do mkLambdaFVars #[b] (← mkAppMFast ``LeanDev.ITree.ITree.bind #[fr.beta #[b], k])
      let outTy ← withLocalDeclD `a aTy fun a => inferType (fl'.beta #[a])
      let m ← withLocalDeclD `s (← whnf (← inferType x)) fun s => mkLambdaFVars #[s] outTy
      let rhs ← mkAppOptMFast ``Sum.casesOn #[some aTy, some bTy, some m, some x, some fl', some fr']
      return some (rhs, ← mkAppMFast ``LeanDev.LLBCSharp.bind_sum_casesOn #[x, fl, fr, k])
    else if let some (x, g) := asProdCases? u' then
      let (aTy, bTy) ← match_expr (← whnf (← inferType x)) with
        | Prod α β => pure (α, β) | _ => throwError "distributeBindCtrl?: Prod expected"
      let g' ← withLocalDeclD `a aTy fun a => withLocalDeclD `b bTy fun b => do
        mkLambdaFVars #[a, b] (← mkAppMFast ``LeanDev.ITree.ITree.bind #[g.beta #[a, b], k])
      let outTy ← withLocalDeclD `a aTy fun a => withLocalDeclD `b bTy fun b => inferType (g'.beta #[a, b])
      let m ← withLocalDeclD `p (← whnf (← inferType x)) fun p => mkLambdaFVars #[p] outTy
      let rhs ← mkAppOptMFast ``Prod.casesOn #[some aTy, some bTy, some m, some x, some g']
      return some (rhs, ← mkAppMFast ``LeanDev.LLBCSharp.bind_prod_casesOn #[x, g, k])
    else if let some (α, scrut, fn, fs) ← asOptionCasesParts? u' then
      let fn' ← mkAppMFast ``LeanDev.ITree.ITree.bind #[fn, k]
      let fs' ← bind1 `a α fs
      let outTy ← inferType fn'
      let m ← withLocalDeclD `o (← inferType scrut) fun o => mkLambdaFVars #[o] outTy
      let rhs ← mkAppOptMFast ``Option.casesOn #[some α, some m, some scrut, some fn', some fs']
      return some (rhs, ← mkAppMFast ``LeanDev.LLBCSharp.bind_option_casesOn #[scrut, fn, fs, k])
    else return none

private partial def mkWrapBackTupleNestedClean (extra : NameHashSet) (eff fdG paramsExpr retTyExpr : Expr) :
    List Expr → Expr → MetaM (Expr × Expr)
  | [], sndExpr => do
    let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
    let nilBc ← mkAppOptM ``List.nil #[some bcTy]
    let regNil ← mkListLit (mkConst ``LeanDev.LLBCSharp.RegionVar) []
    let lhs ← mkAppM ``LeanDev.LLBCSharp.wrapBackTupleNested #[fdG, regNil, sndExpr]
    return (nilBc, ← mkDefEqProof lhs nilBc)
  | [r], sndExpr => do
    let isInnerExpr ← mkAppM ``LeanDev.LLBCSharp.isNestedInnerRegion #[paramsExpr, retTyExpr, r]
    let isInnerB ← stage1Whnf extra isInnerExpr
    let pipeIn ← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeInDataTysAt #[fdG, r]
    let pipeOut ← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeOutDataTysAt #[fdG, r]
    let mainIn ← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainInDataTysAt #[fdG, r]
    let mainOut ← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainOutDataTysAt #[fdG, r]
    if isInnerB.isAppOf ``Bool.true then
      let bp ← mkAppM ``Prod.fst #[sndExpr]
      let bm ← mkAppM ``Prod.snd #[sndExpr]
      let b0 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some pipeIn, some pipeOut, some bp]
      let b1 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some mainIn, some mainOut, some bm]
      let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
      let rhs ← mkListExpr bcTy [b0, b1]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackTupleNested_single_inner
        #[some eff, some fdG, some r, some (← mkEqRefl isInnerExpr), some sndExpr,
          some bp, some bm, some (← mkAppOptM ``HEq.refl #[none, some sndExpr]),
          some b0, some b1, some (← mkEqRefl b0), some (← mkEqRefl b1)]
      return (rhs, pf)
    else
      let mbIn ← mkAppM ``LeanDev.LLBCSharp.Ty.mutBorrowDataTysAt #[r, retTyExpr]
      let mbOut ← mkAppM ``LeanDev.LLBCSharp.FunDecl.outerBackOutDataTysAt #[fdG, r]
      let b0 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some mbIn, some mbOut, some sndExpr]
      let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
      let rhs ← mkListExpr bcTy [b0]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackTupleNested_single_outer
        #[some eff, some fdG, some r, some (← mkEqRefl isInnerExpr), some sndExpr,
          some sndExpr, some (← mkAppOptM ``HEq.refl #[none, some sndExpr]),
          some b0, some (← mkEqRefl b0)]
      return (rhs, pf)
  | r :: r₁ :: rs, sndExpr => do
    let isInnerExpr ← mkAppM ``LeanDev.LLBCSharp.isNestedInnerRegion #[paramsExpr, retTyExpr, r]
    let isInnerB ← stage1Whnf extra isInnerExpr
    let btl ← mkAppM ``Prod.snd #[sndExpr]
    let (btlRaw, pTl) ← mkWrapBackTupleNestedClean extra eff fdG paramsExpr retTyExpr (r₁ :: rs) btl
    let rsTailExpr ← mkListLit (mkConst ``LeanDev.LLBCSharp.RegionVar) rs
    if isInnerB.isAppOf ``Bool.true then
      let hd ← mkAppM ``Prod.fst #[sndExpr]
      let bp ← mkAppM ``Prod.fst #[hd]
      let bm ← mkAppM ``Prod.snd #[hd]
      let pipeIn ← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeInDataTysAt #[fdG, r]
      let pipeOut ← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeOutDataTysAt #[fdG, r]
      let mainIn ← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainInDataTysAt #[fdG, r]
      let mainOut ← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainOutDataTysAt #[fdG, r]
      let b0 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some pipeIn, some pipeOut, some bp]
      let b1 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some mainIn, some mainOut, some bm]
      let rhs ← mkAppM ``List.cons #[b0, ← mkAppM ``List.cons #[b1, btlRaw]]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackTupleNested_cons_inner
        #[some eff, some fdG, some r, some r₁, some rsTailExpr, some (← mkEqRefl isInnerExpr),
          some sndExpr, some bp, some bm, some btl,
          some (← mkAppOptM ``HEq.refl #[none, some sndExpr]),
          some b0, some b1, some btlRaw, some (← mkEqRefl b0), some (← mkEqRefl b1), some pTl]
      return (rhs, pf)
    else
      let bm ← mkAppM ``Prod.fst #[sndExpr]
      let mbIn ← mkAppM ``LeanDev.LLBCSharp.Ty.mutBorrowDataTysAt #[r, retTyExpr]
      let mbOut ← mkAppM ``LeanDev.LLBCSharp.FunDecl.outerBackOutDataTysAt #[fdG, r]
      let b0 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some mbIn, some mbOut, some bm]
      let rhs ← mkAppM ``List.cons #[b0, btlRaw]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackTupleNested_cons_outer
        #[some eff, some fdG, some r, some r₁, some rsTailExpr, some (← mkEqRefl isInnerExpr),
          some sndExpr, some bm, some btl,
          some (← mkAppOptM ``HEq.refl #[none, some sndExpr]),
          some b0, some btlRaw, some (← mkEqRefl b0), some pTl]
      return (rhs, pf)

private partial def mkWrapBackTupleDagClean (extra : NameHashSet) (eff fdG nestedDagExpr : Expr) :
    List Expr → Expr → MetaM (Expr × Expr)
  | [], sndExpr => do
    let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
    let nilBc ← mkAppOptM ``List.nil #[some bcTy]
    let regNil ← mkListLit (mkConst ``LeanDev.LLBCSharp.RegionVar) []
    let lhs ← mkAppM ``LeanDev.LLBCSharp.wrapBackTupleDag #[fdG, regNil, sndExpr]
    return (nilBc, ← mkDefEqProof lhs nilBc)
  | [r], sndExpr => do
    let isInnerExpr ← mkAppM ``List.contains #[nestedDagExpr, r]
    let isInnerB ← stage1Whnf extra isInnerExpr
    let mainIn ← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainInDataTysDagAt #[fdG, r]
    let mainOut ← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainOutDataTysDagAt #[fdG, r]
    if isInnerB.isAppOf ``Bool.true then
      let pipeIn ← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeInDataTysDagAt #[fdG, r]
      let pipeOut ← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeOutDataTysDagAt #[fdG, r]
      let bp ← mkAppM ``Prod.fst #[sndExpr]
      let bm ← mkAppM ``Prod.snd #[sndExpr]
      let b0 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some pipeIn, some pipeOut, some bp]
      let b1 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some mainIn, some mainOut, some bm]
      let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
      let rhs ← mkListExpr bcTy [b0, b1]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackTupleDag_single_inner
        #[some eff, some fdG, some r, some (← mkEqRefl isInnerExpr), some sndExpr,
          some bp, some bm, some (← mkAppOptM ``HEq.refl #[none, some sndExpr]),
          some b0, some b1, some (← mkEqRefl b0), some (← mkEqRefl b1)]
      return (rhs, pf)
    else
      let b0 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some mainIn, some mainOut, some sndExpr]
      let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
      let rhs ← mkListExpr bcTy [b0]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackTupleDag_single_outer
        #[some eff, some fdG, some r, some (← mkEqRefl isInnerExpr), some sndExpr,
          some sndExpr, some (← mkAppOptM ``HEq.refl #[none, some sndExpr]),
          some b0, some (← mkEqRefl b0)]
      return (rhs, pf)
  | r :: r₁ :: rs, sndExpr => do
    let isInnerExpr ← mkAppM ``List.contains #[nestedDagExpr, r]
    let isInnerB ← stage1Whnf extra isInnerExpr
    let btl ← mkAppM ``Prod.snd #[sndExpr]
    let (btlRaw, pTl) ← mkWrapBackTupleDagClean extra eff fdG nestedDagExpr (r₁ :: rs) btl
    let rsTailExpr ← mkListLit (mkConst ``LeanDev.LLBCSharp.RegionVar) rs
    let mainIn ← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainInDataTysDagAt #[fdG, r]
    let mainOut ← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainOutDataTysDagAt #[fdG, r]
    if isInnerB.isAppOf ``Bool.true then
      let hd ← mkAppM ``Prod.fst #[sndExpr]
      let bp ← mkAppM ``Prod.fst #[hd]
      let bm ← mkAppM ``Prod.snd #[hd]
      let pipeIn ← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeInDataTysDagAt #[fdG, r]
      let pipeOut ← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeOutDataTysDagAt #[fdG, r]
      let b0 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some pipeIn, some pipeOut, some bp]
      let b1 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some mainIn, some mainOut, some bm]
      let rhs ← mkAppM ``List.cons #[b0, ← mkAppM ``List.cons #[b1, btlRaw]]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackTupleDag_cons_inner
        #[some eff, some fdG, some r, some r₁, some rsTailExpr, some (← mkEqRefl isInnerExpr),
          some sndExpr, some bp, some bm, some btl,
          some (← mkAppOptM ``HEq.refl #[none, some sndExpr]),
          some b0, some b1, some btlRaw, some (← mkEqRefl b0), some (← mkEqRefl b1), some pTl]
      return (rhs, pf)
    else
      let bm ← mkAppM ``Prod.fst #[sndExpr]
      let b0 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some mainIn, some mainOut, some bm]
      let rhs ← mkAppM ``List.cons #[b0, btlRaw]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackTupleDag_cons_outer
        #[some eff, some fdG, some r, some r₁, some rsTailExpr, some (← mkEqRefl isInnerExpr),
          some sndExpr, some bm, some btl,
          some (← mkAppOptM ``HEq.refl #[none, some sndExpr]),
          some b0, some btlRaw, some (← mkEqRefl b0), some pTl]
      return (rhs, pf)

private inductive FnTier
  | tier1 | tier2 | tier3
  deriving BEq, Inhabited

private def mkDeepPred (ty : Expr) : MetaM Expr := do
  let inst ← synthInstance (← mkAppM ``LeanDev.LLBCSharp.HasDeepNoUnwind #[ty])
  mkAppOptM ``LeanDev.LLBCSharp.HasDeepNoUnwind.deepNoUnwind #[some ty, some inst]

private partial def proveDeepNoUnwind? (eff : Expr) (ctx : List (FVarId × Expr))
    (e : Expr) (depth : Nat := 0) : MetaM (Option Expr) := do
  if depth > 2048 then return none
  let e := e.consumeMData
  let ty ← inferType e
  if (← getLevel ty) != .succ .zero then return none
  let some inst ← synthInstance? (← mkAppM ``LeanDev.LLBCSharp.HasDeepNoUnwind #[ty])
    | return none
  if let some pureInst ← synthInstance?
      (← mkAppOptM ``LeanDev.LLBCSharp.PureDeepNoUnwind #[some ty, some inst]) then
    return some (← mkAppOptM ``LeanDev.LLBCSharp.PureDeepNoUnwind.all_deep
      #[some ty, some inst, some pureInst, some e])
  let go (x : Expr) := proveDeepNoUnwind? eff ctx x (depth + 1)
  if e.isHeadBetaTarget then
    let some p ← go e.headBeta | return none
    let goalTy := mkApp (mkApp2 (mkConst ``LeanDev.LLBCSharp.HasDeepNoUnwind.deepNoUnwind) ty inst) e
    return some (mkApp2 (mkConst ``id [Level.zero]) goalTy p)
  match e with
  | .fvar fid => return (ctx.find? (·.1 == fid)).map Prod.snd
  | .const cName _ =>
    let thmName := cName.appendAfter "_noUnwind"
    if (← getEnv).contains thmName then return some (mkConst thmName)
    if let some unfolded ← unfoldDefOrMatcher? e then
      if let some pUnf ← go unfolded.headBeta then
        let goalTy := mkApp (mkApp2 (mkConst ``LeanDev.LLBCSharp.HasDeepNoUnwind.deepNoUnwind) ty inst) e
        return some (mkApp2 (mkConst ``id [Level.zero]) goalTy pUnf)
    return none
  | .proj ``Prod 0 inner =>
    let some p ← go inner | return none
    return some (← mkAppM ``LeanDev.LLBCSharp.deepNoUnwind_fst #[p])
  | .proj ``Prod 1 inner =>
    let some p ← go inner | return none
    return some (← mkAppM ``LeanDev.LLBCSharp.deepNoUnwind_snd #[p])
  | .lam nm dom body bi =>
    if (← getLevel dom) != .succ .zero || !(← whnf ty).isArrow then return none
    withLocalDecl nm bi dom fun x => do
      let some pBody ← go (body.instantiate1 x) | return none
      let pLam ← mkLambdaFVars #[x] pBody
      try
        return some (← mkAppOptM ``LeanDev.LLBCSharp.deepNoUnwind_lam
          #[some dom, none, none, some e, some pLam])
      catch _ =>
        return none
  | .letE _ _ v b _ =>
    let some p ← go (b.instantiate1 v) | return none
    let goalTy := mkApp (mkApp2 (mkConst ``LeanDev.LLBCSharp.HasDeepNoUnwind.deepNoUnwind) ty inst) e
    return some (mkApp2 (mkConst ``id [Level.zero]) goalTy p)
  | _ =>
    if e.isAppOfArity ``Prod.fst 3 then
      let some p ← go e.appArg! | return none
      return some (← mkAppM ``LeanDev.LLBCSharp.deepNoUnwind_fst #[p])
    if e.isAppOfArity ``Prod.snd 3 then
      let some p ← go e.appArg! | return none
      return some (← mkAppM ``LeanDev.LLBCSharp.deepNoUnwind_snd #[p])
    match_expr e with
    | Prod.mk _ _ a b =>
      let some pa ← go a | return none
      let some pb ← go b | return none
      return some (← mkAppM ``LeanDev.LLBCSharp.deepNoUnwind_pair #[pa, pb])
    | Sum.inl aTy bTy a =>
      let some pa ← go a | return none
      return some (← mkAppOptM ``LeanDev.LLBCSharp.deepNoUnwind_inl
        #[some aTy, some bTy, none, none, some a, some pa])
    | Sum.inr aTy bTy b =>
      let some pb ← go b | return none
      return some (← mkAppOptM ``LeanDev.LLBCSharp.deepNoUnwind_inr
        #[some aTy, some bTy, none, none, some b, some pb])
    | Option.none aTy =>
      return some (← mkAppOptM ``LeanDev.LLBCSharp.deepNoUnwind_none #[some aTy, none])
    | Option.some _ a =>
      let some pa ← go a | return none
      return some (← mkAppM ``LeanDev.LLBCSharp.deepNoUnwind_some #[pa])
    | Empty.elim α em =>
      return some (← mkAppOptM ``LeanDev.LLBCSharp.deepNoUnwind_empty #[some α, some inst, some em])
    | LeanDev.ITree.ITree.unwind _ _ _ => return none
    | LeanDev.ITree.ITree.ret _ rTy r =>
      let some pr ← go r | return none
      return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindWith_ret
        #[some eff, some rTy, some (← mkDeepPred rTy), some r, some pr])
    | LeanDev.ITree.ITree.ub _ _ rTy =>
      return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindWith_ub
        #[some eff, some rTy, some (← mkDeepPred rTy)])
    | LeanDev.ITree.ITree.abort _ _ rTy =>
      return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindWith_abort
        #[some eff, some rTy, some (← mkDeepPred rTy)])
    | LeanDev.ITree.ITree.later _ rTy u =>
      let some pu ← go u | return none
      return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindWith_later
        #[some eff, some rTy, some (← mkDeepPred rTy), some u, some pu])
    | LeanDev.ITree.ITree.catchUnwind _ rTy u =>
      let sumTy ← mkAppM ``Sum #[rTy, mkConst ``PUnit [Level.one]]
      let pFn ← mkDeepPred sumTy
      let hP? ← withLocalDeclD `s sumTy fun s => do
        (← go s).mapM (mkLambdaFVars #[s])
      let some hP := hP? | return none
      return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindWith_catchUnwind
        #[some eff, some rTy, some u, some pFn, some hP])
    | LeanDev.ITree.ITree.trigger e₁ _ _ i =>
      let some subE ← synthInstance? (← mkAppM ``LeanDev.ITree.Subeffect #[e₁, eff]) | return none
      let outTy ← getITreeRetTy e
      let pFn ← mkDeepPred outTy
      let hP? ← withLocalDeclD `o outTy fun o => do
        (← go o).mapM (mkLambdaFVars #[o])
      let some hP := hP? | return none
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.noUnwindWith_trigger_inr
        #[some e₁, some eff, some subE, some i, some pFn, some hP]
      let goalTy := mkApp (mkApp2 (mkConst ``LeanDev.LLBCSharp.HasDeepNoUnwind.deepNoUnwind) ty inst) e
      return some (mkApp2 (mkConst ``id [Level.zero]) goalTy pf)
    | LeanDev.ITree.ITree.bind _ aTy bTy u k =>
      let some pu ← go u | return none
      let paFn ← mkDeepPred aTy; let pbFn ← mkDeepPred bTy
      let hk? ← withLocalDeclD `a aTy fun a => withLocalDeclD `ha (mkApp paFn a) fun ha => do
        let some pk ← proveDeepNoUnwind? eff ((a.fvarId!, ha) :: ctx) (k.beta #[a]) (depth + 1)
          | return none
        return some (← mkLambdaFVars #[a, ha] pk)
      let some hk := hk? | return none
      return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindWith_bind
        #[some eff, some aTy, some bTy, some paFn, some pbFn, some u, some k, some pu, some hk])
    | LeanDev.ITree.ITree.loop _ aTy bTy body a₀ =>
      let some pa₀ ← go a₀ | return none
      let paFn ← mkDeepPred aTy
      let hbody? ← withLocalDeclD `a aTy fun a => withLocalDeclD `ha (mkApp paFn a) fun ha => do
        let some pb ← proveDeepNoUnwind? eff ((a.fvarId!, ha) :: ctx) (body.beta #[a]) (depth + 1)
          | return none
        return some (← mkLambdaFVars #[a, ha] pb)
      let some hbody := hbody? | return none
      return some (← mkAppOptM ``LeanDev.LLBCSharp.deepNoUnwind_loop
        #[some eff, some aTy, some bTy, none, none, some body, some a₀, some pa₀, some hbody])
    | ite _ c dInst t f =>
      let some pt ← go t | return none
      let some pf ← go f | return none
      return some (← mkAppOptM ``LeanDev.LLBCSharp.deepNoUnwind_ite
        #[some ty, some inst, some c, some dInst, some t, some f, some pt, some pf])
    | dite _ c dInst t f =>
      let tTy ← whnf (← inferType t); let fTy ← whnf (← inferType f)
      let pt? ← withLocalDeclD `h tTy.bindingDomain! fun h => do (← go (t.beta #[h])).mapM (mkLambdaFVars #[h])
      let pf? ← withLocalDeclD `h fTy.bindingDomain! fun h => do (← go (f.beta #[h])).mapM (mkLambdaFVars #[h])
      let (some pt, some pf) := (pt?, pf?) | return none
      return some (← mkAppOptM ``LeanDev.LLBCSharp.deepNoUnwind_dite
        #[some ty, some inst, some c, some dInst, some t, some f, some pt, some pf])
    | cond _ c t f =>
      let some pt ← go t | return none
      let some pf ← go f | return none
      return some (← mkAppOptM ``LeanDev.LLBCSharp.deepNoUnwind_cond
        #[some ty, some inst, some c, some t, some f, some pt, some pf])
    | LeanDev.LLBCSharp.matchBoolDataVal _ dv t f u =>
      let (some pt, some pf, some pu) := (← go t, ← go f, ← go u) | return none
      return some (← mkAppOptM ``LeanDev.LLBCSharp.deepNoUnwind_matchBoolDataVal
        #[some ty, some inst, some dv, some t, some f, some u, some pt, some pf, some pu])
    | LeanDev.LLBCSharp.matchSumDataVal _ dv fl fr u =>
      let dvTy := mkConst ``LeanDev.LLBCSharp.DataVal
      let pl? ← withLocalDeclD `a dvTy fun a => do (← go (fl.beta #[a])).mapM (mkLambdaFVars #[a])
      let pr? ← withLocalDeclD `b dvTy fun b => do (← go (fr.beta #[b])).mapM (mkLambdaFVars #[b])
      let (some pl, some pr, some pu) := (pl?, pr?, ← go u) | return none
      return some (← mkAppOptM ``LeanDev.LLBCSharp.deepNoUnwind_matchSumDataVal
        #[some ty, some inst, some dv, some fl, some fr, some u, some pl, some pr, some pu])
    | LeanDev.LLBCSharp.matchLitCases _ l bF bT fInt u =>
      let pi? ← withLocalDeclD `n (mkConst ``Int) fun n => do (← go (fInt.beta #[n])).mapM (mkLambdaFVars #[n])
      let (some pf, some pt, some pi, some pu) := (← go bF, ← go bT, pi?, ← go u) | return none
      return some (← mkAppOptM ``LeanDev.LLBCSharp.deepNoUnwind_matchLitCases
        #[some ty, some inst, some l, some bF, some bT, some fInt, some u, some pf, some pt, some pi, some pu])
    | _ =>
      if let some (dv, onLit, onPair, onInl, onInr, onPtr, onCell, onAdt) ← asDataValCasesParts? e then
        let dvTy := mkConst ``LeanDev.LLBCSharp.DataVal; let natTy := mkConst ``Nat
        let go1 (nm : Name) (d : Expr) (fn : Expr) := withLocalDeclD nm d fun x => do
          (← go (fn.beta #[x])).mapM (mkLambdaFVars #[x])
        let go2 (n1 n2 : Name) (d1 d2 : Expr) (fn : Expr) :=
          withLocalDeclD n1 d1 fun x => withLocalDeclD n2 d2 fun y => do
            (← go (fn.beta #[x, y])).mapM (mkLambdaFVars #[x, y])
        let (some pl, some pp, some pi, some pr, some pu, some pc, some pa) :=
            (← go1 `l (mkConst ``LeanDev.LLBC.Lit) onLit, ← go2 `a `b dvTy dvTy onPair,
             ← go1 `a dvTy onInl, ← go1 `b dvTy onInr, ← go2 `bi `off natTy natTy onPtr,
             ← go1 `cid (mkConst ``LeanDev.LLBC.CellId) onCell,
             ← go2 `nm `mv (mkConst ``LeanDev.LLBC.AdtName) (mkConst ``LeanDev.LLBC.ModelVal) onAdt)
          | return none
        let pf ← mkAppOptM ``LeanDev.LLBCSharp.deepNoUnwind_matchDataValCases
          #[some ty, some inst, some dv, some onLit, some onPair, some onInl, some onInr,
            some onPtr, some onCell, some onAdt, some pl, some pp, some pi, some pr, some pu, some pc, some pa]
        let goalTy := mkApp (mkApp2 (mkConst ``LeanDev.LLBCSharp.HasDeepNoUnwind.deepNoUnwind) ty inst) e
        return some (mkApp2 (mkConst ``id [Level.zero]) goalTy pf)
      if let some (c, f, t) := asBoolCases? e then
        let (some pf, some pt) := (← go f, ← go t) | return none
        return some (← mkAppOptM ``LeanDev.LLBCSharp.deepNoUnwind_bool_casesOn
          #[some ty, some inst, some c, some f, some t, some pf, some pt])
      if let some (x, fl, fr) := asSumCases? e then
        let some px ← go x | return none
        let (aTy, bTy) ← match_expr (← whnf (← inferType x)) with
          | Sum α β => pure (α, β) | _ => return none
        let paFn ← mkDeepPred aTy; let pbFn ← mkDeepPred bTy
        let pl? ← withLocalDeclD `a aTy fun a => withLocalDeclD `ha (mkApp paFn a) fun ha => do
          let some p ← proveDeepNoUnwind? eff ((a.fvarId!, ha) :: ctx) (fl.beta #[a]) (depth + 1) | return none
          return some (← mkLambdaFVars #[a, ha] p)
        let pr? ← withLocalDeclD `b bTy fun b => withLocalDeclD `hb (mkApp pbFn b) fun hb => do
          let some p ← proveDeepNoUnwind? eff ((b.fvarId!, hb) :: ctx) (fr.beta #[b]) (depth + 1) | return none
          return some (← mkLambdaFVars #[b, hb] p)
        let (some pl, some pr) := (pl?, pr?) | return none
        return some (← mkAppOptM ``LeanDev.LLBCSharp.deepNoUnwind_sum_casesOn
          #[some aTy, some bTy, some ty, none, none, some inst, some x, some px, some fl, some fr, some pl, some pr])
      if let some (x, g) := asProdCases? e then
        let some px ← go x | return none
        let (aTy, bTy) ← match_expr (← whnf (← inferType x)) with
          | Prod α β => pure (α, β) | _ => return none
        let paFn ← mkDeepPred aTy; let pbFn ← mkDeepPred bTy
        let pg? ← withLocalDeclD `a aTy fun a => withLocalDeclD `b bTy fun b =>
          withLocalDeclD `ha (mkApp paFn a) fun ha => withLocalDeclD `hb (mkApp pbFn b) fun hb => do
            let some p ← proveDeepNoUnwind? eff ((a.fvarId!, ha) :: (b.fvarId!, hb) :: ctx) (g.beta #[a, b]) (depth + 1)
              | return none
            return some (← mkLambdaFVars #[a, b, ha, hb] p)
        let some pg := pg? | return none
        return some (← mkAppOptM ``LeanDev.LLBCSharp.deepNoUnwind_prod_casesOn
          #[some aTy, some bTy, some ty, none, none, some inst, some x, some px, some g, some pg])
      if let some (aTy, scrut, fn, fs) ← asOptionCasesParts? e then
        let some px ← go scrut | return none
        let some pn ← go fn | return none
        let paFn ← mkDeepPred aTy
        let ps? ← withLocalDeclD `a aTy fun a => withLocalDeclD `ha (mkApp paFn a) fun ha => do
          let some p ← proveDeepNoUnwind? eff ((a.fvarId!, ha) :: ctx) (fs.beta #[a]) (depth + 1) | return none
          return some (← mkLambdaFVars #[a, ha] p)
        let some ps := ps? | return none
        return some (← mkAppOptM ``LeanDev.LLBCSharp.deepNoUnwind_option_casesOn
          #[some aTy, some ty, none, some inst, some scrut, some px, some fn, some fs, some pn, some ps])
      if let .app fn arg := e then
        let appHead := e.getAppFn
        let tryAppFn ← match appHead with
          | .const cName _ =>
            pure ((← getEnv).contains (cName.appendAfter "_noUnwind") ||
              cName == ``Prod.fst || cName == ``Prod.snd ||
              cName == ``ite || cName == ``dite || cName == ``cond ||
              cName == ``Bool.casesOn || cName == ``Bool.rec ||
              cName == ``Sum.casesOn || cName == ``Sum.rec ||
              cName == ``Prod.casesOn || cName == ``Prod.rec ||
              cName == ``Option.casesOn || cName == ``Option.rec ||
              cName == ``LeanDev.LLBC.DataVal.casesOn || cName == ``LeanDev.LLBC.DataVal.rec ||
              cName == ``Empty.elim ||
              cName == ``LeanDev.LLBCSharp.matchBoolDataVal ||
              cName == ``LeanDev.LLBCSharp.matchSumDataVal ||
              cName == ``LeanDev.LLBCSharp.matchLitCases ||
              cName == ``LeanDev.LLBCSharp.matchDataValCases)
          | _ => pure true
        if tryAppFn && (← whnf (← inferType fn)).isArrow then
          if let some pFn ← go fn then
            try
              return some (← mkAppM ``LeanDev.LLBCSharp.deepNoUnwind_app #[pFn, arg])
            catch _ =>
              pure ()
        if let .const cName _ := appHead then
          let isITreePrim :=
            cName == ``LeanDev.ITree.ITree.ret || cName == ``LeanDev.ITree.ITree.later ||
            cName == ``LeanDev.ITree.ITree.vis || cName == ``LeanDev.ITree.ITree.bind ||
            cName == ``LeanDev.ITree.ITree.unwind || cName == ``LeanDev.ITree.ITree.abort ||
            cName == ``LeanDev.ITree.ITree.ub || cName == ``LeanDev.ITree.ITree.catchUnwind ||
            cName == ``LeanDev.ITree.ITree.loop || cName == ``LeanDev.ITree.ITree.loopAux ||
            cName == ``LeanDev.ITree.ITree.mrec || cName == ``LeanDev.ITree.ITree.call ||
            cName == ``LeanDev.ITree.ITree.trigger || cName == ``LeanDev.ITree.ITree.translate
          if !isITreePrim then
            if let some unfolded ← unfoldDefOrMatcher? e then
              if let some pUnf ← go unfolded.headBeta then
                let goalTy := mkApp (mkApp2 (mkConst ``LeanDev.LLBCSharp.HasDeepNoUnwind.deepNoUnwind) ty inst) e
                return some (mkApp2 (mkConst ``id [Level.zero]) goalTy pUnf)
      return none

private partial def proveNoUnwindCallWith? (eff argsTy retTy : Expr)
    (ctx : List (FVarId × Expr)) (e : Expr) (depth : Nat := 0) : MetaM (Option Expr) := do
  if depth > 2048 then return none
  let e := if e.consumeMData.isHeadBetaTarget then e.consumeMData.headBeta else e.consumeMData
  let unitTy := mkConst ``Unit
  let argsFn ← withLocalDeclD `_ unitTy fun u => mkLambdaFVars #[u] argsTy
  let retFn ← withLocalDeclD `_ unitTy fun u => mkLambdaFVars #[u] retTy
  let qRet ← mkDeepPred retTy
  let qFn ← withLocalDeclD `_ unitTy fun u => mkLambdaFVars #[u] qRet
  let rTy ← getITreeRetTy e
  let pFn ← mkDeepPred rTy
  let go (x : Expr) := proveNoUnwindCallWith? eff argsTy retTy ctx x (depth + 1)
  if let .letE _ _ v b _ := e then
    let some p ← go (b.instantiate1 v) | return none
    let goalTy ← mkAppOptM ``LeanDev.LLBCSharp.ITree.NoUnwindCallWith
      #[some unitTy, some argsFn, some retFn, some eff, some qFn, some rTy, some pFn, some e]
    return some (mkApp2 (mkConst ``id [Level.zero]) goalTy p)
  match_expr e with
  | Empty.elim _ em =>
    let goalTy ← mkAppOptM ``LeanDev.LLBCSharp.ITree.NoUnwindCallWith
      #[some unitTy, some argsFn, some retFn, some eff, some qFn, some rTy, some pFn, some e]
    return some (← mkAppOptM ``Empty.elim #[some goalTy, some em])
  | LeanDev.ITree.ITree.unwind _ _ _ => return none
  | LeanDev.ITree.ITree.ret _ _ r =>
    let some pr ← proveDeepNoUnwind? eff ctx r (depth + 1) | return none
    return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindCallWith_ret
      #[some unitTy, some argsFn, some retFn, some eff, some qFn, some rTy, some pFn, some r, some pr])
  | LeanDev.ITree.ITree.ub _ _ _ =>
    return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindCallWith_ub
      #[some unitTy, some argsFn, some retFn, some eff, some qFn, some rTy, some pFn])
  | LeanDev.ITree.ITree.abort _ _ _ =>
    return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindCallWith_abort
      #[some unitTy, some argsFn, some retFn, some eff, some qFn, some rTy, some pFn])
  | LeanDev.ITree.ITree.later _ _ t =>
    let some pt ← go t | return none
    return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindCallWith_later
      #[some unitTy, some argsFn, some retFn, some eff, some qFn, some rTy, some pFn, some t, some pt])
  | LeanDev.ITree.ITree.call _ _ _ _ fn x =>
    return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindCallWith_call
      #[some unitTy, some argsFn, some retFn, some eff, some qFn, some fn, some x])
  | LeanDev.ITree.ITree.translate _ _ _ _ t =>
    let some pt ← proveDeepNoUnwind? eff ctx t (depth + 1) | return none
    return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindCallWith_translate_inr
      #[some unitTy, some argsFn, some retFn, some eff, some qFn, some rTy, some pFn, some t, some pt])
  | LeanDev.ITree.ITree.bind _ aTy _ u k =>
    let some pu ← go u | return none
    let paFn ← mkDeepPred aTy
    let hk? ← withLocalDeclD `a aTy fun a => withLocalDeclD `ha (mkApp paFn a) fun ha => do
      let some pk ← proveNoUnwindCallWith? eff argsTy retTy ((a.fvarId!, ha) :: ctx) (k.beta #[a]) (depth + 1)
        | return none
      return some (← mkLambdaFVars #[a, ha] pk)
    let some hk := hk? | return none
    return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindCallWith_bind
      #[some unitTy, some argsFn, some retFn, some eff, some qFn, some aTy, some rTy,
        some paFn, some pFn, some u, some k, some pu, some hk])
  | LeanDev.ITree.ITree.loop _ aTy bTy body a₀ =>
    let some pa₀ ← proveDeepNoUnwind? eff ctx a₀ (depth + 1) | return none
    let paFn ← mkDeepPred aTy
    let hbody? ← withLocalDeclD `a aTy fun a => withLocalDeclD `ha (mkApp paFn a) fun ha => do
      let some pb ← proveNoUnwindCallWith? eff argsTy retTy ((a.fvarId!, ha) :: ctx) (body.beta #[a]) (depth + 1)
        | return none
      return some (← mkLambdaFVars #[a, ha] pb)
    let some hbody := hbody? | return none
    return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindCallWith_loop_deep
      #[some unitTy, some argsFn, some retFn, some eff, some qFn, some aTy, some bTy,
        none, none, some body, some a₀, some pa₀, some hbody])
  | ite _ c dInst t f =>
    let (some pt, some pf) := (← go t, ← go f) | return none
    return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindCallWith_ite
      #[some unitTy, some argsFn, some retFn, some eff, some qFn, some rTy, some pFn,
        some c, some dInst, some t, some f, some pt, some pf])
  | dite _ c dInst t f =>
    let tTy ← whnf (← inferType t); let fTy ← whnf (← inferType f)
    let pt? ← withLocalDeclD `h tTy.bindingDomain! fun h => do (← go (t.beta #[h])).mapM (mkLambdaFVars #[h])
    let pf? ← withLocalDeclD `h fTy.bindingDomain! fun h => do (← go (f.beta #[h])).mapM (mkLambdaFVars #[h])
    let (some pt, some pf) := (pt?, pf?) | return none
    return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindCallWith_dite
      #[some unitTy, some argsFn, some retFn, some eff, some qFn, some rTy, some pFn,
        some c, some dInst, some t, some f, some pt, some pf])
  | cond _ c t f =>
    let (some pt, some pf) := (← go t, ← go f) | return none
    return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindCallWith_cond
      #[some unitTy, some argsFn, some retFn, some eff, some qFn, some rTy, some pFn,
        some c, some t, some f, some pt, some pf])
  | LeanDev.LLBCSharp.matchBoolDataVal _ dv t f u =>
    let (some pt, some pf, some pu) := (← go t, ← go f, ← go u) | return none
    return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindCallWith_matchBoolDataVal
      #[some unitTy, some argsFn, some retFn, some eff, some qFn, some rTy, some pFn,
        some dv, some t, some f, some u, some pt, some pf, some pu])
  | LeanDev.LLBCSharp.matchSumDataVal _ dv fl fr u =>
    let dvTy := mkConst ``LeanDev.LLBCSharp.DataVal
    let pl? ← withLocalDeclD `a dvTy fun a => do (← go (fl.beta #[a])).mapM (mkLambdaFVars #[a])
    let pr? ← withLocalDeclD `b dvTy fun b => do (← go (fr.beta #[b])).mapM (mkLambdaFVars #[b])
    let (some pl, some pr, some pu) := (pl?, pr?, ← go u) | return none
    return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindCallWith_matchSumDataVal
      #[some unitTy, some argsFn, some retFn, some eff, some qFn, some rTy, some pFn,
        some dv, some fl, some fr, some u, some pl, some pr, some pu])
  | LeanDev.LLBCSharp.matchLitCases _ l bF bT fInt u =>
    let pi? ← withLocalDeclD `n (mkConst ``Int) fun n => do (← go (fInt.beta #[n])).mapM (mkLambdaFVars #[n])
    let (some pf, some pt, some pi, some pu) := (← go bF, ← go bT, pi?, ← go u) | return none
    return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindCallWith_matchLitCases
      #[some unitTy, some argsFn, some retFn, some eff, some qFn, some rTy, some pFn,
        some l, some bF, some bT, some fInt, some u, some pf, some pt, some pi, some pu])
    | _ =>
      if let some (dv, onLit, onPair, onInl, onInr, onPtr, onCell, onAdt) ← asDataValCasesParts? e then
        let dvTy := mkConst ``LeanDev.LLBCSharp.DataVal; let natTy := mkConst ``Nat
        let go1 (nm : Name) (d : Expr) (fn : Expr) := withLocalDeclD nm d fun x => do
          (← go (fn.beta #[x])).mapM (mkLambdaFVars #[x])
        let go2 (n1 n2 : Name) (d1 d2 : Expr) (fn : Expr) :=
          withLocalDeclD n1 d1 fun x => withLocalDeclD n2 d2 fun y => do
            (← go (fn.beta #[x, y])).mapM (mkLambdaFVars #[x, y])
        let (some pl, some pp, some pi, some pr, some pu, some pc, some pa) :=
            (← go1 `l (mkConst ``LeanDev.LLBC.Lit) onLit, ← go2 `a `b dvTy dvTy onPair,
             ← go1 `a dvTy onInl, ← go1 `b dvTy onInr, ← go2 `bi `off natTy natTy onPtr,
             ← go1 `cid (mkConst ``LeanDev.LLBC.CellId) onCell,
             ← go2 `nm `mv (mkConst ``LeanDev.LLBC.AdtName) (mkConst ``LeanDev.LLBC.ModelVal) onAdt)
          | return none
        let pf ← mkAppOptM ``LeanDev.LLBCSharp.noUnwindCallWith_matchDataValCases
          #[some unitTy, some argsFn, some retFn, some eff, some qFn, some rTy, some pFn,
            some dv, some onLit, some onPair, some onInl, some onInr, some onPtr, some onCell, some onAdt,
            some pl, some pp, some pi, some pr, some pu, some pc, some pa]
        let goalTy ← mkAppOptM ``LeanDev.LLBCSharp.ITree.NoUnwindCallWith
          #[some unitTy, some argsFn, some retFn, some eff, some qFn, some rTy, some pFn, some e]
        return some (mkApp2 (mkConst ``id [Level.zero]) goalTy pf)
      if let some (c, f, t) := asBoolCases? e then
        let (some pf, some pt) := (← go f, ← go t) | return none
        return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindCallWith_bool_casesOn
          #[some unitTy, some argsFn, some retFn, some eff, some qFn, some rTy, some pFn,
            some c, some f, some t, some pf, some pt])
      if let some (x, fl, fr) := asSumCases? e then
        let some px ← proveDeepNoUnwind? eff ctx x (depth + 1) | return none
        let (aTy, bTy) ← match_expr (← whnf (← inferType x)) with
          | Sum α β => pure (α, β) | _ => return none
        let paFn ← mkDeepPred aTy; let pbFn ← mkDeepPred bTy
        let pl? ← withLocalDeclD `a aTy fun a => withLocalDeclD `ha (mkApp paFn a) fun ha => do
          let some p ← proveNoUnwindCallWith? eff argsTy retTy ((a.fvarId!, ha) :: ctx) (fl.beta #[a]) (depth + 1)
            | return none
          return some (← mkLambdaFVars #[a, ha] p)
        let pr? ← withLocalDeclD `b bTy fun b => withLocalDeclD `hb (mkApp pbFn b) fun hb => do
          let some p ← proveNoUnwindCallWith? eff argsTy retTy ((b.fvarId!, hb) :: ctx) (fr.beta #[b]) (depth + 1)
            | return none
          return some (← mkLambdaFVars #[b, hb] p)
        let (some pl, some pr) := (pl?, pr?) | return none
        return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindCallWith_sum_casesOn
          #[some unitTy, some argsFn, some retFn, some eff, some qFn, some aTy, some bTy, some rTy,
            some paFn, some pbFn, some pFn, some x, some px, some fl, some fr, some pl, some pr])
      if let some (x, g) := asProdCases? e then
        let some px ← proveDeepNoUnwind? eff ctx x (depth + 1) | return none
        let (aTy, bTy) ← match_expr (← whnf (← inferType x)) with
          | Prod α β => pure (α, β) | _ => return none
        let paFn ← mkDeepPred aTy; let pbFn ← mkDeepPred bTy
        let pg? ← withLocalDeclD `a aTy fun a => withLocalDeclD `b bTy fun b =>
          withLocalDeclD `ha (mkApp paFn a) fun ha => withLocalDeclD `hb (mkApp pbFn b) fun hb => do
            let some p ← proveNoUnwindCallWith? eff argsTy retTy
              ((a.fvarId!, ha) :: (b.fvarId!, hb) :: ctx) (g.beta #[a, b]) (depth + 1) | return none
            return some (← mkLambdaFVars #[a, b, ha, hb] p)
        let some pg := pg? | return none
        return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindCallWith_prod_casesOn
          #[some unitTy, some argsFn, some retFn, some eff, some qFn, some aTy, some bTy, some rTy,
            some paFn, some pbFn, some pFn, some x, some px, some g, some pg])
      if let some (aTy, scrut, fn, fs) ← asOptionCasesParts? e then
        let some px ← proveDeepNoUnwind? eff ctx scrut (depth + 1) | return none
        let some pn ← go fn | return none
        let paFn ← mkDeepPred aTy
        let ps? ← withLocalDeclD `a aTy fun a => withLocalDeclD `ha (mkApp paFn a) fun ha => do
          let some p ← proveNoUnwindCallWith? eff argsTy retTy ((a.fvarId!, ha) :: ctx) (fs.beta #[a]) (depth + 1)
            | return none
          return some (← mkLambdaFVars #[a, ha] p)
        let some ps := ps? | return none
        return some (← mkAppOptM ``LeanDev.LLBCSharp.noUnwindCallWith_option_casesOn
          #[some unitTy, some argsFn, some retFn, some eff, some qFn, some aTy, some rTy,
            some paFn, some pFn, some scrut, some px, some fn, some fs, some pn, some ps])
      if let .const cName _ := e.getAppFn then
        let isITreePrim :=
          cName == ``LeanDev.ITree.ITree.ret || cName == ``LeanDev.ITree.ITree.later ||
          cName == ``LeanDev.ITree.ITree.vis || cName == ``LeanDev.ITree.ITree.bind ||
          cName == ``LeanDev.ITree.ITree.unwind || cName == ``LeanDev.ITree.ITree.abort ||
          cName == ``LeanDev.ITree.ITree.ub || cName == ``LeanDev.ITree.ITree.catchUnwind ||
          cName == ``LeanDev.ITree.ITree.loop || cName == ``LeanDev.ITree.ITree.loopAux ||
          cName == ``LeanDev.ITree.ITree.mrec || cName == ``LeanDev.ITree.ITree.call ||
          cName == ``LeanDev.ITree.ITree.trigger || cName == ``LeanDev.ITree.ITree.translate
        if !isITreePrim then
          if let some unfolded ← unfoldDefOrMatcher? e then
            if let some pUnf ← go unfolded.headBeta then
              let goalTy ← mkAppOptM ``LeanDev.LLBCSharp.ITree.NoUnwindCallWith
                #[some unitTy, some argsFn, some retFn, some eff, some qFn, some rTy, some pFn, some e]
              return some (mkApp2 (mkConst ``id [Level.zero]) goalTy pUnf)
      return none

private partial def toUnwindTree (eff retTy : Expr) (ctx : List (FVarId × Expr))
    (tSum : Expr) : MetaM (Expr × Expr) := do
  let punitTy := mkConst ``PUnit [Level.one]
  let baseE ← mkBaseE eff
  let cleanTreeTy ← mkAppM ``LeanDev.ITree.ITree #[baseE, retTy]
  let catchFn ← mkAppOptM ``LeanDev.ITree.ITree.catchUnwind #[some eff, some retTy]
  let go := toUnwindTree eff retTy ctx
  let go1 (nm : Name) (ty fn : Expr) := withLocalDeclD nm ty fun x => do
    let (c, p) ← go (fn.beta #[x]); pure (← mkLambdaFVars #[x] c, ← mkLambdaFVars #[x] p)
  let go2 (n1 n2 : Name) (t1 t2 fn : Expr) :=
    withLocalDeclD n1 t1 fun x => withLocalDeclD n2 t2 fun y => do
      let (c, p) ← go (fn.beta #[x, y]); pure (← mkLambdaFVars #[x, y] c, ← mkLambdaFVars #[x, y] p)
  match_expr tSum with
  | Empty.elim _ em =>
    let clean ← mkAppOptM ``Empty.elim #[some cleanTreeTy, some em]
    let eqTy ← mkEq (mkApp catchFn clean) tSum
    let pf ← mkAppOptM ``Empty.elim #[some eqTy, some em]
    return (clean, pf)
  | LeanDev.ITree.ITree.ret _ _ v =>
    match_expr v with
    | Sum.inl _ _ r =>
      let clean ← mkBaseRet eff r
      let pf ← mkAppOptM ``LeanDev.ITree.catchUnwind_ret #[some eff, some retTy, some r]
      return (clean, pf)
    | Sum.inr _ _ _ =>
      let clean ← mkBaseSignal ``LeanDev.ITree.ITree.unwind eff retTy
      let pf0 ← mkAppOptM ``LeanDev.ITree.catchUnwind_unwind #[some eff, some retTy]
      let some (_, _, rhs0) := (← inferType pf0).eq? | return (clean, pf0)
      return (clean, ← mkEqTransFast pf0 (← mkDefEqProof rhs0 tSum))
    | _ =>
      let sumTy ← mkAppM ``Sum #[retTy, punitTy]
      let m ← withLocalDeclD `s sumTy fun s => mkLambdaFVars #[s] cleanTreeTy
      let fl ← withLocalDeclD `r retTy fun r => do mkLambdaFVars #[r] (← mkBaseRet eff r)
      let fr ← withLocalDeclD `u punitTy fun u => do
        mkLambdaFVars #[u] (← mkBaseSignal ``LeanDev.ITree.ITree.unwind eff retTy)
      let clean ← mkAppOptM ``Sum.casesOn #[some retTy, some punitTy, some m, some v, some fl, some fr]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.catchUnwind_ret_sum #[some eff, some retTy, some v]
      return (clean, pf)
  | LeanDev.ITree.ITree.abort _ _ _ =>
    return (← mkBaseSignal ``LeanDev.ITree.ITree.abort eff retTy,
      ← mkAppOptM ``LeanDev.ITree.catchUnwind_abort #[some eff, some retTy])
  | LeanDev.ITree.ITree.ub _ _ _ =>
    return (← mkBaseSignal ``LeanDev.ITree.ITree.ub eff retTy,
      ← mkAppOptM ``LeanDev.ITree.catchUnwind_ub #[some eff, some retTy])
  | LeanDev.ITree.ITree.later _ _ u =>
    let (uClean, pu) ← go u
    let clean ← mkAppM ``LeanDev.ITree.ITree.later #[uClean]
    let p₁ ← mkAppOptM ``LeanDev.ITree.catchUnwind_later #[some eff, some retTy, some uClean]
    let p₂ ← mkAppM ``LeanDev.LLBCSharp.itree_later_congr #[pu]
    return (clean, ← mkEqTransFast p₁ p₂)
  | ite _ c dInst t f =>
    let (t', pt) ← go t; let (f', pf) ← go f
    let clean ← mkAppOptM ``ite #[some cleanTreeTy, some c, some dInst, some t', some f']
    let p₁ ← mkAppOptM ``LeanDev.LLBCSharp.catchUnwind_ite_dist
      #[some eff, some retTy, some c, some dInst, some t', some f']
    let p₂ ← mkAppOptM ``LeanDev.LLBCSharp.ite_eq_congr
      #[none, some c, some dInst, none, none, none, none, some pt, some pf]
    return (clean, ← mkEqTransFast p₁ p₂)
  | dite _ c dInst t f =>
    let tTy ← whnf (← inferType t); let fTy ← whnf (← inferType f)
    let (t', pt) ← go1 `h tTy.bindingDomain! t; let (f', pf) ← go1 `h fTy.bindingDomain! f
    let clean ← mkAppOptM ``dite #[some cleanTreeTy, some c, some dInst, some t', some f']
    let p₁ ← mkAppOptM ``LeanDev.LLBCSharp.catchUnwind_dite_dist
      #[some eff, some retTy, some c, some dInst, some t', some f']
    let p₂ ← mkAppOptM ``LeanDev.LLBCSharp.dite_eq_congr
      #[none, some c, some dInst, none, none, none, none, some pt, some pf]
    return (clean, ← mkEqTransFast p₁ p₂)
  | cond _ c t f =>
    let (t', pt) ← go t; let (f', pf) ← go f
    let clean ← mkAppM ``cond #[c, t', f']
    let p₁ ← mkAppOptM ``LeanDev.LLBCSharp.catchUnwind_cond_dist #[some eff, some retTy, some c, some t', some f']
    let p₂ ← mkAppM ``LeanDev.LLBCSharp.cond_eq_congr #[c, pt, pf]
    return (clean, ← mkEqTransFast p₁ p₂)
  | LeanDev.LLBCSharp.matchBoolDataVal _ dv t f u =>
    let (t', pt) ← go t; let (f', pf) ← go f; let (u', pu) ← go u
    let clean ← mkAppM ``LeanDev.LLBCSharp.matchBoolDataVal #[dv, t', f', u']
    let p₁ ← mkAppM ``LeanDev.LLBCSharp.map_matchBoolDataVal #[catchFn, dv, t', f', u']
    let p₂ ← mkAppM ``LeanDev.LLBCSharp.matchBoolDataVal_eq_congr #[dv, pt, pf, pu]
    return (clean, ← mkEqTransFast p₁ p₂)
  | LeanDev.LLBCSharp.matchSumDataVal _ dv fl fr u =>
    let dvTy := mkConst ``LeanDev.LLBCSharp.DataVal
    let (fl', pl) ← go1 `a dvTy fl; let (fr', pr) ← go1 `b dvTy fr; let (u', pu) ← go u
    let clean ← mkAppM ``LeanDev.LLBCSharp.matchSumDataVal #[dv, fl', fr', u']
    let p₁ ← mkAppM ``LeanDev.LLBCSharp.map_matchSumDataVal #[catchFn, dv, fl', fr', u']
    let p₂ ← mkAppM ``LeanDev.LLBCSharp.matchSumDataVal_eq_congr #[dv, pl, pr, pu]
    return (clean, ← mkEqTransFast p₁ p₂)
  | LeanDev.LLBCSharp.matchLitCases _ l bF bT fInt u =>
    let (bF', pf) ← go bF; let (bT', pt) ← go bT
    let (fInt', pi) ← go1 `n (mkConst ``Int) fInt; let (u', pu) ← go u
    let clean ← mkAppM ``LeanDev.LLBCSharp.matchLitCases #[l, bF', bT', fInt', u']
    let p₁ ← mkAppM ``LeanDev.LLBCSharp.map_matchLitCases #[catchFn, l, bF', bT', fInt', u']
    let p₂ ← mkAppM ``LeanDev.LLBCSharp.matchLitCases_eq_congr #[l, pf, pt, pi, pu]
    return (clean, ← mkEqTransFast p₁ p₂)
  | LeanDev.LLBCSharp.matchDataValCases _ dv onLit onPair onInl onInr onPtr onCell onAdt =>
    let dvTy := mkConst ``LeanDev.LLBCSharp.DataVal; let natTy := mkConst ``Nat
    let (onLit', pl) ← go1 `l (mkConst ``LeanDev.LLBC.Lit) onLit
    let (onPair', pp) ← go2 `a `b dvTy dvTy onPair
    let (onInl', pi) ← go1 `a dvTy onInl; let (onInr', pr) ← go1 `b dvTy onInr
    let (onPtr', pu) ← go2 `bi `off natTy natTy onPtr
    let (onCell', pc) ← go1 `cid (mkConst ``LeanDev.LLBC.CellId) onCell
    let (onAdt', pa) ← go2 `nm `mv (mkConst ``LeanDev.LLBC.AdtName) (mkConst ``LeanDev.LLBC.ModelVal) onAdt
    let clean ← mkAppM ``LeanDev.LLBCSharp.matchDataValCases #[dv, onLit', onPair', onInl', onInr', onPtr', onCell', onAdt']
    let p₁ ← mkAppM ``LeanDev.LLBCSharp.map_matchDataValCases #[catchFn, dv, onLit', onPair', onInl', onInr', onPtr', onCell', onAdt']
    let p₂ ← mkAppM ``LeanDev.LLBCSharp.matchDataValCases_eq_congr #[dv, pl, pp, pi, pr, pu, pc, pa]
    return (clean, ← mkEqTransFast p₁ p₂)
  | LeanDev.ITree.ITree.bind _ _ _ u kSum =>
    match_expr u with
    | LeanDev.ITree.ITree.catchUnwind _ aTy u₀ =>
      let isPassthruInr ← withLocalDeclD `pu punitTy fun pu => do
        let inrArg ← mkAppOptM ``Sum.inr #[some aTy, some punitTy, some pu]
        let rhs ← whnfCore (kSum.beta #[inrArg])
        match_expr rhs with
        | LeanDev.ITree.ITree.ret _ _ v =>
          match_expr v with
          | Sum.inr _ _ _ => return true
          | _ => return false
        | _ => return false
      if isPassthruInr then
        let hkInr ← withLocalDeclD `pu punitTy fun pu => do
          let inrArg ← mkAppOptM ``Sum.inr #[some aTy, some punitTy, some pu]
          let lhs ← mkBaseRet eff (← mkAppOptM ``Sum.inr #[some retTy, some punitTy, some pu])
          mkLambdaFVars #[pu] (← mkDefEqProof lhs (mkApp kSum inrArg))
        let isTailId ← if aTy == retTy then
          withLocalDeclD `a aTy fun a => do
            let inlArg ← mkAppOptM ``Sum.inl #[some aTy, some punitTy, some a]
            let rhs ← whnfCore (kSum.beta #[inlArg])
            match_expr rhs with
            | LeanDev.ITree.ITree.ret _ _ v =>
              match_expr v with
              | Sum.inl _ _ a' => return (a' == a)
              | _ => return false
            | _ => return false
        else pure false
        if isTailId then
          let hkInl ← withLocalDeclD `a retTy fun a => do
            let inlArg ← mkAppOptM ``Sum.inl #[some retTy, some punitTy, some a]
            let lhs ← mkBaseRet eff inlArg
            mkLambdaFVars #[a] (← mkDefEqProof lhs (mkApp kSum inlArg))
          let pf ← mkAppOptM ``LeanDev.LLBCSharp.catchUnwind_bind_tail_passthru
            #[some eff, some retTy, some u₀, some kSum, some hkInl, some hkInr]
          return (u₀, pf)
        else
          let (kClean, hkInl) ← withLocalDeclD `a aTy fun a => do
            let inlArg ← mkAppOptM ``Sum.inl #[some aTy, some punitTy, some a]
            let (kc, p) ← go (kSum.beta #[inlArg])
            let p' ← mkEqTransFast p (← mkDefEqProof (kSum.beta #[inlArg]) (mkApp kSum inlArg))
            pure (← mkLambdaFVars #[a] kc, ← mkLambdaFVars #[a] p')
          let clean ← mkAppM ``LeanDev.ITree.ITree.bind #[u₀, kClean]
          let pf ← mkAppOptM ``LeanDev.LLBCSharp.catchUnwind_bind_passthru
            #[some eff, some aTy, some retTy, some u₀, some kClean, some kSum, some hkInl, some hkInr]
          return (clean, pf)
    | _ => pure ()
    let aTy ← getITreeRetTy u
    let some pu ← proveDeepNoUnwind? eff ctx u
      | throwError "toUnwindTree: failed to prove NoUnwind for bind LHS:\n{u}"
    let paFn ← mkDeepPred aTy
    let (kClean, hk) ← withLocalDeclD `a aTy fun a => withLocalDeclD `ha (mkApp paFn a) fun ha => do
      let (kc, p) ← toUnwindTree eff retTy ((a.fvarId!, ha) :: ctx) (kSum.beta #[a])
      let p' ← mkEqTransFast p (← mkDefEqProof (kSum.beta #[a]) (mkApp kSum a))
      pure (← mkLambdaFVars #[a] kc, ← mkLambdaFVars #[a, ha] p')
    let clean ← mkAppM ``LeanDev.ITree.ITree.bind #[u, kClean]
    let pf ← mkAppOptM ``LeanDev.LLBCSharp.catchUnwind_bind_of_noUnwindWith
      #[some eff, some aTy, some retTy, some paFn, some u, some kClean, some kSum, some pu, some hk]
    return (clean, pf)
  | _ =>
    if let some (c, f, tr) := asBoolCases? tSum then
      match_expr c with
      | Bool.false =>
        let (clean, p) ← go f
        return (clean, ← mkEqTransFast p (← mkDefEqProof f tSum))
      | Bool.true =>
        let (clean, p) ← go tr
        return (clean, ← mkEqTransFast p (← mkDefEqProof tr tSum))
      | _ => pure ()
      let (f', pf) ← go f; let (tr', ptr) ← go tr
      let m ← withLocalDeclD `b (mkConst ``Bool) fun b => mkLambdaFVars #[b] cleanTreeTy
      let clean ← mkAppOptM ``Bool.casesOn #[some m, some c, some f', some tr']
      let p₁ ← mkAppOptM ``LeanDev.LLBCSharp.catchUnwind_bool_casesOn #[some eff, some retTy, some c, some f', some tr']
      let p₂ ← mkAppM ``LeanDev.LLBCSharp.bool_casesOn_eq_congr #[c, pf, ptr]
      return (clean, ← mkEqTransFast p₁ p₂)
    if let some (x, fl, fr) := asSumCases? tSum then
      match_expr x with
      | Sum.inl _ _ a₀ =>
        let red := fl.beta #[a₀]
        let (clean, p) ← go red
        return (clean, ← mkEqTransFast p (← mkDefEqProof red tSum))
      | Sum.inr _ _ b₀ =>
        let red := fr.beta #[b₀]
        let (clean, p) ← go red
        return (clean, ← mkEqTransFast p (← mkDefEqProof red tSum))
      | _ => pure ()
      let (aTy, bTy) ← match_expr (← whnf (← inferType x)) with
        | Sum α β => pure (α, β) | _ => throwError "toUnwindTree: Sum expected"
      let m ← withLocalDeclD `s (← whnf (← inferType x)) fun s => mkLambdaFVars #[s] cleanTreeTy
      if let some px ← proveDeepNoUnwind? eff ctx x then
        let paFn ← mkDeepPred aTy; let pbFn ← mkDeepPred bTy
        let (fl', pl) ← withLocalDeclD `a aTy fun a => withLocalDeclD `ha (mkApp paFn a) fun ha => do
          let (c, p) ← toUnwindTree eff retTy ((a.fvarId!, ha) :: ctx) (fl.beta #[a])
          let p' ← mkEqTransFast p (← mkDefEqProof (fl.beta #[a]) (mkApp fl a))
          pure (← mkLambdaFVars #[a] c, ← mkLambdaFVars #[a, ha] p')
        let (fr', pr) ← withLocalDeclD `b bTy fun b => withLocalDeclD `hb (mkApp pbFn b) fun hb => do
          let (c, p) ← toUnwindTree eff retTy ((b.fvarId!, hb) :: ctx) (fr.beta #[b])
          let p' ← mkEqTransFast p (← mkDefEqProof (fr.beta #[b]) (mkApp fr b))
          pure (← mkLambdaFVars #[b] c, ← mkLambdaFVars #[b, hb] p')
        let clean ← mkAppOptM ``Sum.casesOn #[some aTy, some bTy, some m, some x, some fl', some fr']
        let pf ← mkAppOptM ``LeanDev.LLBCSharp.catchUnwind_sum_casesOn_deep
          #[some eff, some aTy, some bTy, some retTy, none, none, some x, some px,
            some fl', some fr', some fl, some fr, some pl, some pr]
        return (clean, pf)
      else
        let (fl', pl) ← go1 `a aTy fl; let (fr', pr) ← go1 `b bTy fr
        let clean ← mkAppOptM ``Sum.casesOn #[some aTy, some bTy, some m, some x, some fl', some fr']
        let p₁ ← mkAppOptM ``LeanDev.LLBCSharp.catchUnwind_sum_casesOn
          #[some eff, some aTy, some bTy, some retTy, some x, some fl', some fr']
        let p₂ ← mkAppM ``LeanDev.LLBCSharp.sum_casesOn_eq_congr #[x, pl, pr]
        return (clean, ← mkEqTransFast p₁ p₂)
    if let some (x, g) := asProdCases? tSum then
      match_expr x with
      | Prod.mk _ _ a₀ b₀ =>
        let red := g.beta #[a₀, b₀]
        let (clean, p) ← go red
        return (clean, ← mkEqTransFast p (← mkDefEqProof red tSum))
      | _ => pure ()
      let (aTy, bTy) ← match_expr (← whnf (← inferType x)) with
        | Prod α β => pure (α, β) | _ => throwError "toUnwindTree: Prod expected"
      let m ← withLocalDeclD `p (← whnf (← inferType x)) fun p => mkLambdaFVars #[p] cleanTreeTy
      if let some px ← proveDeepNoUnwind? eff ctx x then
        let paFn ← mkDeepPred aTy; let pbFn ← mkDeepPred bTy
        let (g', pg) ← withLocalDeclD `a aTy fun a => withLocalDeclD `b bTy fun b =>
          withLocalDeclD `ha (mkApp paFn a) fun ha => withLocalDeclD `hb (mkApp pbFn b) fun hb => do
            let (c, p) ← toUnwindTree eff retTy ((a.fvarId!, ha) :: (b.fvarId!, hb) :: ctx) (g.beta #[a, b])
            let p' ← mkEqTransFast p (← mkDefEqProof (g.beta #[a, b]) (mkApp2 g a b))
            pure (← mkLambdaFVars #[a, b] c, ← mkLambdaFVars #[a, b, ha, hb] p')
        let clean ← mkAppOptM ``Prod.casesOn #[some aTy, some bTy, some m, some x, some g']
        let pf ← mkAppOptM ``LeanDev.LLBCSharp.catchUnwind_prod_casesOn_deep
          #[some eff, some aTy, some bTy, some retTy, none, none, some x, some px, some g', some g, some pg]
        return (clean, pf)
      else
        let (g', pg) ← go2 `a `b aTy bTy g
        let clean ← mkAppOptM ``Prod.casesOn #[some aTy, some bTy, some m, some x, some g']
        let p₁ ← mkAppOptM ``LeanDev.LLBCSharp.catchUnwind_prod_casesOn
          #[some eff, some aTy, some bTy, some retTy, some x, some g']
        let p₂ ← mkAppM ``LeanDev.LLBCSharp.prod_casesOn_eq_congr #[x, pg]
        return (clean, ← mkEqTransFast p₁ p₂)
    if let some (aTy, scrut, fn, fs) ← asOptionCasesParts? tSum then
      match_expr scrut with
      | Option.none _ =>
        let (clean, p) ← go fn
        return (clean, ← mkEqTransFast p (← mkDefEqProof fn tSum))
      | Option.some _ a₀ =>
        let red := fs.beta #[a₀]
        let (clean, p) ← go red
        return (clean, ← mkEqTransFast p (← mkDefEqProof red tSum))
      | _ => pure ()
      let m ← withLocalDeclD `o (← inferType scrut) fun o => mkLambdaFVars #[o] cleanTreeTy
      if let some px ← proveDeepNoUnwind? eff ctx scrut then
        let (fn', pn) ← go fn
        let paFn ← mkDeepPred aTy
        let (fs', ps) ← withLocalDeclD `a aTy fun a => withLocalDeclD `ha (mkApp paFn a) fun ha => do
          let (c, p) ← toUnwindTree eff retTy ((a.fvarId!, ha) :: ctx) (fs.beta #[a])
          let p' ← mkEqTransFast p (← mkDefEqProof (fs.beta #[a]) (mkApp fs a))
          pure (← mkLambdaFVars #[a] c, ← mkLambdaFVars #[a, ha] p')
        let clean ← mkAppOptM ``Option.casesOn #[some aTy, some m, some scrut, some fn', some fs']
        let pf ← mkAppOptM ``LeanDev.LLBCSharp.catchUnwind_option_casesOn_deep
          #[some eff, some aTy, some retTy, none, some scrut, some px, some fn', some fs', some fn, some fs, some pn, some ps]
        return (clean, pf)
      else
        let (fn', pn) ← go fn; let (fs', ps) ← go1 `a aTy fs
        let clean ← mkAppOptM ``Option.casesOn #[some aTy, some m, some scrut, some fn', some fs']
        let p₁ ← mkAppOptM ``LeanDev.LLBCSharp.catchUnwind_option_casesOn
          #[some eff, some aTy, some retTy, some scrut, some fn', some fs']
        let p₂ ← mkAppM ``LeanDev.LLBCSharp.option_casesOn_eq_congr #[scrut, pn, ps]
        return (clean, ← mkEqTransFast p₁ p₂)
    let tSumC := tSum.consumeMData
    if tSumC.isHeadBetaTarget then
      let red := tSumC.headBeta
      let (clean, p) ← go red
      return (clean, ← mkEqTransFast p (← mkDefEqProof red tSum))
    if let .letE _ _ v b _ := tSumC then
      let red := b.instantiate1 v
      let (clean, p) ← go red
      return (clean, ← mkEqTransFast p (← mkDefEqProof red tSum))
    if let .const cName lvls := tSumC.getAppFn then
      if ← isMatcher cName then
        if let some (.defnInfo dinfo) := (← getEnv).find? cName then
          let red := ((dinfo.value.instantiateLevelParams dinfo.levelParams lvls).beta tSumC.getAppArgs).headBeta
          let (clean, p) ← go red
          return (clean, ← mkEqTransFast p (← mkDefEqProof red tSum))
    throwError "toUnwindTree: unsupported ITree shape:\n{tSum}"

private partial def mkWrapPanicBackTupleNestedClean (extra : NameHashSet)
    (eff fdG paramsExpr retTyExpr : Expr) : List Expr → Expr → MetaM (Expr × Expr)
  | [], pbsExpr => do
    let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
    let nilBc ← mkAppOptM ``List.nil #[some bcTy]
    let regNil ← mkListLit (mkConst ``LeanDev.LLBCSharp.RegionVar) []
    let lhs ← mkAppM ``LeanDev.LLBCSharp.wrapPanicBackTupleNested #[fdG, regNil, pbsExpr]
    return (nilBc, ← mkDefEqProof lhs nilBc)
  | [r], pbsExpr => do
    let isInnerExpr ← mkAppM ``LeanDev.LLBCSharp.isNestedInnerRegion #[paramsExpr, retTyExpr, r]
    let isInnerB ← stage1Whnf extra isInnerExpr
    if isInnerB.isAppOf ``Bool.true then
      let pipeIn ← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeInDataTysPanicAt #[fdG, r]
      let pipeOut ← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeOutDataTysPanicAt #[fdG, r]
      let mainIn ← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainInDataTysPanicAt #[fdG, r]
      let mainOut ← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainOutDataTysAt #[fdG, r]
      let bp ← mkAppM ``Prod.fst #[pbsExpr]; let bm ← mkAppM ``Prod.snd #[pbsExpr]
      let b0 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some pipeIn, some pipeOut, some bp]
      let b1 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some mainIn, some mainOut, some bm]
      let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
      let rhs ← mkListExpr bcTy [b0, b1]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapPanicBackTupleNested_single_inner
        #[some eff, some fdG, some r, some (← mkEqRefl isInnerExpr), some pbsExpr,
          some bp, some bm, some (← mkAppOptM ``HEq.refl #[none, some pbsExpr]),
          some b0, some b1, some (← mkEqRefl b0), some (← mkEqRefl b1)]
      return (rhs, pf)
    else
      let nilDty ← mkAppOptM ``List.nil #[some (mkConst ``LeanDev.LLBCSharp.DataTy)]
      let mbOut ← mkAppM ``LeanDev.LLBCSharp.FunDecl.outerBackOutDataTysPanicAt #[fdG, r]
      let b0 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some nilDty, some mbOut, some pbsExpr]
      let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
      let rhs ← mkListExpr bcTy [b0]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapPanicBackTupleNested_single_outer
        #[some eff, some fdG, some r, some (← mkEqRefl isInnerExpr), some pbsExpr,
          some pbsExpr, some (← mkAppOptM ``HEq.refl #[none, some pbsExpr]),
          some b0, some (← mkEqRefl b0)]
      return (rhs, pf)
  | r :: r₁ :: rs, pbsExpr => do
    let isInnerExpr ← mkAppM ``LeanDev.LLBCSharp.isNestedInnerRegion #[paramsExpr, retTyExpr, r]
    let isInnerB ← stage1Whnf extra isInnerExpr
    let btl ← mkAppM ``Prod.snd #[pbsExpr]
    let (btlRaw, pTl) ← mkWrapPanicBackTupleNestedClean extra eff fdG paramsExpr retTyExpr (r₁ :: rs) btl
    let rsTailExpr ← mkListLit (mkConst ``LeanDev.LLBCSharp.RegionVar) rs
    if isInnerB.isAppOf ``Bool.true then
      let hd ← mkAppM ``Prod.fst #[pbsExpr]
      let bp ← mkAppM ``Prod.fst #[hd]; let bm ← mkAppM ``Prod.snd #[hd]
      let pipeIn ← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeInDataTysPanicAt #[fdG, r]
      let pipeOut ← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeOutDataTysPanicAt #[fdG, r]
      let mainIn ← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainInDataTysPanicAt #[fdG, r]
      let mainOut ← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainOutDataTysAt #[fdG, r]
      let b0 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some pipeIn, some pipeOut, some bp]
      let b1 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some mainIn, some mainOut, some bm]
      let rhs ← mkAppM ``List.cons #[b0, ← mkAppM ``List.cons #[b1, btlRaw]]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapPanicBackTupleNested_cons_inner
        #[some eff, some fdG, some r, some r₁, some rsTailExpr, some (← mkEqRefl isInnerExpr),
          some pbsExpr, some bp, some bm, some btl,
          some (← mkAppOptM ``HEq.refl #[none, some pbsExpr]),
          some b0, some b1, some btlRaw, some (← mkEqRefl b0), some (← mkEqRefl b1), some pTl]
      return (rhs, pf)
    else
      let bm ← mkAppM ``Prod.fst #[pbsExpr]
      let nilDty ← mkAppOptM ``List.nil #[some (mkConst ``LeanDev.LLBCSharp.DataTy)]
      let mbOut ← mkAppM ``LeanDev.LLBCSharp.FunDecl.outerBackOutDataTysPanicAt #[fdG, r]
      let b0 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some nilDty, some mbOut, some bm]
      let rhs ← mkAppM ``List.cons #[b0, btlRaw]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapPanicBackTupleNested_cons_outer
        #[some eff, some fdG, some r, some r₁, some rsTailExpr, some (← mkEqRefl isInnerExpr),
          some pbsExpr, some bm, some btl,
          some (← mkAppOptM ``HEq.refl #[none, some pbsExpr]),
          some b0, some btlRaw, some (← mkEqRefl b0), some pTl]
      return (rhs, pf)

private partial def mkWrapPanicBackTupleDagClean (extra : NameHashSet)
    (eff fdG nestedDagExpr : Expr) : List Expr → Expr → MetaM (Expr × Expr)
  | [], pbsExpr => do
    let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
    let nilBc ← mkAppOptM ``List.nil #[some bcTy]
    let regNil ← mkListLit (mkConst ``LeanDev.LLBCSharp.RegionVar) []
    let lhs ← mkAppM ``LeanDev.LLBCSharp.wrapPanicBackTupleDag #[fdG, regNil, pbsExpr]
    return (nilBc, ← mkDefEqProof lhs nilBc)
  | [r], pbsExpr => do
    let isInnerExpr ← mkAppM ``List.contains #[nestedDagExpr, r]
    let isInnerB ← stage1Whnf extra isInnerExpr
    let mainIn ← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainInDataTysDagPanicAt #[fdG, r]
    let mainOut ← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainOutDataTysDagPanicAt #[fdG, r]
    if isInnerB.isAppOf ``Bool.true then
      let pipeIn ← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeInDataTysDagPanicAt #[fdG, r]
      let pipeOut ← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeOutDataTysDagPanicAt #[fdG, r]
      let bp ← mkAppM ``Prod.fst #[pbsExpr]; let bm ← mkAppM ``Prod.snd #[pbsExpr]
      let b0 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some pipeIn, some pipeOut, some bp]
      let b1 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some mainIn, some mainOut, some bm]
      let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
      let rhs ← mkListExpr bcTy [b0, b1]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapPanicBackTupleDag_single_inner
        #[some eff, some fdG, some r, some (← mkEqRefl isInnerExpr), some pbsExpr,
          some bp, some bm, some (← mkAppOptM ``HEq.refl #[none, some pbsExpr]),
          some b0, some b1, some (← mkEqRefl b0), some (← mkEqRefl b1)]
      return (rhs, pf)
    else
      let b0 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some mainIn, some mainOut, some pbsExpr]
      let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
      let rhs ← mkListExpr bcTy [b0]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapPanicBackTupleDag_single_outer
        #[some eff, some fdG, some r, some (← mkEqRefl isInnerExpr), some pbsExpr,
          some pbsExpr, some (← mkAppOptM ``HEq.refl #[none, some pbsExpr]),
          some b0, some (← mkEqRefl b0)]
      return (rhs, pf)
  | r :: r₁ :: rs, pbsExpr => do
    let isInnerExpr ← mkAppM ``List.contains #[nestedDagExpr, r]
    let isInnerB ← stage1Whnf extra isInnerExpr
    let btl ← mkAppM ``Prod.snd #[pbsExpr]
    let (btlRaw, pTl) ← mkWrapPanicBackTupleDagClean extra eff fdG nestedDagExpr (r₁ :: rs) btl
    let rsTailExpr ← mkListLit (mkConst ``LeanDev.LLBCSharp.RegionVar) rs
    let mainIn ← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainInDataTysDagPanicAt #[fdG, r]
    let mainOut ← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainOutDataTysDagPanicAt #[fdG, r]
    if isInnerB.isAppOf ``Bool.true then
      let hd ← mkAppM ``Prod.fst #[pbsExpr]
      let bp ← mkAppM ``Prod.fst #[hd]; let bm ← mkAppM ``Prod.snd #[hd]
      let pipeIn ← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeInDataTysDagPanicAt #[fdG, r]
      let pipeOut ← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeOutDataTysDagPanicAt #[fdG, r]
      let b0 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some pipeIn, some pipeOut, some bp]
      let b1 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some mainIn, some mainOut, some bm]
      let rhs ← mkAppM ``List.cons #[b0, ← mkAppM ``List.cons #[b1, btlRaw]]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapPanicBackTupleDag_cons_inner
        #[some eff, some fdG, some r, some r₁, some rsTailExpr, some (← mkEqRefl isInnerExpr),
          some pbsExpr, some bp, some bm, some btl,
          some (← mkAppOptM ``HEq.refl #[none, some pbsExpr]),
          some b0, some b1, some btlRaw, some (← mkEqRefl b0), some (← mkEqRefl b1), some pTl]
      return (rhs, pf)
    else
      let bm ← mkAppM ``Prod.fst #[pbsExpr]
      let b0 ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure #[some eff, some mainIn, some mainOut, some bm]
      let rhs ← mkAppM ``List.cons #[b0, btlRaw]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapPanicBackTupleDag_cons_outer
        #[some eff, some fdG, some r, some r₁, some rsTailExpr, some (← mkEqRefl isInnerExpr),
          some pbsExpr, some bm, some btl,
          some (← mkAppOptM ``HEq.refl #[none, some pbsExpr]),
          some b0, some btlRaw, some (← mkEqRefl b0), some pTl]
      return (rhs, pf)

private def unwrapWrapFnBody? (mode : SigMode) (extra : NameHashSet)
    (normSub : Expr → MetaM (Expr × Expr))
    (noUnwCtx : List (FVarId × Expr)) (eff u' k fdG g argVals : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let sndFn ← mkAppOptM ``Prod.snd #[some (mkConst ``LeanDev.LLBCSharp.Var), some (mkConst ``LeanDev.LLBCSharp.Ty)]
  let paramTysRaw ← stage1Whnf extra (← mkAppM ``List.map #[sndFn,
    ← mkAppM ``LeanDev.LLBCSharp.FunDecl.params #[fdG]])
  let some paramTys ← whnfList? extra paramTysRaw | throwError "unwrapWrapFnInBind?: params"
  let some dvList ← whnfList? extra argVals | throwError "unwrapWrapFnInBind?: argVals"
  let (argsG, pArgs) ← decodeTupleWithProof extra false paramTys dvList
  let dvTy := mkConst ``LeanDev.LLBCSharp.DataVal
  let listDvTy ← mkAppM ``List #[dvTy]
  let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
  let listBcTy ← mkAppM ``List #[bcTy]
  let fnRetTy ← mkAppM ``Prod #[dvTy, listBcTy]
  let fnOutTy ← mkAppM ``Sum #[fnRetTy, listBcTy]
  let baseE ← mkBaseE eff
  let (wrapFnName, tier2Thm, tier1Thm, tier1NoUnwThm, eraseBackName, wrapBackName, wrapRetName, wrapRetMutName, wrapRetPureName) :=
    match mode with
    | .flat =>
      (``LeanDev.LLBCSharp.wrapFnToSem,
       ``LeanDev.LLBCSharp.wrapFnToSem_toDataTuple_tier2,
       ``LeanDev.LLBCSharp.wrapFnToSem_toDataTuple_tier1,
       ``LeanDev.LLBCSharp.wrapFnToSem_toDataTuple_tier1_noUnwind,
       ``LeanDev.LLBCSharp.EraseBackTuple, ``LeanDev.LLBCSharp.wrapBackTuple,
       ``LeanDev.LLBCSharp.wrapReturnData, ``LeanDev.LLBCSharp.wrapReturnData_mut_raw,
       ``LeanDev.LLBCSharp.wrapReturnData_pure_raw)
    | .nested =>
      (``LeanDev.LLBCSharp.wrapFnToSemNested,
       ``LeanDev.LLBCSharp.wrapFnToSemNested_toDataTuple_tier2,
       ``LeanDev.LLBCSharp.wrapFnToSemNested_toDataTuple_tier1,
       ``LeanDev.LLBCSharp.wrapFnToSemNested_toDataTuple_tier1_noUnwind,
       ``LeanDev.LLBCSharp.EraseBackTupleNested, ``LeanDev.LLBCSharp.wrapBackTupleNested,
       ``LeanDev.LLBCSharp.wrapReturnDataNested, ``LeanDev.LLBCSharp.wrapReturnDataNested_mut_raw,
       ``LeanDev.LLBCSharp.wrapReturnDataNested_pure_raw)
    | .dag =>
      (``LeanDev.LLBCSharp.wrapFnToSemDag,
       ``LeanDev.LLBCSharp.wrapFnToSemDag_toDataTuple_tier2,
       ``LeanDev.LLBCSharp.wrapFnToSemDag_toDataTuple_tier1,
       ``LeanDev.LLBCSharp.wrapFnToSemDag_toDataTuple_tier1_noUnwind,
       ``LeanDev.LLBCSharp.EraseBackTupleDag, ``LeanDev.LLBCSharp.wrapBackTupleDag,
       ``LeanDev.LLBCSharp.wrapReturnDataDag, ``LeanDev.LLBCSharp.wrapReturnDataDag_mut_raw,
       ``LeanDev.LLBCSharp.wrapReturnDataDag_pure_raw)
  let pCallArgs ← mkCongrArgFast (← withLocalDeclD `vs listDvTy fun vs => do
    mkLambdaFVars #[vs] (← mkAppMFast wrapFnName #[fdG, g, vs])) pArgs
  let hmutSig ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.hasNonStaticMutSignature #[fdG])
  let gCall0 := mkApp g argsG
  let regsExpr ← mkAppM ``LeanDev.LLBCSharp.FunDecl.regions #[fdG]
  let hmut ← stage1Whnf extra (← mkAppM ``Bool.and
    #[← mkAppM ``LeanDev.LLBCSharp.FunDecl.hasNonStaticMutSignature #[fdG],
      ← mkAppM ``Bool.not #[← mkAppM ``List.isEmpty #[regsExpr]]])
  let retTyExpr ← mkAppM ``LeanDev.LLBCSharp.FunDecl.retTy #[fdG]
  let eraseRet ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.eraseTy #[retTyExpr])
  let cleanResTy ← normalizeNativeTy <| ← if hmut.isAppOf ``Bool.true then do
    mkAppM ``Prod #[eraseRet, ← stage1Whnf extra (← mkAppM eraseBackName #[eff, fdG, regsExpr])]
  else pure eraseRet
  let regsList? ← if hmut.isAppOf ``Bool.true && mode != .flat then whnfList? extra regsExpr else pure none
  let paramsExpr ← mkAppM ``LeanDev.LLBCSharp.FunDecl.params #[fdG]
  let nestedDagExpr ← mkAppM ``LeanDev.LLBCSharp.FunDecl.nestedInnerRegionsDag #[fdG]
  let mkInlOut (p : Expr) : MetaM Expr := mkAppOptMFast ``Sum.inl #[some fnRetTy, some listBcTy, some p]
  let inlOutFn ← withLocalDeclD `p fnRetTy fun p => do mkLambdaFVars #[p] (← mkInlOut p)
  let mkWrappedAndPf (res : Expr) : MetaM (Expr × Option Expr) := do
    if hmut.isAppOf ``Bool.true then
      let fst ← mkAppMFast ``Prod.fst #[res]; let snd ← mkAppMFast ``Prod.snd #[res]
      let dvRet ← mkAppMFast ``LeanDev.LLBCSharp.toDataVal #[retTyExpr, fst]
      if let some regs := regsList? then
        let (bsClean, pBacks) ←
          match mode with
          | .nested => mkWrapBackTupleNestedClean extra eff fdG paramsExpr retTyExpr regs snd
          | .dag => mkWrapBackTupleDagClean extra eff fdG nestedDagExpr regs snd
          | .flat => pure (snd, ← mkEqRefl snd)
        let wrapped ← mkAppMFast ``Prod.mk #[dvRet, bsClean]
        let pairFn ← withLocalDeclD `bs listBcTy fun bs => do
          mkLambdaFVars #[bs] (← mkAppM ``Prod.mk #[dvRet, bs])
        return (wrapped, some (← mkCongrArg pairFn pBacks))
      else
        let wrapped ← mkAppMFast ``Prod.mk #[dvRet, ← mkAppMFast wrapBackName #[fdG, regsExpr, snd]]
        return (wrapped, none)
    else
      let nilBc ← mkAppOptMFast ``List.nil #[some bcTy]
      let wrapped ← mkAppMFast ``Prod.mk #[← mkAppMFast ``LeanDev.LLBCSharp.toDataVal #[retTyExpr, res], nilBc]
      return (wrapped, none)
  let mkOkWrapProof (res : Expr) : MetaM Expr := do
    let pRaw0 ← if hmut.isAppOf ``Bool.true then
      mkAppOptMFast wrapRetMutName #[some eff, some fdG, some (← mkEqRefl hmut),
        some res, some res, some (← mkAppOptM ``HEq.refl #[none, some res])]
    else
      mkAppOptMFast wrapRetPureName #[some eff, some fdG, some (← mkEqRefl hmut),
        some res, some res, some (← mkAppOptM ``HEq.refl #[none, some res])]
    let (_, pExtra?) ← mkWrappedAndPf res
    let pRaw ← match pExtra? with | some pExtra => mkEqTransFast pRaw0 pExtra | none => pure pRaw0
    let retInlFn ← withLocalDeclD `p fnRetTy fun p => do
      mkLambdaFVars #[p] (← mkBaseRet eff (← mkInlOut p))
    let pBaseRet ← mkCongrArgFast retInlFn pRaw
    mkAppOptMFast ``LeanDev.LLBCSharp.itree_bind_congr_left
      #[none, none, none, none, none, some k, some pBaseRet]
  let _ := inlOutFn
  -- Normalize `gCall0` upfront (stripping `cast` wrappers and normalizing inlined bodies)
  let (gCallClean, pgClean) ←
    if hmutSig.isAppOf ``Bool.true then pure (gCall0, ← mkEqRefl gCall0)
    else normSub gCall0
  -- Check if we can use the 1-branch `NoUnwind` / Tier-2 unwrapping:
  let pToData1? : Option Expr ←
    if hmutSig.isAppOf ``Bool.true then
      pure (some (← mkAppOptMFast tier2Thm #[some eff, some fdG, some g, some (← mkEqRefl hmutSig), some argsG]))
    else
      let pNoUnw0? ← match ← proveDeepNoUnwind? eff noUnwCtx gCall0 with
        | some p => pure (some p)
        | none =>
          match ← proveDeepNoUnwind? eff noUnwCtx gCallClean with
          | some pClean =>
            let treeTy ← mkAppM ``LeanDev.ITree.ITree #[baseE, cleanResTy]
            let deepFn ← mkDeepPred treeTy
            let gCallCleanTyped := mkApp2 (mkConst ``id [Level.one]) treeTy gCallClean
            let gCall0Typed := mkApp2 (mkConst ``id [Level.one]) treeTy gCall0
            let pgTyped : Expr := mkApp2 (mkConst ``id [Level.zero]) (← mkEq gCallCleanTyped gCall0Typed) pgClean
            let pEqProp ← mkCongrArgFast deepFn pgTyped
            let pCleanTyped := mkApp2 (mkConst ``id [Level.zero]) (mkApp deepFn gCallCleanTyped) pClean
            pure (some (← mkEqMP pEqProp pCleanTyped))
          | none => pure none
      match pNoUnw0? with
      | some pNoUnw =>
        pure (some (← mkAppOptMFast tier1NoUnwThm
          #[some eff, some fdG, some g, none, some (← mkEqRefl hmutSig), some argsG, some pNoUnw]))
      | none => pure none
  if let some pToData1 := pToData1? then
    let pWrap ← mkEqTransFast (← mkEqSymm pCallArgs) pToData1
    let resCont ← withLocalDeclD `res cleanResTy fun res => do
      let (wrapped, _) ← mkWrappedAndPf res
      mkLambdaFVars #[res] (← mkAppMFast ``LeanDev.ITree.ITree.bind #[← mkBaseRet eff (← mkInlOut wrapped), k])
    let pLam ← withLocalDeclD `res cleanResTy fun res => do
      mkLambdaFVars #[res] (← mkOkWrapProof res)
    let pBindLeft ← mkAppOptMFast ``LeanDev.LLBCSharp.itree_bind_congr_left
      #[none, none, none, some u', none, some k, some pWrap]
    let midK ← withLocalDeclD `res cleanResTy fun res => do
      mkLambdaFVars #[res] (← mkBaseRet eff (← mkInlOut (← mkAppOptMFast wrapRetName #[some eff, some fdG, some res])))
    let pBindWrap0 ← mkEqTransFast pBindLeft
      (← mkEqTransFast (← mkAppMFast ``LeanDev.ITree.bind_assoc #[gCall0, midK, k])
        (← mkAppOptMFast ``LeanDev.LLBCSharp.itree_bind_congr #[none, none, none, some gCall0, some gCall0,
          none, some resCont, some (← mkEqRefl gCall0), some pLam]))
    if gCallClean == gCall0 then
      return some (gCall0, resCont, pBindWrap0)
    else
      let pCleanSymm ← mkEqSymm pgClean
      let pCongrClean ← mkAppOptMFast ``LeanDev.LLBCSharp.itree_bind_congr_left
        #[none, none, none, some gCall0, some gCallClean, some resCont, some pCleanSymm]
      return some (gCallClean, resCont, ← mkEqTransFast pBindWrap0 pCongrClean)
  else
    -- Tier-1 callee that may unwind: unwrap to `(gCallClean).catchUnwind`
    let pToData ← mkAppOptMFast tier1Thm #[some eff, some fdG, some g, some (← mkEqRefl hmutSig), some argsG]
    let pWrap ← mkEqTransFast (← mkEqSymm pCallArgs) pToData
    let catchFn ← mkAppOptMFast ``LeanDev.ITree.ITree.catchUnwind #[some eff, some cleanResTy]
    let gCatch0 := mkApp catchFn gCall0
    let gCatch := mkApp catchFn gCallClean
    let punitTy := mkConst ``PUnit [Level.one]
    let sumCleanTy ← mkAppM ``Sum #[cleanResTy, punitTy]
    let outTreeTy ← inferType (← mkAppMFast ``LeanDev.ITree.ITree.bind #[u', k])
    let mOut ← withLocalDeclD `s sumCleanTy fun s => mkLambdaFVars #[s] outTreeTy
    let nilBc ← mkAppOptMFast ``List.nil #[some bcTy]
    let inrEmpty ← mkAppOptMFast ``Sum.inr #[some fnRetTy, some listBcTy, some nilBc]
    let flCont ← withLocalDeclD `res cleanResTy fun res => do
      let (wrapped, _) ← mkWrappedAndPf res
      mkLambdaFVars #[res] (← mkAppMFast ``LeanDev.ITree.ITree.bind #[← mkBaseRet eff (← mkInlOut wrapped), k])
    let frCont ← withLocalDeclD `u punitTy fun u => do
      mkLambdaFVars #[u] (← mkAppMFast ``LeanDev.ITree.ITree.bind #[← mkBaseRet eff inrEmpty, k])
    let resCont ← withLocalDeclD `s sumCleanTy fun s => do
      mkLambdaFVars #[s] (← mkAppOptMFast ``Sum.casesOn #[some cleanResTy, some punitTy, some mOut, some s, some flCont, some frCont])
    let rawOutTreeTy ← mkAppM ``LeanDev.ITree.ITree #[baseE, fnOutTy]
    let mRaw ← withLocalDeclD `s sumCleanTy fun s => mkLambdaFVars #[s] rawOutTreeTy
    let flMid ← withLocalDeclD `res cleanResTy fun res => do
      mkLambdaFVars #[res] (← mkBaseRet eff (← mkInlOut (← mkAppOptMFast wrapRetName #[some eff, some fdG, some res])))
    let frMid ← withLocalDeclD `u punitTy fun u => do
      mkLambdaFVars #[u] (← mkBaseRet eff inrEmpty)
    let midK ← withLocalDeclD `s sumCleanTy fun s => do
      mkLambdaFVars #[s] (← mkAppOptMFast ``Sum.casesOn #[some cleanResTy, some punitTy, some mRaw, some s, some flMid, some frMid])
    let pInlLam ← withLocalDeclD `res cleanResTy fun res => do
      mkLambdaFVars #[res] (← mkOkWrapProof res)
    let pInrLam ← withLocalDeclD `u punitTy fun u => do
      mkLambdaFVars #[u] (← mkEqRefl (frCont.beta #[u]))
    let pLam ← withLocalDeclD `s sumCleanTy fun s => do
      let pDist ← mkAppMFast ``LeanDev.LLBCSharp.bind_sum_casesOn #[s, flMid, frMid, k]
      let pCongr ← mkAppMFast ``LeanDev.LLBCSharp.sum_casesOn_eq_congr #[s, pInlLam, pInrLam]
      mkLambdaFVars #[s] (← mkEqTransFast pDist pCongr)
    let pBindLeft ← mkAppOptMFast ``LeanDev.LLBCSharp.itree_bind_congr_left
      #[none, none, none, some u', none, some k, some pWrap]
    let pBindWrap0 ← mkEqTransFast pBindLeft
      (← mkEqTransFast (← mkAppMFast ``LeanDev.ITree.bind_assoc #[gCatch0, midK, k])
        (← mkAppOptMFast ``LeanDev.LLBCSharp.itree_bind_congr #[none, none, none, some gCatch0, some gCatch0,
          none, some resCont, some (← mkEqRefl gCatch0), some pLam]))
    if gCallClean == gCall0 then
      return some (gCatch0, resCont, pBindWrap0)
    else
      let pCatchSymm ← mkCongrArgFast catchFn (← mkEqSymm pgClean)
      let pCongrCatch ← mkAppOptMFast ``LeanDev.LLBCSharp.itree_bind_congr_left
        #[none, none, none, some gCatch0, some gCatch, some resCont, some pCatchSymm]
      return some (gCatch, resCont, ← mkEqTransFast pBindWrap0 pCongrCatch)

private def unwrapWrapFnPanicBody? (mode : SigMode) (extra : NameHashSet)
    (eff u' k fdG g argVals : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let sndFn ← mkAppOptM ``Prod.snd #[some (mkConst ``LeanDev.LLBCSharp.Var), some (mkConst ``LeanDev.LLBCSharp.Ty)]
  let paramTysRaw ← stage1Whnf extra (← mkAppM ``List.map #[sndFn,
    ← mkAppM ``LeanDev.LLBCSharp.FunDecl.params #[fdG]])
  let some paramTys ← whnfList? extra paramTysRaw | throwError "unwrapWrapFnPanic: params"
  let some dvList ← whnfList? extra argVals | throwError "unwrapWrapFnPanic: argVals"
  let (argsG, pArgs) ← decodeTupleWithProof extra false paramTys dvList
  let dvTy := mkConst ``LeanDev.LLBCSharp.DataVal
  let listDvTy ← mkAppM ``List #[dvTy]
  let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
  let listBcTy ← mkAppM ``List #[bcTy]
  let fnRetTy ← mkAppM ``Prod #[dvTy, listBcTy]
  let fnOutTy ← mkAppM ``Sum #[fnRetTy, listBcTy]
  let baseE ← mkBaseE eff
  let (wrapFnName, toDataSumThm, eraseBackName, wrapBackName, wrapRetName, wrapRetMutName, wrapRetPureName,
       erasePBackName, wrapPBackName, wrapPRetName, wrapPRetMutName, wrapPRetPureName) :=
    match mode with
    | .flat =>
      (``LeanDev.LLBCSharp.wrapFnToSemPanic, ``LeanDev.LLBCSharp.wrapFnToSemPanic_toDataTuple_sum,
       ``LeanDev.LLBCSharp.EraseBackTuple, ``LeanDev.LLBCSharp.wrapBackTuple,
       ``LeanDev.LLBCSharp.wrapReturnData, ``LeanDev.LLBCSharp.wrapReturnData_mut_raw,
       ``LeanDev.LLBCSharp.wrapReturnData_pure_raw,
       ``LeanDev.LLBCSharp.ErasePanicBackTuple, ``LeanDev.LLBCSharp.wrapPanicBackTuple,
       ``LeanDev.LLBCSharp.wrapPanicReturnData, ``LeanDev.LLBCSharp.wrapPanicReturnData_mut_raw,
       ``LeanDev.LLBCSharp.wrapPanicReturnData_pure_raw)
    | .nested =>
      (``LeanDev.LLBCSharp.wrapFnToSemPanicNested, ``LeanDev.LLBCSharp.wrapFnToSemPanicNested_toDataTuple_sum,
       ``LeanDev.LLBCSharp.EraseBackTupleNested, ``LeanDev.LLBCSharp.wrapBackTupleNested,
       ``LeanDev.LLBCSharp.wrapReturnDataNested, ``LeanDev.LLBCSharp.wrapReturnDataNested_mut_raw,
       ``LeanDev.LLBCSharp.wrapReturnDataNested_pure_raw,
       ``LeanDev.LLBCSharp.ErasePanicBackTupleNested, ``LeanDev.LLBCSharp.wrapPanicBackTupleNested,
       ``LeanDev.LLBCSharp.wrapPanicReturnDataNested, ``LeanDev.LLBCSharp.wrapPanicReturnDataNested_mut_raw,
       ``LeanDev.LLBCSharp.wrapPanicReturnDataNested_pure_raw)
    | .dag =>
      (``LeanDev.LLBCSharp.wrapFnToSemPanicDag, ``LeanDev.LLBCSharp.wrapFnToSemPanicDag_toDataTuple_sum,
       ``LeanDev.LLBCSharp.EraseBackTupleDag, ``LeanDev.LLBCSharp.wrapBackTupleDag,
       ``LeanDev.LLBCSharp.wrapReturnDataDag, ``LeanDev.LLBCSharp.wrapReturnDataDag_mut_raw,
       ``LeanDev.LLBCSharp.wrapReturnDataDag_pure_raw,
       ``LeanDev.LLBCSharp.ErasePanicBackTupleDag, ``LeanDev.LLBCSharp.wrapPanicBackTupleDag,
       ``LeanDev.LLBCSharp.wrapPanicReturnDataDag, ``LeanDev.LLBCSharp.wrapPanicReturnDataDag_mut_raw,
       ``LeanDev.LLBCSharp.wrapPanicReturnDataDag_pure_raw)
  let pCallArgs ← mkCongrArgFast (← withLocalDeclD `vs listDvTy fun vs => do
    mkLambdaFVars #[vs] (← mkAppMFast wrapFnName #[fdG, g, vs])) pArgs
  let pToData ← mkAppOptMFast toDataSumThm #[some eff, some fdG, some g, some argsG]
  let pWrap ← mkEqTransFast (← mkEqSymm pCallArgs) pToData
  let gCall := mkApp g argsG
  let regsExpr ← mkAppM ``LeanDev.LLBCSharp.FunDecl.regions #[fdG]
  let hmut ← stage1Whnf extra (← mkAppM ``Bool.and
    #[← mkAppM ``LeanDev.LLBCSharp.FunDecl.hasNonStaticMutSignature #[fdG],
      ← mkAppM ``Bool.not #[← mkAppM ``List.isEmpty #[regsExpr]]])
  let isMut := hmut.isAppOf ``Bool.true
  let retTyExpr ← mkAppM ``LeanDev.LLBCSharp.FunDecl.retTy #[fdG]
  let eraseRet ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.eraseTy #[retTyExpr])
  let cleanOkTy ← normalizeNativeTy <| ← if isMut then
    mkAppM ``Prod #[eraseRet, ← stage1Whnf extra (← mkAppM eraseBackName #[eff, fdG, regsExpr])]
  else pure eraseRet
  let cleanErrTy ← normalizeNativeTy <| ← if isMut then
    stage1Whnf extra (← mkAppM erasePBackName #[eff, fdG, regsExpr])
  else pure (mkConst ``Unit)
  let sumCleanTy ← mkAppM ``Sum #[cleanOkTy, cleanErrTy]
  let regsList? ← if isMut && mode != .flat then whnfList? extra regsExpr else pure none
  let paramsExpr ← mkAppM ``LeanDev.LLBCSharp.FunDecl.params #[fdG]
  let nestedDagExpr ← mkAppM ``LeanDev.LLBCSharp.FunDecl.nestedInnerRegionsDag #[fdG]
  let mkInlOut (p : Expr) : MetaM Expr := mkAppOptMFast ``Sum.inl #[some fnRetTy, some listBcTy, some p]
  let mkInrOut (bs : Expr) : MetaM Expr := mkAppOptMFast ``Sum.inr #[some fnRetTy, some listBcTy, some bs]
  let mkWrappedOkAndPf (res : Expr) : MetaM (Expr × Option Expr) := do
    if isMut then
      let fst ← mkAppMFast ``Prod.fst #[res]; let snd ← mkAppMFast ``Prod.snd #[res]
      let dvRet ← mkAppMFast ``LeanDev.LLBCSharp.toDataVal #[retTyExpr, fst]
      if let some regs := regsList? then
        let (bsClean, pBacks) ←
          match mode with
          | .nested => mkWrapBackTupleNestedClean extra eff fdG paramsExpr retTyExpr regs snd
          | .dag => mkWrapBackTupleDagClean extra eff fdG nestedDagExpr regs snd
          | .flat => pure (snd, ← mkEqRefl snd)
        let wrapped ← mkAppMFast ``Prod.mk #[dvRet, bsClean]
        let pairFn ← withLocalDeclD `bs listBcTy fun bs => do mkLambdaFVars #[bs] (← mkAppM ``Prod.mk #[dvRet, bs])
        return (wrapped, some (← mkCongrArg pairFn pBacks))
      else
        return (← mkAppMFast ``Prod.mk #[dvRet, ← mkAppMFast wrapBackName #[fdG, regsExpr, snd]], none)
    else
      let nilBc ← mkAppOptMFast ``List.nil #[some bcTy]
      return (← mkAppMFast ``Prod.mk #[← mkAppMFast ``LeanDev.LLBCSharp.toDataVal #[retTyExpr, res], nilBc], none)
  let mkWrappedErrAndPf (pbs : Expr) : MetaM (Expr × Option Expr) := do
    if isMut then
      if let some regs := regsList? then
        let (bsClean, pBacks) ←
          match mode with
          | .nested => mkWrapPanicBackTupleNestedClean extra eff fdG paramsExpr retTyExpr regs pbs
          | .dag => mkWrapPanicBackTupleDagClean extra eff fdG nestedDagExpr regs pbs
          | .flat => pure (pbs, ← mkEqRefl pbs)
        return (bsClean, some pBacks)
      else
        return (← mkAppMFast wrapPBackName #[fdG, regsExpr, pbs], none)
    else
      return (← mkAppOptMFast ``List.nil #[some bcTy], none)
  let outTreeTy ← inferType (← mkAppMFast ``LeanDev.ITree.ITree.bind #[u', k])
  let mOut ← withLocalDeclD `s sumCleanTy fun s => mkLambdaFVars #[s] outTreeTy
  let flCont ← withLocalDeclD `res cleanOkTy fun res => do
    let (wrapped, _) ← mkWrappedOkAndPf res
    mkLambdaFVars #[res] (← mkAppMFast ``LeanDev.ITree.ITree.bind #[← mkBaseRet eff (← mkInlOut wrapped), k])
  let frCont ← withLocalDeclD `pbs cleanErrTy fun pbs => do
    let (wrapped, _) ← mkWrappedErrAndPf pbs
    mkLambdaFVars #[pbs] (← mkAppMFast ``LeanDev.ITree.ITree.bind #[← mkBaseRet eff (← mkInrOut wrapped), k])
  let resCont ← withLocalDeclD `s sumCleanTy fun s => do
    mkLambdaFVars #[s] (← mkAppOptMFast ``Sum.casesOn #[some cleanOkTy, some cleanErrTy, some mOut, some s, some flCont, some frCont])
  let rawOutTreeTy ← mkAppM ``LeanDev.ITree.ITree #[baseE, fnOutTy]
  let mRaw ← withLocalDeclD `s sumCleanTy fun s => mkLambdaFVars #[s] rawOutTreeTy
  let flMid ← withLocalDeclD `res cleanOkTy fun res => do
    mkLambdaFVars #[res] (← mkBaseRet eff (← mkInlOut (← mkAppOptMFast wrapRetName #[some eff, some fdG, some res])))
  let frMid ← withLocalDeclD `pbs cleanErrTy fun pbs => do
    mkLambdaFVars #[pbs] (← mkBaseRet eff (← mkInrOut (← mkAppOptMFast wrapPRetName #[some eff, some fdG, some pbs])))
  let midK ← withLocalDeclD `s sumCleanTy fun s => do
    mkLambdaFVars #[s] (← mkAppOptMFast ``Sum.casesOn #[some cleanOkTy, some cleanErrTy, some mRaw, some s, some flMid, some frMid])
  let pInlLam ← withLocalDeclD `res cleanOkTy fun res => do
    let pRaw0 ← if isMut then
      mkAppOptMFast wrapRetMutName #[some eff, some fdG, some (← mkEqRefl hmut),
        some res, some res, some (← mkAppOptM ``HEq.refl #[none, some res])]
    else
      mkAppOptMFast wrapRetPureName #[some eff, some fdG, some (← mkEqRefl hmut),
        some res, some res, some (← mkAppOptM ``HEq.refl #[none, some res])]
    let (_, pExtra?) ← mkWrappedOkAndPf res
    let pRaw ← match pExtra? with | some pExtra => mkEqTransFast pRaw0 pExtra | none => pure pRaw0
    let retInlFn ← withLocalDeclD `p fnRetTy fun p => do mkLambdaFVars #[p] (← mkBaseRet eff (← mkInlOut p))
    let pBaseRet ← mkCongrArgFast retInlFn pRaw
    mkLambdaFVars #[res] (← mkAppOptMFast ``LeanDev.LLBCSharp.itree_bind_congr_left
      #[none, none, none, none, none, some k, some pBaseRet])
  let pInrLam ← withLocalDeclD `pbs cleanErrTy fun pbs => do
    let pRaw0 ← if isMut then
      mkAppOptMFast wrapPRetMutName #[some eff, some fdG, some (← mkEqRefl hmut),
        some pbs, some pbs, some (← mkAppOptM ``HEq.refl #[none, some pbs])]
    else
      mkAppOptMFast wrapPRetPureName #[some eff, some fdG, some (← mkEqRefl hmut), some pbs]
    let (_, pExtra?) ← mkWrappedErrAndPf pbs
    let pRaw ← match pExtra? with | some pExtra => mkEqTransFast pRaw0 pExtra | none => pure pRaw0
    let retInrFn ← withLocalDeclD `bs listBcTy fun bs => do mkLambdaFVars #[bs] (← mkBaseRet eff (← mkInrOut bs))
    let pBaseRet ← mkCongrArgFast retInrFn pRaw
    mkLambdaFVars #[pbs] (← mkAppOptMFast ``LeanDev.LLBCSharp.itree_bind_congr_left
      #[none, none, none, none, none, some k, some pBaseRet])
  let pLam ← withLocalDeclD `s sumCleanTy fun s => do
    let pDist ← mkAppMFast ``LeanDev.LLBCSharp.bind_sum_casesOn #[s, flMid, frMid, k]
    let pCongr ← mkAppMFast ``LeanDev.LLBCSharp.sum_casesOn_eq_congr #[s, pInlLam, pInrLam]
    mkLambdaFVars #[s] (← mkEqTransFast pDist pCongr)
  let pBindLeft ← mkAppOptMFast ``LeanDev.LLBCSharp.itree_bind_congr_left
    #[none, none, none, some u', none, some k, some pWrap]
  let pBindWrap ← mkEqTransFast pBindLeft
    (← mkEqTransFast (← mkAppMFast ``LeanDev.ITree.bind_assoc #[gCall, midK, k])
      (← mkAppOptMFast ``LeanDev.LLBCSharp.itree_bind_congr #[none, none, none, some gCall, some gCall,
        none, some resCont, some (← mkEqRefl gCall), some pLam]))
  return some (gCall, resCont, pBindWrap)

private def unwrapWrapFnInBind? (extra : NameHashSet)
    (normSub : Expr → MetaM (Expr × Expr))
    (noUnwCtx : List (FVarId × Expr))
    (eff u' k : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  match_expr u' with
  | LeanDev.LLBCSharp.wrapFnToSem _ fdG g argVals =>
    unwrapWrapFnBody? .flat extra normSub noUnwCtx eff u' k fdG g argVals
  | LeanDev.LLBCSharp.wrapFnToSemNested _ fdG g argVals =>
    unwrapWrapFnBody? .nested extra normSub noUnwCtx eff u' k fdG g argVals
  | LeanDev.LLBCSharp.wrapFnToSemDag _ fdG g argVals =>
    unwrapWrapFnBody? .dag extra normSub noUnwCtx eff u' k fdG g argVals
  | LeanDev.LLBCSharp.wrapFnToSemPanic _ fdG g argVals =>
    unwrapWrapFnPanicBody? .flat extra eff u' k fdG g argVals
  | LeanDev.LLBCSharp.wrapFnToSemPanicNested _ fdG g argVals =>
    unwrapWrapFnPanicBody? .nested extra eff u' k fdG g argVals
  | LeanDev.LLBCSharp.wrapFnToSemPanicDag _ fdG g argVals =>
    unwrapWrapFnPanicBody? .dag extra eff u' k fdG g argVals
  | _ => return none

private def asTypedBackRaw? (u : Expr) : MetaM (Option (Expr × Expr × Expr × Expr × Expr)) := do
  match_expr u with
  | LeanDev.LLBCSharp.TypedBackClosure.raw eff inTys outTys b inVals =>
    return some (eff, inTys, outTys, b, inVals)
  | _ =>
    if u.isApp && u.getAppNumArgs == 1 then
      if let .proj ``LeanDev.LLBCSharp.TypedBackClosure 0 b := u.appFn! then
        let ty ← whnfCore (← inferType b)
        match_expr ty with
        | LeanDev.LLBCSharp.TypedBackClosure eff inTys outTys =>
          return some (eff, inTys, outTys, b, u.appArg!)
        | _ => return none
    return none

private def unwrapWrapBackInBind? (extra : NameHashSet) (eff u' k : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  if let some (eff', inTysRaw, outTysRaw, b, inVals) ← asTypedBackRaw? u' then
    let some inTys ← whnfList? extra inTysRaw | throwError "unwrapWrapBackInBind?: typed inTys"
    let some dvList ← whnfList? extra inVals | throwError "unwrapWrapBackInBind?: typed inVals"
    let (inArgs, pIn) ← decodeTupleWithProof extra true inTys dvList
    let rawFn ← mkAppOptMFast ``LeanDev.LLBCSharp.TypedBackClosure.raw
      #[some eff', some inTysRaw, some outTysRaw, some b]
    let pArg ← mkCongrArgFast rawFn pIn
    let pBindArg ← mkAppOptMFast ``LeanDev.LLBCSharp.itree_bind_congr_left
      #[none, none, none, some u', none, some k, some (← mkEqSymm pArg)]
    let pTo ← mkAppOptMFast ``LeanDev.LLBCSharp.bind_typedBackClosure_toDataTupleD
      #[some eff', some inTysRaw, some outTysRaw, some b, some inArgs, none, some k]
    let cleanFn ← mkAppOptMFast ``LeanDev.LLBCSharp.TypedBackClosure.clean
      #[some eff', some inTysRaw, some outTysRaw, some b]
    let bCall := mkApp cleanFn inArgs
    let outTy ← normalizeNativeTy (← mkAppM ``LeanDev.LLBCSharp.EraseTupleD #[outTysRaw])
    let outCont ← withLocalDeclD `out outTy fun out => do
      let dvOut ← mkAppMFast ``LeanDev.LLBCSharp.toDataTupleD #[outTysRaw, out]
      mkLambdaFVars #[out] (mkApp k dvOut)
    return some (bCall, outCont, ← mkEqTransFast pBindArg pTo)
  match_expr u' with
  | LeanDev.LLBCSharp.wrapBackClosure _ inTysRaw outTysRaw b inVals =>
    let some inTys ← whnfList? extra inTysRaw | throwError "unwrapWrapBackInBind?: inTys"
    let some dvList ← whnfList? extra inVals | throwError "unwrapWrapBackInBind?: inVals"
    let (inArgs, pIn) ← decodeTupleWithProof extra true inTys dvList
    let listDvTy ← mkAppM ``List #[mkConst ``LeanDev.LLBCSharp.DataVal]
    let pArg ← mkCongrArgFast (← withLocalDeclD `vs listDvTy fun vs => do
      mkLambdaFVars #[vs] (← mkAppOptMFast ``LeanDev.LLBCSharp.wrapBackClosure
        #[some eff, some inTysRaw, some outTysRaw, some b, some vs])) pIn
    let pTo ← mkAppOptMFast ``LeanDev.LLBCSharp.wrapBackClosure_toDataTupleD
      #[some eff, some inTysRaw, some outTysRaw, some b, some inArgs]
    let pWrap ← mkEqTransFast (← mkEqSymm pArg) pTo
    let bCall := mkApp b inArgs
    let outTy ← normalizeNativeTy (← mkAppM ``LeanDev.LLBCSharp.EraseTupleD #[outTysRaw])
    let outRetLam ← withLocalDeclD `out outTy fun out => do
      mkLambdaFVars #[out] (← mkBaseRet eff (← mkAppMFast ``LeanDev.LLBCSharp.toDataTupleD #[outTysRaw, out]))
    let outCont ← withLocalDeclD `out outTy fun out => do
      let dvOut ← mkAppMFast ``LeanDev.LLBCSharp.toDataTupleD #[outTysRaw, out]
      mkLambdaFVars #[out] (← mkAppMFast ``LeanDev.ITree.ITree.bind #[← mkBaseRet eff dvOut, k])
    let pBindLeft ← mkAppOptMFast ``LeanDev.LLBCSharp.itree_bind_congr_left
      #[none, none, none, some u', none, some k, some pWrap]
    let pAssoc ← mkAppMFast ``LeanDev.ITree.bind_assoc #[bCall, outRetLam, k]
    return some (bCall, outCont, ← mkEqTransFast pBindLeft pAssoc)
  | _ => return none

private partial def normalizeITree (extra : NameHashSet) (eff : Expr)
    (noUnwCtx : List (FVarId × Expr)) (ad? : Option RetAdapter) (e : Expr) : MetaM (Expr × Expr) := do
  let (w, pw) ← llbcWhnfUnstuck extra e
  if let some res ← normalizeCtrl? (normalizeITree extra eff noUnwCtx) ad? w pw then return res
  if let some res ← normalizeLoop (normalizeITree extra eff noUnwCtx) extra eff ad? w pw then return res
  let finishBind := fun (eff' rTy' sTy' : Expr) (lvls : List Level) (u u' k pu newTerm pStep : Expr) => do
    let (res, pRes) ← normalizeITree extra eff noUnwCtx ad? newTerm
    let pCongr ← if lvls == [Level.zero] then
        pure <| mkAppN (mkConst ``LeanDev.LLBCSharp.itree_bind_congr_left) #[eff', rTy', sTy', u', u, k, pu]
      else
        mkAppOptMFast ``LeanDev.LLBCSharp.itree_bind_congr_left
          #[none, none, none, some u', some u, some k, some pu]
    let pMid ← mkEqTransFast pStep pCongr
    return (res, ← mkEqTransFast (← mkEqTransFast pRes pMid) (← mkEqSymm pw))
  match_expr w with
  | LeanDev.ITree.ITree.ret _ _ v =>
    let some ad := ad? | return (w, ← mkEqSymm pw)
    let (vc, pv) ← ad.stripLeaf v
    let clean ← mkBaseRet eff vc
    let p₁ ← mkAppMFast ``LeanDev.ITree.bind_ret #[vc, ad.wrapK]
    let retF ← withLocalDeclD `x (← inferType v) fun x => do mkLambdaFVars #[x] (← mkBaseRet eff x)
    return (clean, ← mkEqTransFast (← mkEqTransFast p₁ (← mkCongrArgFast retF pv)) (← mkEqSymm pw))
  | LeanDev.ITree.ITree.unwind _ _ _ =>
    let some ad := ad? | return (w, ← mkEqSymm pw)
    let clean ← mkBaseSignal ``LeanDev.ITree.ITree.unwind eff ad.targetTy
    let p₁ ← mkAppOptMFast ``LeanDev.ITree.bind_unwind #[none, none, some ad.targetTy, some (← getITreeRetTy w), some ad.wrapK]
    return (clean, ← mkEqTransFast p₁ (← mkEqSymm pw))
  | LeanDev.ITree.ITree.abort _ _ _ =>
    let some ad := ad? | return (w, ← mkEqSymm pw)
    let clean ← mkBaseSignal ``LeanDev.ITree.ITree.abort eff ad.targetTy
    let p₁ ← mkAppOptMFast ``LeanDev.ITree.bind_abort #[none, none, some ad.targetTy, some (← getITreeRetTy w), some ad.wrapK]
    return (clean, ← mkEqTransFast p₁ (← mkEqSymm pw))
  | LeanDev.ITree.ITree.ub _ _ _ =>
    let some ad := ad? | return (w, ← mkEqSymm pw)
    let clean ← mkBaseSignal ``LeanDev.ITree.ITree.ub eff ad.targetTy
    let p₁ ← mkAppOptMFast ``LeanDev.ITree.bind_ub #[none, none, some ad.targetTy, some (← getITreeRetTy w), some ad.wrapK]
    return (clean, ← mkEqTransFast p₁ (← mkEqSymm pw))
  | LeanDev.ITree.ITree.later _ _ t =>
    let (t', pt) ← normalizeITree extra eff noUnwCtx ad? t
    let clean ← mkAppMFast ``LeanDev.ITree.ITree.later #[t']
    let pMid ← if let some ad := ad? then
        mkEqTransFast (← mkAppMFast ``LeanDev.ITree.bind_later #[t', ad.wrapK]) (← mkAppMFast ``LeanDev.LLBCSharp.itree_later_congr #[pt])
      else mkAppMFast ``LeanDev.LLBCSharp.itree_later_congr #[pt]
    return (clean, ← mkEqTransFast pMid (← mkEqSymm pw))
  | LeanDev.ITree.ITree.bind eff' rTy' sTy' u k =>
    let lvls := w.getAppFn.constLevels!
    let (u', pu) ← normalizeITree extra eff noUnwCtx none u
    if let some (newTerm, pCtrl) ← distributeBindCtrl? u' k then
      return (← finishBind eff' rTy' sTy' lvls u u' k pu newTerm (← mkEqSymm pCtrl))
    if let some (gCall, resCont, pWrap) ← unwrapWrapFnInBind? extra (normalizeITree extra eff noUnwCtx none) noUnwCtx eff u' k then
      return (← finishBind eff' rTy' sTy' lvls u u' k pu (← mkAppMFast ``LeanDev.ITree.ITree.bind #[gCall, resCont]) (← mkEqSymm pWrap))
    if let some (bCall, outCont, pWrap) ← unwrapWrapBackInBind? extra eff u' k then
      return (← finishBind eff' rTy' sTy' lvls u u' k pu (← mkAppMFast ``LeanDev.ITree.ITree.bind #[bCall, outCont]) (← mkEqSymm pWrap))
    match_expr u' with
    | LeanDev.ITree.ITree.ret _ _ r =>
      let rhsBeta := k.beta #[r]
      let pBeta ← if lvls == [Level.zero] then
          pure <| mkDefEqProofOf (Level.succ Level.zero)
            (mkApp2 (mkConst ``LeanDev.ITree.ITree lvls) eff' sTy') rhsBeta (mkApp k r)
        else mkDefEqProof rhsBeta (mkApp k r)
      let pBind ← mkEqSymm (mkAppN (mkConst ``LeanDev.ITree.bind_ret lvls) #[eff', rTy', sTy', r, k])
      return (← finishBind eff' rTy' sTy' lvls u u' k pu rhsBeta (← mkEqTransFast pBeta pBind))
    | LeanDev.ITree.ITree.unwind _ _ _ =>
      let pB ← mkAppOptMFast ``LeanDev.ITree.bind_unwind #[none, none, some rTy', some sTy', some k]
      return (← finishBind eff' rTy' sTy' lvls u u' k pu (← mkBaseSignal ``LeanDev.ITree.ITree.unwind eff sTy') (← mkEqSymm pB))
    | LeanDev.ITree.ITree.abort _ _ _ =>
      let pB ← mkAppOptMFast ``LeanDev.ITree.bind_abort #[none, none, some rTy', some sTy', some k]
      return (← finishBind eff' rTy' sTy' lvls u u' k pu (← mkBaseSignal ``LeanDev.ITree.ITree.abort eff sTy') (← mkEqSymm pB))
    | LeanDev.ITree.ITree.ub _ _ _ =>
      let pB ← mkAppOptMFast ``LeanDev.ITree.bind_ub #[none, none, some rTy', some sTy', some k]
      return (← finishBind eff' rTy' sTy' lvls u u' k pu (← mkBaseSignal ``LeanDev.ITree.ITree.ub eff sTy') (← mkEqSymm pB))
    | LeanDev.ITree.ITree.later _ _ u₁ =>
      let pB := mkAppN (mkConst ``LeanDev.ITree.bind_later lvls) #[eff', rTy', sTy', u₁, k]
      let inner := mkAppN (mkConst ``LeanDev.ITree.ITree.bind lvls) #[eff', rTy', sTy', u₁, k]
      let laterT := mkAppN (mkConst ``LeanDev.ITree.ITree.later lvls) #[eff', sTy', inner]
      return (← finishBind eff' rTy' sTy' lvls u u' k pu laterT (← mkEqSymm pB))
    | LeanDev.ITree.ITree.bind _ rTy1 _ u₁ u₂ =>
      let kNew ← withLocalDeclD `x rTy1 fun x => do
        mkLambdaFVars #[x] (mkAppN (mkConst ``LeanDev.ITree.ITree.bind lvls) #[eff', rTy', sTy', u₂.beta #[x], k])
      let newTerm := mkAppN (mkConst ``LeanDev.ITree.ITree.bind lvls) #[eff', rTy1, sTy', u₁, kNew]
      let pB := mkAppN (mkConst ``LeanDev.ITree.bind_assoc lvls) #[eff', rTy1, rTy', sTy', u₁, u₂, k]
      let some (_, _, rhsB) := (← inferType pB).eq? | throwError "normalizeITree: bind_assoc"
      let pStep ← mkEqTransFast (← mkDefEqProof newTerm rhsB) (← mkEqSymm pB)
      return (← finishBind eff' rTy' sTy' lvls u u' k pu newTerm pStep)
    | _ =>
      let uResTy ← getITreeRetTy u'
      let (kClean, pk) ← withLocalDeclD `x uResTy fun x => do
        let (kc, p) ← normalizeITree extra eff noUnwCtx ad? (k.beta #[x])
        let p' ← match (← inferType p).eq? with
          | some (_, _, pRhs) => mkEqTransFast p (← mkDefEqProof pRhs (mkApp k x))
          | none => pure p
        pure (← mkLambdaFVars #[x] kc, ← mkLambdaFVars #[x] p')
      let clean ← mkAppMFast ``LeanDev.ITree.ITree.bind #[u', kClean]
      let p₁ ←
        if let some ad := ad? then
          let pA ← mkAppMFast ``LeanDev.ITree.bind_assoc #[u', kClean, ad.wrapK]
          let pC ← mkAppOptMFast ``LeanDev.LLBCSharp.itree_bind_congr
            #[none, none, none, some u', some u, none, some k, some pu, some pk]
          mkEqTransFast pA pC
        else
          mkAppOptMFast ``LeanDev.LLBCSharp.itree_bind_congr
            #[none, none, none, some u', some u, some kClean, some k, some pu, some pk]
      return (clean, ← mkEqTransFast p₁ (← mkEqSymm pw))
  | _ =>
    if let some (eff', inTysRaw, outTysRaw, b, inVals) ← asTypedBackRaw? w then
      let some inTys ← whnfList? extra inTysRaw | throwError "normalizeITree: typed inTys"
      let some dvList ← whnfList? extra inVals | throwError "normalizeITree: typed inVals"
      let (inArgs, pIn) ← decodeTupleWithProof extra true inTys dvList
      let rawFn ← mkAppOptMFast ``LeanDev.LLBCSharp.TypedBackClosure.raw
        #[some eff', some inTysRaw, some outTysRaw, some b]
      let pArg ← mkCongrArgFast rawFn pIn
      let pSpec ← mkAppOptMFast ``LeanDev.LLBCSharp.TypedBackClosure.hspec
        #[some eff', some inTysRaw, some outTysRaw, some b, some inArgs]
      let cleanFn ← mkAppOptMFast ``LeanDev.LLBCSharp.TypedBackClosure.clean
        #[some eff', some inTysRaw, some outTysRaw, some b]
      let outTy ← normalizeNativeTy (← mkAppM ``LeanDev.LLBCSharp.EraseTupleD #[outTysRaw])
      let retOutLam ← withLocalDeclD `out outTy fun out => do
        mkLambdaFVars #[out] (← mkBaseRet eff' (← mkAppMFast ``LeanDev.LLBCSharp.toDataTupleD #[outTysRaw, out]))
      let rhs ← mkAppMFast ``LeanDev.ITree.ITree.bind #[mkApp cleanFn inArgs, retOutLam]
      let pfLhsRhs ← mkEqTransFast pw (← mkEqSymm (← mkEqTransFast pSpec pArg))
      let (clean, pfCleanRhs) ← normalizeITree extra eff noUnwCtx ad? rhs
      return (clean, ← mkEqTransFast pfCleanRhs (← mkEqSymm pfLhsRhs))
    match_expr w with
    | LeanDev.LLBCSharp.wrapBackClosure _ inTysRaw outTysRaw b inVals =>
      let some inTys ← whnfList? extra inTysRaw | throwError "normalizeITree: wrapBackClosure inTys"
      let some dvList ← whnfList? extra inVals | throwError "normalizeITree: wrapBackClosure inVals"
      let (inArgs, pIn) ← decodeTupleWithProof extra true inTys dvList
      let listDvTy ← mkAppM ``List #[mkConst ``LeanDev.LLBCSharp.DataVal]
      let pArg ← mkCongrArgFast (← withLocalDeclD `vs listDvTy fun vs => do
        mkLambdaFVars #[vs] (← mkAppOptMFast ``LeanDev.LLBCSharp.wrapBackClosure
          #[some eff, some inTysRaw, some outTysRaw, some b, some vs])) pIn
      let pTo ← mkAppOptMFast ``LeanDev.LLBCSharp.wrapBackClosure_toDataTupleD
        #[some eff, some inTysRaw, some outTysRaw, some b, some inArgs]
      let outTy ← normalizeNativeTy (← mkAppM ``LeanDev.LLBCSharp.EraseTupleD #[outTysRaw])
      let retOutLam ← withLocalDeclD `out outTy fun out => do
        mkLambdaFVars #[out] (← mkBaseRet eff (← mkAppMFast ``LeanDev.LLBCSharp.toDataTupleD #[outTysRaw, out]))
      let rhs ← mkAppMFast ``LeanDev.ITree.ITree.bind #[mkApp b inArgs, retOutLam]
      let pfLhsRhs ← mkEqTransFast pw (← mkEqTransFast (← mkEqSymm pArg) pTo)
      let (clean, pfCleanRhs) ← normalizeITree extra eff noUnwCtx ad? rhs
      return (clean, ← mkEqTransFast pfCleanRhs (← mkEqSymm pfLhsRhs))
    | _ => pure ()
    if let some (rhs, hEq) ← normalizeDataValRec? extra w then
      let pfLhsRhs ← mkEqTransFast pw hEq
      let (clean, pfCleanRhs) ← normalizeITree extra eff noUnwCtx ad? rhs
      return (clean, ← mkEqTransFast pfCleanRhs (← mkEqSymm pfLhsRhs))
    if let some res ← normalizeDataValUnreduced? (normalizeITree extra eff noUnwCtx) ad? w pw then
      return res
    if let some ad := ad? then throwError "normalizeITree: unexpected raw tail {w} for target {ad.targetTy}"
    return (w, ← mkEqSymm pw)

private def normalizeSingleBackWithTys (extra : NameHashSet) (eff inTysExpr outTysExpr bRaw : Expr) :
    MetaM (Expr × Expr) := do
  let some outTys ← whnfList? extra outTysExpr | throwError "normalizeSingleBack: outTys"
  let yTy ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.EraseTupleD #[inTysExpr])
  let outCleanTy ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.EraseTupleD #[outTysExpr])
  let toTupleFn ← mkAppM ``LeanDev.LLBCSharp.toDataTupleD #[outTysExpr]
  let bAd ← mkRetAdapter eff outCleanTy toTupleFn fun dvListExpr => do
    let some dvList ← whnfList? extra dvListExpr | throwError "normalizeSingleBack: expected List DataVal"
    decodeTupleWithProof extra true outTys dvList
  let b₀ ← match_expr (← llbcWhnf extra bRaw) with
    | LeanDev.LLBCSharp.normalizeBackIn _ _ b₀ => pure b₀
    | _ => throwError "normalizeSingleBack: expected normalizeBackIn, got {bRaw}"
  let (bClean, hb) ← withLocalDeclD `y yTy fun y => do
    let rhsCall := mkApp b₀ (← mkAppM ``LeanDev.LLBCSharp.toDataTupleD #[inTysExpr, y])
    let (bc, pb) ← normalizeITree extra eff [] (some bAd) rhsCall
    pure (← mkLambdaFVars #[y] bc, ← mkLambdaFVars #[y] pb)
  let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackClosure_eq_normalizeBackIn
    #[some eff, some inTysExpr, some outTysExpr, some bClean, some b₀, some hb]
  return (bClean, pf)

private def normalizeSingleBack (extra : NameHashSet) (eff fd rExpr bRaw : Expr) :
    MetaM (Expr × Expr) := do
  let retTyExpr ← mkAppM ``LeanDev.LLBCSharp.FunDecl.retTy #[fd]
  let inTysExpr ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.Ty.mutBorrowDataTysAt #[rExpr, retTyExpr])
  let outTysExpr ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.backOutDataTysAt #[fd, rExpr])
  normalizeSingleBackWithTys extra eff inTysExpr outTysExpr bRaw

private def normalizeSingleBackOuter (extra : NameHashSet) (eff fd rExpr bRaw : Expr) :
    MetaM (Expr × Expr) := do
  let retTyExpr ← mkAppM ``LeanDev.LLBCSharp.FunDecl.retTy #[fd]
  let inTysExpr ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.Ty.mutBorrowDataTysAt #[rExpr, retTyExpr])
  let outTysExpr ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.outerBackOutDataTysAt #[fd, rExpr])
  normalizeSingleBackWithTys extra eff inTysExpr outTysExpr bRaw

private partial def normalizeBackTuple (extra : NameHashSet) (eff fd : Expr)
    (regs backs : List Expr) : MetaM (Expr × Expr) := do
  let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
  let nilBc ← mkAppOptM ``List.nil #[some bcTy]
  match regs, backs with
  | [], [] => return (mkConst ``Unit.unit, ← mkEqRefl nilBc)
  | [r], [b] =>
    let (bc, pb) ← normalizeSingleBack extra eff fd r b
    let consOne ← withLocalDeclD `x bcTy fun x => do mkLambdaFVars #[x] (← mkAppM ``List.cons #[x, nilBc])
    return (bc, ← mkCongrArg consOne pb)
  | r :: r₁ :: rs, b :: bs =>
    let (bcHd, pHd) ← normalizeSingleBack extra eff fd r b
    let (bcTl, pTl) ← normalizeBackTuple extra eff fd (r₁ :: rs) bs
    let consFn ← withLocalDeclD `x bcTy fun x => do
      withLocalDeclD `xs (← mkAppM ``List #[bcTy]) fun xs => do
        mkLambdaFVars #[x, xs] (← mkAppM ``List.cons #[x, xs])
    return (← mkAppM ``Prod.mk #[bcHd, bcTl], ← mkCongr (← mkCongrArg consFn pHd) pTl)
  | _, _ => throwError "normalizeBackTuple: length mismatch ({regs.length} vs {backs.length})"

private partial def normalizeBackTupleNested (extra : NameHashSet) (eff fd paramsExpr retTyExpr : Expr)
    (regs backs : List Expr) : MetaM (Expr × Expr × Expr) := do
  let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
  let nilBc ← mkAppOptM ``List.nil #[some bcTy]
  match regs, backs with
  | [], [] => return (mkConst ``Unit.unit, nilBc, ← mkEqRefl nilBc)
  | [r], _ =>
    let isInnerExpr ← stage1Whnf extra
      (← mkAppM ``LeanDev.LLBCSharp.isNestedInnerRegion #[paramsExpr, retTyExpr, r])
    if isInnerExpr.isAppOf ``Bool.true then
      let [bPipe, bMain] := backs
        | throwError "normalizeBackTupleNested: expected 2 closures for nested inner region {r}, got {backs.length}"
      let inPipe ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeInDataTysAt #[fd, r])
      let outPipe ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeOutDataTysAt #[fd, r])
      let inMain ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainInDataTysAt #[fd, r])
      let outMain ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainOutDataTysAt #[fd, r])
      let (bcP, pP) ← normalizeSingleBackWithTys extra eff inPipe outPipe bPipe
      let (bcM, pM) ← normalizeSingleBackWithTys extra eff inMain outMain bMain
      let bcPair ← mkAppM ``Prod.mk #[bcP, bcM]
      let rawList ← mkAppM ``List.cons #[bPipe, ← mkAppM ``List.cons #[bMain, nilBc]]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackTupleNested_single_inner
        #[some eff, some fd, some r, some (← mkEqRefl isInnerExpr), some bcPair, some bcP, some bcM,
          some (← mkAppOptM ``HEq.refl #[none, some bcPair]), some bPipe, some bMain, some pP, some pM]
      return (bcPair, rawList, pf)
    else
      let [bMain] := backs
        | throwError "normalizeBackTupleNested: expected 1 closure for outer region {r}, got {backs.length}"
      let (bcM, pM) ← normalizeSingleBackOuter extra eff fd r bMain
      let rawList ← mkAppM ``List.cons #[bMain, nilBc]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackTupleNested_single_outer
        #[some eff, some fd, some r, some (← mkEqRefl isInnerExpr), some bcM, some bcM,
          some (← mkAppOptM ``HEq.refl #[none, some bcM]), some bMain, some pM]
      return (bcM, rawList, pf)
  | r :: r₁ :: rs, _ =>
    let isInnerExpr ← stage1Whnf extra
      (← mkAppM ``LeanDev.LLBCSharp.isNestedInnerRegion #[paramsExpr, retTyExpr, r])
    let tlRegsExpr ← mkListLit (mkConst ``LeanDev.LLBCSharp.RegionVar) (r₁ :: rs)
    let _ := tlRegsExpr
    if isInnerExpr.isAppOf ``Bool.true then
      let bPipe :: bMain :: bs := backs
        | throwError "normalizeBackTupleNested: expected ≥2 closures for nested inner region {r}"
      let inPipe ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeInDataTysAt #[fd, r])
      let outPipe ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeOutDataTysAt #[fd, r])
      let inMain ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainInDataTysAt #[fd, r])
      let outMain ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainOutDataTysAt #[fd, r])
      let (bcP, pP) ← normalizeSingleBackWithTys extra eff inPipe outPipe bPipe
      let (bcM, pM) ← normalizeSingleBackWithTys extra eff inMain outMain bMain
      let (bcTl, btlRaw, pTl) ← normalizeBackTupleNested extra eff fd paramsExpr retTyExpr (r₁ :: rs) bs
      let bcPair ← mkAppM ``Prod.mk #[bcP, bcM]
      let bcAll ← mkAppM ``Prod.mk #[bcPair, bcTl]
      let rawList ← mkAppM ``List.cons #[bPipe, ← mkAppM ``List.cons #[bMain, btlRaw]]
      let rsTailExpr ← mkListLit (mkConst ``LeanDev.LLBCSharp.RegionVar) rs
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackTupleNested_cons_inner
        #[some eff, some fd, some r, some r₁, some rsTailExpr, some (← mkEqRefl isInnerExpr),
          some bcAll, some bcP, some bcM, some bcTl,
          some (← mkAppOptM ``HEq.refl #[none, some bcAll]),
          some bPipe, some bMain, some btlRaw, some pP, some pM, some pTl]
      return (bcAll, rawList, pf)
    else
      let bMain :: bs := backs
        | throwError "normalizeBackTupleNested: expected ≥1 closure for outer region {r}"
      let (bcM, pM) ← normalizeSingleBackOuter extra eff fd r bMain
      let (bcTl, btlRaw, pTl) ← normalizeBackTupleNested extra eff fd paramsExpr retTyExpr (r₁ :: rs) bs
      let bcAll ← mkAppM ``Prod.mk #[bcM, bcTl]
      let rawList ← mkAppM ``List.cons #[bMain, btlRaw]
      let rsTailExpr ← mkListLit (mkConst ``LeanDev.LLBCSharp.RegionVar) rs
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackTupleNested_cons_outer
        #[some eff, some fd, some r, some r₁, some rsTailExpr, some (← mkEqRefl isInnerExpr),
          some bcAll, some bcM, some bcTl,
          some (← mkAppOptM ``HEq.refl #[none, some bcAll]),
          some bMain, some btlRaw, some pM, some pTl]
      return (bcAll, rawList, pf)
  | _, _ => throwError "normalizeBackTupleNested: unexpected region/back list ({regs.length} vs {backs.length})"

private def normalizeSingleBackDagMain (extra : NameHashSet) (eff fd rExpr bRaw : Expr) :
    MetaM (Expr × Expr) := do
  let inTysExpr ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainInDataTysDagAt #[fd, rExpr])
  let outTysExpr ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainOutDataTysDagAt #[fd, rExpr])
  normalizeSingleBackWithTys extra eff inTysExpr outTysExpr bRaw

private partial def normalizeBackTupleDag (extra : NameHashSet) (eff fd nestedDagExpr : Expr)
    (regs backs : List Expr) : MetaM (Expr × Expr × Expr) := do
  let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
  let nilBc ← mkAppOptM ``List.nil #[some bcTy]
  match regs, backs with
  | [], [] => return (mkConst ``Unit.unit, nilBc, ← mkEqRefl nilBc)
  | [r], _ =>
    let isInnerExpr ← stage1Whnf extra (← mkAppM ``List.contains #[nestedDagExpr, r])
    if isInnerExpr.isAppOf ``Bool.true then
      let [bPipe, bMain] := backs
        | throwError "normalizeBackTupleDag: expected 2 closures for nested inner region {r}, got {backs.length}"
      let inPipe ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeInDataTysDagAt #[fd, r])
      let outPipe ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeOutDataTysDagAt #[fd, r])
      let inMain ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainInDataTysDagAt #[fd, r])
      let outMain ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainOutDataTysDagAt #[fd, r])
      let (bcP, pP) ← normalizeSingleBackWithTys extra eff inPipe outPipe bPipe
      let (bcM, pM) ← normalizeSingleBackWithTys extra eff inMain outMain bMain
      let bcPair ← mkAppM ``Prod.mk #[bcP, bcM]
      let rawList ← mkAppM ``List.cons #[bPipe, ← mkAppM ``List.cons #[bMain, nilBc]]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackTupleDag_single_inner
        #[some eff, some fd, some r, some (← mkEqRefl isInnerExpr), some bcPair, some bcP, some bcM,
          some (← mkAppOptM ``HEq.refl #[none, some bcPair]), some bPipe, some bMain, some pP, some pM]
      return (bcPair, rawList, pf)
    else
      let [bMain] := backs
        | throwError "normalizeBackTupleDag: expected 1 closure for outer region {r}, got {backs.length}"
      let (bcM, pM) ← normalizeSingleBackDagMain extra eff fd r bMain
      let rawList ← mkAppM ``List.cons #[bMain, nilBc]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackTupleDag_single_outer
        #[some eff, some fd, some r, some (← mkEqRefl isInnerExpr), some bcM, some bcM,
          some (← mkAppOptM ``HEq.refl #[none, some bcM]), some bMain, some pM]
      return (bcM, rawList, pf)
  | r :: r₁ :: rs, _ =>
    let isInnerExpr ← stage1Whnf extra (← mkAppM ``List.contains #[nestedDagExpr, r])
    if isInnerExpr.isAppOf ``Bool.true then
      let bPipe :: bMain :: bs := backs
        | throwError "normalizeBackTupleDag: expected ≥2 closures for nested inner region {r}"
      let inPipe ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeInDataTysDagAt #[fd, r])
      let outPipe ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeOutDataTysDagAt #[fd, r])
      let inMain ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainInDataTysDagAt #[fd, r])
      let outMain ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainOutDataTysDagAt #[fd, r])
      let (bcP, pP) ← normalizeSingleBackWithTys extra eff inPipe outPipe bPipe
      let (bcM, pM) ← normalizeSingleBackWithTys extra eff inMain outMain bMain
      let (bcTl, btlRaw, pTl) ← normalizeBackTupleDag extra eff fd nestedDagExpr (r₁ :: rs) bs
      let bcPair ← mkAppM ``Prod.mk #[bcP, bcM]
      let bcAll ← mkAppM ``Prod.mk #[bcPair, bcTl]
      let rawList ← mkAppM ``List.cons #[bPipe, ← mkAppM ``List.cons #[bMain, btlRaw]]
      let rsTailExpr ← mkListLit (mkConst ``LeanDev.LLBCSharp.RegionVar) rs
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackTupleDag_cons_inner
        #[some eff, some fd, some r, some r₁, some rsTailExpr, some (← mkEqRefl isInnerExpr),
          some bcAll, some bcP, some bcM, some bcTl,
          some (← mkAppOptM ``HEq.refl #[none, some bcAll]),
          some bPipe, some bMain, some btlRaw, some pP, some pM, some pTl]
      return (bcAll, rawList, pf)
    else
      let bMain :: bs := backs
        | throwError "normalizeBackTupleDag: expected ≥1 closure for outer region {r}"
      let (bcM, pM) ← normalizeSingleBackDagMain extra eff fd r bMain
      let (bcTl, btlRaw, pTl) ← normalizeBackTupleDag extra eff fd nestedDagExpr (r₁ :: rs) bs
      let bcAll ← mkAppM ``Prod.mk #[bcM, bcTl]
      let rawList ← mkAppM ``List.cons #[bMain, btlRaw]
      let rsTailExpr ← mkListLit (mkConst ``LeanDev.LLBCSharp.RegionVar) rs
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapBackTupleDag_cons_outer
        #[some eff, some fd, some r, some r₁, some rsTailExpr, some (← mkEqRefl isInnerExpr),
          some bcAll, some bcM, some bcTl,
          some (← mkAppOptM ``HEq.refl #[none, some bcAll]),
          some bMain, some btlRaw, some pM, some pTl]
      return (bcAll, rawList, pf)
  | _, _ => throwError "normalizeBackTupleDag: unexpected region/back list ({regs.length} vs {backs.length})"

private def normalizeSinglePanicBack (extra : NameHashSet) (eff fd rExpr bRaw : Expr) :
    MetaM (Expr × Expr) := do
  let inTysExpr ← mkAppOptM ``List.nil #[some (mkConst ``LeanDev.LLBCSharp.DataTy)]
  let outTysExpr ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.backOutDataTysAt #[fd, rExpr])
  normalizeSingleBackWithTys extra eff inTysExpr outTysExpr bRaw

private partial def normalizePanicBackTuple (extra : NameHashSet) (eff fd : Expr)
    (regs backs : List Expr) : MetaM (Expr × Expr) := do
  let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
  let nilBc ← mkAppOptM ``List.nil #[some bcTy]
  match regs, backs with
  | [], [] => return (mkConst ``Unit.unit, ← mkEqRefl nilBc)
  | [r], [b] =>
    let (bc, pb) ← normalizeSinglePanicBack extra eff fd r b
    let consOne ← withLocalDeclD `x bcTy fun x => do mkLambdaFVars #[x] (← mkAppM ``List.cons #[x, nilBc])
    return (bc, ← mkCongrArg consOne pb)
  | r :: r₁ :: rs, b :: bs =>
    let (bcHd, pHd) ← normalizeSinglePanicBack extra eff fd r b
    let (bcTl, pTl) ← normalizePanicBackTuple extra eff fd (r₁ :: rs) bs
    let consFn ← withLocalDeclD `x bcTy fun x => do
      withLocalDeclD `xs (← mkAppM ``List #[bcTy]) fun xs => do
        mkLambdaFVars #[x, xs] (← mkAppM ``List.cons #[x, xs])
    return (← mkAppM ``Prod.mk #[bcHd, bcTl], ← mkCongr (← mkCongrArg consFn pHd) pTl)
  | _, _ => throwError "normalizePanicBackTuple: length mismatch ({regs.length} vs {backs.length})"

private partial def normalizePanicBackTupleNested (extra : NameHashSet)
    (eff fd paramsExpr retTyExpr : Expr) (regs backs : List Expr) : MetaM (Expr × Expr × Expr) := do
  let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
  let nilBc ← mkAppOptM ``List.nil #[some bcTy]
  let nilDty ← mkAppOptM ``List.nil #[some (mkConst ``LeanDev.LLBCSharp.DataTy)]
  match regs, backs with
  | [], [] => return (mkConst ``Unit.unit, nilBc, ← mkEqRefl nilBc)
  | [r], _ =>
    let isInnerExpr ← stage1Whnf extra
      (← mkAppM ``LeanDev.LLBCSharp.isNestedInnerRegion #[paramsExpr, retTyExpr, r])
    if isInnerExpr.isAppOf ``Bool.true then
      let [bPipe, bMain] := backs
        | throwError "normalizePanicBackTupleNested: expected 2 closures for inner region {r}, got {backs.length}"
      let inPipe ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeInDataTysPanicAt #[fd, r])
      let outPipe ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeOutDataTysPanicAt #[fd, r])
      let inMain ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainInDataTysPanicAt #[fd, r])
      let outMain ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainOutDataTysAt #[fd, r])
      let (bcP, pP) ← normalizeSingleBackWithTys extra eff inPipe outPipe bPipe
      let (bcM, pM) ← normalizeSingleBackWithTys extra eff inMain outMain bMain
      let bcPair ← mkAppM ``Prod.mk #[bcP, bcM]
      let rawList ← mkAppM ``List.cons #[bPipe, ← mkAppM ``List.cons #[bMain, nilBc]]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapPanicBackTupleNested_single_inner
        #[some eff, some fd, some r, some (← mkEqRefl isInnerExpr), some bcPair, some bcP, some bcM,
          some (← mkAppOptM ``HEq.refl #[none, some bcPair]), some bPipe, some bMain, some pP, some pM]
      return (bcPair, rawList, pf)
    else
      let [bMain] := backs
        | throwError "normalizePanicBackTupleNested: expected 1 closure for outer region {r}, got {backs.length}"
      let outMain ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.outerBackOutDataTysPanicAt #[fd, r])
      let (bcM, pM) ← normalizeSingleBackWithTys extra eff nilDty outMain bMain
      let rawList ← mkAppM ``List.cons #[bMain, nilBc]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapPanicBackTupleNested_single_outer
        #[some eff, some fd, some r, some (← mkEqRefl isInnerExpr), some bcM, some bcM,
          some (← mkAppOptM ``HEq.refl #[none, some bcM]), some bMain, some pM]
      return (bcM, rawList, pf)
  | r :: r₁ :: rs, _ =>
    let isInnerExpr ← stage1Whnf extra
      (← mkAppM ``LeanDev.LLBCSharp.isNestedInnerRegion #[paramsExpr, retTyExpr, r])
    if isInnerExpr.isAppOf ``Bool.true then
      let bPipe :: bMain :: bs := backs
        | throwError "normalizePanicBackTupleNested: expected ≥2 closures for inner region {r}"
      let inPipe ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeInDataTysPanicAt #[fd, r])
      let outPipe ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeOutDataTysPanicAt #[fd, r])
      let inMain ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainInDataTysPanicAt #[fd, r])
      let outMain ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainOutDataTysAt #[fd, r])
      let (bcP, pP) ← normalizeSingleBackWithTys extra eff inPipe outPipe bPipe
      let (bcM, pM) ← normalizeSingleBackWithTys extra eff inMain outMain bMain
      let (bcTl, btlRaw, pTl) ← normalizePanicBackTupleNested extra eff fd paramsExpr retTyExpr (r₁ :: rs) bs
      let bcPair ← mkAppM ``Prod.mk #[bcP, bcM]
      let bcAll ← mkAppM ``Prod.mk #[bcPair, bcTl]
      let rawList ← mkAppM ``List.cons #[bPipe, ← mkAppM ``List.cons #[bMain, btlRaw]]
      let rsTailExpr ← mkListLit (mkConst ``LeanDev.LLBCSharp.RegionVar) rs
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapPanicBackTupleNested_cons_inner
        #[some eff, some fd, some r, some r₁, some rsTailExpr, some (← mkEqRefl isInnerExpr),
          some bcAll, some bcP, some bcM, some bcTl,
          some (← mkAppOptM ``HEq.refl #[none, some bcAll]),
          some bPipe, some bMain, some btlRaw, some pP, some pM, some pTl]
      return (bcAll, rawList, pf)
    else
      let bMain :: bs := backs
        | throwError "normalizePanicBackTupleNested: expected ≥1 closure for outer region {r}"
      let outMain ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.outerBackOutDataTysPanicAt #[fd, r])
      let (bcM, pM) ← normalizeSingleBackWithTys extra eff nilDty outMain bMain
      let (bcTl, btlRaw, pTl) ← normalizePanicBackTupleNested extra eff fd paramsExpr retTyExpr (r₁ :: rs) bs
      let bcAll ← mkAppM ``Prod.mk #[bcM, bcTl]
      let rawList ← mkAppM ``List.cons #[bMain, btlRaw]
      let rsTailExpr ← mkListLit (mkConst ``LeanDev.LLBCSharp.RegionVar) rs
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapPanicBackTupleNested_cons_outer
        #[some eff, some fd, some r, some r₁, some rsTailExpr, some (← mkEqRefl isInnerExpr),
          some bcAll, some bcM, some bcTl,
          some (← mkAppOptM ``HEq.refl #[none, some bcAll]),
          some bMain, some btlRaw, some pM, some pTl]
      return (bcAll, rawList, pf)
  | _, _ => throwError "normalizePanicBackTupleNested: unexpected region/back list ({regs.length} vs {backs.length})"

private partial def normalizePanicBackTupleDag (extra : NameHashSet)
    (eff fd nestedDagExpr : Expr) (regs backs : List Expr) : MetaM (Expr × Expr × Expr) := do
  let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
  let nilBc ← mkAppOptM ``List.nil #[some bcTy]
  match regs, backs with
  | [], [] => return (mkConst ``Unit.unit, nilBc, ← mkEqRefl nilBc)
  | [r], _ =>
    let isInnerExpr ← stage1Whnf extra (← mkAppM ``List.contains #[nestedDagExpr, r])
    let inMain ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainInDataTysDagPanicAt #[fd, r])
    let outMain ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainOutDataTysDagPanicAt #[fd, r])
    if isInnerExpr.isAppOf ``Bool.true then
      let [bPipe, bMain] := backs
        | throwError "normalizePanicBackTupleDag: expected 2 closures for inner region {r}, got {backs.length}"
      let inPipe ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeInDataTysDagPanicAt #[fd, r])
      let outPipe ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeOutDataTysDagPanicAt #[fd, r])
      let (bcP, pP) ← normalizeSingleBackWithTys extra eff inPipe outPipe bPipe
      let (bcM, pM) ← normalizeSingleBackWithTys extra eff inMain outMain bMain
      let bcPair ← mkAppM ``Prod.mk #[bcP, bcM]
      let rawList ← mkAppM ``List.cons #[bPipe, ← mkAppM ``List.cons #[bMain, nilBc]]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapPanicBackTupleDag_single_inner
        #[some eff, some fd, some r, some (← mkEqRefl isInnerExpr), some bcPair, some bcP, some bcM,
          some (← mkAppOptM ``HEq.refl #[none, some bcPair]), some bPipe, some bMain, some pP, some pM]
      return (bcPair, rawList, pf)
    else
      let [bMain] := backs
        | throwError "normalizePanicBackTupleDag: expected 1 closure for outer region {r}, got {backs.length}"
      let (bcM, pM) ← normalizeSingleBackWithTys extra eff inMain outMain bMain
      let rawList ← mkAppM ``List.cons #[bMain, nilBc]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapPanicBackTupleDag_single_outer
        #[some eff, some fd, some r, some (← mkEqRefl isInnerExpr), some bcM, some bcM,
          some (← mkAppOptM ``HEq.refl #[none, some bcM]), some bMain, some pM]
      return (bcM, rawList, pf)
  | r :: r₁ :: rs, _ =>
    let isInnerExpr ← stage1Whnf extra (← mkAppM ``List.contains #[nestedDagExpr, r])
    let inMain ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainInDataTysDagPanicAt #[fd, r])
    let outMain ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.mainOutDataTysDagPanicAt #[fd, r])
    if isInnerExpr.isAppOf ``Bool.true then
      let bPipe :: bMain :: bs := backs
        | throwError "normalizePanicBackTupleDag: expected ≥2 closures for inner region {r}"
      let inPipe ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeInDataTysDagPanicAt #[fd, r])
      let outPipe ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.pipeOutDataTysDagPanicAt #[fd, r])
      let (bcP, pP) ← normalizeSingleBackWithTys extra eff inPipe outPipe bPipe
      let (bcM, pM) ← normalizeSingleBackWithTys extra eff inMain outMain bMain
      let (bcTl, btlRaw, pTl) ← normalizePanicBackTupleDag extra eff fd nestedDagExpr (r₁ :: rs) bs
      let bcPair ← mkAppM ``Prod.mk #[bcP, bcM]
      let bcAll ← mkAppM ``Prod.mk #[bcPair, bcTl]
      let rawList ← mkAppM ``List.cons #[bPipe, ← mkAppM ``List.cons #[bMain, btlRaw]]
      let rsTailExpr ← mkListLit (mkConst ``LeanDev.LLBCSharp.RegionVar) rs
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapPanicBackTupleDag_cons_inner
        #[some eff, some fd, some r, some r₁, some rsTailExpr, some (← mkEqRefl isInnerExpr),
          some bcAll, some bcP, some bcM, some bcTl,
          some (← mkAppOptM ``HEq.refl #[none, some bcAll]),
          some bPipe, some bMain, some btlRaw, some pP, some pM, some pTl]
      return (bcAll, rawList, pf)
    else
      let bMain :: bs := backs
        | throwError "normalizePanicBackTupleDag: expected ≥1 closure for outer region {r}"
      let (bcM, pM) ← normalizeSingleBackWithTys extra eff inMain outMain bMain
      let (bcTl, btlRaw, pTl) ← normalizePanicBackTupleDag extra eff fd nestedDagExpr (r₁ :: rs) bs
      let bcAll ← mkAppM ``Prod.mk #[bcM, bcTl]
      let rawList ← mkAppM ``List.cons #[bMain, btlRaw]
      let rsTailExpr ← mkListLit (mkConst ``LeanDev.LLBCSharp.RegionVar) rs
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.wrapPanicBackTupleDag_cons_outer
        #[some eff, some fd, some r, some r₁, some rsTailExpr, some (← mkEqRefl isInnerExpr),
          some bcAll, some bcM, some bcTl,
          some (← mkAppOptM ``HEq.refl #[none, some bcAll]),
          some bMain, some btlRaw, some pM, some pTl]
      return (bcAll, rawList, pf)
  | _, _ => throwError "normalizePanicBackTupleDag: unexpected region/back list ({regs.length} vs {backs.length})"

/-- Build the `RetAdapter` and user-facing return type `(fnAd, cleanRetTy)` for `(tier, mode)`:
    - `.tier1`: `fnAd.targetTy = eraseRet ⊕ PUnit.{1}`, `cleanRetTy = eraseRet`
    - `.tier2`: `fnAd.targetTy = okTy`, `cleanRetTy = okTy`
    - `.tier3`: `fnAd.targetTy = okTy ⊕ errTy`, `cleanRetTy = okTy ⊕ errTy` -/
private def mkFnRetAdapterForTier (tier : FnTier) (mode : SigMode) (extra : NameHashSet)
    (eff fd : Expr) : MetaM (RetAdapter × Expr) := do
  let retTyExpr ← mkAppM ``LeanDev.LLBCSharp.FunDecl.retTy #[fd]
  let regsExpr ← mkAppM ``LeanDev.LLBCSharp.FunDecl.regions #[fd]
  let hmut ← stage1Whnf extra (← mkAppM ``Bool.and
    #[← mkAppM ``LeanDev.LLBCSharp.FunDecl.hasNonStaticMutSignature #[fd],
      ← mkAppM ``Bool.not #[← mkAppM ``List.isEmpty #[regsExpr]]])
  let eraseRet ← normalizeNativeTy (← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.eraseTy #[retTyExpr]))
  let isMut := hmut.isAppOf ``Bool.true
  let (eraseBackName, wrapRetName, wrapRetPureName, wrapRetMutName,
       erasePBackName, wrapPRetName, wrapPRetPureName, wrapPRetMutName) :=
    match mode with
    | .flat =>
      (``LeanDev.LLBCSharp.EraseBackTuple, ``LeanDev.LLBCSharp.wrapReturnData,
       ``LeanDev.LLBCSharp.wrapReturnData_pure_raw, ``LeanDev.LLBCSharp.wrapReturnData_mut_raw,
       ``LeanDev.LLBCSharp.ErasePanicBackTuple, ``LeanDev.LLBCSharp.wrapPanicReturnData,
       ``LeanDev.LLBCSharp.wrapPanicReturnData_pure_raw, ``LeanDev.LLBCSharp.wrapPanicReturnData_mut_raw)
    | .nested =>
      (``LeanDev.LLBCSharp.EraseBackTupleNested, ``LeanDev.LLBCSharp.wrapReturnDataNested,
       ``LeanDev.LLBCSharp.wrapReturnDataNested_pure_raw, ``LeanDev.LLBCSharp.wrapReturnDataNested_mut_raw,
       ``LeanDev.LLBCSharp.ErasePanicBackTupleNested, ``LeanDev.LLBCSharp.wrapPanicReturnDataNested,
       ``LeanDev.LLBCSharp.wrapPanicReturnDataNested_pure_raw, ``LeanDev.LLBCSharp.wrapPanicReturnDataNested_mut_raw)
    | .dag =>
      (``LeanDev.LLBCSharp.EraseBackTupleDag, ``LeanDev.LLBCSharp.wrapReturnDataDag,
       ``LeanDev.LLBCSharp.wrapReturnDataDag_pure_raw, ``LeanDev.LLBCSharp.wrapReturnDataDag_mut_raw,
       ``LeanDev.LLBCSharp.ErasePanicBackTupleDag, ``LeanDev.LLBCSharp.wrapPanicReturnDataDag,
       ``LeanDev.LLBCSharp.wrapPanicReturnDataDag_pure_raw, ``LeanDev.LLBCSharp.wrapPanicReturnDataDag_mut_raw)
  let okTy ← normalizeNativeTy <| ← if isMut then
    mkAppM ``Prod #[eraseRet, ← stage1Whnf extra (← mkAppM eraseBackName #[eff, fd, regsExpr])]
  else pure eraseRet
  let dvTy := mkConst ``LeanDev.LLBCSharp.DataVal
  let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
  let listBcTy ← mkAppM ``List #[bcTy]
  let nilBc ← mkAppOptM ``List.nil #[some bcTy]
  let fnRetTy ← mkAppM ``Prod #[dvTy, listBcTy]
  let fnOutTy ← mkAppM ``Sum #[fnRetTy, listBcTy]
  let inlOutFn ← withLocalDeclD `p fnRetTy fun p => do
    mkLambdaFVars #[p] (← mkAppOptM ``Sum.inl #[some fnRetTy, some listBcTy, some p])
  let inrOutFn ← withLocalDeclD `bs listBcTy fun bs => do
    mkLambdaFVars #[bs] (← mkAppOptM ``Sum.inr #[some fnRetTy, some listBcTy, some bs])
  let decodeOkPair (dvPairExpr : Expr) : MetaM (Expr × Expr) := do
    match_expr (← llbcWhnf extra dvPairExpr) with
    | Prod.mk _ _ dvRet backsExpr =>
      let (retClean, pRet) ← decodeValWithProof extra false retTyExpr dvRet
      let prodFn ← withLocalDeclD `d dvTy fun d => withLocalDeclD `bs listBcTy fun bs => do
        mkLambdaFVars #[d, bs] (← mkAppM ``Prod.mk #[d, bs])
      if !isMut then
        let pRaw ← mkAppOptM wrapRetPureName
          #[some eff, some fd, some (← mkEqRefl hmut), some retClean, some retClean,
            some (← mkAppOptM ``HEq.refl #[none, some retClean])]
        let pPair ← mkCongr (← mkCongrArg prodFn pRet) (← mkEqRefl nilBc)
        return (retClean, ← mkEqTrans pRaw pPair)
      else
        let some regs ← whnfList? extra regsExpr | throwError "mkFnRetAdapter: regs"
        let some backs ← whnfList? extra backsExpr | throwError "mkFnRetAdapter: backs"
        let (bsClean, pBacks) ←
          match mode with
          | .nested =>
            let paramsExpr ← mkAppM ``LeanDev.LLBCSharp.FunDecl.params #[fd]
            let (bsC, _, pB) ← normalizeBackTupleNested extra eff fd paramsExpr retTyExpr regs backs
            pure (bsC, pB)
          | .dag =>
            let nestedDagExpr ← mkAppM ``LeanDev.LLBCSharp.FunDecl.nestedInnerRegionsDag #[fd]
            let (bsC, _, pB) ← normalizeBackTupleDag extra eff fd nestedDagExpr regs backs
            pure (bsC, pB)
          | .flat =>
            normalizeBackTuple extra eff fd regs backs
        let resClean ← mkAppM ``Prod.mk #[retClean, bsClean]
        let pRaw ← mkAppOptM wrapRetMutName
          #[some eff, some fd, some (← mkEqRefl hmut), some resClean, some resClean,
            some (← mkAppOptM ``HEq.refl #[none, some resClean])]
        let pPair ← mkCongr (← mkCongrArg prodFn pRet) pBacks
        return (resClean, ← mkEqTrans pRaw pPair)
    | _ => throwError "mkFnRetAdapter: expected FnRetData pair"
  let decodePanicBacks (backsExpr : Expr) : MetaM (Expr × Expr) := do
    if !isMut then
      let unitVal := mkConst ``Unit.unit
      let pRaw ← mkAppOptM wrapPRetPureName #[some eff, some fd, some (← mkEqRefl hmut), some unitVal]
      return (unitVal, ← mkEqTrans pRaw (← mkDefEqProof nilBc backsExpr))
    else
      let some regs ← whnfList? extra regsExpr | throwError "mkFnRetAdapter (panic): regs"
      let some backs ← whnfList? extra backsExpr | throwError "mkFnRetAdapter (panic): backs"
      let (bsClean, pBacks) ←
        match mode with
        | .nested =>
          let paramsExpr ← mkAppM ``LeanDev.LLBCSharp.FunDecl.params #[fd]
          let (bsC, _, pB) ← normalizePanicBackTupleNested extra eff fd paramsExpr retTyExpr regs backs
          pure (bsC, pB)
        | .dag =>
          let nestedDagExpr ← mkAppM ``LeanDev.LLBCSharp.FunDecl.nestedInnerRegionsDag #[fd]
          let (bsC, _, pB) ← normalizePanicBackTupleDag extra eff fd nestedDagExpr regs backs
          pure (bsC, pB)
        | .flat =>
          normalizePanicBackTuple extra eff fd regs backs
      let pRaw ← mkAppOptM wrapPRetMutName
        #[some eff, some fd, some (← mkEqRefl hmut), some bsClean, some bsClean,
          some (← mkAppOptM ``HEq.refl #[none, some bsClean])]
      return (bsClean, ← mkEqTrans pRaw pBacks)
  match tier with
  | .tier2 =>
    let wrapFn ← withLocalDeclD `r okTy fun r => do
      let w ← mkAppOptM wrapRetName #[some eff, some fd, some r]
      mkLambdaFVars #[r] (← mkAppOptM ``Sum.inl #[some fnRetTy, some listBcTy, some w])
    let ad ← mkRetAdapter eff okTy wrapFn fun outExpr => do
      match_expr (← llbcWhnf extra outExpr) with
      | Sum.inl _ _ dvPairExpr =>
        let (okClean, pOk) ← decodeOkPair dvPairExpr
        return (okClean, ← mkCongrArg inlOutFn pOk)
      | _ => throwError "mkFnRetAdapter (tier2): unexpected panic branch in !mayUnwind function"
    return (ad, okTy)
  | .tier1 =>
    let punitTy := mkConst ``PUnit [Level.one]
    let punitVal := mkConst ``PUnit.unit [Level.one]
    let sumTargetTy ← mkAppM ``Sum #[okTy, punitTy]
    let mFnOut ← withLocalDeclD `s sumTargetTy fun s => mkLambdaFVars #[s] fnOutTy
    let flWrap ← withLocalDeclD `r okTy fun r => do
      let w ← mkAppOptM wrapRetName #[some eff, some fd, some r]
      mkLambdaFVars #[r] (← mkAppOptM ``Sum.inl #[some fnRetTy, some listBcTy, some w])
    let frWrap ← withLocalDeclD `u punitTy fun u => do
      mkLambdaFVars #[u] (← mkAppOptM ``Sum.inr #[some fnRetTy, some listBcTy, some nilBc])
    let wrapFn ← withLocalDeclD `r sumTargetTy fun r => do
      mkLambdaFVars #[r] (← mkAppOptM ``Sum.casesOn #[some okTy, some punitTy, some mFnOut, some r, some flWrap, some frWrap])
    let ad ← mkRetAdapter eff sumTargetTy wrapFn fun outExpr => do
      match_expr (← llbcWhnf extra outExpr) with
      | Sum.inl _ _ dvPairExpr =>
        let (okClean, pOk) ← decodeOkPair dvPairExpr
        let vc ← mkAppOptM ``Sum.inl #[some okTy, some punitTy, some okClean]
        return (vc, ← mkCongrArg inlOutFn pOk)
      | Sum.inr _ _ backsExpr =>
        let vc ← mkAppOptM ``Sum.inr #[some okTy, some punitTy, some punitVal]
        let pBacks ← mkDefEqProof nilBc backsExpr
        return (vc, ← mkCongrArg inrOutFn pBacks)
      | _ => throwError "mkFnRetAdapter (tier1): expected Sum.inl/inr FnOutcome"
    return (ad, okTy)
  | .tier3 =>
    let errTy ← normalizeNativeTy <| ← if isMut then
      stage1Whnf extra (← mkAppM erasePBackName #[eff, fd, regsExpr])
    else pure (mkConst ``Unit)
    let sumTargetTy ← mkAppM ``Sum #[okTy, errTy]
    let mFnOut ← withLocalDeclD `s sumTargetTy fun s => mkLambdaFVars #[s] fnOutTy
    let flWrap ← withLocalDeclD `r okTy fun r => do
      let w ← mkAppOptM wrapRetName #[some eff, some fd, some r]
      mkLambdaFVars #[r] (← mkAppOptM ``Sum.inl #[some fnRetTy, some listBcTy, some w])
    let frWrap ← withLocalDeclD `pbs errTy fun pbs => do
      let w ← mkAppOptM wrapPRetName #[some eff, some fd, some pbs]
      mkLambdaFVars #[pbs] (← mkAppOptM ``Sum.inr #[some fnRetTy, some listBcTy, some w])
    let wrapFn ← withLocalDeclD `r sumTargetTy fun r => do
      mkLambdaFVars #[r] (← mkAppOptM ``Sum.casesOn #[some okTy, some errTy, some mFnOut, some r, some flWrap, some frWrap])
    let ad ← mkRetAdapter eff sumTargetTy wrapFn fun outExpr => do
      match_expr (← llbcWhnf extra outExpr) with
      | Sum.inl _ _ dvPairExpr =>
        let (okClean, pOk) ← decodeOkPair dvPairExpr
        let vc ← mkAppOptM ``Sum.inl #[some okTy, some errTy, some okClean]
        return (vc, ← mkCongrArg inlOutFn pOk)
      | Sum.inr _ _ backsExpr =>
        let (errClean, pErr) ← decodePanicBacks backsExpr
        let vc ← mkAppOptM ``Sum.inr #[some okTy, some errTy, some errClean]
        return (vc, ← mkCongrArg inrOutFn pErr)
      | _ => throwError "mkFnRetAdapter (tier3): expected Sum.inl/inr FnOutcome"
    return (ad, sumTargetTy)

private structure MrecLiftCtx where
  eff     : Expr
  argsTy  : Expr
  retTy   : Expr
  callEff : Expr
  dVar    : Expr
  fVar    : Expr
  hfVar   : Expr

private def MrecLiftCtx.mkCall (ctx : MrecLiftCtx) (xArg : Expr) : MetaM Expr := do
  let fFn ← withLocalDeclD `_ (mkConst ``Unit) fun u => mkLambdaFVars #[u] ctx.argsTy
  let rFn ← withLocalDeclD `_ (mkConst ``Unit) fun u => mkLambdaFVars #[u] ctx.retTy
  let baseE ← mkAppM ``LeanDev.ITree.SumE #[mkConst ``LeanDev.ITree.BaseE [Level.zero], ctx.eff]
  mkAppOptM ``LeanDev.ITree.ITree.call #[some (mkConst ``Unit), some fFn, some rFn, some baseE,
    some (mkConst ``Unit.unit), some xArg]

private partial def liftToCallE (ctx : MrecLiftCtx) (t : Expr) : MetaM (Expr × Expr) := do
  let rTy ← getITreeRetTy t
  let baseE ← mkAppM ``LeanDev.ITree.SumE #[mkConst ``LeanDev.ITree.BaseE [Level.zero], ctx.eff]
  let isSelfCall := fun (e : Expr) =>
    if e.isApp && e.getAppFn == ctx.fVar && e.getAppNumArgs == 1 then some e.appArg! else none
  match_expr t with
  | LeanDev.ITree.ITree.ret _ _ v =>
    let lifted ← mkAppOptM ``LeanDev.ITree.ITree.ret #[some ctx.callEff, some rTy, some v]
    return (lifted, ← mkAppOptM ``LeanDev.ITree.mrec_ret #[none, none, none, some baseE, some ctx.dVar, some rTy, some v])
  | LeanDev.ITree.ITree.unwind _ _ _ =>
    let sub ← synthInstance (← mkAppM ``LeanDev.ITree.Subeffect #[mkConst ``LeanDev.ITree.BaseE [Level.zero], ctx.callEff])
    let lifted ← mkAppOptM ``LeanDev.ITree.ITree.unwind #[some ctx.callEff, some sub, some rTy]
    return (lifted, ← mkAppOptM ``LeanDev.LLBCSharp.mrec_unwind' #[none, none, none, some ctx.eff, some ctx.dVar, some rTy])
  | LeanDev.ITree.ITree.abort _ _ _ =>
    let sub ← synthInstance (← mkAppM ``LeanDev.ITree.Subeffect #[mkConst ``LeanDev.ITree.BaseE [Level.zero], ctx.callEff])
    let lifted ← mkAppOptM ``LeanDev.ITree.ITree.abort #[some ctx.callEff, some sub, some rTy]
    return (lifted, ← mkAppOptM ``LeanDev.LLBCSharp.mrec_abort' #[none, none, none, some ctx.eff, some ctx.dVar, some rTy])
  | LeanDev.ITree.ITree.ub _ _ _ =>
    let sub ← synthInstance (← mkAppM ``LeanDev.ITree.Subeffect #[mkConst ``LeanDev.ITree.BaseE [Level.zero], ctx.callEff])
    let lifted ← mkAppOptM ``LeanDev.ITree.ITree.ub #[some ctx.callEff, some sub, some rTy]
    return (lifted, ← mkAppOptM ``LeanDev.LLBCSharp.mrec_ub #[none, none, none, some ctx.eff, some ctx.dVar, some rTy])
  | LeanDev.ITree.ITree.later _ _ u =>
    if let some xArg := isSelfCall u then
      let lifted ← ctx.mkCall xArg
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.mrec_call_eq #[none, none, none, some baseE,
        some ctx.dVar, some (mkConst ``Unit.unit), some ctx.fVar, some ctx.hfVar, some xArg]
      return (lifted, pf)
    match_expr u with
    | LeanDev.ITree.ITree.bind _ _ _ u₀ k =>
      if let some xArg := isSelfCall u₀ then
        let callE ← ctx.mkCall xArg
        let (k', pk) ← withLocalDeclD `r ctx.retTy fun r => do
          let (e, p) ← liftToCallE ctx (k.beta #[r]); pure (← mkLambdaFVars #[r] e, ← mkLambdaFVars #[r] p)
        let lifted ← mkAppM ``LeanDev.ITree.ITree.bind #[callE, k']
        let pf ← mkAppOptM ``LeanDev.LLBCSharp.mrec_bind_call_later #[none, none, none, some baseE,
          some ctx.dVar, some (mkConst ``Unit.unit), some ctx.fVar, some ctx.hfVar, some xArg, some rTy, some k', some k, some pk]
        return (lifted, pf)
    | _ => pure ()
    let (u', pu) ← liftToCallE ctx u
    let lifted ← mkAppM ``LeanDev.ITree.ITree.later #[u']
    let p₁ ← mkAppM ``LeanDev.ITree.mrec_later #[ctx.dVar, u']
    let p₂ ← mkAppM ``LeanDev.LLBCSharp.itree_later_congr #[pu]
    return (lifted, ← mkEqTrans p₁ p₂)
  | LeanDev.ITree.ITree.bind _ _ _ u k =>
    match_expr u with
    | LeanDev.ITree.ITree.later _ _ u₀ =>
      if let some xArg := isSelfCall u₀ then
        let callE ← ctx.mkCall xArg
        let (k', pk) ← withLocalDeclD `r ctx.retTy fun r => do
          let (e, p) ← liftToCallE ctx (k.beta #[r]); pure (← mkLambdaFVars #[r] e, ← mkLambdaFVars #[r] p)
        let lifted ← mkAppM ``LeanDev.ITree.ITree.bind #[callE, k']
        let pf ← mkAppOptM ``LeanDev.LLBCSharp.mrec_bind_call_bind #[none, none, none, some baseE,
          some ctx.dVar, some (mkConst ``Unit.unit), some ctx.fVar, some ctx.hfVar, some xArg, some rTy, some k', some k, some pk]
        return (lifted, pf)
    | _ => pure ()
    let uResTy ← getITreeRetTy u
    let (u', pu) ← liftToCallE ctx u
    let (k', pk) ← withLocalDeclD `x uResTy fun x => do
      let (e, p) ← liftToCallE ctx (k.beta #[x]); pure (← mkLambdaFVars #[x] e, ← mkLambdaFVars #[x] p)
    let lifted ← mkAppM ``LeanDev.ITree.ITree.bind #[u', k']
    let p₁ ← mkAppM ``LeanDev.ITree.mrec_bind #[ctx.dVar, u', k']
    let p₂ ← mkAppOptM ``LeanDev.LLBCSharp.itree_bind_congr #[none, none, none, none, none, none, none, some pu, some pk]
    return (lifted, ← mkEqTrans p₁ p₂)
  | ite _ c inst t₀ f₀ =>
    let (t', pt) ← liftToCallE ctx t₀; let (f', pf) ← liftToCallE ctx f₀
    let lifted ← mkAppOptM ``ite #[none, some c, some inst, some t', some f']
    let p₁ ← mkAppOptM ``LeanDev.LLBCSharp.mrec_ite_dist #[none, none, none, some baseE, some ctx.dVar, some rTy, some c, some inst, some t', some f']
    let p₂ ← mkAppOptM ``LeanDev.LLBCSharp.ite_eq_congr #[none, some c, some inst, none, none, none, none, some pt, some pf]
    return (lifted, ← mkEqTrans p₁ p₂)
  | dite _ c inst t₀ f₀ =>
    let tTy ← whnf (← inferType t₀); let fTy ← whnf (← inferType f₀)
    let (t', pt) ← withLocalDeclD `h tTy.bindingDomain! fun h => do
      let (e, p) ← liftToCallE ctx (t₀.beta #[h]); pure (← mkLambdaFVars #[h] e, ← mkLambdaFVars #[h] p)
    let (f', pf) ← withLocalDeclD `h fTy.bindingDomain! fun h => do
      let (e, p) ← liftToCallE ctx (f₀.beta #[h]); pure (← mkLambdaFVars #[h] e, ← mkLambdaFVars #[h] p)
    let lifted ← mkAppOptM ``dite #[none, some c, some inst, some t', some f']
    let p₁ ← mkAppOptM ``LeanDev.LLBCSharp.mrec_dite_dist #[none, none, none, some baseE, some ctx.dVar, some rTy, some c, some inst, some t', some f']
    let p₂ ← mkAppOptM ``LeanDev.LLBCSharp.dite_eq_congr #[none, some c, some inst, none, none, none, none, some pt, some pf]
    return (lifted, ← mkEqTrans p₁ p₂)
  | cond _ c t₀ f₀ =>
    let (t', pt) ← liftToCallE ctx t₀; let (f', pf) ← liftToCallE ctx f₀
    let lifted ← mkAppM ``cond #[c, t', f']
    let p₁ ← mkAppM ``LeanDev.LLBCSharp.mrec_cond_dist #[ctx.dVar, c, t', f']
    let p₂ ← mkAppM ``LeanDev.LLBCSharp.cond_eq_congr #[c, pt, pf]
    return (lifted, ← mkEqTrans p₁ p₂)
  | LeanDev.ITree.ITree.loop _ _ _ body a₀ =>
    let aTy ← inferType a₀
    let (body', pBody) ← withLocalDeclD `a aTy fun a => do
      let (e, p) ← liftToCallE ctx (body.beta #[a]); pure (← mkLambdaFVars #[a] e, ← mkLambdaFVars #[a] p)
    let lifted ← mkAppM ``LeanDev.ITree.ITree.loop #[body', a₀]
    let p₁ ← mkAppM ``LeanDev.LLBCSharp.mrec_loop #[ctx.dVar, body', a₀]
    let fFun ← withLocalDeclD `b (← inferType body) fun b => do mkLambdaFVars #[b] (← mkAppM ``LeanDev.ITree.ITree.loop #[b, a₀])
    let p₂ ← mkCongrArg fFun (← mkAppM ``funext #[pBody])
    return (lifted, ← mkEqTrans p₁ p₂)
  | _ =>
    if let some (c, f₀, t₀) := asBoolCases? t then
      let (f', pf) ← liftToCallE ctx f₀; let (t', pt) ← liftToCallE ctx t₀
      let (lifted, pIte) ← mkBoolIteAndEq c t' f'
      let pM ← mkCongrArg (← withLocalDeclD `z (← inferType lifted) fun z => do mkLambdaFVars #[z] (← mkAppM ``LeanDev.ITree.ITree.mrec #[ctx.dVar, z])) pIte
      let pB ← mkAppM ``LeanDev.LLBCSharp.mrec_bool_casesOn #[ctx.dVar, c, f', t']
      let pC ← mkAppM ``LeanDev.LLBCSharp.bool_casesOn_eq_congr #[c, pf, pt]
      return (lifted, ← mkEqTrans pM (← mkEqTrans pB pC))
    else if let some (motive, fLam, tLam, c, pfArg) := asBoolRecDep? t then
      normBoolRecDep motive fLam tLam c pfArg (liftToCallE ctx)
        (fun z => mkAppM ``LeanDev.ITree.ITree.mrec #[ctx.dVar, z])
        fun prop inst t₀ f₀ => do
          let p ← mkAppOptM ``LeanDev.LLBCSharp.mrec_ite_dist
            #[none, none, none, some baseE, some ctx.dVar, some rTy, some prop, some inst, some t₀, some f₀]
          return some p
    else if let some (x, fl, fr) := asSumCases? t then
      let (aTy, bTy) ← match_expr (← whnf (← inferType x)) with
        | Sum α β => pure (α, β) | _ => throwError "liftToCallE: Sum expected"
      let (fl', pl) ← withLocalDeclD `a aTy fun a => do
        let (e, p) ← liftToCallE ctx (fl.beta #[a]); pure (← mkLambdaFVars #[a] e, ← mkLambdaFVars #[a] p)
      let (fr', pr) ← withLocalDeclD `b bTy fun b => do
        let (e, p) ← liftToCallE ctx (fr.beta #[b]); pure (← mkLambdaFVars #[b] e, ← mkLambdaFVars #[b] p)
      let outTy ← mkAppM ``LeanDev.ITree.ITree #[ctx.callEff, rTy]
      let m ← withLocalDeclD `s (← whnf (← inferType x)) fun s => mkLambdaFVars #[s] outTy
      let lifted ← mkAppOptM ``Sum.casesOn #[some aTy, some bTy, some m, some x, some fl', some fr']
      let p₁ ← mkAppM ``LeanDev.LLBCSharp.mrec_sum_casesOn #[ctx.dVar, x, fl', fr']
      let p₂ ← mkAppM ``LeanDev.LLBCSharp.sum_casesOn_eq_congr #[x, pl, pr]
      return (lifted, ← mkEqTrans p₁ p₂)
    else if let some (x, g) := asProdCases? t then
      let (aTy, bTy) ← match_expr (← whnf (← inferType x)) with
        | Prod α β => pure (α, β) | _ => throwError "liftToCallE: Prod expected"
      let (g', pg) ← withLocalDeclD `a aTy fun a => withLocalDeclD `b bTy fun b => do
        let (e, p) ← liftToCallE ctx (g.beta #[a, b])
        pure (← mkLambdaFVars #[a, b] e, ← mkLambdaFVars #[a, b] p)
      let outTy ← mkAppM ``LeanDev.ITree.ITree #[ctx.callEff, rTy]
      let m ← withLocalDeclD `p (← whnf (← inferType x)) fun p => mkLambdaFVars #[p] outTy
      let lifted ← mkAppOptM ``Prod.casesOn #[some aTy, some bTy, some m, some x, some g']
      let p₁ ← mkAppM ``LeanDev.LLBCSharp.mrec_prod_casesOn #[ctx.dVar, x, g']
      let p₂ ← mkAppM ``LeanDev.LLBCSharp.prod_casesOn_eq_congr #[x, pg]
      return (lifted, ← mkEqTrans p₁ p₂)
    else if let some (aTy, scrut, fn, fs) ← asOptionCasesParts? t then
      let (fn', pn) ← liftToCallE ctx fn
      let (fs', ps) ← withLocalDeclD `a aTy fun a => do
        let (e, p) ← liftToCallE ctx (fs.beta #[a]); pure (← mkLambdaFVars #[a] e, ← mkLambdaFVars #[a] p)
      let outTy ← mkAppM ``LeanDev.ITree.ITree #[ctx.callEff, rTy]
      let m ← withLocalDeclD `o (← inferType scrut) fun o => mkLambdaFVars #[o] outTy
      let lifted ← mkAppOptM ``Option.casesOn #[some aTy, some m, some scrut, some fn', some fs']
      let p₁ ← mkAppM ``LeanDev.LLBCSharp.mrec_option_casesOn #[ctx.dVar, scrut, fn', fs']
      let p₂ ← mkAppM ``LeanDev.LLBCSharp.option_casesOn_eq_congr #[scrut, pn, ps]
      return (lifted, ← mkEqTrans p₁ p₂)
    else
      let sub ← synthInstance (← mkAppM ``LeanDev.ITree.Subeffect #[baseE, ctx.callEff])
      let lifted ← mkAppOptM ``LeanDev.ITree.ITree.translate #[some baseE, some ctx.callEff, some sub, some rTy, some t]
      let pf ← mkAppOptM ``LeanDev.LLBCSharp.mrec_translate_inr #[none, none, none, some baseE, some ctx.dVar, some rTy, some t]
      return (lifted, pf)

end Elab

private theorem nestedBackInDataTysList_eq_of_noNested (fd : FunDecl)
    (hno : fd.nestedInnerRegions = []) :
    fd.nestedBackInDataTysList = fd.regions.map fd.retTy.mutBorrowDataTysAt := by
  have hmem : ∀ ρ ∈ fd.regions, isNestedInnerRegion fd.params fd.retTy ρ = Bool.false := by
    intro ρ hρ
    cases hc : isNestedInnerRegion fd.params fd.retTy ρ with
    | false => rfl
    | true =>
      exfalso
      have hmem_filt : ρ ∈ fd.nestedInnerRegions := List.mem_filter.mpr ⟨hρ, hc⟩
      rw [hno] at hmem_filt
      cases hmem_filt
  unfold FunDecl.nestedBackInDataTysList
  generalize fd.regions = rs at hmem
  induction rs with
  | nil => rfl
  | cons ρ rs ih =>
    have hρ := hmem ρ List.mem_cons_self
    have hrs := ih (fun r hr => hmem r (List.mem_cons_of_mem _ hr))
    rw [List.flatMap_cons, List.map_cons, hρ]
    simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, hrs]

private theorem normalizeFinalBacksNested_eq_of_noNested {E : Effect} (fd : FunDecl)
    (hno : fd.nestedInnerRegions = []) (backs : List (BackClosure E)) :
    normalizeFinalBacksNested fd backs = normalizeFinalBacks fd backs := by
  unfold normalizeFinalBacksNested normalizeFinalBacks
  rw [nestedBackInDataTysList_eq_of_noNested fd hno]
  dsimp only
  rw [List.length_map]
  split
  · have haux : ∀ (rs : List RegionVar) (bs : List (BackClosure E)),
        ((rs.map fd.retTy.mutBorrowDataTysAt).zip bs).map (fun (inTys, b) => normalizeBackIn inTys b) =
        (rs.zip bs).map (fun (r, b) => normalizeBackIn (fd.retTy.mutBorrowDataTysAt r) b) := by
      intro rs
      induction rs with
      | nil => intro _; rfl
      | cons r rs ih =>
        intro bs
        cases bs with
        | nil => rfl
        | cons b bs => simp [ih bs]
    exact haux fd.regions backs
  · rfl

theorem BorrowChecksSem.to_borrowChecksSemNested {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E}
    (hno : fd.nestedInnerRegions = [])
    (h : BorrowChecksSem prog fnEnv fd fnSem) :
    BorrowChecksSemNested prog fnEnv fd fnSem := by
  rcases h with ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf, hfn, hbr, _hflat⟩
  have habs : (Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId = absIds := by
    cases hinit with
    | mk hlenAbs _ _ _ _ _ hA_in _ _ _ _ _ _ hnoSt =>
      rw [FunDecl.initSymState_abs, hA_in, List.filter_append, filter_not_isStatic_mkStaticOutAbs,
        List.append_nil, List.filter_eq_self.mpr, List.map_map]
      · have hmap : ∀ (l₁ : List AbsId) (l₂ : List RegionVar)
            (f : AbsId × RegionVar → RegionAbs),
            (∀ p, (f p).absId = p.1) →
            l₁.length = l₂.length →
            (l₁.zip l₂).map (RegionAbs.absId ∘ f) = l₁ := by
          intro l₁; induction l₁ with
          | nil => intro _ _ _ _; rfl
          | cons a as ih =>
            intro l₂ f hf hl
            cases l₂ with
            | nil => simp at hl
            | cons ρ rs =>
              simp only [List.length_cons, Nat.succ.injEq] at hl
              rw [List.zip_cons_cons, List.map_cons, Function.comp_apply, hf]
              exact congrArg (a :: ·) (ih rs f hf hl)
        exact hmap absIds fd.regions _ (fun ⟨_, _⟩ => rfl) hlenAbs
      · intro A hA
        obtain ⟨⟨id, ρ⟩, hmem, rfl⟩ := List.mem_map.mp hA
        have hρ : ρ ∈ fd.regions := (List.of_mem_zip hmem).2
        have hne : ρ ≠ staticRegion := fun heq => by
          subst heq; rw [List.contains_iff_mem.mpr hρ] at hnoSt; cases hnoSt
        simp [RegionAbs.isStatic, hne]
    | mkNested hne => exact absurd hno hne
  have hcont : ∀ Ω₁ : State,
      @finalContNestedITree E fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁ =
      @finalContITree E fd absIds := by
    intro Ω₁
    rw [habs]
    funext ρ
    simp only [finalContNestedITree, finalContITree]
    congr 1; funext dv_ret
    split <;> try rfl
    split <;> try rfl
    simp [adaptFinalBacksNested, hno, normalizeFinalBacksNested_eq_of_noNested fd hno]
  refine ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf, hfn, ?_⟩
  intro i hi
  rcases hbr i hi with ⟨Ω', Ω₁_p, hpan_ev, hfin_p, hrel_p⟩ | ⟨Ω', Ω₁, hret_ev, hfin, hrel⟩
  · refine Or.inl ⟨Ω', Ω₁_p, hpan_ev, hfin_p, ?_⟩
    rw [habs, finalContNestedPanicITree_eq_of_noNested fd hno absIds Ω₁_p]
    exact hrel_p
  · refine Or.inr ⟨Ω', Ω₁, hret_ev, hfin, ?_⟩
    rw [hcont Ω₁]
    exact hrel

def buildFnEnv {E : Effect} (entries : List (FunName × FnSem E)) (base : FnEnv E) : FnEnv E :=
  fun nm =>
    match entries.find? (fun p => p.1 == nm) with
    | some p => some p.2
    | none => base nm

namespace Elab

open Lean Meta Elab Command

private def collectOpaqueFnConsts (e : Expr) : CoreM NameHashSet := do
  let env ← getEnv
  let mut s : NameHashSet := {}
  for n in e.getUsedConstants do
    if let some info := env.find? n then
      if info.isDefinition && !n.isInternal then
        if info.type.getForallBody.isAppOf ``LeanDev.ITree.ITree then
          s := s.insert n
  return s

private def mkWrapFnName (tier : FnTier) (mode : SigMode) : Name :=
  match tier, mode with
  | .tier3, .flat   => ``LeanDev.LLBCSharp.wrapFnToSemPanic
  | .tier3, .nested => ``LeanDev.LLBCSharp.wrapFnToSemPanicNested
  | .tier3, .dag    => ``LeanDev.LLBCSharp.wrapFnToSemPanicDag
  | _,      .flat   => ``LeanDev.LLBCSharp.wrapFnToSem
  | _,      .nested => ``LeanDev.LLBCSharp.wrapFnToSemNested
  | _,      .dag    => ``LeanDev.LLBCSharp.wrapFnToSemDag

private def mkBorrowChecksPredName (tier : FnTier) (mode : SigMode) : Name :=
  match tier, mode with
  | .tier3, .flat   => ``LeanDev.LLBCSharp.BorrowChecksITreePanic
  | .tier3, .nested => ``LeanDev.LLBCSharp.BorrowChecksITreePanicNested
  | .tier3, .dag    => ``LeanDev.LLBCSharp.BorrowChecksITreePanicDag
  | _,      .flat   => ``LeanDev.LLBCSharp.BorrowChecksITree
  | _,      .nested => ``LeanDev.LLBCSharp.BorrowChecksITreeNested
  | _,      .dag    => ``LeanDev.LLBCSharp.BorrowChecksITreeDag

private def mkFnEnvSelf (eff fdNameExpr fd fExpr baseFnEnv : Expr)
    (tier : FnTier := .tier1) (mode : SigMode := .flat) :
    MetaM Expr := do
  let fnSemTy ← mkAppM ``LeanDev.LLBCSharp.FnSem #[eff]
  withLocalDeclD `nm (mkConst ``String) fun nm => do
    let condE ← mkAppM ``BEq.beq #[nm, fdNameExpr]
    let wrapName := mkWrapFnName tier mode
    let wrapped ← mkAppOptM wrapName #[some eff, some fd, some fExpr]
    let someE ← mkAppOptM ``Option.some #[some fnSemTy, some wrapped]
    mkLambdaFVars #[nm] (← mkAppM ``cond #[condE, someE, mkApp baseFnEnv nm])

private def finalizeExpr (tag : String) (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar || e.hasLevelMVar then
    throwError "compile_llbc: {tag} has metavariables:\n{e}"
  return ShareCommon.shareCommon e

private unsafe def evalSynthCertsUnsafe (expectedTy expr : Expr) :
    MetaM (Option (List (List Nat × LeanDev.LLBCSharp.JoinCert) ×
      List (Option (List LeanDev.LLBCSharp.StateRelStep)))) :=
  Lean.Meta.evalExpr
    (Option (List (List Nat × LeanDev.LLBCSharp.JoinCert) ×
      List (Option (List LeanDev.LLBCSharp.StateRelStep))))
    expectedTy expr

@[implemented_by evalSynthCertsUnsafe]
private def evalSynthCerts (_expectedTy _expr : Expr) :
    MetaM (Option (List (List Nat × LeanDev.LLBCSharp.JoinCert) ×
      List (Option (List LeanDev.LLBCSharp.StateRelStep)))) :=
  pure none

private def evalSynthFnSem (outName : Name) (synthExpr : Expr) : MetaM (Expr × Expr) := do
  let ws ← withTransparency .default (whnf synthExpr)
  match_expr ws with
  | Option.some _ fnSemVal =>
    return (fnSemVal, ← mkEqRefl (mkConst ``Bool.true))
  | _ => throwError "compile_llbc: failed to synthesize ITree semantics for {outName}"

private def mkSynthITreeExpr (policy prog fnEnv fd fuel extMayUnw : Expr) (reorg? : Option Expr)
    (mode : SigMode := .flat) : MetaM Expr := do
  match reorg? with
  | some manualReorg =>
    if mode != .flat then
      throwError "compile_llbc: manual reorg is not supported for nested or DAG functions"
    mkAppM ``LeanDev.LLBCSharp.synthesizeManualITree? #[manualReorg, prog, fnEnv, fd, extMayUnw]
  | none =>
    let fnName := match mode with
      | .flat => ``LeanDev.LLBCSharp.synthesizeFunSemITree?
      | .nested => ``LeanDev.LLBCSharp.synthesizeFunSemNestedITree?
      | .dag => ``LeanDev.LLBCSharp.synthesizeFunSemDagITree?
    mkAppM fnName #[policy, prog, fnEnv, fd, fuel, extMayUnw]

private def evalSynthFnSemWithCertFallback (outName : Name)
    (policy prog baseFnEnv fd fuel extMayUnw : Expr)
    (reorg? : Option Expr) (mode : SigMode := .flat) : MetaM (Expr × Expr × Option (Expr × Expr)) := do
  let synthExpr ← mkSynthITreeExpr policy prog baseFnEnv fd fuel extMayUnw reorg? mode
  if reorg?.isNone && !(← instantiateMVars synthExpr).hasFVar then
    let (extractName, certSynthName) := match mode with
      | .flat => (``LeanDev.LLBCSharp.extractSynthCerts?, ``LeanDev.LLBCSharp.synthesizeFunSemWithCertITree?)
      | .nested => (``LeanDev.LLBCSharp.extractSynthCertsNested?, ``LeanDev.LLBCSharp.synthesizeFunSemWithCertNestedITree?)
      | .dag => (``LeanDev.LLBCSharp.extractSynthCertsDag?, ``LeanDev.LLBCSharp.synthesizeFunSemWithCertDagITree?)
    let extractExpr ← mkAppM extractName #[policy, prog, baseFnEnv, fd, fuel, extMayUnw]
    let certsOpt ← try
      evalSynthCerts (← inferType extractExpr) extractExpr
    catch _ => pure none
    if let some (joins, finals) := certsOpt then
      let joinsExpr := Lean.toExpr joins
      let finalsExpr := Lean.toExpr finals
      let certSynthExpr ← mkAppM certSynthName
        #[joinsExpr, finalsExpr, policy, prog, baseFnEnv, fd, fuel, extMayUnw]
      let ws := ShareCommon.shareCommon (← withTransparency .default (whnf certSynthExpr))
      match_expr ws with
      | Option.some _ fnSemVal =>
        return (fnSemVal, ← mkEqRefl ws, some (joinsExpr, finalsExpr))
      | _ => pure ()
  let ws := ShareCommon.shareCommon (← withTransparency .default (whnf synthExpr))
  match_expr ws with
  | Option.some _ fnSemVal =>
    return (fnSemVal, ← mkEqRefl ws, none)
  | _ => throwError "compile_llbc: failed to synthesize ITree semantics for {outName}"

private def mkBorrowChecksITreeVal (tier : FnTier)
    (eff policy prog fnEnv fd fuel extMayUnw fConst hsome heqPf : Expr)
    (reorg? : Option Expr) (cert? : Option (Expr × Expr) := none) (fnSemVal? : Option Expr := none)
    (mode : SigMode := .flat) : Expr :=
  let isPanic := tier == .tier3
  match fnSemVal? with
  | some fnSemVal =>
    match reorg? with
    | some manualReorg =>
      let thm := if isPanic then ``LeanDev.LLBCSharp.borrowChecksITreePanic_of_synthesizeManualITree?
        else ``LeanDev.LLBCSharp.borrowChecksITree_of_synthesizeManualITree?
      mkAppN (mkConst thm)
        #[eff, manualReorg, prog, fnEnv, fd, fnSemVal, extMayUnw, fConst, hsome, heqPf]
    | none =>
      match cert? with
      | some (joinsExpr, finalsExpr) =>
        let thm := match isPanic, mode with
          | true,  .flat   => ``LeanDev.LLBCSharp.borrowChecksITreePanic_of_synthesizeFunSemWithCertITree?
          | true,  .nested => ``LeanDev.LLBCSharp.borrowChecksITreePanicNested_of_synthesizeFunSemWithCertNestedITree?
          | true,  .dag    => ``LeanDev.LLBCSharp.borrowChecksITreePanicDag_of_synthesizeFunSemWithCertDagITree?
          | false, .flat   => ``LeanDev.LLBCSharp.borrowChecksITree_of_synthesizeFunSemWithCertITree?
          | false, .nested => ``LeanDev.LLBCSharp.borrowChecksITreeNested_of_synthesizeFunSemWithCertNestedITree?
          | false, .dag    => ``LeanDev.LLBCSharp.borrowChecksITreeDag_of_synthesizeFunSemWithCertDagITree?
        mkAppN (mkConst thm)
          #[eff, joinsExpr, finalsExpr, policy, prog, fnEnv, fd, fnSemVal, fuel, extMayUnw, fConst, hsome, heqPf]
      | none =>
        let thm := match isPanic, mode with
          | true,  .flat   => ``LeanDev.LLBCSharp.borrowChecksITreePanic_of_synthesizeFunSemITree?
          | true,  .nested => ``LeanDev.LLBCSharp.borrowChecksITreePanicNested_of_synthesizeFunSemNestedITree?
          | true,  .dag    => ``LeanDev.LLBCSharp.borrowChecksITreePanicDag_of_synthesizeFunSemDagITree?
          | false, .flat   => ``LeanDev.LLBCSharp.borrowChecksITree_of_synthesizeFunSemITree?
          | false, .nested => ``LeanDev.LLBCSharp.borrowChecksITreeNested_of_synthesizeFunSemNestedITree?
          | false, .dag    => ``LeanDev.LLBCSharp.borrowChecksITreeDag_of_synthesizeFunSemDagITree?
        mkAppN (mkConst thm)
          #[eff, policy, prog, fnEnv, fd, fnSemVal, fuel, extMayUnw, fConst, hsome, heqPf]
  | none =>
    match reorg? with
    | some manualReorg =>
      let thm := if isPanic then ``LeanDev.LLBCSharp.borrowChecksITreePanic_of_manualIsSome
        else ``LeanDev.LLBCSharp.borrowChecksITree_of_manualIsSome
      mkAppN (mkConst thm)
        #[eff, manualReorg, prog, fnEnv, fd, extMayUnw, fConst, hsome, heqPf]
    | none =>
      match cert? with
      | some (joinsExpr, finalsExpr) =>
        let thm := match isPanic, mode with
          | true,  .flat   => ``LeanDev.LLBCSharp.borrowChecksITreePanic_of_certIsSome
          | true,  .nested => ``LeanDev.LLBCSharp.borrowChecksITreePanicNested_of_certIsSome
          | true,  .dag    => ``LeanDev.LLBCSharp.borrowChecksITreePanicDag_of_certIsSome
          | false, .flat   => ``LeanDev.LLBCSharp.borrowChecksITree_of_certIsSome
          | false, .nested => ``LeanDev.LLBCSharp.borrowChecksITreeNested_of_certIsSome
          | false, .dag    => ``LeanDev.LLBCSharp.borrowChecksITreeDag_of_certIsSome
        mkAppN (mkConst thm)
          #[eff, joinsExpr, finalsExpr, policy, prog, fnEnv, fd, fuel, extMayUnw, fConst, hsome, heqPf]
      | none =>
        let thm := match isPanic, mode with
          | true,  .flat   => ``LeanDev.LLBCSharp.borrowChecksITreePanic_of_isSome
          | true,  .nested => ``LeanDev.LLBCSharp.borrowChecksITreePanicNested_of_isSome
          | true,  .dag    => ``LeanDev.LLBCSharp.borrowChecksITreePanicDag_of_isSome
          | false, .flat   => ``LeanDev.LLBCSharp.borrowChecksITree_of_isSome
          | false, .nested => ``LeanDev.LLBCSharp.borrowChecksITreeNested_of_isSome
          | false, .dag    => ``LeanDev.LLBCSharp.borrowChecksITreeDag_of_isSome
        mkAppN (mkConst thm)
          #[eff, policy, prog, fnEnv, fd, fuel, extMayUnw, fConst, hsome, heqPf]

private def mkBindBridge (hL hR : Expr) : MetaM Expr := do
  let some (_, _, rhsL) := (← inferType hL).eq? | return ← mkEqTransFast hL hR
  let some (_, lhsR, _) := (← inferType hR).eq? | return ← mkEqTransFast hL hR
  match_expr rhsL with
  | LeanDev.ITree.ITree.bind eff₁ r₁ s₁ t₁ k₁ =>
    match_expr lhsR with
    | LeanDev.ITree.ITree.bind _ r₂ _ t₂ k₂ =>
      if rhsL == lhsR then return ← mkEqTransFast hL hR
      let hrTy ← mkDefEqProof r₁ r₂
      let htTy ← mkAppOptM ``HEq #[some (← mkAppM ``LeanDev.ITree.ITree #[eff₁, r₁]), some t₁,
        some (← mkAppM ``LeanDev.ITree.ITree #[eff₁, r₂]), some t₂]
      let htPf := mkAppN (mkConst ``id [Level.zero]) #[htTy, ← mkAppOptM ``HEq.refl #[none, some t₁]]
      let hkTy ← mkAppOptM ``HEq #[some (← mkArrow r₁ (← mkAppM ``LeanDev.ITree.ITree #[eff₁, s₁])), some k₁,
        some (← mkArrow r₂ (← mkAppM ``LeanDev.ITree.ITree #[eff₁, s₁])), some k₂]
      let hkPf := mkAppN (mkConst ``id [Level.zero]) #[hkTy, ← mkAppOptM ``HEq.refl #[none, some k₁]]
      let pBridge ← mkAppOptM ``LeanDev.LLBCSharp.itree_bind_wrap_congr
        #[some eff₁, some r₁, some r₂, some s₁, some hrTy, some t₁, some t₂, some htPf, some k₁, some k₂, some hkPf]
      mkEqTransFast hL (← mkEqTransFast pBridge hR)
    | _ => mkEqTransFast hL hR
  | _ => mkEqTransFast hL hR

private def mkWrapToDataBridge (tier : FnTier) (mode : SigMode)
    (eff fd hmutSig fConst args : Expr) : MetaM Expr := do
  let bcTy ← mkAppM ``LeanDev.LLBCSharp.BackClosure #[eff]
  let listBcTy ← mkAppM ``List #[bcTy]
  let fnRetTy ← mkAppM ``Prod #[mkConst ``LeanDev.LLBCSharp.DataVal, listBcTy]
  let (wrapRetName, wrapPRetName) := match mode with
    | .flat   => (``LeanDev.LLBCSharp.wrapReturnData, ``LeanDev.LLBCSharp.wrapPanicReturnData)
    | .nested => (``LeanDev.LLBCSharp.wrapReturnDataNested, ``LeanDev.LLBCSharp.wrapPanicReturnDataNested)
    | .dag    => (``LeanDev.LLBCSharp.wrapReturnDataDag, ``LeanDev.LLBCSharp.wrapPanicReturnDataDag)
  match tier with
  | .tier2 =>
    let thm := match mode with
      | .flat   => ``LeanDev.LLBCSharp.wrapFnToSem_toDataTuple_tier2
      | .nested => ``LeanDev.LLBCSharp.wrapFnToSemNested_toDataTuple_tier2
      | .dag    => ``LeanDev.LLBCSharp.wrapFnToSemDag_toDataTuple_tier2
    mkAppOptM thm #[some eff, some fd, some fConst, some hmutSig, some args]
  | .tier1 =>
    let thm := match mode with
      | .flat   => ``LeanDev.LLBCSharp.wrapFnToSem_toDataTuple_tier1
      | .nested => ``LeanDev.LLBCSharp.wrapFnToSemNested_toDataTuple_tier1
      | .dag    => ``LeanDev.LLBCSharp.wrapFnToSemDag_toDataTuple_tier1
    let pL1 ← mkAppOptM thm #[some eff, some fd, some fConst, some hmutSig, some args]
    let some (_, _, rhs1) := (← inferType pL1).eq? | return pL1
    match_expr rhs1 with
    | LeanDev.ITree.ITree.bind _ _ _ catchE _ =>
      match_expr catchE with
      | LeanDev.ITree.ITree.catchUnwind _ aTy tE =>
        let fWrap ← mkAppOptM wrapRetName #[some eff, some fd]
        let nilBc ← mkAppOptM ``List.nil #[some bcTy]
        let pL2 ← mkAppOptM ``LeanDev.LLBCSharp.bind_catchUnwind_sum_ret
          #[some eff, some aTy, some fnRetTy, some listBcTy, some tE, some fWrap, some nilBc]
        mkEqTransFast pL1 pL2
      | _ => return pL1
    | _ => return pL1
  | .tier3 =>
    let thm := match mode with
      | .flat   => ``LeanDev.LLBCSharp.wrapFnToSemPanic_toDataTuple_sum
      | .nested => ``LeanDev.LLBCSharp.wrapFnToSemPanicNested_toDataTuple_sum
      | .dag    => ``LeanDev.LLBCSharp.wrapFnToSemPanicDag_toDataTuple_sum
    let pL1 ← mkAppOptM thm #[some eff, some fd, some fConst, some args]
    let some (_, _, rhs1) := (← inferType pL1).eq? | return pL1
    match_expr rhs1 with
    | LeanDev.ITree.ITree.bind _ sumTy _ tE _ =>
      match_expr sumTy with
      | Sum aTy bTy =>
        let fWrap ← mkAppOptM wrapRetName #[some eff, some fd]
        let gWrap ← mkAppOptM wrapPRetName #[some eff, some fd]
        let pL2 ← mkAppOptM ``LeanDev.LLBCSharp.bind_tier3_sum_ret
          #[some eff, some aTy, some bTy, some fnRetTy, some listBcTy, some tE, some fWrap, some gWrap]
        mkEqTransFast pL1 pL2
      | _ => return pL1
    | _ => return pL1

private def tryEmitNoUnwindThm (fullName : Name) (fConst : Expr) (pf? : Option Expr) : MetaM (Option Expr) := do
  let some pf := pf? | return none
  let fTy ← inferType fConst
  if (← getLevel fTy) != .succ .zero then return none
  let some inst ← synthInstance? (← mkAppM ``LeanDev.LLBCSharp.HasDeepNoUnwind #[fTy]) | return none
  let noUnwTy ← finalizeExpr "noUnwTy"
    (← mkAppOptM ``LeanDev.LLBCSharp.HasDeepNoUnwind.deepNoUnwind #[some fTy, some inst, some fConst])
  let noUnwVal ← finalizeExpr "noUnwVal" pf
  let noUnwName := fullName.appendAfter "_noUnwind"
  addDecl <| .thmDecl { name := noUnwName, levelParams := [], type := noUnwTy, value := noUnwVal }
  return some (mkConst noUnwName)

private def emitNonRecLLBC (outName : Name) (extra : NameHashSet) (tier : FnTier)
    (eff policy prog baseFnEnv fd fuel extMayUnw argsTy paramTysExpr cleanRetTy hmutSig : Expr)
    (fnAd : RetAdapter) (reorg? : Option Expr := none) (mode : SigMode := .flat) :
    MetaM (Expr × Expr × Expr) := do
  let (fnSemVal, hsome, cert?) ←
    evalSynthFnSemWithCertFallback outName policy prog baseFnEnv fd fuel extMayUnw reorg? mode
  let baseE ← mkAppM ``LeanDev.ITree.SumE #[mkConst ``LeanDev.ITree.BaseE [Level.zero], eff]
  let defTy ← mkArrow argsTy (← mkAppM ``LeanDev.ITree.ITree #[baseE, cleanRetTy])
  let opaqueNames := extra.fold (fun s n => s.insert n) llbcOpaqueSet
  let (fBody, pBodyLam, pCatchLam?) ← withOpaqueConsts opaqueNames do
    withLocalDeclD `args argsTy fun args => do
      let argList ← mkAppM ``LeanDev.LLBCSharp.toDataTuple #[paramTysExpr, args]
      let (normBody, pBody) ← normalizeITree extra eff [] (some fnAd) (mkApp fnSemVal argList)
      if tier == .tier1 then
        let (clean, pCatch) ← toUnwindTree eff cleanRetTy [] normBody
        return (← mkLambdaFVars #[args] clean, ← mkLambdaFVars #[args] pBody,
          some (← mkLambdaFVars #[args] pCatch))
      else
        return (← mkLambdaFVars #[args] normBody, ← mkLambdaFVars #[args] pBody, none)
  let currNs ← getCurrNamespace
  let fullName := currNs ++ outName
  let defTy ← finalizeExpr "defTy" defTy
  let fBody ← finalizeExpr "fBody" fBody
  addAndCompile <| .defnDecl {
    name := fullName, levelParams := [], type := defTy, value := fBody,
    hints := .regular 0, safety := .safe
  }
  let fConst := mkConst fullName
  let _ ← tryEmitNoUnwindThm fullName fConst (← proveDeepNoUnwind? eff [] fBody)
  let bindTargetTy ← mkAppM ``LeanDev.ITree.ITree #[baseE, fnAd.targetTy]
  let bindF ← withLocalDeclD `t bindTargetTy fun t => do
    mkLambdaFVars #[t] (← mkAppM ``LeanDev.ITree.ITree.bind #[t, fnAd.wrapK])
  let heqPf ← withLocalDeclD `args argsTy fun args => do
    let pL ← mkWrapToDataBridge tier mode eff fd hmutSig fConst args
    let pBodyArgs := pBodyLam.beta #[args]
    let pMid ← match pCatchLam? with
      | some pCatchLam =>
        let pCatchArgs := pCatchLam.beta #[args]
        let fCatch ← mkAppOptM ``LeanDev.ITree.ITree.catchUnwind #[some eff, some cleanRetTy, some (mkApp fConst args)]
        let pCatch0 ← mkEqTransFast (← mkDefEqProof fCatch (← inferType pCatchArgs).eq?.get!.2.1) pCatchArgs
        mkEqTransFast (← mkCongrArgFast bindF pCatch0) pBodyArgs
      | none =>
        let fBind ← mkAppM ``LeanDev.ITree.ITree.bind #[mkApp fConst args, fnAd.wrapK]
        mkEqTransFast (← mkDefEqProof fBind (← inferType pBodyArgs).eq?.get!.2.1) pBodyArgs
    mkLambdaFVars #[args] (← mkBindBridge pL pMid)
  let bcPredName := mkBorrowChecksPredName tier mode
  let bcTy ← finalizeExpr "bcTy"
    (← mkAppOptM bcPredName #[some eff, some prog, some baseFnEnv, some fd, some fConst])
  let bcVal ← finalizeExpr "bcVal"
    (mkBorrowChecksITreeVal tier eff policy prog baseFnEnv fd fuel extMayUnw fConst hsome heqPf reorg? cert? (some fnSemVal) mode)
  let bcName := fullName.appendAfter "_borrow_checks"
  addDecl <| .thmDecl { name := bcName, levelParams := [], type := bcTy, value := bcVal }
  return (fConst, baseFnEnv, mkConst bcName)

private def emitRecLLBC (outName : Name) (extra : NameHashSet) (tier : FnTier) (mayUnw : Bool)
    (eff policy prog baseFnEnv fd fuel extMayUnw fdNameExpr argsTy paramTysExpr cleanRetTy hmutSig : Expr)
    (fnAd : RetAdapter) (reorg? : Option Expr := none) (mode : SigMode := .flat) :
    MetaM (Expr × Expr × Expr) := do
  let baseE ← mkAppM ``LeanDev.ITree.SumE #[mkConst ``LeanDev.ITree.BaseE [Level.zero], eff]
  let fTy ← mkArrow argsTy (← mkAppM ``LeanDev.ITree.ITree #[baseE, cleanRetTy])
  let opaqueNames := extra.fold (fun s n => s.insert n) llbcOpaqueSet
  let useSelfNoUnw := tier == .tier1 && !mayUnw
  let (cleanBodyLam, pBodyLam, pCatchLam?) ← withLocalDeclD `f_self fTy fun fSelf => do
    let fnEnvSelf ← mkFnEnvSelf eff fdNameExpr fd fSelf baseFnEnv tier mode
    let synthExpr ← mkSynthITreeExpr policy prog fnEnvSelf fd fuel extMayUnw reorg? mode
    let (fnSemVal, _) ← evalSynthFnSem outName synthExpr
    if useSelfNoUnw then
      let fDeepPred ← mkDeepPred fTy
      withLocalDeclD `hf_noUnw (mkApp fDeepPred fSelf) fun hfNoUnw => do
        let noUnwCtx := [(fSelf.fvarId!, hfNoUnw)]
        withOpaqueConsts opaqueNames do
          withLocalDeclD `args argsTy fun args => do
            let argList ← mkAppM ``LeanDev.LLBCSharp.toDataTuple #[paramTysExpr, args]
            let (normBody, pBody) ← normalizeITree extra eff noUnwCtx (some fnAd) (mkApp fnSemVal argList)
            let (clean, pCatch) ← toUnwindTree eff cleanRetTy noUnwCtx normBody
            return (← mkLambdaFVars #[fSelf, args] clean,
              ← mkLambdaFVars #[fSelf, hfNoUnw, args] pBody,
              some (← mkLambdaFVars #[fSelf, hfNoUnw, args] pCatch))
    else
      withOpaqueConsts opaqueNames do
        withLocalDeclD `args argsTy fun args => do
          let argList ← mkAppM ``LeanDev.LLBCSharp.toDataTuple #[paramTysExpr, args]
          let (normBody, pBody) ← normalizeITree extra eff [] (some fnAd) (mkApp fnSemVal argList)
          if tier == .tier1 then
            let (clean, pCatch) ← toUnwindTree eff cleanRetTy [] normBody
            return (← mkLambdaFVars #[fSelf, args] clean,
              ← mkLambdaFVars #[fSelf, args] pBody,
              some (← mkLambdaFVars #[fSelf, args] pCatch))
          else
            return (← mkLambdaFVars #[fSelf, args] normBody,
              ← mkLambdaFVars #[fSelf, args] pBody, none)
  let argsFn ← withLocalDeclD `_ (mkConst ``Unit) fun u => mkLambdaFVars #[u] argsTy
  let retFn ← withLocalDeclD `_ (mkConst ``Unit) fun u => mkLambdaFVars #[u] cleanRetTy
  let callE ← mkAppM ``LeanDev.ITree.CallE #[mkConst ``Unit, argsFn, retFn]
  let callEff ← mkAppM ``LeanDev.ITree.SumE #[callE, baseE]
  let dTy ← mkArrow (mkConst ``Unit) (← mkArrow argsTy (← mkAppM ``LeanDev.ITree.ITree #[callEff, cleanRetTy]))
  let (dBodyVal, pMrecAll) ← withLocalDeclD `D dTy fun dVar => do
    withLocalDeclD `f fTy fun fVar => do
      let hfTy ← withLocalDeclD `y argsTy fun y => do
        let mrecApp ← mkAppOptM ``LeanDev.ITree.ITree.mrec
          #[none, none, none, some baseE, some dVar, some cleanRetTy, mkApp2 dVar (mkConst ``Unit.unit) y]
        mkForallFVars #[y] (← mkEq mrecApp (mkApp fVar y))
      withLocalDeclD `hf hfTy fun hfVar => do
        withLocalDeclD `args argsTy fun args => do
          let ctx : MrecLiftCtx := { eff, argsTy, retTy := cleanRetTy, callEff, dVar, fVar, hfVar }
          let (dBodyArgs, pMrecArgs) ← liftToCallE ctx (cleanBodyLam.beta #[fVar, args])
          let dVal ← withLocalDeclD `_ (mkConst ``Unit) fun u => mkLambdaFVars #[u, args] dBodyArgs
          return (dVal, ← mkLambdaFVars #[dVar, fVar, hfVar, args] pMrecArgs)
  let currNs ← getCurrNamespace
  let fullName := currNs ++ outName
  let dFullName := fullName.appendAfter "_body"
  let dTy ← finalizeExpr "dTy" dTy
  let dBodyVal ← finalizeExpr "dBodyVal" dBodyVal
  addAndCompile <| .defnDecl {
    name := dFullName, levelParams := [], type := dTy, value := dBodyVal,
    hints := .regular 0, safety := .safe
  }
  let dConst := mkConst dFullName
  let fVal ← withLocalDeclD `args argsTy fun args => do
    let mrecApp ← mkAppOptM ``LeanDev.ITree.ITree.mrec
      #[none, none, none, some baseE, some dConst, some cleanRetTy, mkApp2 dConst (mkConst ``Unit.unit) args]
    mkLambdaFVars #[args] mrecApp
  let fTy ← finalizeExpr "fTy" fTy
  let fVal ← finalizeExpr "fVal" fVal
  addAndCompile <| .defnDecl {
    name := fullName, levelParams := [], type := fTy, value := fVal,
    hints := .regular 0, safety := .safe
  }
  let fConst := mkConst fullName
  let recNoUnwPf? ← do
    let hD? ← withLocalDeclD `x argsTy fun x => do
      let bodyX := dBodyVal.beta #[mkConst ``Unit.unit, x]
      (← proveNoUnwindCallWith? eff argsTy cleanRetTy [] bodyX).mapM (mkLambdaFVars #[x])
    match hD? with
    | some hD =>
      pure (some (← mkAppOptM ``LeanDev.LLBCSharp.deepNoUnwind_mrec_unit
        #[some argsTy, some cleanRetTy, some eff, none, some dConst, some hD]))
    | none => pure none
  let hNoUnwConst? ← tryEmitNoUnwindThm fullName fConst recNoUnwPf?
  let fnEnvFinal ← mkFnEnvSelf eff fdNameExpr fd fConst baseFnEnv tier mode
  let hsomeFinal ← mkEqRefl (mkConst ``Bool.true)
  let hfConst ← withLocalDeclD `y argsTy fun y => do mkLambdaFVars #[y] (← mkEqRefl (mkApp fConst y))
  let bindTargetTy ← mkAppM ``LeanDev.ITree.ITree #[baseE, fnAd.targetTy]
  let bindF ← withLocalDeclD `t bindTargetTy fun t => do
    mkLambdaFVars #[t] (← mkAppM ``LeanDev.ITree.ITree.bind #[t, fnAd.wrapK])
  let heqPf ← withLocalDeclD `args argsTy fun args => do
    let pL ← mkWrapToDataBridge tier mode eff fd hmutSig fConst args
    let pM := pMrecAll.beta #[dConst, fConst, hfConst, args]
    let pBodyArgs ← if useSelfNoUnw then
      let some hNoUnw := hNoUnwConst?
        | throwError "compile_llbc: failed to prove NoUnwind for recursive !mayUnwind function {outName}"
      pure (pBodyLam.beta #[fConst, hNoUnw, args])
    else
      pure (pBodyLam.beta #[fConst, args])
    let pMid ← match pCatchLam? with
      | some pCatchLam =>
        let pCatchArgs ← if useSelfNoUnw then
          let some hNoUnw := hNoUnwConst? | unreachable!
          pure (pCatchLam.beta #[fConst, hNoUnw, args])
        else
          pure (pCatchLam.beta #[fConst, args])
        let catchFn ← mkAppOptM ``LeanDev.ITree.ITree.catchUnwind #[some eff, some cleanRetTy]
        let pCatchM ← mkCongrArgFast catchFn pM
        let fCatch ← mkAppOptM ``LeanDev.ITree.ITree.catchUnwind #[some eff, some cleanRetTy, some (mkApp fConst args)]
        let pCatch0 ← mkEqTransFast (← mkDefEqProof fCatch (← inferType pCatchM).eq?.get!.2.1)
          (← mkEqTransFast pCatchM pCatchArgs)
        mkEqTransFast (← mkCongrArgFast bindF pCatch0) pBodyArgs
      | none =>
        let fBind ← mkAppM ``LeanDev.ITree.ITree.bind #[mkApp fConst args, fnAd.wrapK]
        let pBindM ← mkCongrArgFast bindF pM
        let pMid0 ← mkEqTransFast (← mkDefEqProof fBind (← inferType pBindM).eq?.get!.2.1) pBindM
        mkEqTransFast pMid0 pBodyArgs
    mkLambdaFVars #[args] (← mkBindBridge pL pMid)
  let bcPredName := mkBorrowChecksPredName tier mode
  let bcTy ← finalizeExpr "bcTy (rec)"
    (← mkAppOptM bcPredName #[some eff, some prog, some fnEnvFinal, some fd, some fConst])
  let bcVal ← finalizeExpr "bcVal (rec)"
    (mkBorrowChecksITreeVal tier eff policy prog fnEnvFinal fd fuel extMayUnw fConst hsomeFinal heqPf reorg? none none mode)
  let bcName := fullName.appendAfter "_borrow_checks"
  addDecl <| .thmDecl { name := bcName, levelParams := [], type := bcTy, value := bcVal }
  return (fConst, fnEnvFinal, mkConst bcName)

private def compileOneFun (nameOpt : Option Name) (eff policy prog baseFnEnv fd fuel extMayUnw : Expr)
    (recTerm? : Option Expr) (reorg? : Option Expr := none) :
    MetaM (Expr × Name × Expr × Expr × Expr × FnTier) := do
  let extra ← collectOpaqueFnConsts baseFnEnv
  let fdNameExpr ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.name #[fd])
  let outName ← match nameOpt with
    | some n => pure n
    | none =>
      match fdNameExpr with
      | .lit (.strVal s) => pure (Name.mkSimple s)
      | _ => throwError "compile_llbc: expected literal function name, got {fdNameExpr}"
  let sndFn ← mkAppOptM ``Prod.snd #[some (mkConst ``LeanDev.LLBCSharp.Var), some (mkConst ``LeanDev.LLBCSharp.Ty)]
  let paramTysExpr ← stage1Whnf extra (← mkAppM ``List.map #[sndFn,
    ← mkAppM ``LeanDev.LLBCSharp.FunDecl.params #[fd]])
  let argsTy ← normalizeNativeTy (← mkAppM ``LeanDev.LLBCSharp.EraseTuple #[paramTysExpr])
  let mode ← classifySigMode extra fd
  let mutSigB ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.hasNonStaticMutSignature #[fd])
  let isMutSig := mutSigB.isAppOf ``Bool.true
  let hmutSig ← mkEqRefl mutSigB
  let mayUnwB ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.Prog.mayUnwind #[prog, extMayUnw, fdNameExpr])
  let mayUnw := mayUnwB.isAppOf ``Bool.true
  let tier : FnTier := if !isMutSig then .tier1 else if !mayUnw then .tier2 else .tier3
  let (fnAd, cleanRetTy) ← mkFnRetAdapterForTier tier mode extra eff fd
  let isRec ← match recTerm? with
    | some rt =>
      let bExpr ← stage1Whnf extra (← instantiateMVars rt)
      pure (bExpr.isAppOf ``Bool.true)
    | none =>
      let bExpr ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.Stmt.callsFun?
        #[fdNameExpr, ← mkAppM ``LeanDev.LLBCSharp.FunDecl.body #[fd]])
      pure (bExpr.isAppOf ``Bool.true)
  let (fConst, localFnEnv, bcConst) ← if isRec then
    emitRecLLBC outName extra tier mayUnw eff policy prog baseFnEnv fd fuel extMayUnw
      fdNameExpr argsTy paramTysExpr cleanRetTy hmutSig fnAd reorg? mode
  else
    emitNonRecLLBC outName extra tier eff policy prog baseFnEnv fd fuel extMayUnw
      argsTy paramTysExpr cleanRetTy hmutSig fnAd reorg? mode
  return (fdNameExpr, outName, fConst, localFnEnv, bcConst, tier)

end Elab

/-! ## `#compile_llbc` and `#compile_llbc_prog` Commands -/

declare_syntax_cat compileLLBCOpt
syntax "(" &"name" ":=" ident ")" : compileLLBCOpt
syntax "(" &"fuel" ":=" term ")" : compileLLBCOpt
syntax "(" &"policy" ":=" term ")" : compileLLBCOpt
syntax "(" &"fnEnv" ":=" term ")" : compileLLBCOpt
syntax "(" &"externEnv" ":=" term ")" : compileLLBCOpt
syntax "(" &"effect" ":=" term ")" : compileLLBCOpt
syntax "(" &"eff" ":=" term ")" : compileLLBCOpt
syntax "(" &"rec" ":=" term ")" : compileLLBCOpt
syntax "(" &"reorg" ":=" term ")" : compileLLBCOpt
syntax "(" &"externMayUnwind" ":=" term ")" : compileLLBCOpt

/-- `#compile_llbc opts* prog fd` symbolically borrow-checks a single `LLBCSharp.FunDecl` `fd`
within `prog : LLBCSharp.Prog` and adds the following declarations in the current namespace
(where `<fn>` defaults to `fd.name`, or `<id>` when `(name := <id>)` is passed):
- `<fn>_body` *(self-recursive functions only)*:
  `def <fn>_body : Unit → <Args> → ITree (CallE Unit ... ⊕ₑ (BaseE ⊕ₑ E)) <Ret>`,
  the open `CallE`-lifted body fed into `ITree.mrec`.
- `<fn>`: `def <fn> : <Args> → ITree (BaseE ⊕ₑ E) <Ret>`,
  the normalized native Lean `ITree` function (`<Args>` reduces `EraseTuple (fd.params.map Prod.snd)`,
  and `<Ret>` is `eraseTy fd.retTy` for Tier 1, `EraseReturn* E fd` for Tier 2, or
  `EraseReturn* E fd ⊕ ErasePanicReturn* E fd` for Tier 3 panicking `&mut`-signature functions).
- `<fn>_borrow_checks`:
  `theorem <fn>_borrow_checks : BorrowChecksITree{,Panic}{,Nested,Dag} (E := E) prog fnEnv fd <fn>`,
  the kernel-checked symbolic borrow-checking certificate (`fnEnv` is extended with `<fn>` itself
  when self-recursive).

Supported options: `(name := <id>)`, `(fuel := n)` (default `200`), `(eff := E)` / `(effect := E)`
(default `EmptyE`), `(fnEnv := env)` / `(externEnv := env)`, `(policy := p)`, `(reorg := r)`,
`(rec := b)`, and `(externMayUnwind := pred)`. -/
syntax (name := compileLLBCCmd) "#compile_llbc" compileLLBCOpt* term:max term:max : command

/-- `#compile_llbc_prog opts* prog` topologically sorts and compiles every function in
`prog` (accepting either `LLBC.Prog` or `LLBCSharp.Prog`; let `symProg` be `toSymbolicProg prog`
or `prog`, and let `<prog>` be the identifier `prog` or `<id>` from `(name := <id>)`), adding
the following declarations in the current namespace:

1. **Per function `fd` in `symProg`** (with `<fn>` = `fd.name`):
   - `def <fn>_body` *(only when `fd` is self-recursive)*: the open `CallE`-lifted body for `ITree.mrec`.
   - `def <fn> : <Args> → ITree (BaseE ⊕ₑ E) <Ret>`: the normalized native Lean `ITree` translation.
   - `theorem <fn>_borrow_checks : BorrowChecksITree{,Panic}{,Nested,Dag} (E := E) symProg localFnEnv fd <fn>`:
     per-function borrow-checking theorem against the environment accumulated up to `fd`.

2. **Whole-program declarations** (prefixed with `<prog>`):
   - `def <prog>_fnEnv : FnEnv E`:
     semantic function environment mapping each `fd.name` in `symProg` to `wrapFnToSem{,Panic}* fd <fn>`
     (falling back to `(fnEnv := ...)` / `(externEnv := ...)`, or `fun _ => none` by default).
   - `@[simp] theorem <prog>_fnEnv_<fn> : <prog>_fnEnv "<fn>" = some (wrapFnToSem{,Panic}* fd <fn>)`
     *(one `@[simp]` lookup lemma per function `fd` in `symProg`)*.
   - `theorem <prog>_borrow_checks : ∀ fd ∈ symProg, ∃ f_sem, <prog>_fnEnv fd.name = some f_sem ∧ BorrowChecksSem* symProg <prog>_fnEnv fd f_sem`:
     combined whole-program `BorrowChecksSem*` certificate ready for `pl_adequate_unit_of_itree_wp`. -/
syntax (name := compileLLBCProgCmd) "#compile_llbc_prog" compileLLBCOpt* term:max : command

namespace Elab

open Lean Meta Elab Command

private structure ParsedCompileOpts where
  nameOpt       : Option Name := none
  fuelStx?      : Option Syntax := none
  policyStx?    : Option Syntax := none
  fnEnvStx?     : Option Syntax := none
  effStx?       : Option Syntax := none
  recStx?       : Option Syntax := none
  reorgStx?     : Option Syntax := none
  extMayUnwStx? : Option Syntax := none

private def parseCompileOpts (opts : Array (TSyntax `compileLLBCOpt)) : MacroM ParsedCompileOpts := do
  let mut res : ParsedCompileOpts := {}
  for o in opts do
    match o with
    | `(compileLLBCOpt| (name := $id)) => res := { res with nameOpt := some id.getId }
    | `(compileLLBCOpt| (fuel := $t)) => res := { res with fuelStx? := some t }
    | `(compileLLBCOpt| (policy := $t)) => res := { res with policyStx? := some t }
    | `(compileLLBCOpt| (fnEnv := $t)) => res := { res with fnEnvStx? := some t }
    | `(compileLLBCOpt| (externEnv := $t)) => res := { res with fnEnvStx? := some t }
    | `(compileLLBCOpt| (effect := $t)) => res := { res with effStx? := some t }
    | `(compileLLBCOpt| (eff := $t)) => res := { res with effStx? := some t }
    | `(compileLLBCOpt| (rec := $t)) => res := { res with recStx? := some t }
    | `(compileLLBCOpt| (reorg := $t)) => res := { res with reorgStx? := some t }
    | `(compileLLBCOpt| (externMayUnwind := $t)) => res := { res with extMayUnwStx? := some t }
    | _ => Macro.throwUnsupported
  return res

private def elabCommonOpts (p : ParsedCompileOpts) :
    TermElabM (Expr × Expr × Expr × Expr × Option Expr × Option Expr × Option Expr) := do
  if p.policyStx?.isSome && p.reorgStx?.isSome then
    throwError "compile_llbc: cannot specify both (policy := ...) and (reorg := ...)"
  let eff ← match p.effStx? with
    | some t => Term.elabTermEnsuringType t (mkConst ``LeanDev.ITree.Effect [Level.zero])
    | none => pure (mkConst ``LeanDev.ITree.EmptyE [Level.zero])
  let fuel ← match p.fuelStx? with
    | some t => Term.elabTermEnsuringType t (mkConst ``Nat)
    | none => pure (mkNatLit 200)
  let stTy := mkConst ``LeanDev.LLBCSharp.State
  let polRet ← mkAppM ``Option #[← mkAppM ``List #[mkConst ``LeanDev.LLBCSharp.ReorgStep]]
  let polTy ← mkArrow stTy (← mkArrow (mkConst ``LeanDev.LLBCSharp.Stmt) polRet)
  let policy ← match p.policyStx? with
    | some t => Term.elabTermEnsuringType t polTy
    | none => withLocalDeclD `Ω stTy fun Ω => withLocalDeclD `s (mkConst ``LeanDev.LLBCSharp.Stmt) fun s => do
        mkLambdaFVars #[Ω, s]
          (← mkAppOptM ``Option.none #[← mkAppM ``List #[mkConst ``LeanDev.LLBCSharp.ReorgStep]])
  let fnEnvTy ← mkAppM ``LeanDev.LLBCSharp.FnEnv #[eff]
  let baseFnEnv ← match p.fnEnvStx? with
    | some t => Term.elabTermEnsuringType t fnEnvTy
    | none => withLocalDeclD `_ (mkConst ``String) fun nm => do
        mkLambdaFVars #[nm] (← mkAppOptM ``Option.none #[← mkAppM ``LeanDev.LLBCSharp.FnSem #[eff]])
  let recTerm? ← p.recStx?.mapM fun t => Term.elabTermEnsuringType t (mkConst ``Bool)
  let reorgTy ← mkArrow (mkConst ``LeanDev.LLBCSharp.Stmt)
    (← mkAppM ``List #[mkConst ``LeanDev.LLBCSharp.ReorgStep])
  let reorgTerm? ← p.reorgStx?.mapM fun t => Term.elabTermEnsuringType t reorgTy
  let extMayUnwTy ← mkArrow (mkConst ``LeanDev.LLBCSharp.FunName) (mkConst ``Bool)
  let extMayUnwTerm? ← p.extMayUnwStx?.mapM fun t => Term.elabTermEnsuringType t extMayUnwTy
  Term.synthesizeSyntheticMVarsNoPostponing
  return (← instantiateMVars eff, ← instantiateMVars fuel, ← instantiateMVars policy,
    ← instantiateMVars baseFnEnv, ← recTerm?.mapM instantiateMVars, ← reorgTerm?.mapM instantiateMVars,
    ← extMayUnwTerm?.mapM instantiateMVars)

private def collectAllCalledLits (prog : Expr) (extraFds : List Expr := []) : MetaM (List Expr) := do
  let progFds := (← whnfList? {} prog).getD []
  let mut seen : NameHashSet := {}
  let mut out : Array Expr := #[]
  for fdE in extraFds ++ progFds do
    let cExpr ← stage1Whnf {} (← mkAppM ``LeanDev.LLBCSharp.Stmt.calledFuns
      #[← mkAppM ``LeanDev.LLBCSharp.FunDecl.body #[fdE]])
    if let some cLits ← whnfList? {} cExpr then
      for lit in cLits do
        if let .lit (.strVal s) := lit then
          let k := Name.mkSimple s
          if !seen.contains k then
            seen := seen.insert k
            out := out.push lit
  return out.toList

private def resolveExtMayUnwExpr (eff prog baseFnEnv : Expr) (calledLits : List Expr)
    (extMayUnwOpt : Option Expr) : MetaM Expr := do
  if let some e := extMayUnwOpt then
    return e
  let extra ← collectOpaqueFnConsts baseFnEnv
  let mut mayUnwLits : Array Expr := #[]
  for nmLit in calledLits do
    let findOpt ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.Prog.findFun? #[prog, nmLit])
    let isExternal ← match_expr findOpt with
      | Option.some _ fdFound =>
        let stubB ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.isExternStub #[fdFound])
        pure (stubB.isAppOf ``Bool.true)
      | _ => pure true
    if isExternal then
      let envVal ← llbcWhnf extra (mkApp baseFnEnv nmLit)
      let isMayUnw ← match_expr envVal with
        | Option.some _ wRaw =>
          let w ← llbcWhnf extra wRaw
          let checkTier1 (fdExt gExt : Expr) : MetaM Bool := do
            let hm ← stage1Whnf extra (← mkAppM ``LeanDev.LLBCSharp.FunDecl.hasNonStaticMutSignature #[fdExt])
            if hm.isAppOf ``Bool.true then return false
            return (← proveDeepNoUnwind? eff [] gExt).isNone
          let wBody := if w.isLambda then w.bindingBody! else w
          let args := wBody.getAppArgs
          match wBody.getAppFn.constName? with
          | some ``LeanDev.LLBCSharp.wrapFnToSemPanic
          | some ``LeanDev.LLBCSharp.wrapFnToSemPanicNested
          | some ``LeanDev.LLBCSharp.wrapFnToSemPanicDag =>
            pure (args.size ≥ 3)
          | some ``LeanDev.LLBCSharp.wrapFnToSem
          | some ``LeanDev.LLBCSharp.wrapFnToSemNested
          | some ``LeanDev.LLBCSharp.wrapFnToSemDag =>
            if h : args.size ≥ 3 then checkTier1 args[1] args[2] else pure false
          | _ => pure false
        | _ => pure false
      if isMayUnw then
        mayUnwLits := mayUnwLits.push nmLit
  if mayUnwLits.isEmpty then
    withLocalDeclD `_ (mkConst ``LeanDev.LLBCSharp.FunName) fun fn =>
      mkLambdaFVars #[fn] (mkConst ``Bool.false)
  else
    let listE ← mkListLit (mkConst ``LeanDev.LLBCSharp.FunName) mayUnwLits.toList
    withLocalDeclD `nm (mkConst ``LeanDev.LLBCSharp.FunName) fun nm => do
      mkLambdaFVars #[nm] (← mkAppM ``List.contains #[listE, nm])

private inductive ProgInputKind
  | llbc | safe | sym

private def resolveSymProgAs (kind : ProgInputKind) (progRaw : Expr) : TermElabM (Expr × Bool) := do
  let progRaw ← instantiateMVars progRaw
  match kind with
  | .llbc =>
    let needsE ← stage1Whnf {}
      (← mkAppM ``LeanDev.LLBCSharp.progNeedsRemSlotInference #[progRaw])
    if needsE.isConstOf ``Bool.true then
      let sp ← mkAppM ``LeanDev.LLBCSharp.SafeProg.inferOfProg #[progRaw]
      return (← mkAppM ``LeanDev.LLBCSharp.SafeProg.toSymbolicProg #[sp], true)
    else
      return (← mkAppM ``LeanDev.LLBCSharp.toSymbolicProg #[progRaw], false)
  | .safe =>
    return (← mkAppM ``LeanDev.LLBCSharp.SafeProg.toSymbolicProg #[progRaw], true)
  | .sym =>
    return (progRaw, false)

private def progKindExpectedTy : ProgInputKind → Expr
  | .llbc => mkConst ``LeanDev.LLBC.Prog
  | .safe => mkConst ``LeanDev.LLBCSharp.SafeProg
  | .sym  => mkConst ``LeanDev.LLBCSharp.Prog

private def resolveSymProgWithMode (cmdName : String) (defaultKind : ProgInputKind := .llbc)
    (progStx : Syntax) : TermElabM (Expr × Bool) := do
  let progRaw ← Term.elabTerm progStx none
  Term.synthesizeSyntheticMVarsNoPostponing
  let progRaw ← instantiateMVars progRaw
  let progTy ← whnf (← inferType progRaw)
  if progTy.hasExprMVar then
    if ← isDefEq progTy (progKindExpectedTy defaultKind) then
      resolveSymProgAs defaultKind progRaw
    else if ← isDefEq progTy (mkConst ``LeanDev.LLBC.Prog) then
      resolveSymProgAs .llbc progRaw
    else if ← isDefEq progTy (mkConst ``LeanDev.LLBCSharp.SafeProg) then
      resolveSymProgAs .safe progRaw
    else if ← isDefEq progTy (mkConst ``LeanDev.LLBCSharp.Prog) then
      resolveSymProgAs .sym progRaw
    else
      throwError "{cmdName}: expected `LLBC.Prog`, `LLBCSharp.SafeProg`, or `LLBCSharp.Prog`, got {progTy}"
  else if ← isDefEq progTy (mkConst ``LeanDev.LLBC.Prog) then
    resolveSymProgAs .llbc progRaw
  else if ← isDefEq progTy (mkConst ``LeanDev.LLBCSharp.SafeProg) then
    resolveSymProgAs .safe progRaw
  else if ← isDefEq progTy (mkConst ``LeanDev.LLBCSharp.Prog) then
    resolveSymProgAs .sym progRaw
  else
    throwError "{cmdName}: expected `LLBC.Prog`, `LLBCSharp.SafeProg`, or `LLBCSharp.Prog`, got {progTy}"

private def resolveSymProg (progStx : Syntax) : TermElabM Expr := do
  return (← resolveSymProgWithMode "compile_llbc_prog" .llbc progStx).1

private def elabRawFunDeclWithKind (fdStx : Syntax) : TermElabM (Expr × ProgInputKind) := do
  let fdRaw ← Term.elabTerm fdStx none
  Term.synthesizeSyntheticMVarsNoPostponing
  let fdRaw ← instantiateMVars fdRaw
  let fdTy ← whnf (← inferType fdRaw)
  if ← isDefEq fdTy (mkConst ``LeanDev.LLBC.FunDecl) then
    return (← instantiateMVars fdRaw, .llbc)
  else if ← isDefEq fdTy (mkConst ``LeanDev.LLBCSharp.SafeFunDecl) then
    return (← instantiateMVars fdRaw, .safe)
  else if ← isDefEq fdTy (mkConst ``LeanDev.LLBCSharp.FunDecl) then
    return (← instantiateMVars fdRaw, .sym)
  else
    throwError "compile_llbc: expected `LLBC.FunDecl`, `LLBCSharp.SafeFunDecl`, or `LLBCSharp.FunDecl`, got {fdTy}"

private def finalizeSymFunDecl (fdRaw : Expr) (kind : ProgInputKind) (progUsesInfer : Bool) :
    TermElabM Expr := do
  match kind with
  | .llbc =>
    let singleList ← mkListLit (mkConst ``LeanDev.LLBC.FunDecl) [fdRaw]
    let fdNeedsE ← stage1Whnf {}
      (← mkAppM ``LeanDev.LLBCSharp.progNeedsRemSlotInference #[singleList])
    if progUsesInfer || fdNeedsE.isConstOf ``Bool.true then
      let sfd ← mkAppM ``LeanDev.LLBCSharp.SafeFunDecl.inferOfDecl #[fdRaw]
      mkAppM ``LeanDev.LLBCSharp.SafeFunDecl.toSymbolicFunDecl #[sfd]
    else
      mkAppM ``LeanDev.LLBCSharp.toSymbolicFunDecl #[fdRaw]
  | .safe =>
    mkAppM ``LeanDev.LLBCSharp.SafeFunDecl.toSymbolicFunDecl #[fdRaw]
  | .sym =>
    return fdRaw

@[command_elab compileLLBCCmd]
def elabCompileLLBC : CommandElab := fun stx => do
  let `(command| #compile_llbc $opts:compileLLBCOpt* $progStx:term $fdStx:term) := stx
    | throwUnsupportedSyntax
  let parsed ← liftMacroM <| parseCompileOpts opts
  liftTermElabM do
    let (eff, fuel, policy, baseFnEnv, recTerm?, reorgTerm?, extMayUnwTerm?) ← elabCommonOpts parsed
    let (fdRaw, fdKind) ← elabRawFunDeclWithKind fdStx
    let (prog, progUsesInfer) ← resolveSymProgWithMode "compile_llbc" fdKind progStx
    let fd ← finalizeSymFunDecl fdRaw fdKind progUsesInfer
    let calledLits ← collectAllCalledLits prog [fd]
    let extMayUnw ← resolveExtMayUnwExpr eff prog baseFnEnv calledLits extMayUnwTerm?
    let _ ← compileOneFun parsed.nameOpt eff policy prog baseFnEnv fd fuel extMayUnw recTerm? reorgTerm?

private partial def topoSortFunIndices (names : Array String) (called : Array (List String)) :
    CoreM (Array Nat) := do
  let mut seen : NameHashSet := {}
  for nm in names do
    let k := Name.mkSimple nm
    if seen.contains k then
      throwError "compile_llbc_prog: duplicate function name `{nm}`"
    seen := seen.insert k
  let n := names.size
  let stateRef ← IO.mkRef (Array.replicate n (0 : UInt8))
  let orderRef ← IO.mkRef (#[] : Array Nat)
  let rec visit (i : Nat) : CoreM Unit := do
    let st ← stateRef.get
    if st[i]! == 2 then return
    if st[i]! == 1 then
      throwError "compile_llbc_prog: mutual recursion cycle involving `{names[i]!}`"
    stateRef.modify fun s => s.set! i 1
    for j in [:n] do
      if j != i && called[i]!.contains names[j]! then
        let sj := (← stateRef.get)[j]!
        if sj == 1 then
          throwError "compile_llbc_prog: mutual recursion cycle between `{names[i]!}` and `{names[j]!}`"
        if sj == 0 then
          visit j
    stateRef.modify fun s => s.set! i 2
    orderRef.modify fun o => o.push i
  for i in [:n] do
    if (← stateRef.get)[i]! == 0 then
      visit i
  orderRef.get

private def mkBuildFnEnv (eff : Expr) (pairs : List (Expr × Expr)) (baseFnEnv : Expr) :
    MetaM Expr := do
  let fnSemTy ← mkAppM ``LeanDev.LLBCSharp.FnSem #[eff]
  let pairTy ← mkAppM ``Prod #[mkConst ``String, fnSemTy]
  let pairExprs ← pairs.mapM fun (nm, w) => mkAppM ``Prod.mk #[nm, w]
  let listExpr ← mkListExpr pairTy pairExprs
  mkAppOptM ``LeanDev.LLBCSharp.buildFnEnv #[some eff, some listExpr, some baseFnEnv]

private def resolveProgName (nameOpt : Option Name) (progStx : Syntax) : CoreM Name := do
  match nameOpt with
  | some n => return n
  | none =>
    if progStx.isIdent then
      let nm := progStx.getId.eraseMacroScopes
      return match nm with | .str _ s => Name.mkSimple s | _ => nm
    throwError "compile_llbc_prog: pass `(name := <id>)` for non-identifier program terms"

@[command_elab compileLLBCProgCmd]
def elabCompileLLBCProg : CommandElab := fun stx => do
  let `(command| #compile_llbc_prog $opts:compileLLBCOpt* $progStx:term) := stx
    | throwUnsupportedSyntax
  let parsed ← liftMacroM <| parseCompileOpts opts
  liftTermElabM do
    let progName ← resolveProgName parsed.nameOpt progStx
    let (eff, fuel, policy, baseFnEnv, recTerm?, reorgTerm?, extMayUnwTerm?) ← elabCommonOpts parsed
    let symProg ← resolveSymProg progStx
    let some fdList ← whnfList? {} symProg
      | throwError "compile_llbc_prog: expected concrete program list"
    let fdExprs := fdList.toArray
    let n := fdExprs.size
    let mut fdNameExprs : Array Expr := #[]
    let mut fnNames : Array String := #[]
    let mut calledLitsArr : Array (List Expr) := #[]
    let mut calledStrsArr : Array (List String) := #[]
    let mut seenCalled : NameHashSet := {}
    let mut allCalledLits : Array Expr := #[]
    for fdExpr in fdExprs do
      let nmE ← stage1Whnf {} (← mkAppM ``LeanDev.LLBCSharp.FunDecl.name #[fdExpr])
      let .lit (.strVal nmStr) := nmE
        | throwError "compile_llbc_prog: expected literal function name, got {nmE}"
      let cExpr ← stage1Whnf {} (← mkAppM ``LeanDev.LLBCSharp.Stmt.calledFuns
        #[← mkAppM ``LeanDev.LLBCSharp.FunDecl.body #[fdExpr]])
      let some cLits ← whnfList? {} cExpr
        | throwError "compile_llbc_prog: failed to reduce calledFuns for {nmStr}"
      let cStrs ← cLits.mapM fun x => match x with
        | .lit (.strVal s) => pure s | _ => throwError "compile_llbc_prog: expected string literal {x}"
      for lit in cLits do
        if let .lit (.strVal s) := lit then
          let k := Name.mkSimple s
          if !seenCalled.contains k then
            seenCalled := seenCalled.insert k
            allCalledLits := allCalledLits.push lit
      fdNameExprs := fdNameExprs.push nmE; fnNames := fnNames.push nmStr
      calledLitsArr := calledLitsArr.push cLits; calledStrsArr := calledStrsArr.push cStrs
    let extMayUnw ← resolveExtMayUnwExpr eff symProg baseFnEnv allCalledLits.toList extMayUnwTerm?
    let order ← topoSortFunIndices fnNames calledStrsArr
    let mut curFnEnv := baseFnEnv
    let mut accPairs : List (Expr × Expr) := []
    let mut fConsts : Array Expr := Array.replicate n (mkConst ``Unit.unit)
    let mut localEnvs : Array Expr := Array.replicate n baseFnEnv
    let mut bcConsts : Array Expr := Array.replicate n (mkConst ``Unit.unit)
    let mut wrappeds : Array Expr := Array.replicate n (mkConst ``Unit.unit)
    let mut modeArr : Array SigMode := Array.replicate n .flat
    let mut tierArr : Array FnTier := Array.replicate n .tier1
    for idx in order do
      let mode ← classifySigMode {} fdExprs[idx]!
      let (_, _, fConst, localFnEnv, bcConst, tier) ←
        compileOneFun none eff policy symProg curFnEnv fdExprs[idx]! fuel extMayUnw recTerm? reorgTerm?
      let wrapName := mkWrapFnName tier mode
      let w ← mkAppOptM wrapName #[some eff, some fdExprs[idx]!, some fConst]
      fConsts := fConsts.set! idx fConst; localEnvs := localEnvs.set! idx localFnEnv
      bcConsts := bcConsts.set! idx bcConst; wrappeds := wrappeds.set! idx w
      modeArr := modeArr.set! idx mode; tierArr := tierArr.set! idx tier
      accPairs := accPairs ++ [(fdNameExprs[idx]!, w)]
      curFnEnv ← mkBuildFnEnv eff accPairs baseFnEnv
    let hasAnyDag := modeArr.any (· == .dag)
    let hasAnyNested := modeArr.any (· == .nested)
    let currNs ← getCurrNamespace
    let fnEnvTy ← mkAppM ``LeanDev.LLBCSharp.FnEnv #[eff]
    let fnSemTy ← mkAppM ``LeanDev.LLBCSharp.FnSem #[eff]
    let orderedPairs := (List.range n).map fun i => (fdNameExprs[i]!, wrappeds[i]!)
    let progFnEnvVal ← finalizeExpr "prog_fnEnv" (← mkBuildFnEnv eff orderedPairs baseFnEnv)
    let progFnEnvName := currNs ++ (progName.appendAfter "_fnEnv")
    addAndCompile <| .defnDecl {
      name := progFnEnvName, levelParams := [], type := ← finalizeExpr "fnEnvTy" fnEnvTy,
      value := progFnEnvVal, hints := .regular 0, safety := .safe
    }
    let progFnEnvConst := mkConst progFnEnvName
    let fdTy := mkConst ``LeanDev.LLBCSharp.FunDecl
    let pProg ← withLocalDeclD `fd fdTy fun fd => do
      let body ← withLocalDeclD `f_sem fnSemTy fun fSem => do
        let eq ← mkEq (mkApp progFnEnvConst (← mkAppM ``LeanDev.LLBCSharp.FunDecl.name #[fd]))
          (← mkAppOptM ``Option.some #[some fnSemTy, some fSem])
        let bc ←
          if hasAnyDag then
            let bcF ← mkAppOptM ``LeanDev.LLBCSharp.BorrowChecksSem
              #[some eff, some symProg, some progFnEnvConst, some fd, some fSem]
            let bcN ← mkAppOptM ``LeanDev.LLBCSharp.BorrowChecksSemNested
              #[some eff, some symProg, some progFnEnvConst, some fd, some fSem]
            let notN2 ← mkEq (← mkAppM ``LeanDev.LLBCSharp.FunDecl.isNested2SigBool #[fd])
              (mkConst ``Bool.false)
            let bcDRaw ← mkAppOptM ``LeanDev.LLBCSharp.BorrowChecksSemDag
              #[some eff, some symProg, some progFnEnvConst, some fd, some fSem]
            let bcD ← mkAppM ``And #[notN2, bcDRaw]
            mkAppM ``Or #[bcF, ← mkAppM ``Or #[bcN, bcD]]
          else
            let bcProgPredName := if hasAnyNested then ``LeanDev.LLBCSharp.BorrowChecksSemNested else ``LeanDev.LLBCSharp.BorrowChecksSem
            mkAppOptM bcProgPredName
              #[some eff, some symProg, some progFnEnvConst, some fd, some fSem]
        mkLambdaFVars #[fSem] (← mkAppM ``And #[eq, bc])
      mkLambdaFVars #[fd] (← mkAppOptM ``Exists #[some fnSemTy, some body])
    let mut memProofs : List Expr := []
    for i in [:n] do
      let someWrapped ← mkAppOptM ``Option.some #[some fnSemTy, some wrappeds[i]!]
      let lookupName := currNs ++ (progName.appendAfter s!"_fnEnv_{fnNames[i]!}")
      addDecl <| .thmDecl {
        name := lookupName, levelParams := [],
        type := ← finalizeExpr "fnEnv_lu" (← mkEq (mkApp progFnEnvConst fdNameExprs[i]!) someWrapped),
        value := ← finalizeExpr "fnEnv_lu_pf" (← mkEqRefl someWrapped)
      }
      Lean.Meta.addSimpTheorem Lean.Meta.simpExtension lookupName true false .global (eval_prio default)
      let pEq ← withLocalDeclD `fn (mkConst ``String) fun fn => do
        mkLambdaFVars #[fn] (← mkEq (mkApp progFnEnvConst fn) (mkApp localEnvs[i]! fn))
      let eqPfs ← calledLitsArr[i]!.mapM fun fnLit => mkEqRefl (mkApp progFnEnvConst fnLit)
      let hForall ← mkForallMemChain (mkConst ``String) pEq calledLitsArr[i]! eqPfs
      let isPanic := tierArr[i]! == .tier3
      let (congrName, toSemName) := match isPanic, modeArr[i]! with
        | true,  .dag    => (``LeanDev.LLBCSharp.BorrowChecksITreePanicDag.congr_fnEnv_called,
                             ``LeanDev.LLBCSharp.BorrowChecksITreePanicDag.to_borrowChecksSemDag)
        | false, .dag    => (``LeanDev.LLBCSharp.BorrowChecksITreeDag.congr_fnEnv_called,
                             ``LeanDev.LLBCSharp.BorrowChecksITreeDag.to_borrowChecksSemDag)
        | true,  .nested => (``LeanDev.LLBCSharp.BorrowChecksITreePanicNested.congr_fnEnv_called,
                             ``LeanDev.LLBCSharp.BorrowChecksITreePanicNested.to_borrowChecksSemNested)
        | false, .nested => (``LeanDev.LLBCSharp.BorrowChecksITreeNested.congr_fnEnv_called,
                             ``LeanDev.LLBCSharp.BorrowChecksITreeNested.to_borrowChecksSemNested)
        | true,  .flat   => (``LeanDev.LLBCSharp.BorrowChecksITreePanic.congr_fnEnv_called,
                             ``LeanDev.LLBCSharp.BorrowChecksITreePanic.to_borrowChecksSem)
        | false, .flat   => (``LeanDev.LLBCSharp.BorrowChecksITree.congr_fnEnv_called,
                             ``LeanDev.LLBCSharp.BorrowChecksITree.to_borrowChecksSem)
      let bcLifted ← mkAppOptM congrName
        #[some eff, some symProg, some localEnvs[i]!, some progFnEnvConst,
          some fdExprs[i]!, some fConsts[i]!, some hForall, some bcConsts[i]!]
      let semBcRaw ← mkAppOptM toSemName
        #[some eff, some symProg, some progFnEnvConst, some fdExprs[i]!, some fConsts[i]!, some bcLifted]
      let semBc ←
        if hasAnyDag then
          let bcF ← mkAppOptM ``LeanDev.LLBCSharp.BorrowChecksSem
            #[some eff, some symProg, some progFnEnvConst, some fdExprs[i]!, some wrappeds[i]!]
          let bcN ← mkAppOptM ``LeanDev.LLBCSharp.BorrowChecksSemNested
            #[some eff, some symProg, some progFnEnvConst, some fdExprs[i]!, some wrappeds[i]!]
          let notN2 ← mkEq (← mkAppM ``LeanDev.LLBCSharp.FunDecl.isNested2SigBool #[fdExprs[i]!])
            (mkConst ``Bool.false)
          let bcDRaw ← mkAppOptM ``LeanDev.LLBCSharp.BorrowChecksSemDag
            #[some eff, some symProg, some progFnEnvConst, some fdExprs[i]!, some wrappeds[i]!]
          let bcD ← mkAppM ``And #[notN2, bcDRaw]
          let bcND ← mkAppM ``Or #[bcN, bcD]
          match modeArr[i]! with
          | .dag =>
            let hNotN2 ← mkEqRefl (mkConst ``Bool.false)
            let semBcD ← mkAppM ``And.intro #[hNotN2, semBcRaw]
            mkAppOptM ``Or.inr #[some bcF, some bcND,
              some (← mkAppOptM ``Or.inr #[some bcN, some bcD, some semBcD])]
          | .nested =>
            mkAppOptM ``Or.inr #[some bcF, some bcND,
              some (← mkAppOptM ``Or.inl #[some bcN, some bcD, some semBcRaw])]
          | .flat =>
            mkAppOptM ``Or.inl #[some bcF, some bcND, some semBcRaw]
        else
          match modeArr[i]! with
          | .nested => pure semBcRaw
          | _ =>
            if hasAnyNested then
              let hno ← mkEqRefl (← mkAppM ``LeanDev.LLBCSharp.FunDecl.nestedInnerRegions #[fdExprs[i]!])
              mkAppOptM ``LeanDev.LLBCSharp.BorrowChecksSem.to_borrowChecksSemNested
                #[some eff, some symProg, some progFnEnvConst, some fdExprs[i]!, some wrappeds[i]!, some hno, some semBcRaw]
            else
              pure semBcRaw
      let pair ← mkAppM ``And.intro #[mkConst lookupName, semBc]
      let pred := (pProg.beta #[fdExprs[i]!]).getArg! 1
      memProofs := memProofs ++ [← mkAppOptM ``Exists.intro #[some fnSemTy, some pred, some wrappeds[i]!, some pair]]
    let bcProgTy ← withLocalDeclD `fd fdTy fun fd => do
      mkForallFVars #[fd] (← mkArrow (← mkAppM ``Membership.mem #[symProg, fd]) (pProg.beta #[fd]))
    addDecl <| .thmDecl {
      name := currNs ++ (progName.appendAfter "_borrow_checks"), levelParams := [],
      type := ← finalizeExpr "prog_bc_ty" bcProgTy,
      value := ← finalizeExpr "prog_bc_val" (← mkForallMemChain fdTy pProg fdList memProofs)
    }

end Elab

end LeanDev.LLBCSharp
