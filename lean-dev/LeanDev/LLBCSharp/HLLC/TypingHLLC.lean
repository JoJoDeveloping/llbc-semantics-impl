import LeanDev.LLBCSharp.Basic.Syntax
import LeanDev.LLBCSharp.Basic.Val
import LeanDev.LLBCSharp.Basic.State
import LeanDev.LLBCSharp.Basic.Holes
import LeanDev.LLBCSharp.Basic.Semantics
import LeanDev.LLBCSharp.HLLC.SimulationHLLCCont
import LeanDev.HLLC.Syntax
import LeanDev.HLLC.Semantics
import LeanDev.HLLC.Typing
import LeanDev.HLLC.Determinism

namespace LeanDev.LLBCSharp
open LeanDev.HLLC (TyEnv HasType ValHasType ArgsHaveType FunWellTyped ProgWellTyped)

/-! ## 1. Typing Context Helpers, Default Values, Lookup Tables, and Tuples -/

/-- Root type of a place `p`, which is the declared type of its base variable `Place.var x τ`. -/
def Place.rootTy : Place → Ty
  | .var _ τ => τ
  | .deref p => p.rootTy
  | .proj p _ => p.rootTy

@[simp] theorem Place.rootTy_var (x : Var) (τ : Ty) : (Place.var x τ).rootTy = τ := rfl
@[simp] theorem Place.rootTy_deref (p : Place) : (Place.deref p).rootTy = p.rootTy := rfl
@[simp] theorem Place.rootTy_proj (p : Place) (f : Field) : (Place.proj p f).rootTy = p.rootTy := rfl

@[simp] theorem eraseTySharp_bool : eraseTySharp .bool = .bool := rfl
@[simp] theorem eraseTySharp_int : eraseTySharp .int = .int := rfl
@[simp] theorem eraseTySharp_unit : eraseTySharp .unit = .unit := rfl
@[simp] theorem eraseTySharp_pair (τ₀ τ₁ : Ty) :
    eraseTySharp (.pair τ₀ τ₁) = .pair (eraseTySharp τ₀) (eraseTySharp τ₁) := rfl
@[simp] theorem eraseTySharp_sum (τ₀ τ₁ : Ty) :
    eraseTySharp (.sum τ₀ τ₁) = .sum (eraseTySharp τ₀) (eraseTySharp τ₁) := rfl
@[simp] theorem eraseTySharp_ref (ρ : RegionVar) (τ : Ty) :
    eraseTySharp (.ref ρ τ) = eraseTySharp τ := rfl
@[simp] theorem eraseTySharp_refMut (ρ : RegionVar) (τ : Ty) :
    eraseTySharp (.refMut ρ τ) = eraseTySharp τ := rfl

/-- Subtyping / inclusion between typing environments: every variable typed in `Γ₁`
    has the same type in `Γ₂`. -/
def TyEnv.Sub (Γ₁ Γ₂ : TyEnv) : Prop :=
  ∀ x τ, TyEnv.lookup? Γ₁ x = some τ → TyEnv.lookup? Γ₂ x = some τ

theorem TyEnv.Sub.refl (Γ : TyEnv) : TyEnv.Sub Γ Γ :=
  fun _ _ h => h

theorem TyEnv.Sub.trans {Γ₁ Γ₂ Γ₃ : TyEnv} (h₁₂ : TyEnv.Sub Γ₁ Γ₂) (h₂₃ : TyEnv.Sub Γ₂ Γ₃) :
    TyEnv.Sub Γ₁ Γ₃ :=
  fun x τ h => h₂₃ x τ (h₁₂ x τ h)

theorem TyEnv.Sub.cons {Γ₁ Γ₂ : TyEnv} (h : TyEnv.Sub Γ₁ Γ₂) (y : Var) (τ : HLLC.Ty) :
    TyEnv.Sub ((y, τ) :: Γ₁) ((y, τ) :: Γ₂) := by
  intro x τ' hlook
  simp only [TyEnv.lookup?] at hlook ⊢
  split at hlook
  · rename_i hy
    simp only [hy]
    exact hlook
  · rename_i hne
    simp only [hne]
    exact h x τ' hlook

mutual
/-- Context weakening: an expression well-typed in `Γ₁` is well-typed in any larger `Γ₂`. -/
theorem HasType.weaken {prog_hllc : HLLC.Prog} {Γ₁ Γ₂ : TyEnv} {e : HLLC.Expr} {τ : HLLC.Ty}
    (he : HasType prog_hllc Γ₁ e τ) (hsub : TyEnv.Sub Γ₁ Γ₂) :
    HasType prog_hllc Γ₂ e τ := by
  match he with
  | .val hv => exact .val hv
  | .var hlook => exact .var (hsub _ _ hlook)
  | .unop he hop => exact .unop (HasType.weaken he hsub) hop
  | .binop he₀ he₁ hop => exact .binop (HasType.weaken he₀ hsub) (HasType.weaken he₁ hsub) hop
  | .pair he₀ he₁ => exact .pair (HasType.weaken he₀ hsub) (HasType.weaken he₁ hsub)
  | .fst he => exact .fst (HasType.weaken he hsub)
  | .snd he => exact .snd (HasType.weaken he hsub)
  | .inl he => exact .inl (HasType.weaken he hsub)
  | .inr he => exact .inr (HasType.weaken he hsub)
  | .matchSum he he₀ he₁ =>
    exact .matchSum (HasType.weaken he hsub)
      (HasType.weaken he₀ (hsub.cons _ _))
      (HasType.weaken he₁ (hsub.cons _ _))
  | .ite hc ht he =>
    exact .ite (HasType.weaken hc hsub) (HasType.weaken ht hsub) (HasType.weaken he hsub)
  | .letIn he₁ he₂ =>
    exact .letIn (HasType.weaken he₁ hsub) (HasType.weaken he₂ (hsub.cons _ _))
  | .lam hbody =>
    exact .lam (HasType.weaken hbody (hsub.cons _ _))
  | .app hef hea =>
    exact .app (HasType.weaken hef hsub) (HasType.weaken hea hsub)
  | .call hfind hargs =>
    exact .call hfind (ArgsHaveType.weaken hargs hsub)
  | .loop hinit hbody =>
    exact .loop (HasType.weaken hinit hsub) (HasType.weaken hbody (hsub.cons _ _))
  | .panic => exact .panic

/-- Context weakening for argument lists. -/
theorem ArgsHaveType.weaken {prog_hllc : HLLC.Prog} {Γ₁ Γ₂ : TyEnv} {es : List HLLC.Expr} {τs : List HLLC.Ty}
    (hes : ArgsHaveType prog_hllc Γ₁ es τs) (hsub : TyEnv.Sub Γ₁ Γ₂) :
    ArgsHaveType prog_hllc Γ₂ es τs := by
  match hes with
  | .nil => exact .nil
  | .cons he hes => exact .cons (HasType.weaken he hsub) (ArgsHaveType.weaken hes hsub)
end

theorem TyEnv.Sub.cons_same {Γ : TyEnv} (x : Var) (τ : HLLC.Ty)
    (hlook : TyEnv.lookup? Γ x = some τ) :
    TyEnv.Sub Γ ((x, τ) :: Γ) := by
  intro y τ' hy
  by_cases h : y = x
  · subst h
    rw [hlook] at hy
    injection hy with hτ
    subst hτ
    exact HLLC.TyEnv.lookup?_cons_self y τ Γ
  · rw [HLLC.TyEnv.lookup?_cons_ne (Ne.symm h)]
    exact hy

theorem defaultHLLCVal_hasType (prog_hllc : HLLC.Prog) (τ : Ty) :
    ValHasType prog_hllc (defaultHLLCVal τ) (eraseTySharp τ) := by
  induction τ with
  | bool => exact .litBool Bool.false
  | int => exact .litInt 0
  | unit => exact .litUnit
  | pair τ₀ τ₁ ih₀ ih₁ => exact .pair ih₀ ih₁
  | sum τ₀ τ₁ ih₀ _ => exact .inl ih₀
  | ref _ τ ih | refMut _ τ ih => exact ih

theorem defaultValOfHLLCTy_hasType (prog_hllc : HLLC.Prog) (τ : HLLC.Ty) :
    ValHasType prog_hllc (defaultValOfHLLCTy τ) τ := by
  induction τ with
  | bool => exact .litBool Bool.false
  | int => exact .litInt 0
  | unit => exact .litUnit
  | pair τ₀ τ₁ ih₀ ih₁ => exact .pair ih₀ ih₁
  | sum τ₀ τ₁ ih₀ _ => exact .inl ih₀
  | fn τ_arg τ_ret _ ih_ret => exact .lam (.val ih_ret)

theorem lookupLoanExpr_hasType {prog_hllc : HLLC.Prog} {Γ : TyEnv}
    {table : List ((Loan × HLLC.Ty) × HLLC.Expr)}
    (htable : ∀ q e, (q, e) ∈ table → HasType prog_hllc Γ e q.2)
    (p : Loan × HLLC.Ty) :
    HasType prog_hllc Γ (lookupLoanExpr table p) p.2 := by
  unfold lookupLoanExpr
  induction table with
  | nil =>
    exact .val (defaultValOfHLLCTy_hasType prog_hllc p.2)
  | cons hd tl ih =>
    rcases hd with ⟨q, e⟩
    simp only [List.findSome?_cons]
    by_cases hqp : q == p
    · have hEq : q = p := eq_of_beq hqp
      subst hEq
      simp only [beq_self_eq_true, ↓reduceIte]
      exact htable q e (.head _)
    · simp only [hqp, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun q' e' hmem => htable q' e' (.tail _ hmem))

theorem lookupLoanVarExpr_hasType {prog_hllc : HLLC.Prog} {Γ : TyEnv}
    {table : List ((Loan × HLLC.Ty) × Var)}
    (htable : ∀ q x, (q, x) ∈ table → TyEnv.lookup? Γ x = some q.2)
    (p : Loan × HLLC.Ty) :
    HasType prog_hllc Γ (lookupLoanVarExpr table p) p.2 := by
  unfold lookupLoanVarExpr
  apply lookupLoanExpr_hasType _ p
  intro q e hmem
  simp only [List.mem_map] at hmem
  rcases hmem with ⟨⟨q', x⟩, hmem', hEq⟩
  injection hEq with hq he
  subst hq he
  exact .var (htable q' x hmem')

theorem argsHaveType_of_forall {prog_hllc : HLLC.Prog} {Γ : TyEnv}
    {α : Type} (xs : List α) (f : α → HLLC.Expr) (g : α → HLLC.Ty)
    (h : ∀ a ∈ xs, HasType prog_hllc Γ (f a) (g a)) :
    ArgsHaveType prog_hllc Γ (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons x rest ih =>
    exact .cons (h x (.head _)) (ih (fun a ha => h a (.tail x ha)))

theorem hasType_mkTupleExpr {prog_hllc : HLLC.Prog} {Γ : TyEnv} {es : List HLLC.Expr} {τs : List HLLC.Ty}
    (hes : ArgsHaveType prog_hllc Γ es τs) :
    HasType prog_hllc Γ (mkTupleExpr es) (mkTupleTy τs) := by
  induction es generalizing τs with
  | nil =>
    cases hes
    exact .val .litUnit
  | cons e rest ih =>
    cases hes with
    | cons he hes_rest =>
      cases rest with
      | nil =>
        cases hes_rest
        exact he
      | cons e₂ rest' =>
        cases hes_rest with
        | cons he₂ hes' =>
          exact .pair he (ih (.cons he₂ hes'))

/-- Typing environment produced by `letTuple xs e_tup body tmpBase` for `body`. -/
def letTupleEnv : List Var → List HLLC.Ty → Nat → TyEnv → TyEnv
  | [], _, tmpBase, Γ => (tmpVar tmpBase, .unit) :: Γ
  | [x], [τ], _, Γ => (x, τ) :: Γ
  | x :: x₂ :: rest, τ :: τ₂ :: τs, tmpBase, Γ =>
    let t := tmpVar tmpBase
    letTupleEnv (x₂ :: rest) (τ₂ :: τs) (tmpBase + 1) ((x, τ) :: (t, mkTupleTy (τ :: τ₂ :: τs)) :: Γ)
  | _, _, _, Γ => Γ

theorem hasType_letTuple {prog_hllc : HLLC.Prog} {Γ : TyEnv}
    {xs : List Var} {τs : List HLLC.Ty} {e_tup body : HLLC.Expr} {τ_body : HLLC.Ty}
    (tmpBase : Nat)
    (hlen : xs.length = τs.length)
    (hne : ∀ x ∈ xs, ∀ d, x ≠ tmpVar (tmpBase + d))
    (he_tup : HasType prog_hllc Γ e_tup (mkTupleTy τs))
    (hbody : HasType prog_hllc (letTupleEnv xs τs tmpBase Γ) body τ_body) :
    HasType prog_hllc Γ (letTuple xs e_tup body tmpBase) τ_body := by
  induction xs generalizing τs tmpBase Γ e_tup with
  | nil =>
    cases τs with
    | nil =>
      dsimp [letTuple, letTupleEnv, mkTupleTy] at he_tup hbody ⊢
      exact .letIn he_tup hbody
    | cons _ _ => contradiction
  | cons x rest ih =>
    cases τs with
    | nil => contradiction
    | cons τ τs_rest =>
      cases rest with
      | nil =>
        cases τs_rest with
        | nil =>
          dsimp [letTuple, letTupleEnv, mkTupleTy] at he_tup hbody ⊢
          exact .letIn he_tup hbody
        | cons _ _ => simp at hlen
      | cons x₂ rest' =>
        cases τs_rest with
        | nil => simp at hlen
        | cons τ₂ τs' =>
          dsimp [letTuple, letTupleEnv, mkTupleTy] at he_tup hbody ⊢
          have hx_ne : x ≠ tmpVar tmpBase := by
            have h0 := hne x (.head _) 0
            simpa using h0
          have h_t_fst : HasType prog_hllc ((tmpVar tmpBase, .pair τ (mkTupleTy (τ₂ :: τs'))) :: Γ)
              (.fst (.var (tmpVar tmpBase))) τ :=
            .fst (.var (TyEnv.lookup?_cons_self _ _ _))
          have h_t_in_x : TyEnv.lookup?
              ((x, τ) :: (tmpVar tmpBase, .pair τ (mkTupleTy (τ₂ :: τs'))) :: Γ)
              (tmpVar tmpBase) = some (.pair τ (mkTupleTy (τ₂ :: τs'))) := by
            rw [HLLC.TyEnv.lookup?_cons_ne hx_ne]
            exact TyEnv.lookup?_cons_self _ _ _
          have h_t_snd : HasType prog_hllc
              ((x, τ) :: (tmpVar tmpBase, .pair τ (mkTupleTy (τ₂ :: τs'))) :: Γ)
              (.snd (.var (tmpVar tmpBase))) (mkTupleTy (τ₂ :: τs')) :=
            .snd (.var h_t_in_x)
          refine .letIn he_tup (.letIn h_t_fst ?_)
          exact ih (tmpBase + 1) (by simpa using hlen)
            (fun y hy d => by
              have := hne y (.tail x hy) (1 + d)
              simpa [Nat.add_assoc] using this)
            h_t_snd hbody

theorem lookup?_letTupleEnv_of_ne (xs : List Var) (τs : List HLLC.Ty) (tmpBase : Nat) (Γ : TyEnv)
    {y : Var}
    (hne_xs : ∀ x ∈ xs, x ≠ y)
    (hne_tmp : ∀ d, tmpVar (tmpBase + d) ≠ y) :
    TyEnv.lookup? (letTupleEnv xs τs tmpBase Γ) y = TyEnv.lookup? Γ y := by
  induction xs generalizing τs tmpBase Γ with
  | nil =>
    cases τs <;>
    · dsimp [letTupleEnv]
      have h0 := hne_tmp 0
      simpa using HLLC.TyEnv.lookup?_cons_ne h0
  | cons x rest ih =>
    cases τs with
    | nil => simp [letTupleEnv]
    | cons τ τs_rest =>
      cases rest with
      | nil =>
        cases τs_rest with
        | nil =>
          dsimp [letTupleEnv]
          exact HLLC.TyEnv.lookup?_cons_ne (hne_xs x (.head _))
        | cons _ _ => simp [letTupleEnv]
      | cons x₂ rest' =>
        cases τs_rest with
        | nil => simp [letTupleEnv]
        | cons τ₂ τs' =>
          dsimp [letTupleEnv]
          rw [ih (τ₂ :: τs') (tmpBase + 1) _
              (fun x' hx' => hne_xs x' (.tail x hx'))
              (fun d => by have := hne_tmp (1 + d); simpa [Nat.add_assoc] using this)]
          rw [HLLC.TyEnv.lookup?_cons_ne (hne_xs x (.head _))]
          have h0 := hne_tmp 0
          exact HLLC.TyEnv.lookup?_cons_ne (by simpa using h0)

/-- General lookup in `letTupleEnv` when all occurrences of `x` in `xs.zip τs` agree on type `τ`
    (does not require `xs.Nodup` when `τs = xs.map f`). -/
theorem lookup?_letTupleEnv_of_consistent {xs : List Var} {τs : List HLLC.Ty} (tmpBase : Nat) (Γ : TyEnv)
    (hlen : xs.length = τs.length)
    (hne_tmp : ∀ x ∈ xs, ∀ d, tmpVar (tmpBase + d) ≠ x)
    {x : Var} {τ : HLLC.Ty}
    (hmem : (x, τ) ∈ xs.zip τs)
    (hcons : ∀ τ', (x, τ') ∈ xs.zip τs → τ' = τ) :
    TyEnv.lookup? (letTupleEnv xs τs tmpBase Γ) x = some τ := by
  induction xs generalizing τs tmpBase Γ with
  | nil => cases hmem
  | cons x₀ rest ih =>
    cases τs with
    | nil => contradiction
    | cons τ₀ τs_rest =>
      cases rest with
      | nil =>
        cases τs_rest with
        | nil =>
          simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          exact TyEnv.lookup?_cons_self _ _ _
        | cons _ _ => simp at hlen
      | cons x₂ rest' =>
        cases τs_rest with
        | nil => simp at hlen
        | cons τ₂ τs' =>
          dsimp [letTupleEnv]
          by_cases htail : ∃ τ', (x, τ') ∈ (x₂ :: rest').zip (τ₂ :: τs')
          · obtain ⟨τ', hmem_tail⟩ := htail
            have hτ' : τ' = τ := hcons τ' (List.mem_cons_of_mem _ hmem_tail)
            subst hτ'
            exact ih (tmpBase + 1) _ (Nat.succ.inj hlen)
              (fun y hy d => by
                have := hne_tmp y (.tail x₀ hy) (1 + d)
                simpa [Nat.add_assoc] using this)
              hmem_tail
              (fun τ'' h'' => hcons τ'' (List.mem_cons_of_mem _ h''))
          · rw [List.zip_cons_cons, List.mem_cons] at hmem
            rcases hmem with hhead | hmem_tail
            · simp only [Prod.mk.injEq] at hhead
              rcases hhead with ⟨rfl, rfl⟩
              have hnot_x : ∀ y ∈ (x₂ :: rest'), y ≠ x := by
                intro y hy hEq
                subst hEq
                have hlen' : (x₂ :: rest').length = (τ₂ :: τs').length := Nat.succ.inj hlen
                obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hy
                refine htail ⟨(τ₂ :: τs')[idx]'(by omega), ?_⟩
                have hzip_len : ((x₂ :: rest').zip (τ₂ :: τs')).length = (x₂ :: rest').length := by
                  simp at hlen' ⊢; omega
                have hget : ((x₂ :: rest').zip (τ₂ :: τs'))[idx]'(by omega) =
                    ((x₂ :: rest')[idx], (τ₂ :: τs')[idx]'(by omega)) := List.getElem_zip
                rw [← hget]
                exact List.getElem_mem _
              rw [lookup?_letTupleEnv_of_ne (x₂ :: rest') (τ₂ :: τs') (tmpBase + 1) _
                  hnot_x
                  (fun d => by
                    have := hne_tmp x (.head _) (1 + d)
                    simpa [Nat.add_assoc] using this)]
              exact TyEnv.lookup?_cons_self _ _ _
            · exact False.elim (htail ⟨τ, hmem_tail⟩)

theorem lookup?_letTupleEnv_mem {xs : List Var} {τs : List HLLC.Ty} (tmpBase : Nat) (Γ : TyEnv)
    (hlen : xs.length = τs.length)
    (hnodup : xs.Nodup)
    (hne_tmp : ∀ x ∈ xs, ∀ j, tmpVar j ≠ x)
    {x : Var} {τ : HLLC.Ty} (hmem : (x, τ) ∈ xs.zip τs) :
    TyEnv.lookup? (letTupleEnv xs τs tmpBase Γ) x = some τ := by
  refine lookup?_letTupleEnv_of_consistent tmpBase Γ hlen
    (fun y hy d => hne_tmp y hy (tmpBase + d)) hmem (fun τ' hmem' => ?_)
  clear hne_tmp
  induction xs generalizing τs with
  | nil => cases hmem
  | cons x₀ rest ih =>
    cases τs with
    | nil => cases hmem
    | cons τ₀ τs_rest =>
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hnot, hnodup'⟩
      rw [List.zip_cons_cons, List.mem_cons] at hmem hmem'
      rcases hmem with h₀ | h₁ <;> rcases hmem' with h₀' | h₁'
      · simp only [Prod.mk.injEq] at h₀ h₀'
        exact h₀'.2.trans h₀.2.symm
      · simp only [Prod.mk.injEq] at h₀
        rcases h₀ with ⟨rfl, _⟩
        exact False.elim (hnot (List.of_mem_zip h₁').1)
      · simp only [Prod.mk.injEq] at h₀'
        rcases h₀' with ⟨rfl, _⟩
        exact False.elim (hnot (List.of_mem_zip h₁).1)
      · exact ih (Nat.succ.inj hlen) hnodup' h₁ h₁'

theorem lookup?_letTupleEnv_map (xs : List Var) (f : Var → HLLC.Ty) (tmpBase : Nat) (Γ : TyEnv)
    (hne_tmp : ∀ x ∈ xs, ∀ d, tmpVar (tmpBase + d) ≠ x)
    {x : Var} (hx : x ∈ xs) :
    TyEnv.lookup? (letTupleEnv xs (xs.map f) tmpBase Γ) x = some (f x) := by
  have hzip : ∀ ys : List Var, ys.zip (ys.map f) = ys.map (fun y => (y, f y)) := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [ih]
  refine lookup?_letTupleEnv_of_consistent tmpBase Γ (by simp) hne_tmp ?_ ?_
  · rw [hzip xs]
    exact List.mem_map_of_mem hx
  · intro τ' hmem'
    rw [hzip xs, List.mem_map] at hmem'
    rcases hmem' with ⟨y, _, hEq⟩
    injection hEq with hy hτ
    subst hy
    exact hτ.symm

/-! ## 2. Value HLLC Types, State Typing Invariant (`EnvWellTyped`), and Fuel Bridge -/

/-- Loan-parameterized HLLC type of an LLBC# runtime/symbolic value `v`. -/
def valHLLCTy (_L : Loan → HLLC.Ty) : Val → HLLC.Ty
  | .lit (.bool _) => .bool
  | .lit (.int _) => .int
  | .lit .unit => .unit
  | .pair v₀ v₁ => .pair (valHLLCTy _L v₀) (valHLLCTy _L v₁)
  | .left v τ₁ => .sum (valHLLCTy _L v) (eraseTySharp τ₁)
  | .right v τ₀ => .sum (eraseTySharp τ₀) (valHLLCTy _L v)
  | .borrowMut _ v => valHLLCTy _L v
  | .loanShr _ v => valHLLCTy _L v
  | .borrowShr _ τ | .borrowRes _ τ => eraseTySharp τ
  | .bot τ | .loanMut _ τ | .sym _ τ | .ignored τ => eraseTySharp τ

theorem valHLLCTy_eq_eraseTySharp_ty (L : Loan → HLLC.Ty) (v : Val) :
    valHLLCTy L v = eraseTySharp v.ty := by
  induction v with
  | lit l => cases l <;> rfl
  | pair v₀ v₁ ih₀ ih₁ => simp [valHLLCTy, Val.ty, ih₀, ih₁]
  | left v τ₁ ih => simp [valHLLCTy, Val.ty, ih]
  | right v τ₀ ih => simp [valHLLCTy, Val.ty, ih]
  | borrowMut _ v ih => simp [valHLLCTy, Val.ty, ih]
  | loanShr _ v ih => simp [valHLLCTy, Val.ty, ih]
  | borrowShr _ _ | borrowRes _ _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => rfl

theorem valHLLCTy_congr (L₁ L₂ : Loan → HLLC.Ty) (v : Val) :
    valHLLCTy L₁ v = valHLLCTy L₂ v := by
  rw [valHLLCTy_eq_eraseTySharp_ty, valHLLCTy_eq_eraseTySharp_ty]

@[simp] theorem valHLLCTy_stripLoans (L : Loan → HLLC.Ty) (v : Val) :
    valHLLCTy L v.stripLoans = valHLLCTy L v := by
  induction v with
  | loanShr _ _ ih => exact ih
  | _ => rfl

theorem valHLLCTy_eq_of_borrows_agree {L₁ L₂ : Loan → HLLC.Ty} {v : Val}
    (_h : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → L₁ ℓ = L₂ ℓ) :
    valHLLCTy L₁ v = valHLLCTy L₂ v :=
  valHLLCTy_congr L₁ L₂ v

theorem valHLLCTy_eq_eraseTySharp_of_hasNoBorrows (L : Loan → HLLC.Ty) {v : Val}
    (_h : v.hasNoBorrows = Bool.true) :
    valHLLCTy L v = eraseTySharp v.ty :=
  valHLLCTy_eq_eraseTySharp_ty L v

theorem hasNoBorrows_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.hasNoBorrows = Bool.true := by
  induction v <;> simp_all [Val.isPlainVal, Val.hasNoBorrows]

theorem hasNoBorrows_of_hasNoLoansOrBorrows {v : Val} (h : v.hasNoLoansOrBorrows = Bool.true) :
    v.hasNoBorrows = Bool.true := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.hasNoBorrows]

theorem hasNoBorrows_of_hasNoBorrowsOrBot {v : Val} (h : v.hasNoBorrowsOrBot = Bool.true) :
    v.hasNoBorrows = Bool.true := by
  induction v <;> simp_all [Val.hasNoBorrowsOrBot, Val.hasNoBorrows]

theorem hasNoBorrows_of_isAnonClearable {v : Val} (h : v.isAnonClearable = Bool.true) :
    v.hasNoBorrows = Bool.true := by
  induction v <;> simp_all [Val.isAnonClearable, Val.hasNoBorrows]

/-- Typing environment bindings introduced by `bindValSyms v e k`. -/
def Val.symEnv : Val → TyEnv
  | .sym σ τ => [(symVar σ, eraseTySharp τ)]
  | .pair v₀ v₁ => v₁.symEnv ++ v₀.symEnv
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.symEnv
  | _ => []

theorem mem_symEnv_is_symVar {v : Val} {x : Var} {τ_s : HLLC.Ty}
    (hmem : (x, τ_s) ∈ v.symEnv) : ∃ σ, x = symVar σ := by
  induction v with
  | sym σ τ =>
    simp only [Val.symEnv, List.mem_singleton, Prod.mk.injEq] at hmem
    exact ⟨σ, hmem.1⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.symEnv, List.mem_append] at hmem
    rcases hmem with h₁ | h₀
    · exact ih₁ h₁
    · exact ih₀ h₀
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih hmem
  | _ => cases hmem

theorem lookup?_symEnv_append_of_not_mem (v : Val) (Γ : TyEnv) {x : Var}
    (hnot : ∀ τ_s, (x, τ_s) ∉ v.symEnv) :
    TyEnv.lookup? (v.symEnv ++ Γ) x = TyEnv.lookup? Γ x := by
  induction v generalizing Γ with
  | sym σ τ =>
    simp only [Val.symEnv, List.cons_append]
    have hne : symVar σ ≠ x := by
      rintro rfl
      exact hnot (eraseTySharp τ) (List.mem_singleton.mpr rfl)
    exact HLLC.TyEnv.lookup?_cons_ne hne
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.symEnv, List.append_assoc]
    rw [ih₁ _ (fun τ_s h => hnot τ_s (List.mem_append_left _ h)),
        ih₀ _ (fun τ_s h => hnot τ_s (List.mem_append_right _ h))]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih Γ hnot
  | _ => rfl

theorem lookup?_symEnv_append_of_ne_symVar (v : Val) (Γ : TyEnv) {x : Var}
    (hne : ∀ σ, x ≠ symVar σ) :
    TyEnv.lookup? (v.symEnv ++ Γ) x = TyEnv.lookup? Γ x :=
  lookup?_symEnv_append_of_not_mem v Γ (fun _ hmem => by
    obtain ⟨σ, rfl⟩ := mem_symEnv_is_symVar hmem
    exact hne σ rfl)

theorem hasType_bindValSyms_valHLLCTy {prog_hllc : HLLC.Prog} {Γ : TyEnv} {L : Loan → HLLC.Ty} {v : Val}
    {e k : HLLC.Expr} {τ : HLLC.Ty}
    (he : ∀ Γ', (∀ x, (∀ τ_s, (x, τ_s) ∉ v.symEnv) → TyEnv.lookup? Γ' x = TyEnv.lookup? Γ x) →
      HasType prog_hllc Γ' e (valHLLCTy L v))
    (hk : HasType prog_hllc (v.symEnv ++ Γ) k τ) :
    HasType prog_hllc Γ (bindValSyms v e k) τ := by
  induction v generalizing Γ e k with
  | sym σ τ_s =>
    exact .letIn (he Γ (fun _ _ => rfl)) hk
  | pair v₀ v₁ ih₀ ih₁ =>
    dsimp [bindValSyms, valHLLCTy] at he ⊢
    simp only [Val.symEnv, List.append_assoc] at hk
    have hk₁ : HasType prog_hllc (v₀.symEnv ++ Γ) (bindValSyms v₁ (.snd e) k) τ := by
      refine ih₁ (fun Γ' hΓ' => .snd (he Γ' (fun x hx => ?_))) hk
      rw [hΓ' x (fun τ_s h => hx τ_s (List.mem_append_left _ h))]
      exact lookup?_symEnv_append_of_not_mem v₀ Γ (fun τ_s h => hx τ_s (List.mem_append_right _ h))
    refine ih₀ (fun Γ' hΓ' => .fst (he Γ' (fun x hx => ?_))) hk₁
    exact hΓ' x (fun τ_s h => hx τ_s (List.mem_append_right _ h))
  | left v τ₁ ih =>
    dsimp [bindValSyms, valHLLCTy] at he ⊢
    refine ih (fun Γ' hΓ' => ?_) hk
    exact .matchSum (he Γ' hΓ') (.var (TyEnv.lookup?_cons_self _ _ _)) .panic
  | right v τ₀ ih =>
    dsimp [bindValSyms, valHLLCTy] at he ⊢
    refine ih (fun Γ' hΓ' => ?_) hk
    exact .matchSum (he Γ' hΓ') .panic (.var (TyEnv.lookup?_cons_self _ _ _))
  | borrowMut _ _ ih => exact ih he hk
  | loanShr _ _ ih => exact ih he hk
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact hk

/-- Whether symbolic value `.sym σ τ` occurs inside `v`. -/
def Val.containsSymWithTy : Val → SymId → Ty → Bool
  | .sym σ' τ', σ, τ => (σ' == σ) && (τ' == τ)
  | .pair v₀ v₁, σ, τ => v₀.containsSymWithTy σ τ || v₁.containsSymWithTy σ τ
  | .left v _, σ, τ | .right v _, σ, τ | .borrowMut _ v, σ, τ | .loanShr _ v, σ, τ =>
    v.containsSymWithTy σ τ
  | _, _, _ => Bool.false

/-- Whether `.sym σ τ` occurs anywhere in `Ω` (`Ω.env` or `Ω.abs`). -/
def State.containsSymWithTy (Ω : State) (σ : SymId) (τ : Ty) : Prop :=
  (∃ id v, Ω id = some v ∧ v.containsSymWithTy σ τ = Bool.true) ∨
  (∃ A ∈ Ω.abs, ∃ v ∈ A.vals, v.containsSymWithTy σ τ = Bool.true)

/-- Whether shared loan `.loanShr ℓ w` occurs inside `v`. -/
def Val.containsLoanShrWithVal : Val → Loan → Val → Bool
  | .loanShr ℓ' u, ℓ, w => ((ℓ' == ℓ) && (u == w)) || u.containsLoanShrWithVal ℓ w
  | .pair v₀ v₁, ℓ, w => v₀.containsLoanShrWithVal ℓ w || v₁.containsLoanShrWithVal ℓ w
  | .left v _, ℓ, w | .right v _, ℓ, w | .borrowMut _ v, ℓ, w => v.containsLoanShrWithVal ℓ w
  | _, _, _ => Bool.false

/-- Whether `.loanShr ℓ w` occurs anywhere in `Ω` (`Ω.env` or `Ω.abs`). -/
def State.containsLoanShrWithVal (Ω : State) (ℓ : Loan) (w : Val) : Prop :=
  (∃ id v, Ω id = some v ∧ v.containsLoanShrWithVal ℓ w = Bool.true) ∨
  (∃ A ∈ Ω.abs, ∃ v ∈ A.vals, v.containsLoanShrWithVal ℓ w = Bool.true)

/-- Whether `.borrowShr ℓ τ` or `.borrowRes ℓ τ` occurs inside `v`. -/
def Val.containsBorrowShrResWithTy : Val → Loan → Ty → Bool
  | .borrowShr ℓ' τ', ℓ, τ | .borrowRes ℓ' τ', ℓ, τ => (ℓ' == ℓ) && (τ' == τ)
  | .pair v₀ v₁, ℓ, τ => v₀.containsBorrowShrResWithTy ℓ τ || v₁.containsBorrowShrResWithTy ℓ τ
  | .left v _, ℓ, τ | .right v _, ℓ, τ | .borrowMut _ v, ℓ, τ | .loanShr _ v, ℓ, τ =>
    v.containsBorrowShrResWithTy ℓ τ
  | _, _, _ => Bool.false

/-- Whether `.borrowShr ℓ τ` or `.borrowRes ℓ τ` occurs anywhere in `Ω` (`Ω.env` or `Ω.abs`). -/
def State.containsBorrowShrResWithTy (Ω : State) (ℓ : Loan) (τ : Ty) : Prop :=
  (∃ id v, Ω id = some v ∧ v.containsBorrowShrResWithTy ℓ τ = Bool.true) ∨
  (∃ A ∈ Ω.abs, ∃ v ∈ A.vals, v.containsBorrowShrResWithTy ℓ τ = Bool.true)

theorem Val.containsBorrowShrRes_of_containsBorrowShrResWithTy {v : Val} {ℓ : Loan} {τ : Ty}
    (h : v.containsBorrowShrResWithTy ℓ τ = Bool.true) : v.containsBorrowShrRes ℓ = Bool.true := by
  induction v with
  | borrowShr ℓ' τ' | borrowRes ℓ' τ' =>
    simp only [Val.containsBorrowShrResWithTy, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [Val.containsBorrowShrRes]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrResWithTy, Bool.or_eq_true] at h
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true]
    exact h.imp ih₀ ih₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih h
  | _ => simp [Val.containsBorrowShrResWithTy] at h

theorem State.containsBorrowShrRes_of_containsBorrowShrResWithTy {Ω : State} {ℓ : Loan} {τ : Ty}
    (h : Ω.containsBorrowShrResWithTy ℓ τ) : Ω.containsBorrowShrRes ℓ := by
  rcases h with ⟨id, v, hget, hcon⟩ | ⟨A, hA, v, hv, hcon⟩
  · exact Or.inl ⟨id, v, hget, Val.containsBorrowShrRes_of_containsBorrowShrResWithTy hcon⟩
  · refine Or.inr ⟨A, hA, ?_⟩
    simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true]
    exact ⟨v, hv, Val.containsBorrowShrRes_of_containsBorrowShrResWithTy hcon⟩

theorem Val.containsBorrowShrResWithTy_of_containsLoanShrWithVal {v w : Val} {ℓ ℓ' : Loan} {τ : Ty}
    (hls : v.containsLoanShrWithVal ℓ w = Bool.true)
    (hbw : w.containsBorrowShrResWithTy ℓ' τ = Bool.true) :
    v.containsBorrowShrResWithTy ℓ' τ = Bool.true := by
  induction v with
  | loanShr ℓ'' u ih =>
    simp only [Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hls
    rcases hls with ⟨_, rfl⟩ | hu
    · exact hbw
    · exact ih hu
  | pair a b iha ihb =>
    simp only [Val.containsLoanShrWithVal, Bool.or_eq_true] at hls
    simp only [Val.containsBorrowShrResWithTy, Bool.or_eq_true]
    exact hls.imp iha ihb
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih hls
  | _ => simp [Val.containsLoanShrWithVal] at hls

theorem Val.not_containsBorrowShrResWithTy_of_hasNoBorrows {v : Val} {ℓ : Loan} {τ : Ty}
    (h : v.hasNoBorrows = Bool.true) : v.containsBorrowShrResWithTy ℓ τ = Bool.false := by
  induction v <;> simp_all [Val.hasNoBorrows, Val.containsBorrowShrResWithTy]

theorem Val.containsSymWithTy_of_containsLoanShrWithVal {v w : Val} {ℓ : Loan} {σ : SymId} {τ : Ty}
    (hls : v.containsLoanShrWithVal ℓ w = Bool.true)
    (hsw : w.containsSymWithTy σ τ = Bool.true) :
    v.containsSymWithTy σ τ = Bool.true := by
  induction v with
  | loanShr ℓ' u ih =>
    simp only [Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hls
    rcases hls with ⟨_, rfl⟩ | hu
    · exact hsw
    · exact ih hu
  | pair a b iha ihb =>
    simp only [Val.containsLoanShrWithVal, Bool.or_eq_true] at hls
    simp only [Val.containsSymWithTy, Bool.or_eq_true]
    exact hls.imp iha ihb
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih hls
  | _ => simp [Val.containsLoanShrWithVal] at hls

theorem Val.containsSym_of_containsSymWithTy {v : Val} {σ : SymId} {τ : Ty}
    (h : v.containsSymWithTy σ τ = Bool.true) : v.containsSym σ = Bool.true := by
  induction v with
  | sym σ' τ' =>
    simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [Val.containsSym]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSymWithTy, Bool.or_eq_true] at h
    simp only [Val.containsSym, Bool.or_eq_true]
    exact h.imp ih₀ ih₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih h
  | _ => simp [Val.containsSymWithTy] at h

theorem State.not_containsSymWithTy_of_freshSym {Ω : State} {σ : SymId}
    (hf : Ω.FreshSym σ) (τ : Ty) : ¬ Ω.containsSymWithTy σ τ := by
  rintro (⟨id, v, hget, hcon⟩ | ⟨A, hA, v, hv, hcon⟩)
  · exact hf (Or.inl ⟨id, v, hget, Val.containsSym_of_containsSymWithTy hcon⟩)
  · refine hf (Or.inr ⟨A, hA, ?_⟩)
    simp only [RegionAbs.containsSym, List.any_eq_true]
    exact ⟨v, hv, Val.containsSym_of_containsSymWithTy hcon⟩

theorem Val.containsLoanShr_of_containsLoanShrWithVal {v : Val} {ℓ : Loan} {w : Val}
    (h : v.containsLoanShrWithVal ℓ w = Bool.true) : v.containsLoanShr ℓ = Bool.true := by
  induction v with
  | loanShr ℓ' u ih =>
    simp only [Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq]
    rcases h with ⟨rfl, rfl⟩ | hu
    · exact Or.inl rfl
    · exact Or.inr (ih hu)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoanShrWithVal, Bool.or_eq_true] at h
    simp only [Val.containsLoanShr, Bool.or_eq_true]
    exact h.imp ih₀ ih₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih h
  | _ => simp [Val.containsLoanShrWithVal] at h

theorem State.containsLoanShr_of_containsLoanShrWithVal {Ω : State} {ℓ : Loan} {w : Val}
    (h : Ω.containsLoanShrWithVal ℓ w) : Ω.containsLoanShr ℓ := by
  rcases h with ⟨id, v, hget, hcon⟩ | ⟨A, hA, v, hv, hcon⟩
  · exact Or.inl ⟨id, v, hget, Val.containsLoanShr_of_containsLoanShrWithVal hcon⟩
  · refine Or.inr ⟨A, hA, ?_⟩
    simp only [RegionAbs.containsLoanShr, List.any_eq_true]
    exact ⟨v, hv, Val.containsLoanShr_of_containsLoanShrWithVal hcon⟩

theorem Val.findSharedLoan?_some_implies {v : Val} {ℓ : Loan} {w : Val}
    (h : v.findSharedLoan? ℓ = some w) : v.containsLoanShrWithVal ℓ w = Bool.true := by
  induction v with
  | loanShr ℓ' u ih =>
    simp only [Val.findSharedLoan?] at h
    cases hℓ : ℓ' == ℓ
    · simp only [hℓ, Bool.false_eq_true, ↓reduceIte] at h
      simp [Val.containsLoanShrWithVal, ih h]
    · simp only [hℓ, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [Val.containsLoanShrWithVal, hℓ]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?] at h
    cases hv₀ : v₀.findSharedLoan? ℓ with
    | some u =>
      rw [hv₀] at h
      injection h with hEq
      subst hEq
      simp [Val.containsLoanShrWithVal, ih₀ hv₀]
    | none =>
      rw [hv₀] at h
      simp [Val.containsLoanShrWithVal, ih₁ h]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih h
  | _ => simp [Val.findSharedLoan?] at h

private theorem Val.findSharedLoan?_eq_none_iff {v : Val} {ℓ : Loan} :
    v.findSharedLoan? ℓ = none ↔ v.containsLoanShr ℓ = Bool.false := by
  induction v with
  | loanShr ℓ' u ih =>
    simp only [Val.findSharedLoan?, Val.containsLoanShr]
    cases hℓ : ℓ' == ℓ
    · have hℓ' : (ℓ == ℓ') = Bool.false := by
        rw [beq_eq_false_iff_ne] at hℓ ⊢; exact Ne.symm hℓ
      simp [hℓ', ih]
    · have hℓ' : (ℓ == ℓ') = Bool.true := by
        rw [beq_iff_eq] at hℓ ⊢; exact hℓ.symm
      simp [hℓ']
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?, Val.containsLoanShr]
    cases hv₀ : v₀.findSharedLoan? ℓ with
    | some _ =>
      have ht : v₀.containsLoanShr ℓ = Bool.true := by
        cases hc : v₀.containsLoanShr ℓ
        · rw [← ih₀, hv₀] at hc; cases hc
        · rfl
      simp [ht]
    | none =>
      have hf : v₀.containsLoanShr ℓ = Bool.false := ih₀.mp hv₀
      simp [hf, ih₁]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih
  | _ => simp [Val.findSharedLoan?, Val.containsLoanShr]

theorem State.findSharedLoanVal?_some_implies {Ω : State} {ℓ : Loan} {w : Val}
    (h : Ω.findSharedLoanVal? ℓ = some w) : Ω.containsLoanShrWithVal ℓ w := by
  unfold State.findSharedLoanVal? at h
  cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) with
  | some u =>
    rw [henv] at h
    injection h with hEq; subst hEq
    obtain ⟨⟨id, v⟩, hmem, hv⟩ := List.exists_of_findSome?_eq_some henv
    have hget : Ω id = some v :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
    exact Or.inl ⟨id, v, hget, Val.findSharedLoan?_some_implies hv⟩
  | none =>
    rw [henv] at h
    dsimp only [Option.or] at h
    obtain ⟨A, hA, hAv⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨v, hv, hvw⟩ := List.exists_of_findSome?_eq_some hAv
    exact Or.inr ⟨A, hA, v, hv, Val.findSharedLoan?_some_implies hvw⟩

theorem State.findSharedLoanVal?_none_implies {Ω : State} {ℓ : Loan}
    (h : Ω.findSharedLoanVal? ℓ = none) : ¬ Ω.containsLoanShr ℓ := by
  unfold State.findSharedLoanVal? at h
  have ⟨henv, habs⟩ :
      (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) = none ∧
      Ω.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ)) = none := by
    cases h₁ : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) with
    | some _ => rw [h₁] at h; cases h
    | none => rw [h₁] at h; exact ⟨rfl, h⟩
  rintro (⟨id, v, hget, hls⟩ | ⟨A, hA, hls⟩)
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
    have hnone : v.findSharedLoan? ℓ = none := List.findSome?_eq_none_iff.mp henv (id, v) hmem
    rw [Val.findSharedLoan?_eq_none_iff.mp hnone] at hls
    cases hls
  · simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hls
    obtain ⟨v, hv, hls_v⟩ := hls
    have hAnone : A.vals.findSome? (fun v => v.findSharedLoan? ℓ) = none :=
      List.findSome?_eq_none_iff.mp habs A hA
    have hvnone : v.findSharedLoan? ℓ = none :=
      List.findSome?_eq_none_iff.mp hAnone v hv
    rw [Val.findSharedLoan?_eq_none_iff.mp hvnone] at hls_v
    cases hls_v

/-- Core state typing invariant connecting an LLBC# state `Ω` to an HLLC typing environment `Γ`
    under shared-loan typing `L`. -/
structure EnvWellTypedWith (Ω : State) (Γ : TyEnv) (L : Loan → HLLC.Ty) (_rank : Loan → Nat) : Prop where
  env_wt : ∀ id v, Ω id = some v → v.isBot = Bool.false →
    TyEnv.lookup? Γ (identToHLLC id) = some (valHLLCTy L v)
  sym_wt : ∀ σ τ, Ω.containsSymWithTy σ τ →
    TyEnv.lookup? Γ (symVar σ) = some (eraseTySharp τ)
  abs_wt : ∀ A ∈ Ω.abs,
    TyEnv.lookup? Γ (backVar A.absId) = some A.backFnTy
  shr_wt : ∀ ℓ w, Ω.containsLoanShrWithVal ℓ w →
    L ℓ = valHLLCTy L w
  bor_wt : ∀ ℓ τ, Ω.containsBorrowShrResWithTy ℓ τ →
    L ℓ = eraseTySharp τ

/-- Existentially packaged state typing invariant between `Ω` and `Γ`. -/
def EnvWellTyped (Ω : State) (Γ : TyEnv) : Prop :=
  ∃ L rank, EnvWellTypedWith Ω Γ L rank

theorem EnvWellTypedWith.weaken {Ω : State} {Γ₁ Γ₂ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ₁ L rank) (hsub : TyEnv.Sub Γ₁ Γ₂) :
    EnvWellTypedWith Ω Γ₂ L rank where
  env_wt id v hget hbot := hsub _ _ (hw.env_wt id v hget hbot)
  sym_wt σ τ hsym := hsub _ _ (hw.sym_wt σ τ hsym)
  abs_wt A hA := hsub _ _ (hw.abs_wt A hA)
  shr_wt := hw.shr_wt
  bor_wt := hw.bor_wt

theorem EnvWellTypedWith.cons_tmpVar {Ω : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank) (idx : Nat) (τ : HLLC.Ty) :
    EnvWellTypedWith Ω ((tmpVar idx, τ) :: Γ) L rank where
  env_wt id v hget hbot := by
    rw [HLLC.TyEnv.lookup?_cons_ne (identToHLLC_ne_tmpVar id idx).symm]
    exact hw.env_wt id v hget hbot
  sym_wt σ τ_s hsym := by
    rw [HLLC.TyEnv.lookup?_cons_ne (symVar_ne_tmpVar σ idx).symm]
    exact hw.sym_wt σ τ_s hsym
  abs_wt A hA := by
    rw [HLLC.TyEnv.lookup?_cons_ne (backVar_ne_tmpVar A.absId idx).symm]
    exact hw.abs_wt A hA
  shr_wt := hw.shr_wt
  bor_wt := hw.bor_wt

theorem EnvWellTypedWith.letTuple_tmpVars {Ω : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank) (xs : List Var) (τs : List HLLC.Ty) (tmpBase : Nat)
    (hxs : ∀ x ∈ xs, ∃ j, x = tmpVar j) :
    EnvWellTypedWith Ω (letTupleEnv xs τs tmpBase Γ) L rank where
  env_wt id v hget hbot := by
    rw [lookup?_letTupleEnv_of_ne xs τs tmpBase Γ
        (fun x hx => by obtain ⟨j, rfl⟩ := hxs x hx; exact (identToHLLC_ne_tmpVar id j).symm)
        (fun d => (identToHLLC_ne_tmpVar id (tmpBase + d)).symm)]
    exact hw.env_wt id v hget hbot
  sym_wt σ τ_s hsym := by
    rw [lookup?_letTupleEnv_of_ne xs τs tmpBase Γ
        (fun x hx => by obtain ⟨j, rfl⟩ := hxs x hx; exact (symVar_ne_tmpVar σ j).symm)
        (fun d => (symVar_ne_tmpVar σ (tmpBase + d)).symm)]
    exact hw.sym_wt σ τ_s hsym
  abs_wt A hA := by
    rw [lookup?_letTupleEnv_of_ne xs τs tmpBase Γ
        (fun x hx => by obtain ⟨j, rfl⟩ := hxs x hx; exact (backVar_ne_tmpVar A.absId j).symm)
        (fun d => (backVar_ne_tmpVar A.absId (tmpBase + d)).symm)]
    exact hw.abs_wt A hA
  shr_wt := hw.shr_wt
  bor_wt := hw.bor_wt

/-- Pigeonhole bound: any duplicate-free list of naturals `≤ M` has length `≤ M + 1`. -/
theorem nodup_length_le_of_le {xs : List Nat} {M : Nat}
    (hn : xs.Nodup) (hle : ∀ x ∈ xs, x ≤ M) :
    xs.length ≤ M + 1 := by
  induction M generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons x rest =>
      cases rest with
      | nil => simp
      | cons y rest' =>
        rw [List.nodup_cons] at hn
        have hx0 : x = 0 := Nat.le_zero.mp (hle x (.head _))
        have hy0 : y = 0 := Nat.le_zero.mp (hle y (.tail x (.head _)))
        exact False.elim (hn.1 (by rw [hx0, hy0]; exact .head _))
  | succ M' ih =>
    by_cases hmem : (M' + 1) ∈ xs
    · have hperm := List.perm_cons_erase hmem
      have hn' : ((M' + 1) :: xs.erase (M' + 1)).Nodup := hperm.nodup_iff.mp hn
      rw [List.nodup_cons] at hn'
      have hle' : ∀ x ∈ xs.erase (M' + 1), x ≤ M' := by
        intro x hx
        have hx_in : x ∈ xs := List.mem_of_mem_erase hx
        have hx_ne : x ≠ M' + 1 := fun hEq => hn'.1 (hEq ▸ hx)
        have := hle x hx_in
        omega
      have hlen_er := ih hn'.2 hle'
      have hlen_eq : xs.length = (xs.erase (M' + 1)).length + 1 := by
        have := hperm.length_eq
        simpa using this
      omega
    · have hle' : ∀ x ∈ xs, x ≤ M' := by
        intro x hx
        have hne : x ≠ M' + 1 := fun hEq => hmem (hEq ▸ hx)
        have := hle x hx
        omega
      exact Nat.le_succ_of_le (ih hn hle')

theorem translateValHLLC_hasType {prog_hllc : HLLC.Prog} {Ω : State} {Γ : TyEnv}
    {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank) {v : Val} {e : HLLC.Expr}
    (htr : TranslateValHLLC Ω v e)
    (hsym : ∀ σ τ, v.containsSymWithTy σ τ = Bool.true →
      TyEnv.lookup? Γ (symVar σ) = some (eraseTySharp τ))
    (hbor : ∀ ℓ τ, v.containsBorrowShrResWithTy ℓ τ = Bool.true →
      L ℓ = eraseTySharp τ) :
    HasType prog_hllc Γ e (valHLLCTy L v) := by
  induction htr with
  | lit l =>
    cases l <;> simp only [evalLit, valHLLCTy]
    · exact .val (.litBool _)
    · exact .val (.litInt _)
    · exact .val .litUnit
  | pair _ _ ih₀ ih₁ =>
    simp only [valHLLCTy]
    exact .pair
      (ih₀
        (fun σ τ hs => hsym σ τ (by simp [Val.containsSymWithTy, hs]))
        (fun ℓ τ hb => hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy, hb])))
      (ih₁
        (fun σ τ hs => hsym σ τ (by simp [Val.containsSymWithTy, hs]))
        (fun ℓ τ hb => hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy, hb])))
  | left _ _ ih => simp only [valHLLCTy]; exact .inl (ih hsym hbor)
  | right _ _ ih => simp only [valHLLCTy]; exact .inr (ih hsym hbor)
  | borrowMut _ _ ih | loanShr _ _ ih => simp only [valHLLCTy]; exact ih hsym hbor
  | sym σ τ =>
    simp only [valHLLCTy]
    exact .var (hsym σ τ (by simp [Val.containsSymWithTy]))
  | bot τ | loanMut _ τ | ignored τ =>
    simp only [valHLLCTy]
    exact .val (defaultHLLCVal_hasType prog_hllc τ)
  | @borrowShr ℓ τ w _ hfind _ ih | @borrowRes ℓ τ w _ hfind _ ih =>
    simp only [valHLLCTy]
    have hcon_w : Ω.containsLoanShrWithVal ℓ w := State.findSharedLoanVal?_some_implies hfind
    have hL_w : L ℓ = valHLLCTy L w := hw.shr_wt ℓ w hcon_w
    have hL_τ : L ℓ = eraseTySharp τ := hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy])
    have hsym_w : ∀ σ τ_s, w.containsSymWithTy σ τ_s = Bool.true →
        TyEnv.lookup? Γ (symVar σ) = some (eraseTySharp τ_s) := by
      intro σ τ_s hsw
      apply hw.sym_wt σ τ_s
      rcases hcon_w with ⟨id, v_id, hget, hls⟩ | ⟨A, hA, v_A, hv_A, hls⟩
      · exact Or.inl ⟨id, v_id, hget, Val.containsSymWithTy_of_containsLoanShrWithVal hls hsw⟩
      · exact Or.inr ⟨A, hA, v_A, hv_A, Val.containsSymWithTy_of_containsLoanShrWithVal hls hsw⟩
    have hbor_w : ∀ ℓ' τ', w.containsBorrowShrResWithTy ℓ' τ' = Bool.true →
        L ℓ' = eraseTySharp τ' := by
      intro ℓ' τ' hbw
      apply hw.bor_wt ℓ' τ'
      rcases hcon_w with ⟨id, v_id, hget, hls⟩ | ⟨A, hA, v_A, hv_A, hls⟩
      · exact Or.inl ⟨id, v_id, hget, Val.containsBorrowShrResWithTy_of_containsLoanShrWithVal hls hbw⟩
      · exact Or.inr ⟨A, hA, v_A, hv_A, Val.containsBorrowShrResWithTy_of_containsLoanShrWithVal hls hbw⟩
    rw [← hL_τ, hL_w]
    exact ih hsym_w hbor_w
theorem valHLLCTy_eq_stateValTy {Ω : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (_hw : EnvWellTypedWith Ω Γ L rank) (v : Val) :
    eraseTySharp (stateValTy Ω v) = valHLLCTy L v := by
  simp [stateValTy, eraseTySharp_eraseRegions, valHLLCTy_eq_eraseTySharp_ty]

/-! ## 3. Hole Typing (`HoleHasType`), Hole Expressions, and State Update Helpers -/

/-- A hole `h` in `Ω.env` is well-typed under typing environment `Γ` with HLLC type `τ`. -/
inductive HoleHasType (Γ : TyEnv) : Hole → HLLC.Ty → Prop where
  | id (x : Ident) (τ : HLLC.Ty) (hlook : TyEnv.lookup? Γ (identToHLLC x) = some τ) :
      HoleHasType Γ (.id x) τ
  | borrowMut {h : Hole} {τ : HLLC.Ty} (hh : HoleHasType Γ h τ) :
      HoleHasType Γ (.step h .borrowMut) τ
  | loanShr {h : Hole} {τ : HLLC.Ty} (hh : HoleHasType Γ h τ) :
      HoleHasType Γ (.step h .loanShr) τ
  | fst {h : Hole} {τ₀ τ₁ : HLLC.Ty} (hh : HoleHasType Γ h (.pair τ₀ τ₁)) :
      HoleHasType Γ (.step h .fst) τ₀
  | snd {h : Hole} {τ₀ τ₁ : HLLC.Ty} (hh : HoleHasType Γ h (.pair τ₀ τ₁)) :
      HoleHasType Γ (.step h .snd) τ₁
  | left {h : Hole} {τ₀ τ₁ : HLLC.Ty} (hh : HoleHasType Γ h (.sum τ₀ τ₁)) :
      HoleHasType Γ (.step h .left) τ₀
  | right {h : Hole} {τ₀ τ₁ : HLLC.Ty} (hh : HoleHasType Γ h (.sum τ₀ τ₁)) :
      HoleHasType Γ (.step h .right) τ₁

theorem HoleHasType.insideAbs_false {Γ : TyEnv} {h : Hole} {τ : HLLC.Ty}
    (hh : HoleHasType Γ h τ) : h.insideAbs = Bool.false := by
  induction hh with
  | id _ _ _ => rfl
  | borrowMut _ ih | loanShr _ ih | fst _ ih | snd _ ih | left _ ih | right _ ih => exact ih

theorem holeToExprHLLC_hasType {prog_hllc : HLLC.Prog} {Γ : TyEnv} {h : Hole} {τ : HLLC.Ty}
    (hh : HoleHasType Γ h τ) :
    ∃ e, holeToExprHLLC h = some e ∧ HasType prog_hllc Γ e τ := by
  induction hh with
  | id x τ hlook =>
    exact ⟨.var (identToHLLC x), rfl, .var hlook⟩
  | borrowMut _ ih | loanShr _ ih => exact ih
  | fst _ ih =>
    obtain ⟨e, he_eq, he_ty⟩ := ih
    exact ⟨.fst e, by simp [holeToExprHLLC, he_eq], .fst he_ty⟩
  | snd _ ih =>
    obtain ⟨e, he_eq, he_ty⟩ := ih
    exact ⟨.snd e, by simp [holeToExprHLLC, he_eq], .snd he_ty⟩
  | left _ ih =>
    obtain ⟨e, he_eq, he_ty⟩ := ih
    refine ⟨.matchSum e (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic,
      by simp [holeToExprHLLC, he_eq], ?_⟩
    exact .matchSum he_ty (.var (TyEnv.lookup?_cons_self _ _ _)) .panic
  | right _ ih =>
    obtain ⟨e, he_eq, he_ty⟩ := ih
    refine ⟨.matchSum e (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0)),
      by simp [holeToExprHLLC, he_eq], ?_⟩
    exact .matchSum he_ty .panic (.var (TyEnv.lookup?_cons_self _ _ _))

theorem holeUpdateExprHLLC_hasType {prog_hllc : HLLC.Prog} {Γ : TyEnv} {h : Hole} {τ : HLLC.Ty}
    (hh : HoleHasType Γ h τ) {rhs : HLLC.Expr} (hrhs : HasType prog_hllc Γ rhs τ) :
    ∃ x_root e_upd τ_root,
      holeUpdateExprHLLC h rhs = some (x_root, e_upd) ∧
      TyEnv.lookup? Γ x_root = some τ_root ∧
      HasType prog_hllc Γ e_upd τ_root := by
  induction hh generalizing rhs with
  | id x τ hlook =>
    exact ⟨identToHLLC x, rhs, τ, rfl, hlook, hrhs⟩
  | borrowMut _ ih | loanShr _ ih => exact ih hrhs
  | left _ ih => exact ih (.inl hrhs)
  | right _ ih => exact ih (.inr hrhs)
  | fst hh ih =>
    obtain ⟨e, he_eq, he_ty⟩ := holeToExprHLLC_hasType (prog_hllc := prog_hllc) hh
    dsimp [holeUpdateExprHLLC]
    rw [he_eq]
    exact ih (.pair hrhs (.snd he_ty))
  | snd hh ih =>
    obtain ⟨e, he_eq, he_ty⟩ := holeToExprHLLC_hasType (prog_hllc := prog_hllc) hh
    dsimp [holeUpdateExprHLLC]
    rw [he_eq]
    exact ih (.pair (.fst he_ty) hrhs)

theorem State.containsSymWithTy_of_lookup {Ω : State} {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) {σ : SymId} {τ : Ty}
    (hsym : v.containsSymWithTy σ τ = Bool.true) :
    Ω.containsSymWithTy σ τ := by
  induction h generalizing v with
  | id i =>
    exact Or.inl ⟨i, v, hlook, hsym⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hfind, v, List.mem_of_getElem? hlook, hsym⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;>
      exact ih ‹_› (by simp [Val.containsSymWithTy, hsym])

theorem State.containsLoanShrWithVal_of_lookup {Ω : State} {h : Hole} {ℓ : Loan} {w : Val}
    (hlook : Ω.lookup h = some (.loanShr ℓ w)) :
    Ω.containsLoanShrWithVal ℓ w := by
  suffices hsub : ∀ {h' : Hole} {v : Val}, Ω.lookup h' = some v →
      v.containsLoanShrWithVal ℓ w = Bool.true → Ω.containsLoanShrWithVal ℓ w by
    exact hsub hlook (by simp [Val.containsLoanShrWithVal])
  intro h' v hl hcon
  induction h' generalizing v with
  | id i => exact Or.inl ⟨i, v, hl, hcon⟩
  | abs absId idx =>
    simp only [State.lookup] at hl
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hl
    | some A =>
      simp only [hfind] at hl
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hfind, v, List.mem_of_getElem? hl, hcon⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hl <;>
      (split at hl <;> try contradiction) <;>
      cases hl <;>
      exact ih ‹_› (by simp [Val.containsLoanShrWithVal, hcon])

/-- Under `EnvWellTypedWith Ω Γ L rank`, any environment hole `h` (`h.insideAbs = false`)
    whose value `v` is non-bot (or is strict sub-hole `(∀ id, h ≠ .id id)`) has `HoleHasType Γ h (valHLLCTy L v)`. -/
theorem EnvWellTypedWith.holeHasType_of_lookup {Ω : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank) {h : Hole} {v : Val}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some v)
    (hnonBot : v.isBot = Bool.false ∨ ∀ id, h ≠ .id id) :
    HoleHasType Γ h (valHLLCTy L v) := by
  induction h generalizing v with
  | id i =>
    rcases hnonBot with hnb | hne
    · exact .id i (valHLLCTy L v) (hw.env_wt i v hlook hnb)
    · exact False.elim (hne i rfl)
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      cases hlook
      exact .fst (ih hnotAbs hpair (Or.inl rfl))
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      cases hlook
      exact .snd (ih hnotAbs hpair (Or.inl rfl))
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      cases hlook
      exact .left (ih hnotAbs hleft (Or.inl rfl))
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      cases hlook
      exact .right (ih hnotAbs hright (Or.inl rfl))
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      cases hlook
      exact .borrowMut (ih (v := .borrowMut ℓ v) hnotAbs hbor (Or.inl rfl))
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      cases hlook
      exact .loanShr (ih (v := .loanShr ℓ v) hnotAbs hloan (Or.inl rfl))

private theorem holeToExprHLLC_eq_none_of_insideAbs {h : Hole} (ht : h.insideAbs = Bool.true) :
    holeToExprHLLC h = none := by
  induction h with
  | id _ => simp [Hole.insideAbs] at ht
  | abs _ _ => rfl
  | step h' δ ih =>
    simp only [Hole.insideAbs] at ht
    cases δ <;> simp [holeToExprHLLC, ih ht]

theorem Val.containsSymWithTy_of_stripLoans {v : Val} {σ : SymId} {τ : Ty}
    (h : v.stripLoans.containsSymWithTy σ τ = Bool.true) :
    v.containsSymWithTy σ τ = Bool.true := by
  induction v with
  | loanShr _ _ ih => exact ih h
  | _ => exact h

theorem holeToExprStateHLLC_hasType {prog_hllc : HLLC.Prog} {Ω : State} {Γ : TyEnv}
    {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank) {h : Hole} {u : Val}
    (hlook : Ω.lookup h = some u) :
    ∀ e, holeToExprStateHLLC Ω h = some e → HasType prog_hllc Γ e (valHLLCTy L u) := by
  intro e he
  unfold holeToExprStateHLLC at he
  rw [hlook] at he
  dsimp only [Option.map] at he
  rw [← valHLLCTy_stripLoans L u]
  cases hstrip : u.stripLoans with
  | sym σ τ =>
    rw [hstrip] at he
    injection he with hEq; subst hEq
    have hcon : u.containsSymWithTy σ τ = Bool.true :=
      Val.containsSymWithTy_of_stripLoans (by simp [hstrip, Val.containsSymWithTy])
    exact .var (hw.sym_wt σ τ (State.containsSymWithTy_of_lookup hlook hcon))
  | borrowMut ℓ w =>
    rw [hstrip] at he
    cases w with
    | sym σ τ =>
      injection he with hEq; subst hEq
      have hcon : u.containsSymWithTy σ τ = Bool.true :=
        Val.containsSymWithTy_of_stripLoans (by simp [hstrip, Val.containsSymWithTy])
      exact .var (hw.sym_wt σ τ (State.containsSymWithTy_of_lookup hlook hcon))
    | _ =>
      have hnotAbs : h.insideAbs = Bool.false := by
        cases ht : h.insideAbs
        · rfl
        · rw [holeToExprHLLC_eq_none_of_insideAbs ht] at he; cases he
      have hnb : u.isBot = Bool.false := by
        cases u <;> simp_all [Val.stripLoans, Val.isBot]
      have hh := hw.holeHasType_of_lookup hnotAbs hlook (Or.inl hnb)
      obtain ⟨e', he'_eq, he'_ty⟩ := holeToExprHLLC_hasType (prog_hllc := prog_hllc) hh
      rw [he'_eq] at he
      injection he with hEq; subst hEq
      rw [← hstrip, valHLLCTy_stripLoans]
      exact he'_ty
  | bot _ | loanMut _ _ =>
    rw [hstrip] at he; cases he
  | loanShr _ _ =>
    exfalso
    have : ∀ z : Val, ∀ ℓ' z', z.stripLoans ≠ .loanShr ℓ' z' := by
      intro z; induction z with
      | loanShr _ _ ih => exact ih
      | _ => rintro _ _ ⟨⟩
    exact this u _ _ hstrip
  | _ =>
    rw [hstrip] at he
    have hnotAbs : h.insideAbs = Bool.false := by
      cases ht : h.insideAbs
      · rfl
      · rw [holeToExprHLLC_eq_none_of_insideAbs ht] at he; cases he
    have hnb : u.isBot = Bool.false := by
      cases u <;> simp_all [Val.stripLoans, Val.isBot]
    have hh := hw.holeHasType_of_lookup hnotAbs hlook (Or.inl hnb)
    obtain ⟨e', he'_eq, he'_ty⟩ := holeToExprHLLC_hasType (prog_hllc := prog_hllc) hh
    rw [he'_eq] at he
    injection he with hEq; subst hEq
    rw [← hstrip, valHLLCTy_stripLoans]
    exact he'_ty

theorem State.containsBorrowShrResWithTy_of_lookup {Ω : State} {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) {ℓ : Loan} {τ : Ty}
    (hbor : v.containsBorrowShrResWithTy ℓ τ = Bool.true) :
    Ω.containsBorrowShrResWithTy ℓ τ := by
  induction h generalizing v with
  | id i =>
    exact Or.inl ⟨i, v, hlook, hbor⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hfind, v, List.mem_of_getElem? hlook, hbor⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;>
      exact ih ‹_› (by simp [Val.containsBorrowShrResWithTy, hbor])

/-- Universal hole/value expression typing: if `Ω.lookup h = some u` where `valHLLCTy L u = valHLLCTy L v`
    and `v`'s symbols are in `Ω` (covering `u = v`, `u = .borrowMut ℓ₀ v`, and `u = .loanShr ℓ v`),
    then `HoleOrValToExprHLLC Ω h v e` implies `e` has HLLC type `valHLLCTy L v`. -/
theorem holeOrValToExprHLLC_hasType_gen {prog_hllc : HLLC.Prog} {Ω : State} {Γ : TyEnv}
    {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank) {h : Hole} {u v : Val} {e : HLLC.Expr}
    (hlook : Ω.lookup h = some u)
    (he : HoleOrValToExprHLLC Ω h v e)
    (hty : valHLLCTy L u = valHLLCTy L v)
    (hsym : ∀ σ τ, v.containsSymWithTy σ τ = Bool.true → Ω.containsSymWithTy σ τ)
    (hbor : ∀ ℓ τ, v.containsBorrowShrResWithTy ℓ τ = Bool.true →
      u.containsBorrowShrResWithTy ℓ τ = Bool.true := by intro _ _ h; exact h) :
    HasType prog_hllc Γ e (valHLLCTy L v) := by
  cases he with
  | someHole hs =>
    rw [← hty]
    exact holeToExprStateHLLC_hasType hw hlook e hs
  | noneHole _ htr =>
    exact translateValHLLC_hasType hw htr
      (fun σ τ hsv => hw.sym_wt σ τ (hsym σ τ hsv))
      (fun ℓ τ hbv => hw.bor_wt ℓ τ (State.containsBorrowShrResWithTy_of_lookup hlook (hbor ℓ τ hbv)))

theorem holeOrValToExprHLLC_hasType {prog_hllc : HLLC.Prog} {Ω : State} {Γ : TyEnv}
    {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank) {h : Hole} {v : Val} {e : HLLC.Expr}
    (hlook : Ω.lookup h = some v)
    (he : HoleOrValToExprHLLC Ω h v e) :
    HasType prog_hllc Γ e (valHLLCTy L v) :=
  holeOrValToExprHLLC_hasType_gen hw hlook he rfl
    (fun _ _ hsv => State.containsSymWithTy_of_lookup hlook hsv)

/-! ## 4. Value Replacement, State Updates, Place Typing, and Expression/Rvalue Evaluation -/

theorem Val.valHLLCTy_congr {L₁ L₂ : Loan → HLLC.Ty} {v : Val}
    (_h : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → L₁ ℓ = L₂ ℓ) :
    valHLLCTy L₁ v = valHLLCTy L₂ v :=
  LeanDev.LLBCSharp.valHLLCTy_congr L₁ L₂ v

theorem Val.containsLoan_of_containsBorrowShrRes {v : Val} {ℓ : Loan}
    (h : v.containsBorrowShrRes ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | borrowShr _ _ | borrowRes _ _ => exact h
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => simp [Val.containsBorrowShrRes] at h
  | left _ _ ih | right _ _ ih => exact ih h
  | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true]
    exact Or.inr (ih h)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h
    simp only [Val.containsLoan, Bool.or_eq_true]
    exact h.imp ih₀ ih₁

theorem Val.containsBorrowShrRes_of_containsLoanShrWithVal {v : Val} {ℓ : Loan} {w : Val}
    (hls : v.containsLoanShrWithVal ℓ w = Bool.true) {ℓ' : Loan}
    (hbor : w.containsBorrowShrRes ℓ' = Bool.true) :
    v.containsBorrowShrRes ℓ' = Bool.true := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.containsLoanShrWithVal] at hls
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih hls
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoanShrWithVal, Bool.or_eq_true] at hls
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true]
    exact hls.imp ih₀ ih₁
  | loanShr ℓ₀ u ih =>
    simp only [Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hls
    rcases hls with ⟨_, rfl⟩ | hsub
    · exact hbor
    · exact ih hsub

theorem State.containsLoan_of_containsBorrowShrRes {Ω : State} {ℓ : Loan}
    (h : Ω.containsBorrowShrRes ℓ) : Ω.containsLoan ℓ := by
  rcases h with ⟨id, v, hget, hv⟩ | ⟨A, hA, hv⟩
  · exact Or.inl ⟨id, v, hget, Val.containsLoan_of_containsBorrowShrRes hv⟩
  · simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hv
    obtain ⟨v, hv_mem, hvb⟩ := hv
    refine Or.inr ⟨A, hA, ?_⟩
    simp only [RegionAbs.containsLoan, List.any_eq_true]
    exact ⟨v, hv_mem, Val.containsLoan_of_containsBorrowShrRes hvb⟩

theorem Val.containsBorrowShrRes_false_of_lookup_freshLoan {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (hlook : Ω.lookup h = some v) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  cases hb : v.containsBorrowShrRes ℓ
  · rfl
  · exact False.elim (hfresh (State.containsLoan_of_lookup hlook (Val.containsLoan_of_containsBorrowShrRes hb)))

theorem Val.containsLoanShr_false_of_canTakeMutBor {v : Val} (h : v.canTakeMutBor = Bool.true) (ℓ : Loan) :
    v.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [Val.canTakeMutBor, Val.containsLoanShr]

theorem Val.containsLoanShrWithVal_false_of_canTakeMutBor {v : Val} (h : v.canTakeMutBor = Bool.true)
    (ℓ : Loan) (w : Val) : v.containsLoanShrWithVal ℓ w = Bool.false := by
  induction v <;> simp_all [Val.canTakeMutBor, Val.containsLoanShrWithVal]

private theorem Val.containsLoanShr_false_of_canEndMutBor {v : Val} (h : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [Val.canEndMutBor, Val.containsLoanShr]

theorem Val.containsLoanShrWithVal_false_of_canEndMutBor {v : Val} (h : v.canEndMutBor = Bool.true)
    (ℓ : Loan) (w : Val) : v.containsLoanShrWithVal ℓ w = Bool.false := by
  induction v <;> simp_all [Val.canEndMutBor, Val.containsLoanShrWithVal]

private theorem Val.containsLoanShr_false_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) : v.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoanShr]

theorem Val.containsLoanShrWithVal_false_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) (w : Val) :
    v.containsLoanShrWithVal ℓ w = Bool.false := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoanShrWithVal]

theorem Val.containsBorrowShrRes_false_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) : v.containsBorrowShrRes ℓ = Bool.false := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsBorrowShrRes]

theorem Val.containsLoanShr_false_of_isPlainVal {v : Val}
    (h : v.isPlainVal = Bool.true) (ℓ : Loan) : v.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsLoanShr]

theorem Val.containsLoanShrWithVal_false_of_isPlainVal {v : Val}
    (h : v.isPlainVal = Bool.true) (ℓ : Loan) (w : Val) :
    v.containsLoanShrWithVal ℓ w = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsLoanShrWithVal]

theorem Val.containsBorrowShrRes_false_of_isPlainVal {v : Val}
    (h : v.isPlainVal = Bool.true) (ℓ : Loan) : v.containsBorrowShrRes ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsBorrowShrRes]

theorem Val.isBot_false_of_canTakeMutBor {v : Val} (h : v.canTakeMutBor = Bool.true) :
    v.isBot = Bool.false := by
  cases v <;> simp_all [Val.canTakeMutBor, Val.isBot]

theorem CopyVal.isBot_false {m : SymMode} {Ω : State} {v v' : Val}
    (h : CopyVal m Ω v v') : v.isBot = Bool.false := by
  cases h <;> rfl

theorem CopyVal.valHLLCTy_eq {m : SymMode} {Ω : State} {v v' : Val}
    (h : CopyVal m Ω v v') (L : Loan → HLLC.Ty) :
    valHLLCTy L v' = valHLLCTy L v := by
  induction h with
  | scalar _ | sharedBorrow _ _ | sym _ _ => rfl
  | sharedLoan _ ih => exact ih
  | sumLeft _ ih | sumRight _ ih => simp [valHLLCTy, ih]
  | pair _ _ _ ih₀ ih₁ => simp [valHLLCTy, ih₀, ih₁]

/-- Hole-injectivity of `stateValTy`: if `Ω₁.envTypesPreserved Ω₂ = true`, then any environment hole
    `h` (`h.insideAbs = false`) present in both `Ω₁` and `Ω₂` has identical `stateValTy`. -/
theorem stateValTy_lookup_eq_of_envTypesPreserved {Ω₁ Ω₂ : State}
    (htys : Ω₁.envTypesPreserved Ω₂ = Bool.true)
    {h : Hole} (hnotAbs : h.insideAbs = Bool.false)
    {u₁ u₂ : Val} (hl₁ : Ω₁.lookup h = some u₁) (hl₂ : Ω₂.lookup h = some u₂) :
    stateValTy Ω₂ u₂ = stateValTy Ω₁ u₁ := by
  induction h generalizing u₁ u₂ with
  | id i =>
    exact State.stateValTy_eq_of_envTypesPreserved htys hl₁ hl₂
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup] at hl₁ hl₂
    · split at hl₁ <;> try contradiction
      split at hl₂ <;> try contradiction
      cases hl₁; cases hl₂
      have heq := ih hnotAbs ‹_› ‹_›
      simp only [stateValTy, Val.ty, Ty.eraseRegions] at heq ⊢
      injection heq
    · split at hl₁ <;> try contradiction
      split at hl₂ <;> try contradiction
      cases hl₁; cases hl₂
      have heq := ih hnotAbs ‹_› ‹_›
      simp only [stateValTy, Val.ty, Ty.eraseRegions] at heq ⊢
      injection heq
    · split at hl₁ <;> try contradiction
      split at hl₂ <;> try contradiction
      cases hl₁; cases hl₂
      have heq := ih hnotAbs ‹_› ‹_›
      simp only [stateValTy, Val.ty, Ty.eraseRegions] at heq ⊢
      injection heq
    · split at hl₁ <;> try contradiction
      split at hl₂ <;> try contradiction
      cases hl₁; cases hl₂
      have heq := ih hnotAbs ‹_› ‹_›
      simp only [stateValTy, Val.ty, Ty.eraseRegions] at heq ⊢
      injection heq
    · split at hl₁ <;> try contradiction
      split at hl₂ <;> try contradiction
      cases hl₁; cases hl₂
      have heq := ih hnotAbs ‹_› ‹_›
      simp only [stateValTy, Val.ty, Ty.eraseRegions] at heq ⊢
      injection heq
    · split at hl₁ <;> try contradiction
      split at hl₂ <;> try contradiction
      cases hl₁; cases hl₂
      have heq := ih hnotAbs ‹_› ‹_›
      simpa only [stateValTy, Val.ty] using heq

/-- Single-hole subvalue replacement `ValReplaced v_old w_new inShr u u'`, tracking whether
    the path from `u` to `v_old` stepped inside a `.loanShr` (`inShr = true`). -/
inductive ValReplaced (v_old w_new : Val) : Bool → Val → Val → Prop where
  | here : ValReplaced v_old w_new Bool.false v_old w_new
  | fst {b : Bool} {u u' v₁ : Val} (h : ValReplaced v_old w_new b u u') :
      ValReplaced v_old w_new b (.pair u v₁) (.pair u' v₁)
  | snd {b : Bool} {v₀ u u' : Val} (h : ValReplaced v_old w_new b u u') :
      ValReplaced v_old w_new b (.pair v₀ u) (.pair v₀ u')
  | left {b : Bool} {u u' : Val} {τ₁ : Ty} (h : ValReplaced v_old w_new b u u') :
      ValReplaced v_old w_new b (.left u τ₁) (.left u' τ₁)
  | right {b : Bool} {u u' : Val} {τ₀ : Ty} (h : ValReplaced v_old w_new b u u') :
      ValReplaced v_old w_new b (.right u τ₀) (.right u' τ₀)
  | borrowMut {b : Bool} {ℓ : Loan} {u u' : Val} (h : ValReplaced v_old w_new b u u') :
      ValReplaced v_old w_new b (.borrowMut ℓ u) (.borrowMut ℓ u')
  | loanShr {b : Bool} {ℓ : Loan} {u u' : Val} (h : ValReplaced v_old w_new b u u') :
      ValReplaced v_old w_new Bool.true (.loanShr ℓ u) (.loanShr ℓ u')

theorem ValReplaced.comp {v_old w_new sub_old sub_new ro rn : Val} {b₁ b₂ : Bool}
    (h₁ : ValReplaced v_old w_new b₁ sub_old sub_new)
    (h₂ : ValReplaced sub_old sub_new b₂ ro rn) :
    ValReplaced v_old w_new (b₁ || b₂) ro rn := by
  induction h₂ with
  | here => simpa using h₁
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | borrowMut _ ih => exact .borrowMut ih
  | loanShr _ ih => simpa using ValReplaced.loanShr ih

theorem ValReplaced.isBot_false {v_old w_new ro rn : Val} {b : Bool}
    (h : ValReplaced v_old w_new b ro rn)
    (hv : v_old.isBot = Bool.false) (hw : w_new.isBot = Bool.false) :
    ro.isBot = Bool.false ∧ rn.isBot = Bool.false := by
  cases h with
  | here => exact ⟨hv, hw⟩
  | _ => exact ⟨rfl, rfl⟩

theorem ValReplaced.valHLLCTy_eq {v_old w_new u u' : Val} {b : Bool}
    (h : ValReplaced v_old w_new b u u') {L₁ L₂ : Loan → HLLC.Ty}
    (hw : valHLLCTy L₂ w_new = valHLLCTy L₁ v_old)
    (hL : ∀ ℓ, u.containsBorrowShrRes ℓ = Bool.true → L₂ ℓ = L₁ ℓ) :
    valHLLCTy L₂ u' = valHLLCTy L₁ u := by
  induction h with
  | here => exact hw
  | fst _ ih =>
    simp only [valHLLCTy]
    rw [ih (fun ℓ hℓ => hL ℓ (by simp [Val.containsBorrowShrRes, hℓ])),
        Val.valHLLCTy_congr (fun ℓ hℓ => hL ℓ (by simp [Val.containsBorrowShrRes, hℓ]))]
  | snd _ ih =>
    simp only [valHLLCTy]
    rw [Val.valHLLCTy_congr (fun ℓ hℓ => hL ℓ (by simp [Val.containsBorrowShrRes, hℓ])),
        ih (fun ℓ hℓ => hL ℓ (by simp [Val.containsBorrowShrRes, hℓ]))]
  | left _ ih | right _ ih =>
    simp only [valHLLCTy]
    rw [ih hL]
  | borrowMut _ ih | loanShr _ ih =>
    exact ih hL

theorem ValReplaced.ty_eq {v_old w_new u u' : Val} {b : Bool}
    (h : ValReplaced v_old w_new b u u') (hty : w_new.ty = v_old.ty) :
    u'.ty = u.ty := by
  induction h with
  | here => exact hty
  | fst _ ih | snd _ ih | left _ ih | right _ ih | borrowMut _ ih => simp [Val.ty, ih]
  | loanShr _ ih => exact ih

theorem ValReplaced.activeLoansMutTyped_eq {v_old w_new u u' : Val} {b : Bool}
    (h : ValReplaced v_old w_new b u u')
    (hl : w_new.activeLoansMutTyped = v_old.activeLoansMutTyped) :
    u'.activeLoansMutTyped = u.activeLoansMutTyped := by
  induction h with
  | here => exact hl
  | fst _ ih | snd _ ih => simp [Val.activeLoansMutTyped, ih]
  | left _ ih | right _ ih | borrowMut _ ih | loanShr _ ih => exact ih

theorem ValReplaced.eraseTySharp_ty_eq {v_old w_new u u' : Val} {b : Bool}
    (h : ValReplaced v_old w_new b u u') (hty : eraseTySharp w_new.ty = eraseTySharp v_old.ty) :
    eraseTySharp u'.ty = eraseTySharp u.ty := by
  rw [← valHLLCTy_eq_eraseTySharp_ty (fun _ => .unit) u',
      ← valHLLCTy_eq_eraseTySharp_ty (fun _ => .unit) u]
  exact h.valHLLCTy_eq
    ((valHLLCTy_eq_eraseTySharp_ty _ w_new).trans (hty.trans (valHLLCTy_eq_eraseTySharp_ty _ v_old).symm))
    (fun _ _ => rfl)

theorem ValReplaced.activeBorrowsMutTyped_snd_eq {v_old w_new u u' : Val} {b : Bool}
    (h : ValReplaced v_old w_new b u u')
    (hty : eraseTySharp w_new.ty = eraseTySharp v_old.ty)
    (hb : w_new.activeBorrowsMutTyped.map Prod.snd = v_old.activeBorrowsMutTyped.map Prod.snd) :
    u'.activeBorrowsMutTyped.map Prod.snd = u.activeBorrowsMutTyped.map Prod.snd := by
  induction h with
  | here => exact hb
  | fst _ ih | snd _ ih => simp [Val.activeBorrowsMutTyped, List.map_append, ih]
  | left _ ih | right _ ih | loanShr _ ih => exact ih
  | borrowMut hr _ =>
    simp [Val.activeBorrowsMutTyped, hr.eraseTySharp_ty_eq hty]

theorem ValReplaced.containsSymWithTy {v_old w_new u u' : Val} {b : Bool}
    (h : ValReplaced v_old w_new b u u') {σ : SymId} {τ : Ty}
    (hsym : u'.containsSymWithTy σ τ = Bool.true) :
    u.containsSymWithTy σ τ = Bool.true ∨ w_new.containsSymWithTy σ τ = Bool.true := by
  induction h with
  | here => exact Or.inr hsym
  | fst _ ih =>
    simp only [Val.containsSymWithTy, Bool.or_eq_true] at hsym ⊢
    rcases hsym with h₀ | h₁
    · exact (ih h₀).imp Or.inl id
    · exact Or.inl (Or.inr h₁)
  | snd _ ih =>
    simp only [Val.containsSymWithTy, Bool.or_eq_true] at hsym ⊢
    rcases hsym with h₀ | h₁
    · exact Or.inl (Or.inl h₀)
    · exact (ih h₁).imp Or.inr id
  | left _ ih | right _ ih | borrowMut _ ih | loanShr _ ih => exact ih hsym

theorem ValReplaced.containsBorrowShrRes {v_old w_new u u' : Val} {b : Bool}
    (h : ValReplaced v_old w_new b u u') {ℓ : Loan}
    (hbor : u'.containsBorrowShrRes ℓ = Bool.true) :
    u.containsBorrowShrRes ℓ = Bool.true ∨ w_new.containsBorrowShrRes ℓ = Bool.true := by
  induction h with
  | here => exact Or.inr hbor
  | fst _ ih =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hbor ⊢
    rcases hbor with h₀ | h₁
    · exact (ih h₀).imp Or.inl id
    · exact Or.inl (Or.inr h₁)
  | snd _ ih =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hbor ⊢
    rcases hbor with h₀ | h₁
    · exact Or.inl (Or.inl h₀)
    · exact (ih h₁).imp Or.inr id
  | left _ ih | right _ ih | borrowMut _ ih | loanShr _ ih => exact ih hbor

theorem ValReplaced.containsLoanShr {v_old w_new u u' : Val} {b : Bool}
    (h : ValReplaced v_old w_new b u u') {ℓ : Loan}
    (hls : u'.containsLoanShr ℓ = Bool.true) :
    u.containsLoanShr ℓ = Bool.true ∨ w_new.containsLoanShr ℓ = Bool.true := by
  induction h with
  | here => exact Or.inr hls
  | fst _ ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hls ⊢
    rcases hls with h₀ | h₁
    · exact (ih h₀).imp Or.inl id
    · exact Or.inl (Or.inr h₁)
  | snd _ ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hls ⊢
    rcases hls with h₀ | h₁
    · exact Or.inl (Or.inl h₀)
    · exact (ih h₁).imp Or.inr id
  | left _ ih | right _ ih | borrowMut _ ih => exact ih hls
  | loanShr _ ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hls ⊢
    rcases hls with hEq | hsub
    · exact Or.inl (Or.inl hEq)
    · exact (ih hsub).imp Or.inr id

theorem ValReplaced.containsLoanShr_of_new {v_old w_new u u' : Val} {b : Bool}
    (h : ValReplaced v_old w_new b u u') {ℓ : Loan}
    (hls : w_new.containsLoanShr ℓ = Bool.true) :
    u'.containsLoanShr ℓ = Bool.true := by
  induction h with
  | here => exact hls
  | fst _ ih => simp [Val.containsLoanShr, ih]
  | snd _ ih => simp [Val.containsLoanShr, ih]
  | left _ ih | right _ ih | borrowMut _ ih => exact ih
  | loanShr _ ih => simp [Val.containsLoanShr, ih]

theorem ValReplaced.containsLoanShr_preserved {v_old w_new u u' : Val} {b : Bool}
    (h : ValReplaced v_old w_new b u u') {ℓ : Loan}
    (hpres : v_old.containsLoanShr ℓ = Bool.true → w_new.containsLoanShr ℓ = Bool.true)
    (hls : u.containsLoanShr ℓ = Bool.true) :
    u'.containsLoanShr ℓ = Bool.true := by
  induction h with
  | here => exact hpres hls
  | fst _ ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hls ⊢
    exact hls.imp ih id
  | snd _ ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hls ⊢
    exact hls.imp id ih
  | left _ ih | right _ ih | borrowMut _ ih => exact ih hls
  | loanShr _ ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hls ⊢
    exact hls.imp id ih

theorem ValReplaced.containsLoanShrWithVal {v_old w_new u u' : Val} {b : Bool}
    (h : ValReplaced v_old w_new b u u') {ℓ : Loan} {w : Val}
    (hls : u'.containsLoanShrWithVal ℓ w = Bool.true) :
    u.containsLoanShrWithVal ℓ w = Bool.true ∨
    w_new.containsLoanShrWithVal ℓ w = Bool.true ∨
    (b = Bool.true ∧ ∃ w_old b₀, u.containsLoanShrWithVal ℓ w_old = Bool.true ∧
      ValReplaced v_old w_new b₀ w_old w) := by
  induction h with
  | here => exact Or.inr (Or.inl hls)
  | fst _ ih =>
    simp only [Val.containsLoanShrWithVal, Bool.or_eq_true] at hls
    rcases hls with h₀ | h₁
    · rcases ih h₀ with hu | hw | ⟨hb, w_old, b₀, hw_old, hr⟩
      · exact Or.inl (by simp [Val.containsLoanShrWithVal, hu])
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr ⟨hb, w_old, b₀, by simp [Val.containsLoanShrWithVal, hw_old], hr⟩)
    · exact Or.inl (by simp [Val.containsLoanShrWithVal, h₁])
  | snd _ ih =>
    simp only [Val.containsLoanShrWithVal, Bool.or_eq_true] at hls
    rcases hls with h₀ | h₁
    · exact Or.inl (by simp [Val.containsLoanShrWithVal, h₀])
    · rcases ih h₁ with hu | hw | ⟨hb, w_old, b₀, hw_old, hr⟩
      · exact Or.inl (by simp [Val.containsLoanShrWithVal, hu])
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr ⟨hb, w_old, b₀, by simp [Val.containsLoanShrWithVal, hw_old], hr⟩)
  | left _ ih | right _ ih | borrowMut _ ih =>
    exact ih hls
  | @loanShr b₀ ℓ₀ u₀ u₀' hr ih =>
    simp only [Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hls
    rcases hls with ⟨rfl, rfl⟩ | hsub
    · refine Or.inr (Or.inr ⟨rfl, u₀, b₀, ?_, hr⟩)
      simp [Val.containsLoanShrWithVal]
    · rcases ih hsub with hu | hw | ⟨_, w_old, b₁, hw_old, hr'⟩
      · exact Or.inl (by simp [Val.containsLoanShrWithVal, hu])
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr ⟨rfl, w_old, b₁, by simp [Val.containsLoanShrWithVal, hw_old], hr'⟩)

/-- Exact root decomposition of `State.lookup` + `State.update` into `ValReplaced`. -/
theorem State.update_decomp {Ω Ω' : State} {h : Hole} {v_old w_new : Val}
    (hlook : Ω.lookup h = some v_old) (hupd : Ω.update h w_new = some Ω') :
    (h.insideAbs = Bool.false ∧
      ∃ id root_old root_new,
        Ω id = some root_old ∧
        Ω' = Ω.set id root_new ∧
        ValReplaced v_old w_new h.insideSharedValue root_old root_new ∧
        ((h = .id id ∧ root_old = v_old ∧ root_new = w_new) ∨
         ((∀ i, h ≠ .id i) ∧ root_old.isBot = Bool.false ∧ root_new.isBot = Bool.false))) ∨
    (h.insideAbs = Bool.true ∧
      ∃ absId A idx root_old root_new,
        h.absId? = some absId ∧
        Ω.findAbs? absId = some A ∧
        idx < A.vals.length ∧
        A.vals[idx]? = some root_old ∧
        Ω' = Ω.updateAbsVals absId (A.vals.set idx root_new) ∧
        ValReplaced v_old w_new h.insideSharedValue root_old root_new) := by
  induction h generalizing v_old w_new Ω' with
  | id i =>
    simp only [State.lookup, State.update] at hlook hupd
    injection hupd with hEq
    exact Or.inl ⟨rfl, ⟨i, v_old, w_new, hlook, hEq.symm, .here, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩
  | abs absId idx =>
    simp only [State.lookup, State.update] at hlook hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook hupd
      split at hupd <;> try contradiction
      rename_i hlt
      injection hupd with hEq
      exact Or.inr ⟨rfl, ⟨absId, A, idx, v_old, w_new, rfl, hfind, hlt, hlook, hEq.symm, .here⟩⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · split at hlook <;> try contradiction
      rename_i a d hpair
      cases hlook; rw [hpair] at hupd
      rcases ih hpair hupd with
        ⟨hna, id, ro, rn, hget, hset, hr, _⟩ |
        ⟨hia, absId, A, idx, ro, rn, habsId, hfind, hlt, hidx, hupdA, hr⟩
      · have hr' : ValReplaced v_old w_new (Hole.step h₀ .fst).insideSharedValue ro rn := by
          simpa [Hole.insideSharedValue, ValStep.isShared] using (ValReplaced.fst .here).comp hr
        exact Or.inl ⟨hna, ⟨id, ro, rn, hget, hset, hr',
          Or.inr ⟨fun _ h => Hole.noConfusion h, hr.isBot_false rfl rfl⟩⟩⟩
      · have hr' : ValReplaced v_old w_new (Hole.step h₀ .fst).insideSharedValue ro rn := by
          simpa [Hole.insideSharedValue, ValStep.isShared] using (ValReplaced.fst .here).comp hr
        exact Or.inr ⟨hia, ⟨absId, A, idx, ro, rn, habsId, hfind, hlt, hidx, hupdA, hr'⟩⟩
    · split at hlook <;> try contradiction
      rename_i a d hpair
      cases hlook; rw [hpair] at hupd
      rcases ih hpair hupd with
        ⟨hna, id, ro, rn, hget, hset, hr, _⟩ |
        ⟨hia, absId, A, idx, ro, rn, habsId, hfind, hlt, hidx, hupdA, hr⟩
      · have hr' : ValReplaced v_old w_new (Hole.step h₀ .snd).insideSharedValue ro rn := by
          simpa [Hole.insideSharedValue, ValStep.isShared] using (ValReplaced.snd .here).comp hr
        exact Or.inl ⟨hna, ⟨id, ro, rn, hget, hset, hr',
          Or.inr ⟨fun _ h => Hole.noConfusion h, hr.isBot_false rfl rfl⟩⟩⟩
      · have hr' : ValReplaced v_old w_new (Hole.step h₀ .snd).insideSharedValue ro rn := by
          simpa [Hole.insideSharedValue, ValStep.isShared] using (ValReplaced.snd .here).comp hr
        exact Or.inr ⟨hia, ⟨absId, A, idx, ro, rn, habsId, hfind, hlt, hidx, hupdA, hr'⟩⟩
    · split at hlook <;> try contradiction
      rename_i a τ₁ hleft
      cases hlook; rw [hleft] at hupd
      rcases ih hleft hupd with
        ⟨hna, id, ro, rn, hget, hset, hr, _⟩ |
        ⟨hia, absId, A, idx, ro, rn, habsId, hfind, hlt, hidx, hupdA, hr⟩
      · have hr' : ValReplaced v_old w_new (Hole.step h₀ .left).insideSharedValue ro rn := by
          simpa [Hole.insideSharedValue, ValStep.isShared] using (ValReplaced.left .here).comp hr
        exact Or.inl ⟨hna, ⟨id, ro, rn, hget, hset, hr',
          Or.inr ⟨fun _ h => Hole.noConfusion h, hr.isBot_false rfl rfl⟩⟩⟩
      · have hr' : ValReplaced v_old w_new (Hole.step h₀ .left).insideSharedValue ro rn := by
          simpa [Hole.insideSharedValue, ValStep.isShared] using (ValReplaced.left .here).comp hr
        exact Or.inr ⟨hia, ⟨absId, A, idx, ro, rn, habsId, hfind, hlt, hidx, hupdA, hr'⟩⟩
    · split at hlook <;> try contradiction
      rename_i d τ₀ hright
      cases hlook; rw [hright] at hupd
      rcases ih hright hupd with
        ⟨hna, id, ro, rn, hget, hset, hr, _⟩ |
        ⟨hia, absId, A, idx, ro, rn, habsId, hfind, hlt, hidx, hupdA, hr⟩
      · have hr' : ValReplaced v_old w_new (Hole.step h₀ .right).insideSharedValue ro rn := by
          simpa [Hole.insideSharedValue, ValStep.isShared] using (ValReplaced.right .here).comp hr
        exact Or.inl ⟨hna, ⟨id, ro, rn, hget, hset, hr',
          Or.inr ⟨fun _ h => Hole.noConfusion h, hr.isBot_false rfl rfl⟩⟩⟩
      · have hr' : ValReplaced v_old w_new (Hole.step h₀ .right).insideSharedValue ro rn := by
          simpa [Hole.insideSharedValue, ValStep.isShared] using (ValReplaced.right .here).comp hr
        exact Or.inr ⟨hia, ⟨absId, A, idx, ro, rn, habsId, hfind, hlt, hidx, hupdA, hr'⟩⟩
    · split at hlook <;> try contradiction
      rename_i ℓ a hbor
      cases hlook; rw [hbor] at hupd
      rcases ih hbor hupd with
        ⟨hna, id, ro, rn, hget, hset, hr, _⟩ |
        ⟨hia, absId, A, idx, ro, rn, habsId, hfind, hlt, hidx, hupdA, hr⟩
      · have hr' : ValReplaced v_old w_new (Hole.step h₀ .borrowMut).insideSharedValue ro rn := by
          simpa [Hole.insideSharedValue, ValStep.isShared] using (ValReplaced.borrowMut .here).comp hr
        exact Or.inl ⟨hna, ⟨id, ro, rn, hget, hset, hr',
          Or.inr ⟨fun _ h => Hole.noConfusion h, hr.isBot_false rfl rfl⟩⟩⟩
      · have hr' : ValReplaced v_old w_new (Hole.step h₀ .borrowMut).insideSharedValue ro rn := by
          simpa [Hole.insideSharedValue, ValStep.isShared] using (ValReplaced.borrowMut .here).comp hr
        exact Or.inr ⟨hia, ⟨absId, A, idx, ro, rn, habsId, hfind, hlt, hidx, hupdA, hr'⟩⟩
    · split at hlook <;> try contradiction
      rename_i ℓ a hloan
      cases hlook; rw [hloan] at hupd
      rcases ih hloan hupd with
        ⟨hna, id, ro, rn, hget, hset, hr, _⟩ |
        ⟨hia, absId, A, idx, ro, rn, habsId, hfind, hlt, hidx, hupdA, hr⟩
      · have hr' : ValReplaced v_old w_new (Hole.step h₀ .loanShr).insideSharedValue ro rn := by
          simpa [Hole.insideSharedValue, ValStep.isShared] using (ValReplaced.loanShr .here).comp hr
        exact Or.inl ⟨hna, ⟨id, ro, rn, hget, hset, hr',
          Or.inr ⟨fun _ h => Hole.noConfusion h, hr.isBot_false rfl rfl⟩⟩⟩
      · have hr' : ValReplaced v_old w_new (Hole.step h₀ .loanShr).insideSharedValue ro rn := by
          simpa [Hole.insideSharedValue, ValStep.isShared] using (ValReplaced.loanShr .here).comp hr
        exact Or.inr ⟨hia, ⟨absId, A, idx, ro, rn, habsId, hfind, hlt, hidx, hupdA, hr'⟩⟩

theorem State.eq_of_mem_of_findAbs?_of_uniqueAbsAt {Ω : State} {absId : AbsId} {A B : RegionAbs}
    (huniq : Ω.UniqueAbsAt absId) (hfind : Ω.findAbs? absId = some A)
    (hmem : B ∈ Ω.abs) (hid : B.absId = absId) : B = A := by
  unfold State.UniqueAbsAt at huniq
  unfold State.findAbs? at hfind
  generalize hxs : Ω.abs = xs at huniq hfind hmem
  clear hxs
  induction xs with
  | nil => simp at hfind
  | cons hd tl ih =>
    rw [List.countP_cons] at huniq
    cases hhd : hd.absId == absId
    · simp only [List.find?, hhd] at hfind
      simp only [hhd] at huniq
      rcases List.mem_cons.mp hmem with rfl | hmem_tl
      · simp [hid] at hhd
      · exact ih huniq hfind hmem_tl
    · simp only [List.find?, hhd, Option.some.injEq] at hfind
      subst hfind
      simp only [hhd, ↓reduceIte] at huniq
      have hzero : tl.countP (fun C => C.absId == absId) = 0 := by omega
      rcases List.mem_cons.mp hmem with rfl | hmem_tl
      · rfl
      · exfalso
        have hfalse := List.countP_eq_zero.mp hzero B hmem_tl
        simp [hid] at hfalse

theorem List.flatMap_set_eq_of_eq {α β : Type _} {xs : List α} {idx : Nat} {y : α} (f : α → List β)
    {x : α} (hget : xs[idx]? = some x) (hf : f y = f x) :
    (xs.set idx y).flatMap f = xs.flatMap f := by
  induction xs generalizing idx with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp [List.set, hf]
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      simp [List.set, ih hget]

theorem List.map_flatMap_set_eq_of_eq {α β γ : Type _} {xs : List α} {idx : Nat} {y : α}
    (f : α → List β) (g : β → γ)
    {x : α} (hget : xs[idx]? = some x) (hf : (f y).map g = (f x).map g) :
    ((xs.set idx y).flatMap f).map g = (xs.flatMap f).map g := by
  induction xs generalizing idx with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp [List.set, List.map_append, hf]
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      simp [List.set, List.map_append, ih hget]

theorem List.mem_set_cases {α : Type _} {xs : List α} {idx : Nat} {y z : α}
    (hz : z ∈ xs.set idx y) : z = y ∨ z ∈ xs := by
  induction xs generalizing idx with
  | nil => simp [List.set] at hz
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.set, List.mem_cons] at hz
      exact hz.imp id (List.mem_cons_of_mem hd)
    | succ idx' =>
      simp only [List.set, List.mem_cons] at hz
      rcases hz with rfl | htl
      · exact Or.inr (.head _)
      · exact (ih htl).imp id (List.mem_cons_of_mem hd)

theorem List.getElem_mem_set {α : Type _} {xs : List α} {idx : Nat} (hlt : idx < xs.length) (y : α) :
    y ∈ xs.set idx y := by
  induction xs generalizing idx with
  | nil => simp at hlt
  | cons hd tl ih =>
    cases idx with
    | zero => exact .head _
    | succ idx' =>
      simp only [List.length_cons] at hlt
      exact .tail hd (ih (Nat.lt_of_succ_lt_succ hlt))

theorem RegionAbs.backFnTy_set_eq {A : RegionAbs} {idx : Nat} {root_old root_new : Val}
    (hidx : A.vals[idx]? = some root_old)
    (hloans : root_new.activeLoansMutTyped = root_old.activeLoansMutTyped)
    (hbors : root_new.activeBorrowsMutTyped.map Prod.snd = root_old.activeBorrowsMutTyped.map Prod.snd) :
    ({ A with vals := A.vals.set idx root_new } : RegionAbs).backFnTy = A.backFnTy := by
  simp only [RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
    RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped]
  rw [List.flatMap_set_eq_of_eq Val.activeLoansMutTyped hidx hloans,
      List.map_flatMap_set_eq_of_eq Val.activeBorrowsMutTyped Prod.snd hidx hbors]

theorem ValReplaced.containsBorrowShrRes_of_old {v_old w_new u u' : Val} {b : Bool}
    (h : ValReplaced v_old w_new b u u') {ℓ : Loan}
    (hbor : v_old.containsBorrowShrRes ℓ = Bool.true) :
    u.containsBorrowShrRes ℓ = Bool.true := by
  induction h with
  | here => exact hbor
  | fst _ ih => simp [Val.containsBorrowShrRes, ih]
  | snd _ ih => simp [Val.containsBorrowShrRes, ih]
  | left _ ih | right _ ih | borrowMut _ ih | loanShr _ ih => exact ih

theorem ValReplaced.containsBorrowShrResWithTy {v_old w_new u u' : Val} {b : Bool}
    (h : ValReplaced v_old w_new b u u') {ℓ : Loan} {τ : Ty}
    (hbor : u'.containsBorrowShrResWithTy ℓ τ = Bool.true) :
    u.containsBorrowShrResWithTy ℓ τ = Bool.true ∨ w_new.containsBorrowShrResWithTy ℓ τ = Bool.true := by
  induction h with
  | here => exact Or.inr hbor
  | fst _ ih =>
    simp only [Val.containsBorrowShrResWithTy, Bool.or_eq_true] at hbor ⊢
    rcases hbor with h₀ | h₁
    · exact (ih h₀).imp Or.inl id
    · exact Or.inl (Or.inr h₁)
  | snd _ ih =>
    simp only [Val.containsBorrowShrResWithTy, Bool.or_eq_true] at hbor ⊢
    rcases hbor with h₀ | h₁
    · exact Or.inl (Or.inl h₀)
    · exact (ih h₁).imp Or.inr id
  | left _ ih | right _ ih | borrowMut _ ih | loanShr _ ih => exact ih hbor

theorem EnvWellTyped.of_unclamped (Ω' : State) (Γ : TyEnv) (L : Loan → HLLC.Ty) (rank : Loan → Nat)
    (henv : ∀ id v, Ω' id = some v → v.isBot = Bool.false →
      TyEnv.lookup? Γ (identToHLLC id) = some (valHLLCTy L v))
    (hsym : ∀ σ τ, Ω'.containsSymWithTy σ τ →
      TyEnv.lookup? Γ (symVar σ) = some (eraseTySharp τ))
    (habs : ∀ A ∈ Ω'.abs,
      TyEnv.lookup? Γ (backVar A.absId) = some A.backFnTy)
    (hshr : ∀ ℓ w, Ω'.containsLoanShrWithVal ℓ w →
      L ℓ = valHLLCTy L w)
    (hbor : ∀ ℓ τ, Ω'.containsBorrowShrResWithTy ℓ τ →
      L ℓ = eraseTySharp τ) :
    EnvWellTyped Ω' Γ :=
  ⟨L, rank, { env_wt := henv, sym_wt := hsym, abs_wt := habs, shr_wt := hshr, bor_wt := hbor }⟩

theorem State.containsLoanShrWithVal_of_lookup_sub {Ω : State} {h : Hole} {u : Val}
    (hlook : Ω.lookup h = some u) {ℓ : Loan} {w : Val}
    (hls : u.containsLoanShrWithVal ℓ w = Bool.true) :
    Ω.containsLoanShrWithVal ℓ w := by
  induction h generalizing u with
  | id i => exact Or.inl ⟨i, u, hlook, hls⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hf : Ω.findAbs? absId with
    | none => simp [hf] at hlook
    | some A =>
      simp only [hf] at hlook
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hf, u, List.mem_of_getElem? hlook, hls⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;> cases hlook <;>
      exact ih ‹_› (by simp [Val.containsLoanShrWithVal, hls])

theorem List.exists_mem_set {α : Type _} {xs : List α} {idx : Nat} {x y : α}
    (hidx : xs[idx]? = some x) {p : α → Bool}
    (hpres : p x = Bool.true → p y = Bool.true)
    {u : α} (hu : u ∈ xs) (hp : p u = Bool.true) :
    ∃ u' ∈ xs.set idx y, p u' = Bool.true := by
  induction xs generalizing idx with
  | nil => nomatch hu
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hidx
      subst hidx
      rcases List.mem_cons.mp hu with rfl | htl
      · exact ⟨y, .head _, hpres hp⟩
      · exact ⟨u, .tail _ htl, hp⟩
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hidx
      rcases List.mem_cons.mp hu with rfl | htl
      · exact ⟨u, .head _, hp⟩
      · obtain ⟨u', hu', hpu'⟩ := ih hidx htl
        exact ⟨u', .tail _ hu', hpu'⟩





/-- Core update preservation lemma: updating hole `h` (`Ω.lookup h = some v_old`) to `w_new`
    (`Ω.update h w_new = some Ω'`) preserves `EnvWellTypedWith` with the SAME `L` and `rank`. -/
theorem EnvWellTypedWith.of_update_raw {Ω Ω' : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank)
    {h : Hole} {v_old w_new : Val}
    (hlook : Ω.lookup h = some v_old)
    (hupd : Ω.update h w_new = some Ω')
    (hty_env : h.insideAbs = Bool.false →
      (w_new.isBot = Bool.false ∨ ∀ i, h ≠ .id i) →
      (v_old.isBot = Bool.false ∨ ∀ i, h ≠ .id i) ∧ valHLLCTy L w_new = valHLLCTy L v_old)
    (hty_shr : h.insideSharedValue = Bool.true →
      valHLLCTy L w_new = valHLLCTy L v_old)
    (hsym_new : ∀ σ τ, w_new.containsSymWithTy σ τ = Bool.true →
      TyEnv.lookup? Γ (symVar σ) = some (eraseTySharp τ))
    (hshr_new : ∀ ℓ w, w_new.containsLoanShrWithVal ℓ w = Bool.true →
      L ℓ = valHLLCTy L w)
    (habs_upd : h.insideAbs = Bool.true →
      h.UniqueAbsIn Ω ∧ eraseTySharp w_new.ty = eraseTySharp v_old.ty ∧
      w_new.activeLoansMutTyped = v_old.activeLoansMutTyped ∧
      w_new.activeBorrowsMutTyped.map Prod.snd = v_old.activeBorrowsMutTyped.map Prod.snd)
    (hbor_new : ∀ ℓ' τ', w_new.containsBorrowShrResWithTy ℓ' τ' = Bool.true →
      L ℓ' = eraseTySharp τ' := by
        intro ℓ' τ' hb
        first
          | (simp [Val.containsBorrowShrResWithTy] at hb; done)
          | exact hw.bor_wt ℓ' τ' (State.containsBorrowShrResWithTy_of_lookup hlook hb)) :
    EnvWellTypedWith Ω' Γ L rank := by
  have hshr_check : ∀ {ro rn : Val} {b : Bool},
      (b = Bool.true → h.insideSharedValue = Bool.true) →
      ((∃ id, Ω id = some ro) ∨ (∃ A ∈ Ω.abs, ro ∈ A.vals)) →
      ValReplaced v_old w_new b ro rn →
      ∀ ℓ w, rn.containsLoanShrWithVal ℓ w = Bool.true →
        L ℓ = valHLLCTy L w := by
    intro ro rn b hb_imp hsrc_ro hr ℓ w hls_rn
    have hcon_ro : ∀ {ℓ₀ w₀}, ro.containsLoanShrWithVal ℓ₀ w₀ = Bool.true → Ω.containsLoanShrWithVal ℓ₀ w₀ := by
      intro ℓ₀ w₀ hls₀
      rcases hsrc_ro with ⟨id, hget⟩ | ⟨A, hA, hmem⟩
      · exact Or.inl ⟨id, ro, hget, hls₀⟩
      · exact Or.inr ⟨A, hA, ro, hmem, hls₀⟩
    rcases hr.containsLoanShrWithVal hls_rn with hro_ls | hnew_ls | ⟨hb, w_old, _, hw_old, hr_w⟩
    · exact hw.shr_wt ℓ w (hcon_ro hro_ls)
    · exact hshr_new ℓ w hnew_ls
    · have hty_eq := hty_shr (hb_imp hb)
      have hL_eq := hw.shr_wt ℓ w_old (hcon_ro hw_old)
      have hw_ty : valHLLCTy L w = valHLLCTy L w_old :=
        hr_w.valHLLCTy_eq hty_eq (fun _ _ => rfl)
      rw [hw_ty]
      exact hL_eq
  rcases State.update_decomp hlook hupd with
    ⟨hna, id_u, ro, rn, hget_ro, rfl, hr, hcases_id⟩ |
    ⟨hia, absId, A, idx, ro, rn, habsId, hfind, _, hidx, rfl, hr⟩
  · refine {
      env_wt := fun id u hget hbot => ?_
      sym_wt := fun σ τ hsym => ?_
      abs_wt := fun B hB => hw.abs_wt B hB
      shr_wt := fun ℓ w hcon => ?_
      bor_wt := fun ℓ τ hbor => ?_
    }
    · by_cases hid : id = id_u
      · subst hid; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
        subst hget
        have hcond_new : w_new.isBot = Bool.false ∨ ∀ i, h ≠ .id i := by
          rcases hcases_id with ⟨_, _, rfl⟩ | ⟨hne_all, _, _⟩
          · exact Or.inl hbot
          · exact Or.inr hne_all
        obtain ⟨hcond_old, hty_eq⟩ := hty_env hna hcond_new
        have hty_rn : valHLLCTy L rn = valHLLCTy L ro := hr.valHLLCTy_eq hty_eq (fun _ _ => rfl)
        have hro_nb : ro.isBot = Bool.false := by
          rcases hcases_id with ⟨hh, rfl, _⟩ | ⟨_, hro_b, _⟩
          · rcases hcond_old with hv_b | hne_all
            · exact hv_b
            · exact False.elim (hne_all id hh)
          · exact hro_b
        rw [hty_rn]
        exact hw.env_wt id ro hget_ro hro_nb
      · simp only [State.set_apply, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hget
        exact hw.env_wt id u hget hbot
    · rcases hsym with ⟨id, u, hget, hs⟩ | ⟨B, hB, u, hu, hs⟩
      · by_cases hid : id = id_u
        · subst hid; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
          subst hget
          rcases hr.containsSymWithTy hs with hs_ro | hs_new
          · exact hw.sym_wt σ τ (Or.inl ⟨id, ro, hget_ro, hs_ro⟩)
          · exact hsym_new σ τ hs_new
        · simp only [State.set_apply, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hget
          exact hw.sym_wt σ τ (Or.inl ⟨id, u, hget, hs⟩)
      · exact hw.sym_wt σ τ (Or.inr ⟨B, hB, u, hu, hs⟩)
    · rcases hcon with ⟨id, u, hget, hls⟩ | ⟨B, hB, u, hu, hls⟩
      · by_cases hid : id = id_u
        · subst hid; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
          subst hget
          exact hshr_check (fun x => x) (Or.inl ⟨id, hget_ro⟩) hr ℓ w hls
        · simp only [State.set_apply, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hget
          exact hw.shr_wt ℓ w (Or.inl ⟨id, u, hget, hls⟩)
      · exact hw.shr_wt ℓ w (Or.inr ⟨B, hB, u, hu, hls⟩)
    · rcases hbor with ⟨id, u, hget, hb⟩ | ⟨B, hB, u, hu, hb⟩
      · by_cases hid : id = id_u
        · subst hid; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
          subst hget
          rcases hr.containsBorrowShrResWithTy hb with hb_ro | hb_new
          · exact hw.bor_wt ℓ τ (Or.inl ⟨id, ro, hget_ro, hb_ro⟩)
          · exact hbor_new ℓ τ hb_new
        · simp only [State.set_apply, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hget
          exact hw.bor_wt ℓ τ (Or.inl ⟨id, u, hget, hb⟩)
      · exact hw.bor_wt ℓ τ (Or.inr ⟨B, hB, u, hu, hb⟩)
  · obtain ⟨huniq, hty_w, hloans_w, hbors_w⟩ := habs_upd hia
    have huniqA : Ω.UniqueAbsAt absId := by simpa [Hole.UniqueAbsIn, habsId] using huniq
    have hro_mem : ro ∈ A.vals := List.mem_of_getElem? hidx
    refine {
      env_wt := fun id u hget hbot => hw.env_wt id u hget hbot
      sym_wt := fun σ τ hsym => ?_
      abs_wt := fun B' hB' => ?_
      shr_wt := fun ℓ w hcon => ?_
      bor_wt := fun ℓ τ hbor => ?_
    }
    · rcases hsym with ⟨id, u, hget, hs⟩ | ⟨B', hB', u, hu, hs⟩
      · exact hw.sym_wt σ τ (Or.inl ⟨id, u, hget, hs⟩)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, hB'_eq⟩ := hB'
        by_cases hid : B.absId == absId
        · simp only [hid, ↓reduceIte] at hB'_eq
          have hB_eq : B = A := State.eq_of_mem_of_findAbs?_of_uniqueAbsAt huniqA hfind hB (eq_of_beq hid)
          subst hB_eq; subst hB'_eq
          rcases List.mem_set_cases hu with rfl | hu_old
          · rcases hr.containsSymWithTy hs with hs_ro | hs_new
            · exact hw.sym_wt σ τ (Or.inr ⟨B, hB, ro, hro_mem, hs_ro⟩)
            · exact hsym_new σ τ hs_new
          · exact hw.sym_wt σ τ (Or.inr ⟨B, hB, u, hu_old, hs⟩)
        · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hB'_eq
          subst hB'_eq
          exact hw.sym_wt σ τ (Or.inr ⟨B, hB, u, hu, hs⟩)
    · simp only [State.updateAbsVals, List.mem_map] at hB'
      obtain ⟨B, hB, hB'_eq⟩ := hB'
      by_cases hid : B.absId == absId
      · simp only [hid, ↓reduceIte] at hB'_eq
        have hB_eq : B = A := State.eq_of_mem_of_findAbs?_of_uniqueAbsAt huniqA hfind hB (eq_of_beq hid)
        subst hB_eq; subst hB'_eq
        rw [RegionAbs.backFnTy_set_eq hidx
          (hr.activeLoansMutTyped_eq hloans_w)
          (hr.activeBorrowsMutTyped_snd_eq hty_w hbors_w)]
        exact hw.abs_wt B hB
      · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hB'_eq
        subst hB'_eq
        exact hw.abs_wt B hB
    · rcases hcon with ⟨id, u, hget, hls⟩ | ⟨B', hB', u, hu, hls⟩
      · exact hw.shr_wt ℓ w (Or.inl ⟨id, u, hget, hls⟩)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, hB'_eq⟩ := hB'
        by_cases hid : B.absId == absId
        · simp only [hid, ↓reduceIte] at hB'_eq
          have hB_eq : B = A := State.eq_of_mem_of_findAbs?_of_uniqueAbsAt huniqA hfind hB (eq_of_beq hid)
          subst hB_eq; subst hB'_eq
          rcases List.mem_set_cases hu with rfl | hu_old
          · exact hshr_check (fun x => x) (Or.inr ⟨B, hB, hro_mem⟩) hr ℓ w hls
          · exact hw.shr_wt ℓ w (Or.inr ⟨B, hB, u, hu_old, hls⟩)
        · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hB'_eq
          subst hB'_eq
          exact hw.shr_wt ℓ w (Or.inr ⟨B, hB, u, hu, hls⟩)
    · rcases hbor with ⟨id, u, hget, hb⟩ | ⟨B', hB', u, hu, hb⟩
      · exact hw.bor_wt ℓ τ (Or.inl ⟨id, u, hget, hb⟩)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, hB'_eq⟩ := hB'
        by_cases hid : B.absId == absId
        · simp only [hid, ↓reduceIte] at hB'_eq
          have hB_eq : B = A := State.eq_of_mem_of_findAbs?_of_uniqueAbsAt huniqA hfind hB (eq_of_beq hid)
          subst hB_eq; subst hB'_eq
          rcases List.mem_set_cases hu with rfl | hu_old
          · rcases hr.containsBorrowShrResWithTy hb with hb_ro | hb_new
            · exact hw.bor_wt ℓ τ (Or.inr ⟨B, hB, ro, hro_mem, hb_ro⟩)
            · exact hbor_new ℓ τ hb_new
          · exact hw.bor_wt ℓ τ (Or.inr ⟨B, hB, u, hu_old, hb⟩)
        · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hB'_eq
          subst hB'_eq
          exact hw.bor_wt ℓ τ (Or.inr ⟨B, hB, u, hu, hb⟩)

/-- `EnvWellTypedWith` preservation under hole update (preserves the EXACT SAME `L` and `rank`). -/
theorem EnvWellTypedWith.of_update_keepLoans {Ω Ω' : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank)
    {h : Hole} {v_old w_new : Val}
    (hlook : Ω.lookup h = some v_old)
    (hupd : Ω.update h w_new = some Ω')
    (_hkeep : ∀ ℓ, v_old.containsLoanShr ℓ = Bool.true → w_new.containsLoanShr ℓ = Bool.true)
    (hty_env : h.insideAbs = Bool.false →
      (w_new.isBot = Bool.false ∨ ∀ i, h ≠ .id i) →
      (v_old.isBot = Bool.false ∨ ∀ i, h ≠ .id i) ∧ valHLLCTy L w_new = valHLLCTy L v_old)
    (hty_shr : h.insideSharedValue = Bool.true →
      valHLLCTy L w_new = valHLLCTy L v_old ∧
      (∀ ℓ', w_new.containsBorrowShrRes ℓ' = Bool.true → v_old.containsBorrowShrRes ℓ' = Bool.true))
    (hsym_new : ∀ σ τ, w_new.containsSymWithTy σ τ = Bool.true →
      TyEnv.lookup? Γ (symVar σ) = some (eraseTySharp τ))
    (hshr_new : ∀ ℓ w, w_new.containsLoanShrWithVal ℓ w = Bool.true →
      L ℓ = valHLLCTy L w)
    (habs_upd : h.insideAbs = Bool.true →
      h.UniqueAbsIn Ω ∧ eraseTySharp w_new.ty = eraseTySharp v_old.ty ∧
      w_new.activeLoansMutTyped = v_old.activeLoansMutTyped ∧
      w_new.activeBorrowsMutTyped.map Prod.snd = v_old.activeBorrowsMutTyped.map Prod.snd)
    (hbor_new : ∀ ℓ' τ', w_new.containsBorrowShrResWithTy ℓ' τ' = Bool.true →
      L ℓ' = eraseTySharp τ' := by
        intro ℓ' τ' hb
        first
          | (simp [Val.containsBorrowShrResWithTy] at hb; done)
          | exact hw.bor_wt ℓ' τ' (State.containsBorrowShrResWithTy_of_lookup hlook hb)) :
    EnvWellTypedWith Ω' Γ L rank :=
  hw.of_update_raw hlook hupd hty_env (fun his => (hty_shr his).1) hsym_new hshr_new habs_upd hbor_new
theorem EnvWellTypedWith.extend_fresh_loan {Ω : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank) {ℓ_fresh : Loan} (hfresh : Ω.FreshLoan ℓ_fresh) (τ_fresh : HLLC.Ty) :
    EnvWellTypedWith Ω Γ (fun ℓ => if ℓ = ℓ_fresh then τ_fresh else L ℓ) rank where
  env_wt id u hget hbot := by
    rw [valHLLCTy_congr _ L u]
    exact hw.env_wt id u hget hbot
  sym_wt := hw.sym_wt
  abs_wt := hw.abs_wt
  shr_wt ℓ w hcon := by
    have hne : ℓ ≠ ℓ_fresh := by
      rintro rfl
      exact hfresh (State.containsLoan_of_containsLoanShr (State.containsLoanShr_of_containsLoanShrWithVal hcon))
    simp only [hne, ↓reduceIte, valHLLCTy_congr _ L w]
    exact hw.shr_wt ℓ w hcon
  bor_wt ℓ τ hbor := by
    have hne : ℓ ≠ ℓ_fresh := by
      rintro rfl
      exact hfresh (State.containsLoan_of_containsBorrowShrRes
        (State.containsBorrowShrRes_of_containsBorrowShrResWithTy hbor))
    simp only [hne, ↓reduceIte]
    exact hw.bor_wt ℓ τ hbor

/-- Master `EnvWellTypedWith` preservation lemma when wrapping hole `h` in a fresh shared loan
    `.loanShr ℓ_fresh v` (`Ω.FreshLoan ℓ_fresh`). Covers `EvalRval.sharedBorrow`,
    `EvalRval.reservedBorrow`, and `StateRelHLLC.freshSharedLoan`. -/
theorem EnvWellTypedWith.of_wrapLoanShr {Ω Ω' : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank)
    {h : Hole} {v : Val} {ℓ_fresh : Loan}
    (hlook : Ω.lookup h = some v)
    (hfresh : Ω.FreshLoan ℓ_fresh)
    (hupd : Ω.update h (.loanShr ℓ_fresh v) = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hv_nb : v.isBot = Bool.false ∨ ∀ id, h ≠ .id id) :
    ∃ L' rank',
      EnvWellTypedWith Ω' Γ L' rank' ∧
      L' ℓ_fresh = valHLLCTy L v ∧
      (∀ ℓ, ℓ ≠ ℓ_fresh → L' ℓ = L ℓ) := by
  let L' : Loan → HLLC.Ty := fun ℓ => if ℓ = ℓ_fresh then valHLLCTy L v else L ℓ
  have hw_ext : EnvWellTypedWith Ω Γ L' rank := hw.extend_fresh_loan hfresh (valHLLCTy L v)
  refine ⟨L', rank, ?_, by simp [L'], fun ℓ hne => by simp [L', hne]⟩
  exact hw_ext.of_update_keepLoans hlook hupd
    (fun ℓ hls => by simp [Val.containsLoanShr, hls])
    (fun _ _ => ⟨hv_nb, rfl⟩)
    (fun _ => ⟨rfl, fun _ hb => hb⟩)
    (fun σ τ hs => hw.sym_wt σ τ (State.containsSymWithTy_of_lookup hlook hs))
    (fun ℓ w hls => by
      simp only [Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hls
      rcases hls with ⟨rfl, rfl⟩ | hv_ls
      · simp only [L', ↓reduceIte]; exact valHLLCTy_congr L L' v
      · exact hw_ext.shr_wt ℓ w (State.containsLoanShrWithVal_of_lookup_sub hlook hv_ls))
    (fun _ => ⟨huniq, rfl, rfl, rfl⟩)
    (fun ℓ' τ' hb => hw_ext.bor_wt ℓ' τ' (State.containsBorrowShrResWithTy_of_lookup hlook hb))

/-- Setting a fresh environment entry `Ω id_new = none` preserves `EnvWellTypedWith` with the same `L, rank`. -/
theorem EnvWellTypedWith.set_fresh_env {Ω : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank)
    {id_new : Ident} {v : Val}
    (hfresh : Ω id_new = none)
    (hval_wt : v.isBot = Bool.false → TyEnv.lookup? Γ (identToHLLC id_new) = some (valHLLCTy L v))
    (hsym_v : ∀ σ τ, v.containsSymWithTy σ τ = Bool.true →
      TyEnv.lookup? Γ (symVar σ) = some (eraseTySharp τ))
    (hshr_v : ∀ ℓ w, v.containsLoanShrWithVal ℓ w = Bool.true →
      L ℓ = valHLLCTy L w)
    (hbor_v : ∀ ℓ τ, v.containsBorrowShrResWithTy ℓ τ = Bool.true →
      L ℓ = eraseTySharp τ := by
        intro _ _ hb; simp [Val.containsBorrowShrResWithTy] at hb) :
    EnvWellTypedWith (Ω.set id_new v) Γ L rank where
  env_wt id u hget hbot := by
    by_cases hid : id = id_new
    · subst hid; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
      subst hget; exact hval_wt hbot
    · simp only [State.set_apply, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hget
      exact hw.env_wt id u hget hbot
  sym_wt σ τ hsym := by
    rcases hsym with ⟨id, u, hget, hs⟩ | ⟨B, hB, u, hu, hs⟩
    · by_cases hid : id = id_new
      · subst hid; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
        subst hget; exact hsym_v σ τ hs
      · simp only [State.set_apply, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hget
        exact hw.sym_wt σ τ (Or.inl ⟨id, u, hget, hs⟩)
    · exact hw.sym_wt σ τ (Or.inr ⟨B, hB, u, hu, hs⟩)
  abs_wt B hB := hw.abs_wt B hB
  shr_wt ℓ w hcon := by
    rcases hcon with ⟨id, u, hget, hls⟩ | ⟨B, hB, u, hu, hls⟩
    · by_cases hid : id = id_new
      · subst hid; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
        subst hget; exact hshr_v ℓ w hls
      · simp only [State.set_apply, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hget
        exact hw.shr_wt ℓ w (Or.inl ⟨id, u, hget, hls⟩)
    · exact hw.shr_wt ℓ w (Or.inr ⟨B, hB, u, hu, hls⟩)
  bor_wt ℓ τ hbor := by
    rcases hbor with ⟨id, u, hget, hb⟩ | ⟨B, hB, u, hu, hb⟩
    · by_cases hid : id = id_new
      · subst hid; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
        subst hget; exact hbor_v ℓ τ hb
      · simp only [State.set_apply, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hget
        exact hw.bor_wt ℓ τ (Or.inl ⟨id, u, hget, hb⟩)
    · exact hw.bor_wt ℓ τ (Or.inr ⟨B, hB, u, hu, hb⟩)

theorem resolvePlaceIn_unwraps_loanShr {Ω : State} {k : Cap} {p : Place} {h : Hole} {u : Val}
    (hin : ResolvePlaceIn Ω k p h) (hlook : Ω.lookup h = some u) :
    ∃ h₀ u₀, ResolvePlace Ω k p h₀ ∧ Ω.lookup h₀ = some u₀ ∧
      (∀ L, valHLLCTy L u = valHLLCTy L u₀) ∧
      (u.isBot = Bool.false → u₀.isBot = Bool.false) ∧
      (k = .mut → h₀ = h ∧ u₀ = u) := by
  match hin with
  | .sub hp =>
    exact ⟨h, u, hp, hlook, fun _ => rfl, fun hb => hb, fun _ => ⟨rfl, rfl⟩⟩
  | .sharedLoan hp' hlook' =>
    simp only [State.lookup, hlook', Option.some.injEq] at hlook
    subst hlook
    obtain ⟨h₀, u₀, hres₀, hlook₀, hty₀, hnb₀, _⟩ := resolvePlaceIn_unwraps_loanShr hp' hlook'
    exact ⟨h₀, u₀, hres₀, hlook₀, fun L => hty₀ L, fun _ => hnb₀ rfl, fun hk => nomatch hk⟩

theorem resolvePlace_valHLLCTy_eq {Ω : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank)
    {k₁ k₂ : Cap} {p : Place} {h₁ h₂ : Hole} {v₁ v₂ : Val}
    (hres₁ : ResolvePlace Ω k₁ p h₁) (hlook₁ : Ω.lookup h₁ = some v₁)
    (hres₂ : ResolvePlace Ω k₂ p h₂) (hlook₂ : Ω.lookup h₂ = some v₂) :
    valHLLCTy L v₁ = valHLLCTy L v₂ := by
  induction p generalizing k₁ k₂ h₁ h₂ v₁ v₂ with
  | var x τ =>
    cases hres₁; cases hres₂
    rw [hlook₁] at hlook₂; injection hlook₂ with hEq; subst hEq; rfl
  | proj p₀ f ih =>
    cases f with
    | fst =>
      match hres₁, hres₂ with
      | .projPairFst hp₁ ha₁, .projPairFst hp₂ ha₂ =>
        simp only [State.lookup, ha₁, Option.some.injEq] at hlook₁; subst hlook₁
        simp only [State.lookup, ha₂, Option.some.injEq] at hlook₂; subst hlook₂
        obtain ⟨h₁', u₁', hr₁, hl₁, hty₁, _, _⟩ := resolvePlaceIn_unwraps_loanShr hp₁ ha₁
        obtain ⟨h₂', u₂', hr₂, hl₂, hty₂, _, _⟩ := resolvePlaceIn_unwraps_loanShr hp₂ ha₂
        have heq := (hty₁ L).trans ((ih hr₁ hl₁ hr₂ hl₂).trans (hty₂ L).symm)
        simp only [valHLLCTy] at heq
        injection heq with h₁ _
    | snd =>
      match hres₁, hres₂ with
      | .projPairSnd hp₁ ha₁ _, .projPairSnd hp₂ ha₂ _ =>
        simp only [State.lookup, ha₁, Option.some.injEq] at hlook₁; subst hlook₁
        simp only [State.lookup, ha₂, Option.some.injEq] at hlook₂; subst hlook₂
        obtain ⟨h₁', u₁', hr₁, hl₁, hty₁, _, _⟩ := resolvePlaceIn_unwraps_loanShr hp₁ ha₁
        obtain ⟨h₂', u₂', hr₂, hl₂, hty₂, _, _⟩ := resolvePlaceIn_unwraps_loanShr hp₂ ha₂
        have heq := (hty₁ L).trans ((ih hr₁ hl₁ hr₂ hl₂).trans (hty₂ L).symm)
        simp only [valHLLCTy] at heq
        injection heq with _ h₂
    | left =>
      match hres₁, hres₂ with
      | .projSumLeft hp₁ ha₁, .projSumLeft hp₂ ha₂ =>
        simp only [State.lookup, ha₁, Option.some.injEq] at hlook₁; subst hlook₁
        simp only [State.lookup, ha₂, Option.some.injEq] at hlook₂; subst hlook₂
        obtain ⟨h₁', u₁', hr₁, hl₁, hty₁, _, _⟩ := resolvePlaceIn_unwraps_loanShr hp₁ ha₁
        obtain ⟨h₂', u₂', hr₂, hl₂, hty₂, _, _⟩ := resolvePlaceIn_unwraps_loanShr hp₂ ha₂
        have heq := (hty₁ L).trans ((ih hr₁ hl₁ hr₂ hl₂).trans (hty₂ L).symm)
        simp only [valHLLCTy] at heq
        injection heq with h₁ _
    | right =>
      match hres₁, hres₂ with
      | .projSumRight hp₁ ha₁, .projSumRight hp₂ ha₂ =>
        simp only [State.lookup, ha₁, Option.some.injEq] at hlook₁; subst hlook₁
        simp only [State.lookup, ha₂, Option.some.injEq] at hlook₂; subst hlook₂
        obtain ⟨h₁', u₁', hr₁, hl₁, hty₁, _, _⟩ := resolvePlaceIn_unwraps_loanShr hp₁ ha₁
        obtain ⟨h₂', u₂', hr₂, hl₂, hty₂, _, _⟩ := resolvePlaceIn_unwraps_loanShr hp₂ ha₂
        have heq := (hty₁ L).trans ((ih hr₁ hl₁ hr₂ hl₂).trans (hty₂ L).symm)
        simp only [valHLLCTy] at heq
        injection heq with _ h₂
  | deref p₀ ih =>
    match hres₁, hres₂ with
    | .derefMutBorrow _ hp₁ hb₁, .derefMutBorrow _ hp₂ hb₂ =>
      simp only [State.lookup, hb₁, Option.some.injEq] at hlook₁; subst hlook₁
      simp only [State.lookup, hb₂, Option.some.injEq] at hlook₂; subst hlook₂
      obtain ⟨h₁', u₁', hr₁, hl₁, hty₁, _, _⟩ := resolvePlaceIn_unwraps_loanShr hp₁ hb₁
      obtain ⟨h₂', u₂', hr₂, hl₂, hty₂, _, _⟩ := resolvePlaceIn_unwraps_loanShr hp₂ hb₂
      exact (hty₁ L).trans ((ih hr₁ hl₁ hr₂ hl₂).trans (hty₂ L).symm)
    | .derefMutBorrow _ hp₁ hb₁, .derefSharedBorrow (ℓ := ℓ₂) (τ_b := τ₂) (v := w₂) hp₂ hb₂ hloan₂ =>
      simp only [State.lookup, hb₁, Option.some.injEq] at hlook₁; subst hlook₁
      rw [hloan₂] at hlook₂; injection hlook₂ with hEq; subst hEq
      obtain ⟨h₁', u₁', hr₁, hl₁, hty₁, _, _⟩ := resolvePlaceIn_unwraps_loanShr hp₁ hb₁
      obtain ⟨h₂', u₂', hr₂, hl₂, hty₂, _, _⟩ := resolvePlaceIn_unwraps_loanShr hp₂ hb₂
      have heq := (hty₁ L).trans ((ih hr₁ hl₁ hr₂ hl₂).trans (hty₂ L).symm)
      have hB₂ := hw.bor_wt ℓ₂ τ₂ (State.containsBorrowShrResWithTy_of_lookup hb₂
        (by simp [Val.containsBorrowShrResWithTy]))
      have hL₂ := hw.shr_wt ℓ₂ w₂ (State.containsLoanShrWithVal_of_lookup_sub hloan₂
        (by simp [Val.containsLoanShrWithVal]))
      exact heq.trans (hB₂.symm.trans hL₂)
    | .derefSharedBorrow (ℓ := ℓ₁) (τ_b := τ₁) (v := w₁) hp₁ hb₁ hloan₁, .derefMutBorrow _ hp₂ hb₂ =>
      rw [hloan₁] at hlook₁; injection hlook₁ with hEq; subst hEq
      simp only [State.lookup, hb₂, Option.some.injEq] at hlook₂; subst hlook₂
      obtain ⟨h₁', u₁', hr₁, hl₁, hty₁, _, _⟩ := resolvePlaceIn_unwraps_loanShr hp₁ hb₁
      obtain ⟨h₂', u₂', hr₂, hl₂, hty₂, _, _⟩ := resolvePlaceIn_unwraps_loanShr hp₂ hb₂
      have heq := (hty₁ L).trans ((ih hr₁ hl₁ hr₂ hl₂).trans (hty₂ L).symm)
      have hB₁ := hw.bor_wt ℓ₁ τ₁ (State.containsBorrowShrResWithTy_of_lookup hb₁
        (by simp [Val.containsBorrowShrResWithTy]))
      have hL₁ := hw.shr_wt ℓ₁ w₁ (State.containsLoanShrWithVal_of_lookup_sub hloan₁
        (by simp [Val.containsLoanShrWithVal]))
      exact (hL₁.symm.trans hB₁).trans heq
    | .derefSharedBorrow (ℓ := ℓ₁) (τ_b := τ₁) (v := w₁) hp₁ hb₁ hloan₁,
      .derefSharedBorrow (ℓ := ℓ₂) (τ_b := τ₂) (v := w₂) hp₂ hb₂ hloan₂ =>
      rw [hloan₁] at hlook₁; injection hlook₁ with hEq; subst hEq
      rw [hloan₂] at hlook₂; injection hlook₂ with hEq; subst hEq
      obtain ⟨h₁', u₁', hr₁, hl₁, hty₁, _, _⟩ := resolvePlaceIn_unwraps_loanShr hp₁ hb₁
      obtain ⟨h₂', u₂', hr₂, hl₂, hty₂, _, _⟩ := resolvePlaceIn_unwraps_loanShr hp₂ hb₂
      have heq := (hty₁ L).trans ((ih hr₁ hl₁ hr₂ hl₂).trans (hty₂ L).symm)
      have hB₁ := hw.bor_wt ℓ₁ τ₁ (State.containsBorrowShrResWithTy_of_lookup hb₁
        (by simp [Val.containsBorrowShrResWithTy]))
      have hL₁ := hw.shr_wt ℓ₁ w₁ (State.containsLoanShrWithVal_of_lookup_sub hloan₁
        (by simp [Val.containsLoanShrWithVal]))
      have hB₂ := hw.bor_wt ℓ₂ τ₂ (State.containsBorrowShrResWithTy_of_lookup hb₂
        (by simp [Val.containsBorrowShrResWithTy]))
      have hL₂ := hw.shr_wt ℓ₂ w₂ (State.containsLoanShrWithVal_of_lookup_sub hloan₂
        (by simp [Val.containsLoanShrWithVal]))
      exact (hL₁.symm.trans hB₁).trans (heq.trans (hB₂.symm.trans hL₂))

theorem Val.stripLoans_valHLLCTy (L : Loan → HLLC.Ty) (v : Val) :
    valHLLCTy L v.stripLoans = valHLLCTy L v := by
  induction v with
  | loanShr _ _ ih => exact ih
  | _ => rfl

theorem Val.stripLoans_containsSymWithTy {v : Val} {σ : SymId} {τ : Ty}
    (hs : v.stripLoans = .sym σ τ) :
    v.containsSymWithTy σ τ = Bool.true := by
  induction v with
  | loanShr _ _ ih => exact ih hs
  | sym σ' τ' =>
    simp only [Val.stripLoans, Val.sym.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp [Val.containsSymWithTy]
  | _ => simp [Val.stripLoans] at hs

theorem translatePlace_hasType {prog_hllc : HLLC.Prog} {Ω : State} {Γ : TyEnv}
    {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank)
    {k : Cap} {p : Place} {h : Hole} {v : Val}
    (hres : ResolvePlace Ω k p h) (hlook : Ω.lookup h = some v)
    (hnb : v.isBot = Bool.false ∨ ∀ id, h ≠ .id id) :
    HasType prog_hllc Γ (translatePlace Ω p) (valHLLCTy L v) := by
  induction p generalizing k h v with
  | var x τ =>
    cases hres
    have hv_nb : v.isBot = Bool.false := by
      rcases hnb with hb | hne
      · exact hb
      · exact False.elim (hne (.var x) rfl)
    exact .var (hw.env_wt (.var x) v hlook hv_nb)
  | deref p₀ ih =>
    match hres with
    | .derefMutBorrow _ hp₀ hb₀ =>
      simp only [State.lookup, hb₀, Option.some.injEq] at hlook; subst hlook
      obtain ⟨h₀, u₀, hr₀, hl₀, hty₀, hnb₀, _⟩ := resolvePlaceIn_unwraps_loanShr hp₀ hb₀
      have hty := ih hr₀ hl₀ (Or.inl (hnb₀ rfl))
      simpa [translatePlace, ← hty₀ L, valHLLCTy] using hty
    | .derefSharedBorrow (ℓ := ℓ) (τ_b := τ_b) (v := w) hp₀ hb₀ hloan =>
      rw [hloan] at hlook; injection hlook with hEq; subst hEq
      obtain ⟨h₀, u₀, hr₀, hl₀, hty₀, hnb₀, _⟩ := resolvePlaceIn_unwraps_loanShr hp₀ hb₀
      have hty := ih hr₀ hl₀ (Or.inl (hnb₀ rfl))
      have hB := hw.bor_wt ℓ τ_b (State.containsBorrowShrResWithTy_of_lookup hb₀
        (by simp [Val.containsBorrowShrResWithTy]))
      have hL := hw.shr_wt ℓ w (State.containsLoanShrWithVal_of_lookup_sub hloan
        (by simp [Val.containsLoanShrWithVal]))
      simpa [translatePlace, ← hty₀ L, valHLLCTy, ← hB, hL] using hty
  | proj p₀ f ih =>
    cases f with
    | fst =>
      match hres with
      | .projPairFst hp₀ hp_look =>
        simp only [State.lookup, hp_look, Option.some.injEq] at hlook; subst hlook
        obtain ⟨h₀, u₀, hr₀, hl₀, hty₀, hnb₀, _⟩ := resolvePlaceIn_unwraps_loanShr hp₀ hp_look
        have hty := ih hr₀ hl₀ (Or.inl (hnb₀ rfl))
        rw [← hty₀ L] at hty
        exact .fst hty
    | snd =>
      match hres with
      | .projPairSnd hp₀ hp_look _ =>
        simp only [State.lookup, hp_look, Option.some.injEq] at hlook; subst hlook
        obtain ⟨h₀, u₀, hr₀, hl₀, hty₀, hnb₀, _⟩ := resolvePlaceIn_unwraps_loanShr hp₀ hp_look
        have hty := ih hr₀ hl₀ (Or.inl (hnb₀ rfl))
        rw [← hty₀ L] at hty
        exact .snd hty
    | left =>
      match hres with
      | .projSumLeft (v := v_l) (τ₁ := τ₁) hp₀ hp_look =>
        simp only [State.lookup, hp_look, Option.some.injEq] at hlook; subst hlook
        obtain ⟨h₀, u₀, hr₀, hl₀, hty₀, hnb₀, _⟩ := resolvePlaceIn_unwraps_loanShr hp₀ hp_look
        have hty_sum : HasType prog_hllc Γ (translatePlace Ω p₀) (.sum (valHLLCTy L v_l) (eraseTySharp τ₁)) := by
          have hty := ih hr₀ hl₀ (Or.inl (hnb₀ rfl))
          rw [← hty₀ L] at hty
          exact hty
        have hmatch : HasType prog_hllc Γ
            (.matchSum (translatePlace Ω p₀) (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic)
            (valHLLCTy L v_l) :=
          .matchSum hty_sum (.var (HLLC.TyEnv.lookup?_cons_self _ _ _)) .panic
        simp only [translatePlace]
        cases hrd : readPlace? Ω .imm (.proj p₀ .left) with
        | none => exact hmatch
        | some v_imm =>
          dsimp only
          cases hst : v_imm.stripLoans with
          | sym σ τ_s =>
            match readPlace_of_readPlace? hrd with
            | .mk hres_imm hlook_imm _ =>
              have heq := resolvePlace_valHLLCTy_eq hw hres_imm hlook_imm
                (.projSumLeft hp₀ hp_look) (by simp [State.lookup, hp_look] : Ω.lookup _ = some v_l)
              have hst_ty : eraseTySharp τ_s = valHLLCTy L v_imm := by
                have h := Val.stripLoans_valHLLCTy L v_imm
                rw [hst] at h; exact h
              have hsym_in : Ω.containsSymWithTy σ τ_s :=
                State.containsSymWithTy_of_lookup hlook_imm (Val.stripLoans_containsSymWithTy hst)
              rw [← heq, ← hst_ty]
              exact .var (hw.sym_wt σ τ_s hsym_in)
          | _ => exact hmatch
    | right =>
      match hres with
      | .projSumRight (v := v_r) (τ₀ := τ₀) hp₀ hp_look =>
        simp only [State.lookup, hp_look, Option.some.injEq] at hlook; subst hlook
        obtain ⟨h₀, u₀, hr₀, hl₀, hty₀, hnb₀, _⟩ := resolvePlaceIn_unwraps_loanShr hp₀ hp_look
        have hty_sum : HasType prog_hllc Γ (translatePlace Ω p₀) (.sum (eraseTySharp τ₀) (valHLLCTy L v_r)) := by
          have hty := ih hr₀ hl₀ (Or.inl (hnb₀ rfl))
          rw [← hty₀ L] at hty
          exact hty
        have hmatch : HasType prog_hllc Γ
            (.matchSum (translatePlace Ω p₀) (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0)))
            (valHLLCTy L v_r) :=
          .matchSum hty_sum .panic (.var (HLLC.TyEnv.lookup?_cons_self _ _ _))
        simp only [translatePlace]
        cases hrd : readPlace? Ω .imm (.proj p₀ .right) with
        | none => exact hmatch
        | some v_imm =>
          dsimp only
          cases hst : v_imm.stripLoans with
          | sym σ τ_s =>
            match readPlace_of_readPlace? hrd with
            | .mk hres_imm hlook_imm _ =>
              have heq := resolvePlace_valHLLCTy_eq hw hres_imm hlook_imm
                (.projSumRight hp₀ hp_look) (by simp [State.lookup, hp_look] : Ω.lookup _ = some v_r)
              have hst_ty : eraseTySharp τ_s = valHLLCTy L v_imm := by
                have h := Val.stripLoans_valHLLCTy L v_imm
                rw [hst] at h; exact h
              have hsym_in : Ω.containsSymWithTy σ τ_s :=
                State.containsSymWithTy_of_lookup hlook_imm (Val.stripLoans_containsSymWithTy hst)
              rw [← heq, ← hst_ty]
              exact .var (hw.sym_wt σ τ_s hsym_in)
          | _ => exact hmatch

theorem resolvePlace_nonImm_props {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hk : k ≠ .imm) (hres : ResolvePlace Ω k p h) :
    h.root = .id (.var p.rootVar) ∧
    h.insideAbs = Bool.false ∧
    h.insideSharedValue = Bool.false ∧
    ((∃ τ, p = .var p.rootVar τ ∧ h = .id (.var p.rootVar)) ∨ ∀ i, h ≠ .id i) := by
  induction p generalizing h with
  | var x τ =>
    cases hres
    exact ⟨rfl, rfl, rfl, Or.inl ⟨τ, rfl, rfl⟩⟩
  | deref p₀ ih =>
    match hres with
    | .derefMutBorrow _ hp₀ hb₀ =>
      cases hp₀ with
      | sub hr₀ =>
        obtain ⟨hroot, hna, hns, _⟩ := ih hr₀
        exact ⟨hroot, hna, by simp [Hole.insideSharedValue, ValStep.isShared, hns],
          Or.inr (fun _ h => Hole.noConfusion h)⟩
      | sharedLoan => exact False.elim (hk rfl)
    | .derefSharedBorrow _ _ _ => exact False.elim (hk rfl)
  | proj p₀ f ih =>
    cases f with
    | fst =>
      match hres with
      | .projPairFst hp₀ hl₀ =>
        cases hp₀ with
        | sub hr₀ =>
          obtain ⟨hroot, hna, hns, _⟩ := ih hr₀
          exact ⟨hroot, hna, by simp [Hole.insideSharedValue, ValStep.isShared, hns],
            Or.inr (fun _ h => Hole.noConfusion h)⟩
        | sharedLoan => exact False.elim (hk rfl)
    | snd =>
      match hres with
      | .projPairSnd hp₀ hl₀ _ =>
        cases hp₀ with
        | sub hr₀ =>
          obtain ⟨hroot, hna, hns, _⟩ := ih hr₀
          exact ⟨hroot, hna, by simp [Hole.insideSharedValue, ValStep.isShared, hns],
            Or.inr (fun _ h => Hole.noConfusion h)⟩
        | sharedLoan => exact False.elim (hk rfl)
    | left =>
      match hres with
      | .projSumLeft hp₀ hl₀ =>
        cases hp₀ with
        | sub hr₀ =>
          obtain ⟨hroot, hna, hns, _⟩ := ih hr₀
          exact ⟨hroot, hna, by simp [Hole.insideSharedValue, ValStep.isShared, hns],
            Or.inr (fun _ h => Hole.noConfusion h)⟩
        | sharedLoan => exact False.elim (hk rfl)
    | right =>
      match hres with
      | .projSumRight hp₀ hl₀ =>
        cases hp₀ with
        | sub hr₀ =>
          obtain ⟨hroot, hna, hns, _⟩ := ih hr₀
          exact ⟨hroot, hna, by simp [Hole.insideSharedValue, ValStep.isShared, hns],
            Or.inr (fun _ h => Hole.noConfusion h)⟩
        | sharedLoan => exact False.elim (hk rfl)

theorem resolvePlace_mut_props {Ω : State} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω .mut p h) :
    h.root = .id (.var p.rootVar) ∧
    h.insideAbs = Bool.false ∧
    h.insideSharedValue = Bool.false ∧
    ((∃ τ, p = .var p.rootVar τ ∧ h = .id (.var p.rootVar)) ∨ ∀ i, h ≠ .id i) :=
  resolvePlace_nonImm_props (by decide) hres

theorem resolvePlaceIn_eq_of_resolvePlace_not_loanShr {Ω : State} {k : Cap} {p : Place} {h₀ h : Hole}
    (heq_base : ∀ h', ResolvePlace Ω k p h' → h' = h₀)
    {u : Val} (hlook : Ω.lookup h₀ = some u) (hnot_shr : ∀ ℓ w, u ≠ .loanShr ℓ w)
    (hin : ResolvePlaceIn Ω k p h) : h = h₀ := by
  match hin with
  | .sub hr => exact heq_base _ hr
  | .sharedLoan hin₀ hl =>
    have ih := resolvePlaceIn_eq_of_resolvePlace_not_loanShr heq_base hlook hnot_shr hin₀
    subst ih
    rw [hlook] at hl
    injection hl with hEq
    exact False.elim (hnot_shr _ _ hEq)

theorem resolvePlace_eq_of_mut {Ω : State} {k : Cap} {p : Place} {h_mut h_k : Hole}
    (hmut : ResolvePlace Ω .mut p h_mut) (hk : ResolvePlace Ω k p h_k) :
    h_k = h_mut := by
  induction p generalizing k h_mut h_k with
  | var x τ =>
    cases hmut; cases hk; rfl
  | deref p₀ ih =>
    match hmut with
    | .derefMutBorrow _ (.sub hr₀) hb₀ =>
      match hk with
      | .derefMutBorrow _ hin_k _ =>
        rw [resolvePlaceIn_eq_of_resolvePlace_not_loanShr (fun _ hr => ih hr₀ hr) hb₀
          (fun _ _ h => Val.noConfusion h) hin_k]
      | .derefSharedBorrow hin_k hb_k _ =>
        have h_eq := resolvePlaceIn_eq_of_resolvePlace_not_loanShr (fun _ hr => ih hr₀ hr) hb₀
          (fun _ _ h => Val.noConfusion h) hin_k
        subst h_eq; rw [hb₀] at hb_k; cases hb_k
  | proj p₀ f ih =>
    cases f with
    | fst =>
      match hmut, hk with
      | .projPairFst (.sub hr₀) hl₀, .projPairFst hin_k _ =>
        rw [resolvePlaceIn_eq_of_resolvePlace_not_loanShr (fun _ hr => ih hr₀ hr) hl₀
          (fun _ _ h => Val.noConfusion h) hin_k]
    | snd =>
      match hmut, hk with
      | .projPairSnd (.sub hr₀) hl₀ _, .projPairSnd hin_k _ _ =>
        rw [resolvePlaceIn_eq_of_resolvePlace_not_loanShr (fun _ hr => ih hr₀ hr) hl₀
          (fun _ _ h => Val.noConfusion h) hin_k]
    | left =>
      match hmut, hk with
      | .projSumLeft (.sub hr₀) hl₀, .projSumLeft hin_k _ =>
        rw [resolvePlaceIn_eq_of_resolvePlace_not_loanShr (fun _ hr => ih hr₀ hr) hl₀
          (fun _ _ h => Val.noConfusion h) hin_k]
    | right =>
      match hmut, hk with
      | .projSumRight (.sub hr₀) hl₀, .projSumRight hin_k _ =>
        rw [resolvePlaceIn_eq_of_resolvePlace_not_loanShr (fun _ hr => ih hr₀ hr) hl₀
          (fun _ _ h => Val.noConfusion h) hin_k]

theorem translatePlace_mut_nonSym_hasType {prog_hllc : HLLC.Prog} {Ω : State} {Γ₀ Γ : TyEnv}
    {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ₀ L rank)
    {p : Place} {h : Hole} {u : Val}
    (hroot : TyEnv.lookup? Γ (progVar p.rootVar) = TyEnv.lookup? Γ₀ (progVar p.rootVar))
    (hres : ResolvePlace Ω .mut p h) (hlook : Ω.lookup h = some u)
    (hnb : u.isBot = Bool.false ∨ ∀ id, h ≠ .id id)
    (hnot_sym : ∀ σ τ, u.stripLoans ≠ .sym σ τ) :
    HasType prog_hllc Γ (translatePlace Ω p) (valHLLCTy L u) := by
  induction p generalizing h u with
  | var x τ =>
    cases hres
    have hu_nb : u.isBot = Bool.false := by
      rcases hnb with hb | hne
      · exact hb
      · exact False.elim (hne (.var x) rfl)
    have hlk₀ := hw.env_wt (.var x) u hlook hu_nb
    simp only [Place.rootVar] at hroot
    exact .var (hroot.trans hlk₀)
  | deref p₀ ih =>
    match hres with
    | .derefMutBorrow (ℓ := ℓ) (v := w) _ (.sub hr₀) hb₀ =>
      simp only [State.lookup, hb₀, Option.some.injEq] at hlook; subst hlook
      exact ih (u := .borrowMut ℓ w) hroot hr₀ hb₀ (Or.inl rfl)
        (fun _ _ h => by simp [Val.stripLoans] at h)
  | proj p₀ f ih =>
    cases f with
    | fst =>
      match hres with
      | .projPairFst (.sub hr₀) hl₀ =>
        simp only [State.lookup, hl₀, Option.some.injEq] at hlook; subst hlook
        exact .fst (ih hroot hr₀ hl₀ (Or.inl rfl) (fun _ _ h => by simp [Val.stripLoans] at h))
    | snd =>
      match hres with
      | .projPairSnd (.sub hr₀) hl₀ _ =>
        simp only [State.lookup, hl₀, Option.some.injEq] at hlook; subst hlook
        exact .snd (ih hroot hr₀ hl₀ (Or.inl rfl) (fun _ _ h => by simp [Val.stripLoans] at h))
    | left =>
      match hres with
      | .projSumLeft (v := v_l) (τ₁ := τ₁) (.sub hr₀) hl₀ =>
        simp only [State.lookup, hl₀, Option.some.injEq] at hlook; subst hlook
        have hty_sum : HasType prog_hllc Γ (translatePlace Ω p₀) (.sum (valHLLCTy L v_l) (eraseTySharp τ₁)) :=
          ih hroot hr₀ hl₀ (Or.inl rfl) (fun _ _ h => by simp [Val.stripLoans] at h)
        have hmatch : HasType prog_hllc Γ
            (.matchSum (translatePlace Ω p₀) (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic)
            (valHLLCTy L v_l) :=
          .matchSum hty_sum (.var (HLLC.TyEnv.lookup?_cons_self _ _ _)) .panic
        simp only [translatePlace]
        cases hrd : readPlace? Ω .imm (.proj p₀ .left) with
        | none => exact hmatch
        | some v_imm =>
          dsimp only
          cases hst : v_imm.stripLoans with
          | sym σ τ_s =>
            match readPlace_of_readPlace? hrd with
            | .mk hres_imm hlook_imm _ =>
              have hh_eq := resolvePlace_eq_of_mut (.projSumLeft (.sub hr₀) hl₀) hres_imm
              subst hh_eq
              simp only [State.lookup, hl₀, Option.some.injEq] at hlook_imm
              subst hlook_imm
              exact False.elim (hnot_sym σ τ_s hst)
          | _ => exact hmatch
    | right =>
      match hres with
      | .projSumRight (v := v_r) (τ₀ := τ₀) (.sub hr₀) hl₀ =>
        simp only [State.lookup, hl₀, Option.some.injEq] at hlook; subst hlook
        have hty_sum : HasType prog_hllc Γ (translatePlace Ω p₀) (.sum (eraseTySharp τ₀) (valHLLCTy L v_r)) :=
          ih hroot hr₀ hl₀ (Or.inl rfl) (fun _ _ h => by simp [Val.stripLoans] at h)
        have hmatch : HasType prog_hllc Γ
            (.matchSum (translatePlace Ω p₀) (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0)))
            (valHLLCTy L v_r) :=
          .matchSum hty_sum .panic (.var (HLLC.TyEnv.lookup?_cons_self _ _ _))
        simp only [translatePlace]
        cases hrd : readPlace? Ω .imm (.proj p₀ .right) with
        | none => exact hmatch
        | some v_imm =>
          dsimp only
          cases hst : v_imm.stripLoans with
          | sym σ τ_s =>
            match readPlace_of_readPlace? hrd with
            | .mk hres_imm hlook_imm _ =>
              have hh_eq := resolvePlace_eq_of_mut (.projSumRight (.sub hr₀) hl₀) hres_imm
              subst hh_eq
              simp only [State.lookup, hl₀, Option.some.injEq] at hlook_imm
              subst hlook_imm
              exact False.elim (hnot_sym σ τ_s hst)
          | _ => exact hmatch

theorem translatePlaceUpdate_hasType {prog_hllc : HLLC.Prog} {Ω : State} {Γ₀ Γ : TyEnv}
    {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ₀ L rank)
    {p : Place} {h : Hole} {u : Val}
    (hroot : TyEnv.lookup? Γ (progVar p.rootVar) = TyEnv.lookup? Γ₀ (progVar p.rootVar))
    (hres : ResolvePlace Ω .mut p h) (hlook : Ω.lookup h = some u) :
    ∃ v_root, Ω (.var p.rootVar) = some v_root ∧
      ((∃ τ, p = .var p.rootVar τ ∧ h = .id (.var p.rootVar) ∧ u = v_root ∧
          ∀ rhs, translatePlaceUpdate Ω p rhs = rhs) ∨
       ((∀ id, h ≠ .id id) ∧ v_root.isBot = Bool.false ∧
          ∀ rhs, HasType prog_hllc Γ rhs (valHLLCTy L u) →
            HasType prog_hllc Γ (translatePlaceUpdate Ω p rhs) (valHLLCTy L v_root))) := by
  induction p generalizing h u with
  | var x τ =>
    cases hres
    exact ⟨u, hlook, Or.inl ⟨τ, rfl, rfl, rfl, fun _ => rfl⟩⟩
  | deref p₀ ih =>
    match hres with
    | .derefMutBorrow (ℓ := ℓ) (v := w) _ (.sub hr₀) hb₀ =>
      simp only [State.lookup, hb₀, Option.some.injEq] at hlook; subst hlook
      obtain ⟨v_root, hget_root, hcases⟩ := ih hroot hr₀ hb₀
      refine ⟨v_root, hget_root, Or.inr ⟨fun _ h => Hole.noConfusion h, ?_, fun rhs hrhs => ?_⟩⟩
      · rcases hcases with ⟨_, _, _, hEq, _⟩ | ⟨_, hnb, _⟩
        · subst hEq; rfl
        · exact hnb
      · simp only [translatePlaceUpdate]
        rcases hcases with ⟨τ, hp_eq, _, hEq, hupd_eq⟩ | ⟨_, _, hupd_wt⟩
        · subst hEq; rw [hupd_eq]; exact hrhs
        · exact hupd_wt rhs hrhs
  | proj p₀ f ih =>
    cases f with
    | fst =>
      match hres with
      | .projPairFst (v₀ := a) (v₁ := b) (.sub hr₀) hl₀ =>
        simp only [State.lookup, hl₀, Option.some.injEq] at hlook; subst hlook
        obtain ⟨v_root, hget_root, hcases⟩ := ih hroot hr₀ hl₀
        have hsnd : HasType prog_hllc Γ (.snd (translatePlace Ω p₀)) (valHLLCTy L b) :=
          .snd (translatePlace_mut_nonSym_hasType (p := p₀) hw hroot hr₀ hl₀ (Or.inl rfl)
            (fun _ _ h => by simp [Val.stripLoans] at h))
        refine ⟨v_root, hget_root, Or.inr ⟨fun _ h => Hole.noConfusion h, ?_, fun rhs hrhs => ?_⟩⟩
        · rcases hcases with ⟨_, _, _, hEq, _⟩ | ⟨_, hnb, _⟩
          · subst hEq; rfl
          · exact hnb
        · simp only [translatePlaceUpdate]
          rcases hcases with ⟨_, _, _, hEq, hupd_eq⟩ | ⟨_, _, hupd_wt⟩
          · subst hEq; rw [hupd_eq]; exact .pair hrhs hsnd
          · exact hupd_wt _ (.pair hrhs hsnd)
    | snd =>
      match hres with
      | .projPairSnd (v₀ := a) (v₁ := b) (.sub hr₀) hl₀ _ =>
        simp only [State.lookup, hl₀, Option.some.injEq] at hlook; subst hlook
        obtain ⟨v_root, hget_root, hcases⟩ := ih hroot hr₀ hl₀
        have hfst : HasType prog_hllc Γ (.fst (translatePlace Ω p₀)) (valHLLCTy L a) :=
          .fst (translatePlace_mut_nonSym_hasType (p := p₀) hw hroot hr₀ hl₀ (Or.inl rfl)
            (fun _ _ h => by simp [Val.stripLoans] at h))
        refine ⟨v_root, hget_root, Or.inr ⟨fun _ h => Hole.noConfusion h, ?_, fun rhs hrhs => ?_⟩⟩
        · rcases hcases with ⟨_, _, _, hEq, _⟩ | ⟨_, hnb, _⟩
          · subst hEq; rfl
          · exact hnb
        · simp only [translatePlaceUpdate]
          rcases hcases with ⟨_, _, _, hEq, hupd_eq⟩ | ⟨_, _, hupd_wt⟩
          · subst hEq; rw [hupd_eq]; exact .pair hfst hrhs
          · exact hupd_wt _ (.pair hfst hrhs)
    | left =>
      match hres with
      | .projSumLeft (v := a) (τ₁ := τ₁) (.sub hr₀) hl₀ =>
        simp only [State.lookup, hl₀, Option.some.injEq] at hlook; subst hlook
        obtain ⟨v_root, hget_root, hcases⟩ := ih hroot hr₀ hl₀
        refine ⟨v_root, hget_root, Or.inr ⟨fun _ h => Hole.noConfusion h, ?_, fun rhs hrhs => ?_⟩⟩
        · rcases hcases with ⟨_, _, _, hEq, _⟩ | ⟨_, hnb, _⟩
          · subst hEq; rfl
          · exact hnb
        · simp only [translatePlaceUpdate]
          rcases hcases with ⟨_, _, _, hEq, hupd_eq⟩ | ⟨_, _, hupd_wt⟩
          · subst hEq; rw [hupd_eq]; exact .inl hrhs
          · exact hupd_wt _ (.inl hrhs)
    | right =>
      match hres with
      | .projSumRight (v := b) (τ₀ := τ₀) (.sub hr₀) hl₀ =>
        simp only [State.lookup, hl₀, Option.some.injEq] at hlook; subst hlook
        obtain ⟨v_root, hget_root, hcases⟩ := ih hroot hr₀ hl₀
        refine ⟨v_root, hget_root, Or.inr ⟨fun _ h => Hole.noConfusion h, ?_, fun rhs hrhs => ?_⟩⟩
        · rcases hcases with ⟨_, _, _, hEq, _⟩ | ⟨_, hnb, _⟩
          · subst hEq; rfl
          · exact hnb
        · simp only [translatePlaceUpdate]
          rcases hcases with ⟨_, _, _, hEq, hupd_eq⟩ | ⟨_, _, hupd_wt⟩
          · subst hEq; rw [hupd_eq]; exact .inr hrhs
          · exact hupd_wt _ (.inr hrhs)

/-! ### 4b. Symbolic Consistency, `BotExactHLLC`, `RvalStepHLLC`, and `EvalOp` / `EvalArgs` / `EvalRval` Typing -/

theorem mem_symEnv_iff {v : Val} {x : Var} {τ_s : HLLC.Ty} :
    (x, τ_s) ∈ v.symEnv ↔ ∃ σ τ, x = symVar σ ∧ τ_s = eraseTySharp τ ∧ v.containsSymWithTy σ τ = Bool.true := by
  induction v with
  | sym σ' τ' =>
    simp only [Val.symEnv, List.mem_singleton, Prod.mk.injEq, Val.containsSymWithTy,
      Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨σ', τ', rfl, rfl, rfl, rfl⟩
    · rintro ⟨σ, τ, rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.symEnv, List.mem_append, Val.containsSymWithTy, Bool.or_eq_true, ih₀, ih₁]
    constructor
    · rintro (⟨σ, τ, hx, hτ, h₁⟩ | ⟨σ, τ, hx, hτ, h₀⟩)
      · exact ⟨σ, τ, hx, hτ, Or.inr h₁⟩
      · exact ⟨σ, τ, hx, hτ, Or.inl h₀⟩
    · rintro ⟨σ, τ, hx, hτ, h₀ | h₁⟩
      · exact Or.inr ⟨σ, τ, hx, hτ, h₀⟩
      · exact Or.inl ⟨σ, τ, hx, hτ, h₁⟩
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | _ => simp [Val.symEnv, Val.containsSymWithTy]

theorem Val.exists_containsSymWithTy_of_containsSym {v : Val} {σ : SymId}
    (h : v.containsSym σ = Bool.true) : ∃ τ, v.containsSymWithTy σ τ = Bool.true := by
  induction v with
  | sym σ' τ' =>
    simp only [Val.containsSym, beq_iff_eq] at h
    subst h
    exact ⟨τ', by simp [Val.containsSymWithTy]⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · obtain ⟨τ, hτ⟩ := ih₀ h₀
      exact ⟨τ, by simp [Val.containsSymWithTy, hτ]⟩
    · obtain ⟨τ, hτ⟩ := ih₁ h₁
      exact ⟨τ, by simp [Val.containsSymWithTy, hτ]⟩
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih h
  | _ => simp [Val.containsSym] at h

theorem State.containsSym_of_containsSymWithTy {Ω : State} {σ : SymId} {τ : Ty}
    (h : Ω.containsSymWithTy σ τ) : Ω.containsSym σ := by
  rcases h with ⟨id, v, hid, hv⟩ | ⟨A, hA, v, hv, hs⟩
  · exact Or.inl ⟨id, v, hid, Val.containsSym_of_containsSymWithTy hv⟩
  · refine Or.inr ⟨A, hA, ?_⟩
    simp only [RegionAbs.containsSym, List.any_eq_true]
    exact ⟨v, hv, Val.containsSym_of_containsSymWithTy hs⟩

theorem State.exists_containsSymWithTy_of_containsSym {Ω : State} {σ : SymId}
    (h : Ω.containsSym σ) : ∃ τ, Ω.containsSymWithTy σ τ := by
  rcases h with ⟨id, v, hid, hs⟩ | ⟨A, hA, hs⟩
  · obtain ⟨τ, hτ⟩ := Val.exists_containsSymWithTy_of_containsSym hs
    exact ⟨τ, Or.inl ⟨id, v, hid, hτ⟩⟩
  · simp only [RegionAbs.containsSym, List.any_eq_true] at hs
    obtain ⟨v, hv, hsv⟩ := hs
    obtain ⟨τ, hτ⟩ := Val.exists_containsSymWithTy_of_containsSym hsv
    exact ⟨τ, Or.inr ⟨A, hA, v, hv, hτ⟩⟩

/-- Symbolic values inside `v` agree on erased HLLC types and do not conflict with `Ω`/`Γ`. -/
def Val.SymConsistentHLLC (Ω : State) (Γ : TyEnv) (v : Val) : Prop :=
  (∀ σ τ₁ τ₂, v.containsSymWithTy σ τ₁ = Bool.true → v.containsSymWithTy σ τ₂ = Bool.true →
    eraseTySharp τ₁ = eraseTySharp τ₂) ∧
  (∀ σ τ, v.containsSymWithTy σ τ = Bool.true →
    Ω.FreshSym σ ∨ TyEnv.lookup? Γ (symVar σ) = some (eraseTySharp τ))

theorem lookup?_append_of_mem_consistent {Δ Γ : TyEnv} {x : Var} {τ : HLLC.Ty}
    (hmem : (x, τ) ∈ Δ)
    (hcons : ∀ τ', (x, τ') ∈ Δ → τ' = τ) :
    TyEnv.lookup? (Δ ++ Γ) x = some τ := by
  induction Δ with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases hd with ⟨y, τ_y⟩
    by_cases hy : y = x
    · subst hy
      have hτ := hcons τ_y (.head _)
      subst hτ
      exact TyEnv.lookup?_cons_self _ _ _
    · simp only [List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, _⟩ | htl
      · exact False.elim (hy rfl)
      · simp only [List.cons_append, HLLC.TyEnv.lookup?_cons_ne hy]
        exact ih htl (fun τ' h => hcons τ' (.tail _ h))

theorem lookup?_symEnv_of_symConsistent {Ω : State} {Γ : TyEnv} {v : Val}
    (hcons : v.SymConsistentHLLC Ω Γ) {σ : SymId} {τ : Ty}
    (hsym : v.containsSymWithTy σ τ = Bool.true) :
    TyEnv.lookup? (v.symEnv ++ Γ) (symVar σ) = some (eraseTySharp τ) := by
  refine lookup?_append_of_mem_consistent
    (mem_symEnv_iff.mpr ⟨σ, τ, rfl, rfl, hsym⟩) (fun τ' hmem' => ?_)
  obtain ⟨σ', τ₂, heq_var, rfl, hsym₂⟩ := mem_symEnv_iff.mp hmem'
  have hσ := symVar_inj.mp heq_var
  subst hσ
  exact hcons.1 σ τ₂ τ hsym₂ hsym

theorem lookup?_append_of_forall_ne {Δ Γ : TyEnv} {x : Var}
    (hne : ∀ p ∈ Δ, p.1 ≠ x) :
    TyEnv.lookup? (Δ ++ Γ) x = TyEnv.lookup? Γ x := by
  induction Δ with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.cons_append, HLLC.TyEnv.lookup?_cons_ne (hne hd (.head _))]
    exact ih (fun p hp => hne p (.tail _ hp))

theorem EnvWellTypedWith.append_sub_symEnv {Ω : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank) {v : Val}
    (hcons : v.SymConsistentHLLC Ω Γ) {Δ : TyEnv}
    (hsub : ∀ p ∈ Δ, p ∈ v.symEnv) :
    EnvWellTypedWith Ω (Δ ++ Γ) L rank := by
  have hvar_is_sym : ∀ p ∈ Δ, ∃ σ, p.1 = symVar σ := by
    intro ⟨x, τ_s⟩ hp
    exact mem_symEnv_is_symVar (hsub (x, τ_s) hp)
  refine {
    env_wt := fun id u hget hbot => by
      rw [lookup?_append_of_forall_ne (fun p hp => by
        obtain ⟨σ, hσ⟩ := hvar_is_sym p hp
        rw [hσ]; exact fun h => identToHLLC_ne_symVar id σ h.symm)]
      exact hw.env_wt id u hget hbot
    sym_wt := fun σ τ hsym_Ω => ?_
    abs_wt := fun B hB => by
      rw [lookup?_append_of_forall_ne (fun p hp => by
        obtain ⟨σ', hσ'⟩ := hvar_is_sym p hp
        rw [hσ']; exact symVar_ne_backVar σ' B.absId)]
      exact hw.abs_wt B hB
    shr_wt := hw.shr_wt
    bor_wt := hw.bor_wt
  }
  by_cases hmem : ∃ τ_s, (symVar σ, τ_s) ∈ Δ
  · obtain ⟨τ_s, hmem_Δ⟩ := hmem
    obtain ⟨σ', τ', heq_v, rfl, hsym_v⟩ := mem_symEnv_iff.mp (hsub _ hmem_Δ)
    have hσ := symVar_inj.mp heq_v
    subst hσ
    have hnot_fresh : ¬ Ω.FreshSym σ := fun hf => hf (State.containsSym_of_containsSymWithTy hsym_Ω)
    have hΓ_eq : TyEnv.lookup? Γ (symVar σ) = some (eraseTySharp τ') := by
      rcases hcons.2 σ τ' hsym_v with hf | hlk
      · exact False.elim (hnot_fresh hf)
      · exact hlk
    have hτ_eq : eraseTySharp τ' = eraseTySharp τ := by
      have h1 := hw.sym_wt σ τ hsym_Ω
      rw [h1] at hΓ_eq
      injection hΓ_eq with hEq; exact hEq.symm
    rw [← hτ_eq]
    refine lookup?_append_of_mem_consistent hmem_Δ (fun τ'' hmem'' => ?_)
    obtain ⟨σ'', τ₂, heq₂, rfl, hsym₂⟩ := mem_symEnv_iff.mp (hsub _ hmem'')
    have hσ₂ := symVar_inj.mp heq₂
    subst hσ₂
    exact hcons.1 σ τ₂ τ' hsym₂ hsym_v
  · rw [lookup?_append_of_forall_ne (fun ⟨y, τ_y⟩ hp hy => by
      subst hy; exact hmem ⟨τ_y, hp⟩)]
    exact hw.sym_wt σ τ hsym_Ω

theorem hasType_bindValSyms_subenv {prog_hllc : HLLC.Prog} {Γ : TyEnv} {L : Loan → HLLC.Ty} {v : Val}
    {e k : HLLC.Expr} {τ : HLLC.Ty}
    (he : ∀ Δ : TyEnv, (∀ p ∈ Δ, p ∈ v.symEnv) →
      HasType prog_hllc (Δ ++ Γ) e (valHLLCTy L v))
    (hk : HasType prog_hllc (v.symEnv ++ Γ) k τ) :
    HasType prog_hllc Γ (bindValSyms v e k) τ := by
  induction v generalizing Γ e k with
  | sym σ τ_s =>
    exact .letIn (he [] (fun _ h => nomatch h)) hk
  | pair v₀ v₁ ih₀ ih₁ =>
    dsimp [bindValSyms, valHLLCTy] at he ⊢
    simp only [Val.symEnv, List.append_assoc] at hk
    have hk₁ : HasType prog_hllc (v₀.symEnv ++ Γ) (bindValSyms v₁ (.snd e) k) τ := by
      refine ih₁ (fun Δ₁ hΔ₁ => ?_) hk
      rw [← List.append_assoc]
      refine .snd (he (Δ₁ ++ v₀.symEnv) (fun p hp => ?_))
      simp only [Val.symEnv, List.mem_append] at hp ⊢
      exact hp.imp (hΔ₁ p) (fun h => h)
    refine ih₀ (fun Δ₀ hΔ₀ => .fst (he Δ₀ (fun p hp => ?_))) hk₁
    simp only [Val.symEnv, List.mem_append]
    exact Or.inr (hΔ₀ p hp)
  | left v τ₁ ih =>
    dsimp [bindValSyms, valHLLCTy] at he ⊢
    refine ih (fun Δ hΔ => ?_) hk
    exact .matchSum (he Δ hΔ) (.var (TyEnv.lookup?_cons_self _ _ _)) .panic
  | right v τ₀ ih =>
    dsimp [bindValSyms, valHLLCTy] at he ⊢
    refine ih (fun Δ hΔ => ?_) hk
    exact .matchSum (he Δ hΔ) .panic (.var (TyEnv.lookup?_cons_self _ _ _))
  | borrowMut _ _ ih => exact ih he hk
  | loanShr _ _ ih => exact ih he hk
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact hk

private def valContainsBot : Val → Bool
  | .bot _ => Bool.true
  | .pair v₀ v₁ => valContainsBot v₀ || valContainsBot v₁
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => valContainsBot v
  | _ => Bool.false

private theorem valContainsBot_false_of_canTakeMutBor {v : Val} (h : v.canTakeMutBor = Bool.true) :
    valContainsBot v = Bool.false := by
  induction v <;> simp_all [Val.canTakeMutBor, valContainsBot]

private theorem valContainsBot_false_of_canTakeImmBor {v : Val} (h : v.canTakeImmBor = Bool.true) :
    valContainsBot v = Bool.false := by
  induction v <;> simp_all [Val.canTakeImmBor, valContainsBot]

private theorem isBot_false_of_valContainsBot_false {v : Val} (h : valContainsBot v = Bool.false) :
    v.isBot = Bool.false := by
  cases v <;> simp_all [valContainsBot, Val.isBot]

theorem ValReplaced.eq_of_eq {v ro rn : Val} {b : Bool}
    (hr : ValReplaced v v b ro rn) : rn = ro := by
  induction hr with
  | here => rfl
  | fst _ ih | snd _ ih | left _ ih | right _ ih | borrowMut _ ih | loanShr _ ih => rw [ih]

theorem Hole.uniqueAbsIn_of_not_insideAbs {Ω : State} {h : Hole}
    (hna : h.insideAbs = Bool.false) : h.UniqueAbsIn Ω := by
  induction h with
  | id _ => trivial
  | abs _ _ => simp [Hole.insideAbs] at hna
  | step h₀ _ ih => exact ih hna

theorem State.lookup_of_update_self {Ω Ω' : State} {h : Hole} {v_old w_new : Val}
    (hna : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some v_old)
    (hupd : Ω.update h w_new = some Ω') :
    Ω'.lookup h = some w_new := by
  induction h generalizing v_old w_new Ω' with
  | id id =>
    simp only [State.lookup] at hlook
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    simp [State.lookup]
  | abs _ _ => simp [Hole.insideAbs] at hna
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hna
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · split at hlook <;> try contradiction
      rename_i a b hp; rw [hp] at hupd
      simp [State.lookup, ih hna hp hupd]
    · split at hlook <;> try contradiction
      rename_i a b hp; rw [hp] at hupd
      simp [State.lookup, ih hna hp hupd]
    · split at hlook <;> try contradiction
      rename_i a τ₁ hp; rw [hp] at hupd
      simp [State.lookup, ih hna hp hupd]
    · split at hlook <;> try contradiction
      rename_i a τ₀ hp; rw [hp] at hupd
      simp [State.lookup, ih hna hp hupd]
    · split at hlook <;> try contradiction
      rename_i ℓ a hp; rw [hp] at hupd
      simp [State.lookup, ih hna hp hupd]
    · split at hlook <;> try contradiction
      rename_i ℓ a hp; rw [hp] at hupd
      simp [State.lookup, ih hna hp hupd]

/-- Value-level `.bot` refinement caused by `EvalOp.move`. -/
inductive Val.BotExactHLLC : Val → Val → Prop where
  | refl (v : Val) : Val.BotExactHLLC v v
  | bot (v : Val) (τ : Ty) (hnb : valContainsBot v = Bool.false) (hsize : v.sizeof = τ.sizeof) :
      Val.BotExactHLLC v (.bot τ)
  | pair {a₀ a₁ b₀ b₁ : Val} (h₀ : Val.BotExactHLLC a₀ a₁) (h₁ : Val.BotExactHLLC b₀ b₁) :
      Val.BotExactHLLC (.pair a₀ b₀) (.pair a₁ b₁)
  | left {a₀ a₁ : Val} (τ₁ : Ty) (h : Val.BotExactHLLC a₀ a₁) :
      Val.BotExactHLLC (.left a₀ τ₁) (.left a₁ τ₁)
  | right {a₀ a₁ : Val} (τ₀ : Ty) (h : Val.BotExactHLLC a₀ a₁) :
      Val.BotExactHLLC (.right a₀ τ₀) (.right a₁ τ₀)
  | borrowMut (ℓ : Loan) {a₀ a₁ : Val} (h : Val.BotExactHLLC a₀ a₁) :
      Val.BotExactHLLC (.borrowMut ℓ a₀) (.borrowMut ℓ a₁)
  | loanShr (ℓ : Loan) {a₀ a₁ : Val} (h : Val.BotExactHLLC a₀ a₁) :
      Val.BotExactHLLC (.loanShr ℓ a₀) (.loanShr ℓ a₁)

theorem Val.BotExactHLLC.eq_of_not_bot {u₀ u₁ : Val} (h : Val.BotExactHLLC u₀ u₁)
    (hnb : valContainsBot u₁ = Bool.false) : u₀ = u₁ := by
  induction h with
  | refl => rfl
  | bot _ _ _ _ => simp [valContainsBot] at hnb
  | pair _ _ ih₀ ih₁ =>
    simp only [valContainsBot, Bool.or_eq_false_iff] at hnb
    rw [ih₀ hnb.1, ih₁ hnb.2]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [valContainsBot] at hnb
    rw [ih hnb]

theorem Val.BotExactHLLC.trans {u₀ u₁ u₂ : Val}
    (h₀₁ : Val.BotExactHLLC u₀ u₁) (h₁₂ : Val.BotExactHLLC u₁ u₂) :
    Val.BotExactHLLC u₀ u₂ := by
  induction h₁₂ generalizing u₀ with
  | refl => exact h₀₁
  | @bot v₁ τ hnb₁ hsize₁ =>
    have hEq := h₀₁.eq_of_not_bot hnb₁
    subst hEq
    exact .bot _ τ hnb₁ hsize₁
  | pair _ _ ih₀ ih₁ =>
    cases h₀₁ with
    | refl => exact .pair (ih₀ (.refl _)) (ih₁ (.refl _))
    | pair ha hb => exact .pair (ih₀ ha) (ih₁ hb)
  | left τ₁ _ ih =>
    cases h₀₁ with
    | refl => exact .left τ₁ (ih (.refl _))
    | left _ ha => exact .left τ₁ (ih ha)
  | right τ₀ _ ih =>
    cases h₀₁ with
    | refl => exact .right τ₀ (ih (.refl _))
    | right _ ha => exact .right τ₀ (ih ha)
  | borrowMut ℓ _ ih =>
    cases h₀₁ with
    | refl => exact .borrowMut ℓ (ih (.refl _))
    | borrowMut _ ha => exact .borrowMut ℓ (ih ha)
  | loanShr ℓ _ ih =>
    cases h₀₁ with
    | refl => exact .loanShr ℓ (ih (.refl _))
    | loanShr _ ha => exact .loanShr ℓ (ih ha)

theorem Val.BotExactHLLC.sizeof_eq {u₀ u₁ : Val} (h : Val.BotExactHLLC u₀ u₁) :
    u₀.sizeof = u₁.sizeof := by
  induction h with
  | refl => rfl
  | bot _ _ _ hsize => exact hsize
  | pair _ _ ih₀ ih₁ => simp [Val.sizeof, ih₀, ih₁]
  | left _ _ ih | right _ _ ih => simp [Val.sizeof, ih]
  | borrowMut _ _ _ => rfl
  | loanShr _ _ ih => exact ih

theorem Val.BotExactHLLC.of_valReplaced {v_old w_new ro rn : Val} {b : Bool}
    (hstep : Val.BotExactHLLC v_old w_new) (hr : ValReplaced v_old w_new b ro rn) :
    Val.BotExactHLLC ro rn := by
  induction hr with
  | here => exact hstep
  | fst _ ih => exact .pair ih (.refl _)
  | snd _ ih => exact .pair (.refl _) ih
  | left _ ih => exact .left _ ih
  | right _ ih => exact .right _ ih
  | borrowMut _ ih => exact .borrowMut _ ih
  | loanShr _ ih => exact .loanShr _ ih

/-- State-level `.bot` refinement across `EvalOp` / `EvalArgs`. -/
def State.BotExactHLLC (Ω₀ Ω₁ : State) : Prop :=
  Ω₀.abs = Ω₁.abs ∧
  ∀ id, (Ω₀ id = none ∧ Ω₁ id = none) ∨
    ∃ u₀ u₁, Ω₀ id = some u₀ ∧ Ω₁ id = some u₁ ∧ Val.BotExactHLLC u₀ u₁

theorem State.BotExactHLLC.refl (Ω : State) : State.BotExactHLLC Ω Ω :=
  ⟨rfl, fun id => by
    cases h : Ω id with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some u => exact Or.inr ⟨u, u, rfl, rfl, .refl u⟩⟩

theorem State.BotExactHLLC.trans {Ω₀ Ω₁ Ω₂ : State}
    (h₀₁ : State.BotExactHLLC Ω₀ Ω₁) (h₁₂ : State.BotExactHLLC Ω₁ Ω₂) :
    State.BotExactHLLC Ω₀ Ω₂ := by
  refine ⟨h₀₁.1.trans h₁₂.1, fun id => ?_⟩
  rcases h₀₁.2 id with ⟨hn₀, hn₁⟩ | ⟨u₀, u₁, hg₀, hg₁, hb₀₁⟩ <;>
    rcases h₁₂.2 id with ⟨hm₁, hm₂⟩ | ⟨w₁, u₂, hk₁, hg₂, hb₁₂⟩
  · exact Or.inl ⟨hn₀, hm₂⟩
  · rw [hn₁] at hk₁; cases hk₁
  · rw [hg₁] at hm₁; cases hm₁
  · rw [hg₁] at hk₁; injection hk₁ with hEq; subst hEq
    exact Or.inr ⟨u₀, u₂, hg₀, hg₂, hb₀₁.trans hb₁₂⟩

theorem State.BotExactHLLC.lookup_back {Ω₀ Ω₁ : State} (hbe : State.BotExactHLLC Ω₀ Ω₁)
    {h : Hole} {u₁ : Val} (hlook : Ω₁.lookup h = some u₁) :
    ∃ u₀, Ω₀.lookup h = some u₀ ∧ Val.BotExactHLLC u₀ u₁ := by
  induction h generalizing u₁ with
  | id id =>
    rcases hbe.2 id with ⟨_, hn₁⟩ | ⟨u₀, w₁, hg₀, hg₁, hb⟩
    · rw [State.lookup, hn₁] at hlook; cases hlook
    · rw [State.lookup, hg₁] at hlook; injection hlook with hEq; subst hEq
      exact ⟨u₀, hg₀, hb⟩
  | abs absId idx =>
    refine ⟨u₁, ?_, .refl u₁⟩
    simpa [State.lookup, State.findAbs?, hbe.1] using hlook
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i a₁ b₁ hp₁; injection hlook with hEq; subst hEq
      obtain ⟨w₀, hl₀, hbw⟩ := ih hp₁
      cases hbw with
      | refl => exact ⟨_, by simp [State.lookup, hl₀], .refl _⟩
      | pair ha _ => exact ⟨_, by simp [State.lookup, hl₀], ha⟩
    · split at hlook <;> try contradiction
      rename_i a₁ b₁ hp₁; injection hlook with hEq; subst hEq
      obtain ⟨w₀, hl₀, hbw⟩ := ih hp₁
      cases hbw with
      | refl => exact ⟨_, by simp [State.lookup, hl₀], .refl _⟩
      | pair _ hb => exact ⟨_, by simp [State.lookup, hl₀], hb⟩
    · split at hlook <;> try contradiction
      rename_i a₁ τ₁ hp₁; injection hlook with hEq; subst hEq
      obtain ⟨w₀, hl₀, hbw⟩ := ih hp₁
      cases hbw with
      | refl => exact ⟨_, by simp [State.lookup, hl₀], .refl _⟩
      | left _ ha => exact ⟨_, by simp [State.lookup, hl₀], ha⟩
    · split at hlook <;> try contradiction
      rename_i a₁ τ₀ hp₁; injection hlook with hEq; subst hEq
      obtain ⟨w₀, hl₀, hbw⟩ := ih hp₁
      cases hbw with
      | refl => exact ⟨_, by simp [State.lookup, hl₀], .refl _⟩
      | right _ ha => exact ⟨_, by simp [State.lookup, hl₀], ha⟩
    · split at hlook <;> try contradiction
      rename_i ℓ a₁ hp₁; injection hlook with hEq; subst hEq
      obtain ⟨w₀, hl₀, hbw⟩ := ih hp₁
      cases hbw with
      | refl => exact ⟨_, by simp [State.lookup, hl₀], .refl _⟩
      | borrowMut _ ha => exact ⟨_, by simp [State.lookup, hl₀], ha⟩
    · split at hlook <;> try contradiction
      rename_i ℓ a₁ hp₁; injection hlook with hEq; subst hEq
      obtain ⟨w₀, hl₀, hbw⟩ := ih hp₁
      cases hbw with
      | refl => exact ⟨_, by simp [State.lookup, hl₀], .refl _⟩
      | loanShr _ ha => exact ⟨_, by simp [State.lookup, hl₀], ha⟩

theorem State.BotExactHLLC.lookup_forward_hasBot {Ω₁ Ω₂ : State} (hbe : State.BotExactHLLC Ω₁ Ω₂)
    {h : Hole} {u₁ : Val} (hlook : Ω₁.lookup h = some u₁) (hbot : valContainsBot u₁ = Bool.true) :
    ∃ u₂, Ω₂.lookup h = some u₂ ∧ Val.BotExactHLLC u₁ u₂ := by
  induction h generalizing u₁ with
  | id id =>
    rcases hbe.2 id with ⟨hn₁, _⟩ | ⟨w₁, u₂, hg₁, hg₂, hb⟩
    · rw [State.lookup, hn₁] at hlook; cases hlook
    · rw [State.lookup, hg₁] at hlook; injection hlook with hEq; subst hEq
      exact ⟨u₂, hg₂, hb⟩
  | abs absId idx =>
    refine ⟨u₁, ?_, .refl u₁⟩
    simpa [State.lookup, State.findAbs?, ← hbe.1] using hlook
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i a₁ b₁ hp₁; injection hlook with hEq; subst hEq
      obtain ⟨w₂, hl₂, hbw⟩ := ih hp₁ (by simp [valContainsBot, hbot])
      cases hbw with
      | refl => exact ⟨_, by simp [State.lookup, hl₂], .refl _⟩
      | bot _ _ hnb _ => simp [valContainsBot, hbot] at hnb
      | pair ha _ => exact ⟨_, by simp [State.lookup, hl₂], ha⟩
    · split at hlook <;> try contradiction
      rename_i a₁ b₁ hp₁; injection hlook with hEq; subst hEq
      obtain ⟨w₂, hl₂, hbw⟩ := ih hp₁ (by simp [valContainsBot, hbot])
      cases hbw with
      | refl => exact ⟨_, by simp [State.lookup, hl₂], .refl _⟩
      | bot _ _ hnb _ => simp [valContainsBot, hbot] at hnb
      | pair _ hb => exact ⟨_, by simp [State.lookup, hl₂], hb⟩
    · split at hlook <;> try contradiction
      rename_i a₁ τ₁ hp₁; injection hlook with hEq; subst hEq
      obtain ⟨w₂, hl₂, hbw⟩ := ih hp₁ (by simp [valContainsBot, hbot])
      cases hbw with
      | refl => exact ⟨_, by simp [State.lookup, hl₂], .refl _⟩
      | bot _ _ hnb _ => simp [valContainsBot, hbot] at hnb
      | left _ ha => exact ⟨_, by simp [State.lookup, hl₂], ha⟩
    · split at hlook <;> try contradiction
      rename_i a₁ τ₀ hp₁; injection hlook with hEq; subst hEq
      obtain ⟨w₂, hl₂, hbw⟩ := ih hp₁ (by simp [valContainsBot, hbot])
      cases hbw with
      | refl => exact ⟨_, by simp [State.lookup, hl₂], .refl _⟩
      | bot _ _ hnb _ => simp [valContainsBot, hbot] at hnb
      | right _ ha => exact ⟨_, by simp [State.lookup, hl₂], ha⟩
    · split at hlook <;> try contradiction
      rename_i ℓ a₁ hp₁; injection hlook with hEq; subst hEq
      obtain ⟨w₂, hl₂, hbw⟩ := ih hp₁ (by simp [valContainsBot, hbot])
      cases hbw with
      | refl => exact ⟨_, by simp [State.lookup, hl₂], .refl _⟩
      | bot _ _ hnb _ => simp [valContainsBot, hbot] at hnb
      | borrowMut _ ha => exact ⟨_, by simp [State.lookup, hl₂], ha⟩
    · split at hlook <;> try contradiction
      rename_i ℓ a₁ hp₁; injection hlook with hEq; subst hEq
      obtain ⟨w₂, hl₂, hbw⟩ := ih hp₁ (by simp [valContainsBot, hbot])
      cases hbw with
      | refl => exact ⟨_, by simp [State.lookup, hl₂], .refl _⟩
      | bot _ _ hnb _ => simp [valContainsBot, hbot] at hnb
      | loanShr _ ha => exact ⟨_, by simp [State.lookup, hl₂], ha⟩

theorem State.BotExactHLLC.lookup_bot_forward {Ω₁ Ω₂ : State} (hbe : State.BotExactHLLC Ω₁ Ω₂)
    {h : Hole} {τ : Ty} (hlook : Ω₁.lookup h = some (.bot τ)) :
    Ω₂.lookup h = some (.bot τ) := by
  obtain ⟨u₂, hl₂, hb⟩ := hbe.lookup_forward_hasBot hlook rfl
  cases hb with
  | refl => exact hl₂
  | bot _ _ hnb _ => simp [valContainsBot] at hnb

mutual
theorem State.BotExactHLLC.resolvePlace_back {Ω₀ Ω₁ : State} (hbe : State.BotExactHLLC Ω₀ Ω₁)
    {k : Cap} {p : Place} {h : Hole} (hres : ResolvePlace Ω₁ k p h) :
    ResolvePlace Ω₀ k p h := by
  match hres with
  | .base (x := x) hdom =>
    apply ResolvePlace.base
    simp only [State.inDom, Option.isSome_iff_exists] at hdom ⊢
    obtain ⟨v₁, hv₁⟩ := hdom
    obtain ⟨v₀, hv₀, _⟩ := hbe.lookup_back (h := .id (.var x)) hv₁
    exact ⟨v₀, hv₀⟩
  | .projPairFst hp₁ hl₁ =>
    obtain ⟨w₀, hl₀, hbw⟩ := hbe.lookup_back hl₁
    cases hbw with
    | refl => exact .projPairFst (hbe.resolvePlaceIn_back hp₁) hl₀
    | pair _ _ => exact .projPairFst (hbe.resolvePlaceIn_back hp₁) hl₀
  | .projPairSnd hp₁ hl₁ hfst =>
    obtain ⟨w₀, hl₀, hbw⟩ := hbe.lookup_back hl₁
    cases hbw with
    | refl => exact .projPairSnd (hbe.resolvePlaceIn_back hp₁) hl₀ hfst
    | pair ha _ => exact .projPairSnd (hbe.resolvePlaceIn_back hp₁) hl₀ (ha.sizeof_eq.trans hfst)
  | .projSumLeft hp₁ hl₁ =>
    obtain ⟨w₀, hl₀, hbw⟩ := hbe.lookup_back hl₁
    cases hbw with
    | refl => exact .projSumLeft (hbe.resolvePlaceIn_back hp₁) hl₀
    | left _ _ => exact .projSumLeft (hbe.resolvePlaceIn_back hp₁) hl₀
  | .projSumRight hp₁ hl₁ =>
    obtain ⟨w₀, hl₀, hbw⟩ := hbe.lookup_back hl₁
    cases hbw with
    | refl => exact .projSumRight (hbe.resolvePlaceIn_back hp₁) hl₀
    | right _ _ => exact .projSumRight (hbe.resolvePlaceIn_back hp₁) hl₀
  | .derefMutBorrow hk hp₁ hl₁ =>
    obtain ⟨w₀, hl₀, hbw⟩ := hbe.lookup_back hl₁
    cases hbw with
    | refl => exact .derefMutBorrow hk (hbe.resolvePlaceIn_back hp₁) hl₀
    | borrowMut _ _ => exact .derefMutBorrow hk (hbe.resolvePlaceIn_back hp₁) hl₀
  | .derefSharedBorrow hp₁ hl₁ hloan₁ =>
    obtain ⟨b₀, hb₀, hbb⟩ := hbe.lookup_back hl₁
    have hb_eq := hbb.eq_of_not_bot rfl
    subst hb_eq
    obtain ⟨l₀, hl_loan₀, hbl⟩ := hbe.lookup_back hloan₁
    cases hbl with
    | refl => exact .derefSharedBorrow (hbe.resolvePlaceIn_back hp₁) hb₀ hl_loan₀
    | loanShr _ _ => exact .derefSharedBorrow (hbe.resolvePlaceIn_back hp₁) hb₀ hl_loan₀

theorem State.BotExactHLLC.resolvePlaceIn_back {Ω₀ Ω₁ : State} (hbe : State.BotExactHLLC Ω₀ Ω₁)
    {k : Cap} {p : Place} {h : Hole} (hin : ResolvePlaceIn Ω₁ k p h) :
    ResolvePlaceIn Ω₀ k p h := by
  match hin with
  | .sub hp => exact .sub (hbe.resolvePlace_back hp)
  | .sharedLoan hp₁ hl₁ =>
    obtain ⟨l₀, hl₀, hbl⟩ := hbe.lookup_back hl₁
    cases hbl with
    | refl => exact .sharedLoan (hbe.resolvePlaceIn_back hp₁) hl₀
    | loanShr _ _ => exact .sharedLoan (hbe.resolvePlaceIn_back hp₁) hl₀
end

/-- Value-level step across `EvalRval` (`move`, `mutBorrow`, `sharedBorrow`, `reservedBorrow`). -/
inductive Val.RvalStepHLLC (L : Loan → HLLC.Ty) : Val → Val → Prop where
  | refl (v : Val) : Val.RvalStepHLLC L v v
  | bot (v : Val) (τ : Ty) (hnb : v.isBot = Bool.false) (hsize : v.sizeof = τ.sizeof)
      (hty : valHLLCTy L v = eraseTySharp τ) :
      Val.RvalStepHLLC L v (.bot τ)
  | loanMut (v : Val) (ℓ : Loan) (τ : Ty) (hnb : v.isBot = Bool.false) (hsize : v.sizeof = τ.sizeof)
      (hty : valHLLCTy L v = eraseTySharp τ) :
      Val.RvalStepHLLC L v (.loanMut ℓ τ)
  | wrapShr (v : Val) (ℓ : Loan) (hnb : v.isBot = Bool.false) :
      Val.RvalStepHLLC L v (.loanShr ℓ v)
  | pair {a₀ a₁ b₀ b₁ : Val} (h₀ : Val.RvalStepHLLC L a₀ a₁) (h₁ : Val.RvalStepHLLC L b₀ b₁) :
      Val.RvalStepHLLC L (.pair a₀ b₀) (.pair a₁ b₁)
  | left {a₀ a₁ : Val} (τ₁ : Ty) (h : Val.RvalStepHLLC L a₀ a₁) :
      Val.RvalStepHLLC L (.left a₀ τ₁) (.left a₁ τ₁)
  | right {a₀ a₁ : Val} (τ₀ : Ty) (h : Val.RvalStepHLLC L a₀ a₁) :
      Val.RvalStepHLLC L (.right a₀ τ₀) (.right a₁ τ₀)
  | borrowMut (ℓ : Loan) {a₀ a₁ : Val} (h : Val.RvalStepHLLC L a₀ a₁) :
      Val.RvalStepHLLC L (.borrowMut ℓ a₀) (.borrowMut ℓ a₁)
  | loanShr (ℓ : Loan) {a₀ a₁ : Val} (h : Val.RvalStepHLLC L a₀ a₁) :
      Val.RvalStepHLLC L (.loanShr ℓ a₀) (.loanShr ℓ a₁)

theorem Val.RvalStepHLLC.sizeof_eq {L : Loan → HLLC.Ty} {u₀ u₁ : Val}
    (h : Val.RvalStepHLLC L u₀ u₁) : u₀.sizeof = u₁.sizeof := by
  induction h with
  | refl => rfl
  | bot _ _ _ hsize _ | loanMut _ _ _ _ hsize _ => exact hsize
  | wrapShr _ _ _ => rfl
  | pair _ _ ih₀ ih₁ => simp [Val.sizeof, ih₀, ih₁]
  | left _ _ ih | right _ _ ih => simp [Val.sizeof, ih]
  | borrowMut _ _ _ => rfl
  | loanShr _ _ ih => exact ih

theorem Val.RvalStepHLLC.isBot_false {L : Loan → HLLC.Ty} {u₀ u₁ : Val}
    (h : Val.RvalStepHLLC L u₀ u₁) (hnb : u₁.isBot = Bool.false) : u₀.isBot = Bool.false := by
  cases h with
  | refl => exact hnb
  | bot _ _ h₀ _ _ | loanMut _ _ _ h₀ _ _ | wrapShr _ _ h₀ => exact h₀
  | pair _ _ | left _ _ | right _ _ | borrowMut _ _ | loanShr _ _ => rfl

theorem Val.RvalStepHLLC.valHLLCTy_eq {L : Loan → HLLC.Ty} {u₀ u₁ : Val}
    (h : Val.RvalStepHLLC L u₀ u₁) : valHLLCTy L u₀ = valHLLCTy L u₁ := by
  induction h with
  | refl => rfl
  | bot _ _ _ _ hty | loanMut _ _ _ _ _ hty => exact hty
  | wrapShr _ _ _ => rfl
  | pair _ _ ih₀ ih₁ => simp [valHLLCTy, ih₀, ih₁]
  | left _ _ ih | right _ _ ih => simp [valHLLCTy, ih]
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih

theorem Val.RvalStepHLLC.of_valReplaced {L : Loan → HLLC.Ty} {v_old w_new ro rn : Val} {b : Bool}
    (hstep : Val.RvalStepHLLC L v_old w_new) (hr : ValReplaced v_old w_new b ro rn) :
    Val.RvalStepHLLC L ro rn := by
  induction hr with
  | here => exact hstep
  | fst _ ih => exact .pair ih (.refl _)
  | snd _ ih => exact .pair (.refl _) ih
  | left _ ih => exact .left _ ih
  | right _ ih => exact .right _ ih
  | borrowMut _ ih => exact .borrowMut _ ih
  | loanShr _ ih => exact .loanShr _ ih

theorem Val.RvalStepHLLC.congr_L {L L' : Loan → HLLC.Ty} {u₀ u₁ : Val}
    (h : Val.RvalStepHLLC L u₀ u₁)
    (hL : ∀ ℓ, u₀.containsBorrowShrRes ℓ = Bool.true → L' ℓ = L ℓ) :
    Val.RvalStepHLLC L' u₀ u₁ := by
  induction h with
  | refl v => exact .refl v
  | bot v τ hnb hsize hty =>
    exact .bot v τ hnb hsize ((Val.valHLLCTy_congr hL).trans hty)
  | loanMut v ℓ τ hnb hsize hty =>
    exact .loanMut v ℓ τ hnb hsize ((Val.valHLLCTy_congr hL).trans hty)
  | wrapShr v ℓ hnb => exact .wrapShr v ℓ hnb
  | pair _ _ ih₀ ih₁ =>
    exact .pair
      (ih₀ (fun ℓ hℓ => hL ℓ (by simp [Val.containsBorrowShrRes, hℓ])))
      (ih₁ (fun ℓ hℓ => hL ℓ (by simp [Val.containsBorrowShrRes, hℓ])))
  | left τ₁ _ ih => exact .left τ₁ (ih hL)
  | right τ₀ _ ih => exact .right τ₀ (ih hL)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih hL)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih hL)

/-- Environment-level `RvalStepHLLC` (ignores `Ω.abs`, so also holds across `pushAbsList`). -/
def State.RvalStepHLLC (L : Loan → HLLC.Ty) (Ω₀ Ω₁ : State) : Prop :=
  ∀ id, (Ω₀ id = none ∧ Ω₁ id = none) ∨
    ∃ u₀ u₁, Ω₀ id = some u₀ ∧ Ω₁ id = some u₁ ∧ Val.RvalStepHLLC L u₀ u₁

theorem State.RvalStepHLLC.refl (L : Loan → HLLC.Ty) (Ω : State) : State.RvalStepHLLC L Ω Ω :=
  fun id => by
    cases h : Ω id with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some u => exact Or.inr ⟨u, u, rfl, rfl, .refl u⟩

theorem State.RvalStepHLLC.lookup_env_back {L : Loan → HLLC.Ty} {Ω₀ Ω₁ : State}
    (hrs : State.RvalStepHLLC L Ω₀ Ω₁) {h : Hole} {u₁ : Val}
    (hna : h.insideAbs = Bool.false) (hns : h.insideSharedValue = Bool.false)
    (hlook : Ω₁.lookup h = some u₁) :
    ∃ u₀, Ω₀.lookup h = some u₀ ∧ Val.RvalStepHLLC L u₀ u₁ := by
  induction h generalizing u₁ with
  | id id =>
    rcases hrs id with ⟨_, hn₁⟩ | ⟨u₀, w₁, hg₀, hg₁, hr⟩
    · rw [State.lookup, hn₁] at hlook; cases hlook
    · rw [State.lookup, hg₁] at hlook; injection hlook with hEq; subst hEq
      exact ⟨u₀, hg₀, hr⟩
  | abs _ _ => simp [Hole.insideAbs] at hna
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hna
    cases δ <;> simp only [State.lookup] at hlook
    · simp only [Hole.insideSharedValue, ValStep.isShared, Bool.false_or] at hns
      split at hlook <;> try contradiction
      rename_i a₁ b₁ hp₁; injection hlook with hEq; subst hEq
      obtain ⟨w₀, hl₀, hrw⟩ := ih hna hns hp₁
      cases hrw with
      | refl => exact ⟨_, by simp [State.lookup, hl₀], .refl _⟩
      | pair ha _ => exact ⟨_, by simp [State.lookup, hl₀], ha⟩
    · simp only [Hole.insideSharedValue, ValStep.isShared, Bool.false_or] at hns
      split at hlook <;> try contradiction
      rename_i a₁ b₁ hp₁; injection hlook with hEq; subst hEq
      obtain ⟨w₀, hl₀, hrw⟩ := ih hna hns hp₁
      cases hrw with
      | refl => exact ⟨_, by simp [State.lookup, hl₀], .refl _⟩
      | pair _ hb => exact ⟨_, by simp [State.lookup, hl₀], hb⟩
    · simp only [Hole.insideSharedValue, ValStep.isShared, Bool.false_or] at hns
      split at hlook <;> try contradiction
      rename_i a₁ τ₁ hp₁; injection hlook with hEq; subst hEq
      obtain ⟨w₀, hl₀, hrw⟩ := ih hna hns hp₁
      cases hrw with
      | refl => exact ⟨_, by simp [State.lookup, hl₀], .refl _⟩
      | left _ ha => exact ⟨_, by simp [State.lookup, hl₀], ha⟩
    · simp only [Hole.insideSharedValue, ValStep.isShared, Bool.false_or] at hns
      split at hlook <;> try contradiction
      rename_i a₁ τ₀ hp₁; injection hlook with hEq; subst hEq
      obtain ⟨w₀, hl₀, hrw⟩ := ih hna hns hp₁
      cases hrw with
      | refl => exact ⟨_, by simp [State.lookup, hl₀], .refl _⟩
      | right _ ha => exact ⟨_, by simp [State.lookup, hl₀], ha⟩
    · simp only [Hole.insideSharedValue, ValStep.isShared, Bool.false_or] at hns
      split at hlook <;> try contradiction
      rename_i ℓ a₁ hp₁; injection hlook with hEq; subst hEq
      obtain ⟨w₀, hl₀, hrw⟩ := ih hna hns hp₁
      cases hrw with
      | refl => exact ⟨_, by simp [State.lookup, hl₀], .refl _⟩
      | borrowMut _ ha => exact ⟨_, by simp [State.lookup, hl₀], ha⟩
    · simp [Hole.insideSharedValue, ValStep.isShared] at hns

theorem State.RvalStepHLLC.resolvePlace_mut_back {L : Loan → HLLC.Ty} {Ω₀ Ω₁ : State}
    (hrs : State.RvalStepHLLC L Ω₀ Ω₁) {p : Place} {h : Hole}
    (hres : ResolvePlace Ω₁ .mut p h) :
    ResolvePlace Ω₀ .mut p h := by
  induction p generalizing h with
  | var x τ =>
    cases hres with
    | base hdom =>
      apply ResolvePlace.base
      simp only [State.inDom, Option.isSome_iff_exists] at hdom ⊢
      obtain ⟨v₁, hv₁⟩ := hdom
      rcases hrs (.var x) with ⟨_, hn₁⟩ | ⟨u₀, _, hg₀, _, _⟩
      · rw [hn₁] at hv₁; cases hv₁
      · exact ⟨u₀, hg₀⟩
  | deref p₀ ih =>
    match hres with
    | .derefMutBorrow hk (.sub hr₁) hl₁ =>
      obtain ⟨_, hna, hns, _⟩ := resolvePlace_mut_props hr₁
      obtain ⟨w₀, hl₀, hrw⟩ := hrs.lookup_env_back hna hns hl₁
      cases hrw with
      | refl => exact .derefMutBorrow hk (.sub (ih hr₁)) hl₀
      | borrowMut _ _ => exact .derefMutBorrow hk (.sub (ih hr₁)) hl₀
  | proj p₀ f ih =>
    cases f with
    | fst =>
      match hres with
      | .projPairFst (.sub hr₁) hl₁ =>
        obtain ⟨_, hna, hns, _⟩ := resolvePlace_mut_props hr₁
        obtain ⟨w₀, hl₀, hrw⟩ := hrs.lookup_env_back hna hns hl₁
        cases hrw with
        | refl => exact .projPairFst (.sub (ih hr₁)) hl₀
        | pair _ _ => exact .projPairFst (.sub (ih hr₁)) hl₀
    | snd =>
      match hres with
      | .projPairSnd (.sub hr₁) hl₁ hfst =>
        obtain ⟨_, hna, hns, _⟩ := resolvePlace_mut_props hr₁
        obtain ⟨w₀, hl₀, hrw⟩ := hrs.lookup_env_back hna hns hl₁
        cases hrw with
        | refl => exact .projPairSnd (.sub (ih hr₁)) hl₀ hfst
        | pair ha _ => exact .projPairSnd (.sub (ih hr₁)) hl₀ (ha.sizeof_eq.trans hfst)
    | left =>
      match hres with
      | .projSumLeft (.sub hr₁) hl₁ =>
        obtain ⟨_, hna, hns, _⟩ := resolvePlace_mut_props hr₁
        obtain ⟨w₀, hl₀, hrw⟩ := hrs.lookup_env_back hna hns hl₁
        cases hrw with
        | refl => exact .projSumLeft (.sub (ih hr₁)) hl₀
        | left _ _ => exact .projSumLeft (.sub (ih hr₁)) hl₀
    | right =>
      match hres with
      | .projSumRight (.sub hr₁) hl₁ =>
        obtain ⟨_, hna, hns, _⟩ := resolvePlace_mut_props hr₁
        obtain ⟨w₀, hl₀, hrw⟩ := hrs.lookup_env_back hna hns hl₁
        cases hrw with
        | refl => exact .projSumRight (.sub (ih hr₁)) hl₀
        | right _ _ => exact .projSumRight (.sub (ih hr₁)) hl₀

/-- Transitive typed `.bot` step across `EvalOp` and `EvalArgs` (specializing `RvalStepHLLC` to `.bot`). -/
inductive Val.BotTypedStepHLLC (L : Loan → HLLC.Ty) : Val → Val → Prop where
  | refl (v : Val) : Val.BotTypedStepHLLC L v v
  | bot (v : Val) (τ : Ty) (hnb : valContainsBot v = Bool.false) (hsize : v.sizeof = τ.sizeof)
      (hty : valHLLCTy L v = eraseTySharp τ) :
      Val.BotTypedStepHLLC L v (.bot τ)
  | pair {a₀ a₁ b₀ b₁ : Val} (h₀ : Val.BotTypedStepHLLC L a₀ a₁) (h₁ : Val.BotTypedStepHLLC L b₀ b₁) :
      Val.BotTypedStepHLLC L (.pair a₀ b₀) (.pair a₁ b₁)
  | left {a₀ a₁ : Val} (τ₁ : Ty) (h : Val.BotTypedStepHLLC L a₀ a₁) :
      Val.BotTypedStepHLLC L (.left a₀ τ₁) (.left a₁ τ₁)
  | right {a₀ a₁ : Val} (τ₀ : Ty) (h : Val.BotTypedStepHLLC L a₀ a₁) :
      Val.BotTypedStepHLLC L (.right a₀ τ₀) (.right a₁ τ₀)
  | borrowMut (ℓ : Loan) {a₀ a₁ : Val} (h : Val.BotTypedStepHLLC L a₀ a₁) :
      Val.BotTypedStepHLLC L (.borrowMut ℓ a₀) (.borrowMut ℓ a₁)
  | loanShr (ℓ : Loan) {a₀ a₁ : Val} (h : Val.BotTypedStepHLLC L a₀ a₁) :
      Val.BotTypedStepHLLC L (.loanShr ℓ a₀) (.loanShr ℓ a₁)

theorem Val.BotTypedStepHLLC.toBotExact {L : Loan → HLLC.Ty} {u₀ u₁ : Val}
    (h : Val.BotTypedStepHLLC L u₀ u₁) : Val.BotExactHLLC u₀ u₁ := by
  induction h with
  | refl v => exact .refl v
  | bot v τ hnb hsize _ => exact .bot v τ hnb hsize
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ₁ _ ih => exact .left τ₁ ih
  | right τ₀ _ ih => exact .right τ₀ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih

theorem Val.BotTypedStepHLLC.toRvalStep {L : Loan → HLLC.Ty} {u₀ u₁ : Val}
    (h : Val.BotTypedStepHLLC L u₀ u₁) : Val.RvalStepHLLC L u₀ u₁ := by
  induction h with
  | refl v => exact .refl v
  | bot v τ hnb hsize hty => exact .bot v τ (isBot_false_of_valContainsBot_false hnb) hsize hty
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ₁ _ ih => exact .left τ₁ ih
  | right τ₀ _ ih => exact .right τ₀ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih

theorem Val.BotTypedStepHLLC.trans {L : Loan → HLLC.Ty} {u₀ u₁ u₂ : Val}
    (h₀₁ : Val.BotTypedStepHLLC L u₀ u₁) (h₁₂ : Val.BotTypedStepHLLC L u₁ u₂) :
    Val.BotTypedStepHLLC L u₀ u₂ := by
  induction h₁₂ generalizing u₀ with
  | refl => exact h₀₁
  | @bot v₁ τ hnb₁ hsize₁ hty₁ =>
    have hEq := h₀₁.toBotExact.eq_of_not_bot hnb₁
    subst hEq
    exact .bot _ τ hnb₁ hsize₁ hty₁
  | pair _ _ ih₀ ih₁ =>
    cases h₀₁ with
    | refl => exact .pair (ih₀ (.refl _)) (ih₁ (.refl _))
    | pair ha hb => exact .pair (ih₀ ha) (ih₁ hb)
  | left τ₁ _ ih =>
    cases h₀₁ with
    | refl => exact .left τ₁ (ih (.refl _))
    | left _ ha => exact .left τ₁ (ih ha)
  | right τ₀ _ ih =>
    cases h₀₁ with
    | refl => exact .right τ₀ (ih (.refl _))
    | right _ ha => exact .right τ₀ (ih ha)
  | borrowMut ℓ _ ih =>
    cases h₀₁ with
    | refl => exact .borrowMut ℓ (ih (.refl _))
    | borrowMut _ ha => exact .borrowMut ℓ (ih ha)
  | loanShr ℓ _ ih =>
    cases h₀₁ with
    | refl => exact .loanShr ℓ (ih (.refl _))
    | loanShr _ ha => exact .loanShr ℓ (ih ha)

theorem Val.BotTypedStepHLLC.of_valReplaced {L : Loan → HLLC.Ty} {v_old w_new ro rn : Val} {b : Bool}
    (hstep : Val.BotTypedStepHLLC L v_old w_new) (hr : ValReplaced v_old w_new b ro rn) :
    Val.BotTypedStepHLLC L ro rn := by
  induction hr with
  | here => exact hstep
  | fst _ ih => exact .pair ih (.refl _)
  | snd _ ih => exact .pair (.refl _) ih
  | left _ ih => exact .left _ ih
  | right _ ih => exact .right _ ih
  | borrowMut _ ih => exact .borrowMut _ ih
  | loanShr _ ih => exact .loanShr _ ih

def State.BotTypedStepHLLC (L : Loan → HLLC.Ty) (Ω₀ Ω₁ : State) : Prop :=
  ∀ id, (Ω₀ id = none ∧ Ω₁ id = none) ∨
    ∃ u₀ u₁, Ω₀ id = some u₀ ∧ Ω₁ id = some u₁ ∧ Val.BotTypedStepHLLC L u₀ u₁

theorem State.BotTypedStepHLLC.refl (L : Loan → HLLC.Ty) (Ω : State) :
    State.BotTypedStepHLLC L Ω Ω :=
  fun id => by
    cases h : Ω id with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some u => exact Or.inr ⟨u, u, rfl, rfl, .refl u⟩

theorem State.BotTypedStepHLLC.trans {L : Loan → HLLC.Ty} {Ω₀ Ω₁ Ω₂ : State}
    (h₀₁ : State.BotTypedStepHLLC L Ω₀ Ω₁) (h₁₂ : State.BotTypedStepHLLC L Ω₁ Ω₂) :
    State.BotTypedStepHLLC L Ω₀ Ω₂ := by
  intro id
  rcases h₀₁ id with ⟨hn₀, hn₁⟩ | ⟨u₀, u₁, hg₀, hg₁, hb₀₁⟩ <;>
    rcases h₁₂ id with ⟨hm₁, hm₂⟩ | ⟨w₁, u₂, hk₁, hg₂, hb₁₂⟩
  · exact Or.inl ⟨hn₀, hm₂⟩
  · rw [hn₁] at hk₁; cases hk₁
  · rw [hg₁] at hm₁; cases hm₁
  · rw [hg₁] at hk₁; injection hk₁ with hEq; subst hEq
    exact Or.inr ⟨u₀, u₂, hg₀, hg₂, hb₀₁.trans hb₁₂⟩

theorem State.BotTypedStepHLLC.toRvalStep {L : Loan → HLLC.Ty} {Ω₀ Ω₁ : State}
    (h : State.BotTypedStepHLLC L Ω₀ Ω₁) : State.RvalStepHLLC L Ω₀ Ω₁ :=
  fun id => (h id).imp (fun x => x) (fun ⟨u₀, u₁, hg₀, hg₁, hb⟩ => ⟨u₀, u₁, hg₀, hg₁, hb.toRvalStep⟩)

/-! ### `CopyVal`, `EvalOp`, `EvalArgs`, and `EvalRval` Properties -/

theorem CopyVal.props {m : SymMode} {Ω : State} {v v' : Val} (hc : CopyVal m Ω v v') :
    valContainsBot v = Bool.false ∧
    v'.isBot = Bool.false ∧
    (∀ L, valHLLCTy L v' = valHLLCTy L v) ∧
    (∀ ℓ w, v'.containsLoanShrWithVal ℓ w = Bool.false) ∧
    (∀ ℓ, v'.containsBorrowShrRes ℓ = Bool.true → v.containsBorrowShrRes ℓ = Bool.true) ∧
    (∀ σ τ, v'.containsSymWithTy σ τ = Bool.true → Ω.FreshSym σ) ∧
    (∀ σ τ₁ τ₂, v'.containsSymWithTy σ τ₁ = Bool.true → v'.containsSymWithTy σ τ₂ = Bool.true → τ₁ = τ₂) := by
  induction hc with
  | scalar l =>
    refine ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ h => h, fun _ _ h => ?_, fun _ _ _ h _ => ?_⟩ <;>
      simp [Val.containsSymWithTy] at h
  | sharedBorrow ℓ τ =>
    refine ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ h => h, fun _ _ h => ?_, fun _ _ _ h _ => ?_⟩ <;>
      simp [Val.containsSymWithTy] at h
  | sharedLoan _ ih =>
    obtain ⟨hnb, hnb', hty, hls, hbor, hfr, huniq⟩ := ih
    exact ⟨hnb, hnb', hty, hls, hbor, hfr, huniq⟩
  | sumLeft _ ih =>
    obtain ⟨hnb, _, hty, hls, hbor, hfr, huniq⟩ := ih
    exact ⟨hnb, rfl, fun L => by simp [valHLLCTy, hty L], hls, hbor, hfr, huniq⟩
  | sumRight _ ih =>
    obtain ⟨hnb, _, hty, hls, hbor, hfr, huniq⟩ := ih
    exact ⟨hnb, rfl, fun L => by simp [valHLLCTy, hty L], hls, hbor, hfr, huniq⟩
  | pair _ _ hdisj ih₀ ih₁ =>
    obtain ⟨hnb₀, _, hty₀, hls₀, hbor₀, hfr₀, huniq₀⟩ := ih₀
    obtain ⟨hnb₁, _, hty₁, hls₁, hbor₁, hfr₁, huniq₁⟩ := ih₁
    refine ⟨by simp [valContainsBot, hnb₀, hnb₁], rfl,
      fun L => by simp [valHLLCTy, hty₀ L, hty₁ L],
      fun ℓ w => by simp [Val.containsLoanShrWithVal, hls₀, hls₁],
      fun ℓ h => ?_, fun σ τ h => ?_, fun σ τ₁ τ₂ h₁ h₂ => ?_⟩
    · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h ⊢
      exact h.imp (hbor₀ ℓ) (hbor₁ ℓ)
    · simp only [Val.containsSymWithTy, Bool.or_eq_true] at h
      rcases h with h₀ | h₁
      · exact hfr₀ σ τ h₀
      · exact hfr₁ σ τ h₁
    · simp only [Val.containsSymWithTy, Bool.or_eq_true] at h₁ h₂
      rcases h₁ with h₁₀ | h₁₁ <;> rcases h₂ with h₂₀ | h₂₁
      · exact huniq₀ σ τ₁ τ₂ h₁₀ h₂₀
      · have hc₁ := hdisj σ (Val.containsSym_of_containsSymWithTy h₁₀)
        rw [Val.containsSym_of_containsSymWithTy h₂₁] at hc₁; cases hc₁
      · have hc₁ := hdisj σ (Val.containsSym_of_containsSymWithTy h₂₀)
        rw [Val.containsSym_of_containsSymWithTy h₁₁] at hc₁; cases hc₁
      · exact huniq₁ σ τ₁ τ₂ h₁₁ h₂₁
  | sym _ hfresh =>
    refine ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ h => ?_, fun σ τ h => ?_, fun σ τ₁ τ₂ h₁ h₂ => ?_⟩
    · simp [Val.containsBorrowShrRes] at h
    · simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl⟩; exact hfresh
    · simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
      exact h₁.2.symm.trans h₂.2

theorem ValReplaced.containsSym_of_not_old {v_old w_new ro rn : Val} {b : Bool} {σ : SymId}
    (hr : ValReplaced v_old w_new b ro rn)
    (hno : v_old.containsSym σ = Bool.false)
    (hs : ro.containsSym σ = Bool.true) :
    rn.containsSym σ = Bool.true := by
  induction hr with
  | here => rw [hno] at hs; cases hs
  | fst _ ih =>
    simp only [Val.containsSym, Bool.or_eq_true] at hs ⊢
    exact hs.imp ih (fun x => x)
  | snd _ ih =>
    simp only [Val.containsSym, Bool.or_eq_true] at hs ⊢
    exact hs.imp (fun x => x) ih
  | left _ ih | right _ ih | borrowMut _ ih | loanShr _ ih =>
    exact ih hs

/-- Structural properties of `EvalOp` prior to using typing environments. -/
theorem EvalOp.struct_props {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') :
    State.BotExactHLLC Ω Ω' ∧
    v.isBot = Bool.false ∧
    (∀ ℓ w, v.containsLoanShrWithVal ℓ w = Bool.false) ∧
    (∀ σ τ, Ω'.containsSymWithTy σ τ → Ω.containsSymWithTy σ τ) ∧
    (∀ σ, Ω.containsSym σ → Ω'.containsSym σ ∨ v.containsSym σ = Bool.true) ∧
    (∀ σ τ, v.containsSymWithTy σ τ = Bool.true → Ω.containsSymWithTy σ τ ∨ Ω.FreshSym σ) := by
  induction heval with
  | @move Ω_m Ω'_m p _ v_m hres hlook hvalid hupd hsize =>
    have hna := (resolvePlace_nonImm_props (by decide) hres).2.1
    have hnb := valContainsBot_false_of_canTakeMutBor hvalid
    have hbe : State.BotExactHLLC Ω_m Ω'_m := by
      rcases State.update_decomp hlook hupd with
        ⟨_, id_u, ro, rn, hget_ro, rfl, hr, _⟩ | ⟨hia, _⟩
      · refine ⟨rfl, fun id => ?_⟩
        by_cases hid : id = id_u
        · subst hid
          exact Or.inr ⟨ro, rn, hget_ro, by simp,
            Val.BotExactHLLC.of_valReplaced (.bot v_m p.ty hnb hsize) hr⟩
        · cases hg : Ω_m id with
          | none => exact Or.inl ⟨rfl, by simp [hid, hg]⟩
          | some u => exact Or.inr ⟨u, u, rfl, by simp [hid, hg], .refl u⟩
      · rw [hna] at hia; cases hia
    have hsym_sub : ∀ σ τ, Ω'_m.containsSymWithTy σ τ → Ω_m.containsSymWithTy σ τ := by
      intro σ τ hsym
      rcases State.update_decomp hlook hupd with
        ⟨_, id_u, ro, rn, hget_ro, rfl, hr, _⟩ | ⟨hia, _⟩
      · rcases hsym with ⟨id, u, hget, hs⟩ | ⟨B, hB, u, hu, hs⟩
        · by_cases hid : id = id_u
          · subst hid; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
            subst hget
            rcases hr.containsSymWithTy hs with hs_ro | hs_bot
            · exact Or.inl ⟨id, ro, hget_ro, hs_ro⟩
            · simp [Val.containsSymWithTy] at hs_bot
          · simp only [State.set_apply, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hget
            exact Or.inl ⟨id, u, hget, hs⟩
        · exact Or.inr ⟨B, hB, u, hu, hs⟩
      · rw [hna] at hia; cases hia
    have hcons : ∀ σ, Ω_m.containsSym σ → Ω'_m.containsSym σ ∨ v_m.containsSym σ = Bool.true := by
      intro σ hcon
      cases hv : v_m.containsSym σ
      · left
        rcases State.update_decomp hlook hupd with
          ⟨_, id_u, ro, rn, hget_ro, rfl, hr, _⟩ | ⟨hia, _⟩
        · rcases hcon with ⟨id, u, hget, hs⟩ | ⟨B, hB, hs⟩
          · by_cases hid : id = id_u
            · subst hid; rw [hget_ro] at hget; injection hget with hEq; subst hEq
              exact Or.inl ⟨id, rn, by simp, hr.containsSym_of_not_old hv hs⟩
            · exact Or.inl ⟨id, u, by simp [hid, hget], hs⟩
          · exact Or.inr ⟨B, hB, hs⟩
        · rw [hna] at hia; cases hia
      · exact Or.inr rfl
    exact ⟨hbe, isBot_false_of_valContainsBot_false hnb,
      Val.containsLoanShrWithVal_false_of_canTakeMutBor hvalid, hsym_sub, hcons,
      fun σ τ hs => Or.inl (State.containsSymWithTy_of_lookup hlook hs)⟩
  | copy _ hcopy =>
    obtain ⟨_, hnb', _, hls, _, hfr, _⟩ := hcopy.props
    exact ⟨.refl _, hnb', hls, fun _ _ h => h, fun _ h => Or.inl h, fun σ τ hs => Or.inr (hfr σ τ hs)⟩
  | const l =>
    exact ⟨.refl _, rfl, fun _ _ => rfl, fun _ _ h => h, fun _ h => Or.inl h,
      fun _ _ hs => by simp [Val.containsSymWithTy] at hs⟩
  | sumLeft _ ih =>
    obtain ⟨hbe, _, hls, hsub, hcons, hsrc⟩ := ih
    exact ⟨hbe, rfl, hls, hsub, hcons, hsrc⟩
  | sumRight _ ih =>
    obtain ⟨hbe, _, hls, hsub, hcons, hsrc⟩ := ih
    exact ⟨hbe, rfl, hls, hsub, hcons, hsrc⟩
  | @pair _ Ω₁ _ _ _ v₀ v₁ _ _ hdisj ih₀ ih₁ =>
    obtain ⟨hbe₀, _, hls₀, hsub₀, hcons₀, hsrc₀⟩ := ih₀
    obtain ⟨hbe₁, _, hls₁, hsub₁, hcons₁, hsrc₁⟩ := ih₁
    refine ⟨hbe₀.trans hbe₁, rfl,
      fun ℓ w => by simp [Val.containsLoanShrWithVal, hls₀, hls₁],
      fun σ τ h => hsub₀ σ τ (hsub₁ σ τ h),
      fun σ h => ?_, fun σ τ h => ?_⟩
    · rcases hcons₀ σ h with h₁ | hv₀
      · rcases hcons₁ σ h₁ with h₂ | hv₁
        · exact Or.inl h₂
        · exact Or.inr (by simp [Val.containsSym, hv₁])
      · exact Or.inr (by simp [Val.containsSym, hv₀])
    · simp only [Val.containsSymWithTy, Bool.or_eq_true] at h
      rcases h with h₀ | h₁
      · exact hsrc₀ σ τ h₀
      · rcases hsrc₁ σ τ h₁ with h_in₁ | hfr₁
        · exact Or.inl (hsub₀ σ τ h_in₁)
        · right
          intro hcon₀
          rcases hcons₀ σ hcon₀ with hcon₁ | hv₀
          · exact hfr₁ hcon₁
          · have hno_env₁ : ∀ id w, Ω₁ id = some w → w.containsSym σ = Bool.false := by
              intro id w hgw
              cases hb : w.containsSym σ
              · rfl
              · exact False.elim (hfr₁ (Or.inl ⟨id, w, hgw, hb⟩))
            have hf := hdisj σ hv₀ hno_env₁
            rw [Val.containsSym_of_containsSymWithTy h₁] at hf; cases hf

theorem CopyVal.containsBorrowShrResWithTy {m : SymMode} {Ω : State} {v v' : Val}
    (hc : CopyVal m Ω v v') {ℓ : Loan} {τ : Ty}
    (hb : v'.containsBorrowShrResWithTy ℓ τ = Bool.true) :
    v.containsBorrowShrResWithTy ℓ τ = Bool.true := by
  induction hc with
  | scalar _ => simp [Val.containsBorrowShrResWithTy] at hb
  | sharedBorrow _ _ => exact hb
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih hb
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrResWithTy, Bool.or_eq_true] at hb ⊢
    exact hb.imp ih₀ ih₁
  | sym _ _ => simp [Val.containsBorrowShrResWithTy] at hb

theorem Val.BotExactHLLC.containsBorrowShrResWithTy {u₀ u₁ : Val}
    (hbe : Val.BotExactHLLC u₀ u₁) {ℓ : Loan} {τ : Ty}
    (hb : u₁.containsBorrowShrResWithTy ℓ τ = Bool.true) :
    u₀.containsBorrowShrResWithTy ℓ τ = Bool.true := by
  induction hbe with
  | refl => exact hb
  | bot _ _ _ _ => simp [Val.containsBorrowShrResWithTy] at hb
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrResWithTy, Bool.or_eq_true] at hb ⊢
    exact hb.imp ih₀ ih₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih hb

theorem State.BotExactHLLC.containsBorrowShrResWithTy {Ω₀ Ω₁ : State}
    (hbe : State.BotExactHLLC Ω₀ Ω₁) {ℓ : Loan} {τ : Ty}
    (hb : Ω₁.containsBorrowShrResWithTy ℓ τ) :
    Ω₀.containsBorrowShrResWithTy ℓ τ := by
  rcases hb with ⟨id, u₁, hg₁, hb₁⟩ | ⟨B, hB, u, hu, hbu⟩
  · rcases hbe.2 id with ⟨_, hn₁⟩ | ⟨u₀, w₁, hg₀, hg₁', hbv⟩
    · rw [hn₁] at hg₁; cases hg₁
    · rw [hg₁'] at hg₁; injection hg₁ with hEq; subst hEq
      exact Or.inl ⟨id, u₀, hg₀, hbv.containsBorrowShrResWithTy hb₁⟩
  · exact Or.inr ⟨B, hbe.1 ▸ hB, u, hu, hbu⟩

theorem EvalOp.containsBorrowShrResWithTy {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') {ℓ : Loan} {τ : Ty}
    (hb : v.containsBorrowShrResWithTy ℓ τ = Bool.true) :
    Ω.containsBorrowShrResWithTy ℓ τ := by
  induction heval with
  | move _ hlook _ _ _ => exact State.containsBorrowShrResWithTy_of_lookup hlook hb
  | copy hread hcopy =>
    cases hread with
    | mk _ hlook _ =>
      exact State.containsBorrowShrResWithTy_of_lookup hlook (hcopy.containsBorrowShrResWithTy hb)
  | const _ => simp [Val.containsBorrowShrResWithTy] at hb
  | sumLeft _ ih | sumRight _ ih => exact ih hb
  | pair heval₀ _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrResWithTy, Bool.or_eq_true] at hb
    rcases hb with hb₀ | hb₁
    · exact ih₀ hb₀
    · exact heval₀.struct_props.1.containsBorrowShrResWithTy (ih₁ hb₁)

theorem EvalArgs.toBotExact {m : SymMode} {Ω₀ Ω_n : State} {args : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω₀ args vs Ω_n) :
    State.BotExactHLLC Ω₀ Ω_n := by
  induction hargs with
  | nil Ω => exact .refl Ω
  | cons hhead _ ih => exact hhead.struct_props.1.trans ih

/-- Core typing and state-preservation theorem for `EvalOp` inside any sequence `Ω_init →* Ω → op → Ω' →* Ω_end`
    whose endpoints satisfy `Ω_init.envTypesPreserved Ω_end = Bool.true`. -/
theorem evalOp_preserves_and_hasType {prog_hllc : HLLC.Prog} {m : SymMode}
    {Ω_init Ω Ω' Ω_end : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw_init : EnvWellTypedWith Ω_init Γ L rank)
    (hw : EnvWellTypedWith Ω Γ L rank)
    (hbe_pre : State.BotExactHLLC Ω_init Ω)
    (hbe_post : State.BotExactHLLC Ω' Ω_end)
    (htys : Ω_init.envTypesPreserved Ω_end = Bool.true)
    {op : Operand} {v : Val} (heval : EvalOp m Ω op v Ω') :
    EnvWellTypedWith Ω' Γ L rank ∧
    State.BotTypedStepHLLC L Ω Ω' ∧
    v.SymConsistentHLLC Ω' Γ ∧
    (∀ Γ', EnvWellTypedWith Ω_init Γ' L rank →
      HasType prog_hllc Γ' (translateOperand Ω_init op) (valHLLCTy L v)) := by
  induction heval generalizing Γ with
  | @move Ω_m Ω'_m p h v_m hres hlook hvalid hupd hsize =>
    obtain ⟨_, hna, hns, _⟩ := resolvePlace_nonImm_props (by decide) hres
    have hnb_bot := valContainsBot_false_of_canTakeMutBor hvalid
    have hv_nb := isBot_false_of_valContainsBot_false hnb_bot
    obtain ⟨v₀, hlook_init, hbv⟩ := hbe_pre.lookup_back hlook
    have hv₀_eq := hbv.eq_of_not_bot hnb_bot
    subst hv₀_eq
    have hres_init := hbe_pre.resolvePlace_back hres
    have hlook_bot : Ω'_m.lookup h = some (.bot p.ty) :=
      State.lookup_of_update_self hna hlook hupd
    have hlook_end : Ω_end.lookup h = some (.bot p.ty) :=
      hbe_post.lookup_bot_forward hlook_bot
    have hty_move : valHLLCTy L v₀ = eraseTySharp p.ty := by
      have h1 := (valHLLCTy_eq_stateValTy hw_init v₀).symm
      have h2 := congrArg eraseTySharp
        (stateValTy_lookup_eq_of_envTypesPreserved htys hna hlook_init hlook_end).symm
      simp only [stateValTy, eraseTySharp_eraseRegions] at h1 h2
      exact h1.trans h2
    have hw' : EnvWellTypedWith Ω'_m Γ L rank := by
      refine hw.of_update_keepLoans hlook hupd
        (fun ℓ hls => by rw [Val.containsLoanShr_false_of_canTakeMutBor hvalid ℓ] at hls; cases hls)
        (fun _ _ => ⟨Or.inl hv_nb, hty_move.symm⟩)
        (fun his => by rw [hns] at his; cases his)
        (fun _ _ hs => by simp [Val.containsSymWithTy] at hs)
        (fun _ _ hls => by simp [Val.containsLoanShrWithVal] at hls)
        (fun hia => by rw [hna] at hia; cases hia)
    have hbs : State.BotTypedStepHLLC L Ω_m Ω'_m := by
      rcases State.update_decomp hlook hupd with
        ⟨_, id_u, ro, rn, hget_ro, rfl, hr, _⟩ | ⟨hia, _⟩
      · intro id
        by_cases hid : id = id_u
        · subst hid
          exact Or.inr ⟨ro, rn, hget_ro, by simp,
            Val.BotTypedStepHLLC.of_valReplaced (.bot v₀ p.ty hnb_bot hsize hty_move) hr⟩
        · cases hg : Ω_m id with
          | none => exact Or.inl ⟨rfl, by simp [hid, hg]⟩
          | some u => exact Or.inr ⟨u, u, rfl, by simp [hid, hg], .refl u⟩
      · rw [hna] at hia; cases hia
    have hcons : v₀.SymConsistentHLLC Ω'_m Γ := by
      refine ⟨fun σ τ₁ τ₂ hs₁ hs₂ => ?_, fun σ τ hs => ?_⟩
      · have h₁ := hw_init.sym_wt σ τ₁ (State.containsSymWithTy_of_lookup hlook_init hs₁)
        have h₂ := hw_init.sym_wt σ τ₂ (State.containsSymWithTy_of_lookup hlook_init hs₂)
        exact Option.some.inj (h₁.symm.trans h₂)
      · exact Or.inr (hw_init.sym_wt σ τ (State.containsSymWithTy_of_lookup hlook_init hs))
    exact ⟨hw', hbs, hcons, fun Γ' hw_Γ' =>
      translatePlace_hasType hw_Γ' hres_init hlook_init (Or.inl hv_nb)⟩
  | @copy Ω_c _ _ v' hread hcopy =>
    obtain ⟨hnb, _, hty_copy, _, _, hfr, huniq⟩ := hcopy.props
    cases hread with
    | mk hres hlook _ =>
      obtain ⟨v₀, hlook_init, hbv⟩ := hbe_pre.lookup_back hlook
      have hv₀_eq := hbv.eq_of_not_bot hnb
      subst hv₀_eq
      have hres_init := hbe_pre.resolvePlace_back hres
      have hv_nb := isBot_false_of_valContainsBot_false hnb
      have hcons : v'.SymConsistentHLLC Ω_c Γ :=
        ⟨fun σ τ₁ τ₂ hs₁ hs₂ => congrArg eraseTySharp (huniq σ τ₁ τ₂ hs₁ hs₂),
         fun σ τ hs => Or.inl (hfr σ τ hs)⟩
      refine ⟨hw, .refl L _, hcons, fun Γ' hw_Γ' => ?_⟩
      rw [hty_copy L]
      exact translatePlace_hasType hw_Γ' hres_init hlook_init (Or.inl hv_nb)
  | const l =>
    refine ⟨hw, .refl L _, ?_, fun Γ' _ => ?_⟩
    · refine ⟨fun _ _ _ h _ => ?_, fun _ _ h => ?_⟩ <;> simp [Val.containsSymWithTy] at h
    · cases l with
      | bool b => exact .val (.litBool b)
      | int n => exact .val (.litInt n)
      | unit => exact .val .litUnit
  | sumLeft _ ih =>
    obtain ⟨hw', hbs, hcons, hty⟩ := ih hw_init hw hbe_pre hbe_post
    exact ⟨hw', hbs, hcons, fun Γ' hw_Γ' => .inl (hty Γ' hw_Γ')⟩
  | sumRight _ ih =>
    obtain ⟨hw', hbs, hcons, hty⟩ := ih hw_init hw hbe_pre hbe_post
    exact ⟨hw', hbs, hcons, fun Γ' hw_Γ' => .inr (hty Γ' hw_Γ')⟩
  | @pair _ Ω₁ Ω₂ _ _ v₀ v₁ heval₀ heval₁ hdisj ih₀ ih₁ =>
    obtain ⟨hbe₀, _⟩ := heval₀.struct_props
    obtain ⟨hbe₁, _, _, hsub₁, _, hsrc₁⟩ := heval₁.struct_props
    obtain ⟨hw₁, hbs₀, hcons₀, hty₀⟩ :=
      ih₀ hw_init hw hbe_pre (hbe₁.trans hbe_post)
    obtain ⟨hw₂, hbs₁, hcons₁, hty₁⟩ :=
      ih₁ hw_init hw₁ (hbe_pre.trans hbe₀) hbe_post
    have hdisj_not_both : ∀ {σ τ₀ τ₁},
        v₀.containsSymWithTy σ τ₀ = Bool.true →
        v₁.containsSymWithTy σ τ₁ = Bool.true →
        Ω₁.FreshSym σ → False := by
      intro σ τ₀ τ₁ hs₀ hs₁ hfr₁
      have hno_env₁ : ∀ id w, Ω₁ id = some w → w.containsSym σ = Bool.false := by
        intro id w hgw
        cases hb : w.containsSym σ
        · rfl
        · exact False.elim (hfr₁ (Or.inl ⟨id, w, hgw, hb⟩))
      have hf := hdisj σ (Val.containsSym_of_containsSymWithTy hs₀) hno_env₁
      rw [Val.containsSym_of_containsSymWithTy hs₁] at hf; cases hf
    have hcross_eq : ∀ {σ τ₀ τ₁},
        v₀.containsSymWithTy σ τ₀ = Bool.true →
        v₁.containsSymWithTy σ τ₁ = Bool.true →
        eraseTySharp τ₀ = eraseTySharp τ₁ := by
      intro σ τ₀ τ₁ hs₀ hs₁
      rcases hcons₀.2 σ τ₀ hs₀ with hfr₁ | hlk₀
      · exact False.elim (hdisj_not_both hs₀ hs₁ hfr₁)
      · rcases hsrc₁ σ τ₁ hs₁ with h_in₁ | hfr₁
        · have hlk₁ := hw₁.sym_wt σ τ₁ h_in₁
          exact Option.some.inj (hlk₀.symm.trans hlk₁)
        · exact False.elim (hdisj_not_both hs₀ hs₁ hfr₁)
    have hcons : (Val.pair v₀ v₁).SymConsistentHLLC Ω₂ Γ := by
      refine ⟨fun σ τ₁ τ₂ hs₁ hs₂ => ?_, fun σ τ hs => ?_⟩
      · simp only [Val.containsSymWithTy, Bool.or_eq_true] at hs₁ hs₂
        rcases hs₁ with h₁₀ | h₁₁ <;> rcases hs₂ with h₂₀ | h₂₁
        · exact hcons₀.1 σ τ₁ τ₂ h₁₀ h₂₀
        · exact hcross_eq h₁₀ h₂₁
        · exact (hcross_eq h₂₀ h₁₁).symm
        · exact hcons₁.1 σ τ₁ τ₂ h₁₁ h₂₁
      · simp only [Val.containsSymWithTy, Bool.or_eq_true] at hs
        rcases hs with hs₀ | hs₁
        · rcases hcons₀.2 σ τ hs₀ with hfr₁ | hlk
          · left
            intro hcon₂
            obtain ⟨τ', hτ'⟩ := State.exists_containsSymWithTy_of_containsSym hcon₂
            exact hfr₁ (State.containsSym_of_containsSymWithTy (hsub₁ σ τ' hτ'))
          · exact Or.inr hlk
        · exact hcons₁.2 σ τ hs₁
    exact ⟨hw₂, hbs₀.trans hbs₁, hcons,
      fun Γ' hw_Γ' => .pair (hty₀ Γ' hw_Γ') (hty₁ Γ' hw_Γ')⟩

theorem evalArgs_preserves_and_hasType {prog_hllc : HLLC.Prog} {m : SymMode}
    {Ω_init Ω Ω_n : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw_init : EnvWellTypedWith Ω_init Γ L rank)
    (hw : EnvWellTypedWith Ω Γ L rank)
    (hbe_pre : State.BotExactHLLC Ω_init Ω)
    (htys : Ω_init.envTypesPreserved Ω_n = Bool.true)
    {args : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω args vs Ω_n) :
    EnvWellTypedWith Ω_n Γ L rank ∧
    State.BotTypedStepHLLC L Ω Ω_n ∧
    HLLC.ArgsHaveType prog_hllc Γ (args.map (translateOperand Ω_init)) (vs.map (valHLLCTy L)) := by
  induction hargs with
  | nil _ =>
    exact ⟨hw, .refl L _, .nil⟩
  | cons hhead htail ih =>
    have hbe_head := hhead.struct_props.1
    have hbe_tail := htail.toBotExact
    obtain ⟨hw₁, hbs_head, _, hty_head⟩ :=
      evalOp_preserves_and_hasType hw_init hw hbe_pre hbe_tail htys hhead
    obtain ⟨hw_n, hbs_tail, hty_tail⟩ :=
      ih hw₁ (hbe_pre.trans hbe_head) htys
    exact ⟨hw_n, hbs_head.trans hbs_tail, .cons (hty_head Γ hw_init) hty_tail⟩

private theorem isIntOrSymInt_valHLLCTy {L : Loan → HLLC.Ty} {v : Val}
    (h : v.isIntOrSymInt = Bool.true) : valHLLCTy L v = .int := by
  cases v with
  | lit l => cases l <;> simp [Val.isIntOrSymInt] at h; rfl
  | sym _ τ => cases τ <;> simp [Val.isIntOrSymInt] at h; rfl
  | _ => simp [Val.isIntOrSymInt] at h

/-- Master typing and state-preservation theorem for all 15 constructors of `EvalRval`. -/
theorem evalRval_preserves_and_hasType {prog_hllc : HLLC.Prog} {m : SymMode}
    {Ω Ω' : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank)
    (htys : Ω.envTypesPreserved Ω' = Bool.true)
    {rv : Rval} {v : Val} (hrv : EvalRval m Ω rv v Ω') :
    ∃ L' rank',
      EnvWellTypedWith Ω' Γ L' rank' ∧
      State.RvalStepHLLC L' Ω Ω' ∧
      v.isBot = Bool.false ∧
      v.SymConsistentHLLC Ω' Γ ∧
      (∀ ℓ w, v.containsLoanShrWithVal ℓ w = Bool.false) ∧
      (∀ ℓ τ, v.containsBorrowShrResWithTy ℓ τ = Bool.true → L' ℓ = eraseTySharp τ) ∧
      HasType prog_hllc Γ (translateRval Ω rv) (valHLLCTy L' v) := by
  cases hrv with
  | op heval =>
    obtain ⟨_, hnb, hls, _⟩ := heval.struct_props
    obtain ⟨hw', hbs, hcons, hty⟩ :=
      evalOp_preserves_and_hasType hw hw (.refl Ω) (.refl Ω') htys heval
    exact ⟨L, rank, hw', hbs.toRvalStep, hnb, hcons, hls,
      fun ℓ τ hb => hw.bor_wt ℓ τ (heval.containsBorrowShrResWithTy hb), hty Γ hw⟩
  | @mutBorrow _ p h v₀ ℓ τ hres hlook hvalid hfresh hupd hsize =>
    obtain ⟨_, hna, hns, _⟩ := resolvePlace_mut_props hres
    have hv₀_nb := isBot_false_of_valContainsBot_false (valContainsBot_false_of_canTakeMutBor hvalid)
    have hlook' : Ω'.lookup h = some (.loanMut ℓ τ) :=
      State.lookup_of_update_self hna hlook hupd
    have hty_v₀ : valHLLCTy L v₀ = eraseTySharp τ := by
      have h1 := (valHLLCTy_eq_stateValTy hw v₀).symm
      have h2 := congrArg eraseTySharp
        (stateValTy_lookup_eq_of_envTypesPreserved htys hna hlook hlook').symm
      simp only [stateValTy, eraseTySharp_eraseRegions] at h1 h2
      exact h1.trans h2
    have hw' : EnvWellTypedWith Ω' Γ L rank := by
      refine hw.of_update_keepLoans hlook hupd
        (fun ℓ' hls => by rw [Val.containsLoanShr_false_of_canTakeMutBor hvalid ℓ'] at hls; cases hls)
        (fun _ _ => ⟨Or.inl hv₀_nb, hty_v₀.symm⟩)
        (fun his => by rw [hns] at his; cases his)
        (fun _ _ hs => by simp [Val.containsSymWithTy] at hs)
        (fun _ _ hls => by simp [Val.containsLoanShrWithVal] at hls)
        (fun hia => by rw [hna] at hia; cases hia)
    have hrs : State.RvalStepHLLC L Ω Ω' := by
      rcases State.update_decomp hlook hupd with
        ⟨_, id_u, ro, rn, hget_ro, rfl, hr, _⟩ | ⟨hia, _⟩
      · intro id
        by_cases hid : id = id_u
        · subst hid
          exact Or.inr ⟨ro, rn, hget_ro, by simp,
            Val.RvalStepHLLC.of_valReplaced (.loanMut v₀ ℓ τ hv₀_nb hsize hty_v₀) hr⟩
        · cases hg : Ω id with
          | none => exact Or.inl ⟨rfl, by simp [hid, hg]⟩
          | some u => exact Or.inr ⟨u, u, rfl, by simp [hid, hg], .refl u⟩
      · rw [hna] at hia; cases hia
    have hcons : (Val.borrowMut ℓ v₀).SymConsistentHLLC Ω' Γ := by
      refine ⟨fun σ τ₁ τ₂ hs₁ hs₂ => ?_, fun σ τ hs => ?_⟩
      · have h₁ := hw.sym_wt σ τ₁ (State.containsSymWithTy_of_lookup hlook hs₁)
        have h₂ := hw.sym_wt σ τ₂ (State.containsSymWithTy_of_lookup hlook hs₂)
        exact Option.some.inj (h₁.symm.trans h₂)
      · exact Or.inr (hw.sym_wt σ τ (State.containsSymWithTy_of_lookup hlook hs))
    exact ⟨L, rank, hw', hrs, rfl, hcons,
      Val.containsLoanShrWithVal_false_of_canTakeMutBor hvalid,
      fun ℓ' τ' hb => hw.bor_wt ℓ' τ' (State.containsBorrowShrResWithTy_of_lookup hlook hb),
      translatePlace_hasType (v := v₀) hw hres hlook (Or.inl hv₀_nb)⟩
  | @sharedBorrow _ p h v₀ v' ℓ hres hlook hvalid hloan hupd huniq =>
    have hv₀_nb := isBot_false_of_valContainsBot_false (valContainsBot_false_of_canTakeImmBor hvalid)
    have hcons_shr : (Val.borrowShr ℓ v₀.ty).SymConsistentHLLC Ω' Γ := by
      refine ⟨fun _ _ _ hs _ => ?_, fun _ _ hs => ?_⟩ <;> simp [Val.containsSymWithTy] at hs
    rcases hloan with ⟨v'', rfl, rfl⟩ | ⟨_, hfresh, rfl⟩
    · have hw' : EnvWellTypedWith Ω' Γ L rank :=
        hw.of_update_keepLoans hlook hupd (fun _ h => h)
          (fun _ hc => ⟨hc, rfl⟩)
          (fun _ => ⟨rfl, fun _ h => h⟩)
          (fun σ τ hs => hw.sym_wt σ τ (State.containsSymWithTy_of_lookup hlook hs))
          (fun ℓ' w hls => hw.shr_wt ℓ' w (State.containsLoanShrWithVal_of_lookup_sub hlook hls))
          (fun _ => ⟨huniq, rfl, rfl, rfl⟩)
      have hrs : State.RvalStepHLLC L Ω Ω' := by
        rcases State.update_decomp hlook hupd with
          ⟨_, id_u, ro, rn, hget_ro, rfl, hr, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩
        · rw [hr.eq_of_eq]
          intro id
          by_cases hid : id = id_u
          · subst hid; exact Or.inr ⟨ro, ro, hget_ro, by simp, .refl ro⟩
          · cases hg : Ω id with
            | none => exact Or.inl ⟨rfl, by simp [hid, hg]⟩
            | some u => exact Or.inr ⟨u, u, rfl, by simp [hid, hg], .refl u⟩
        · exact State.RvalStepHLLC.refl L Ω
      have hL_eq : L ℓ = valHLLCTy L (.loanShr ℓ v'') :=
        hw.shr_wt ℓ v'' (State.containsLoanShrWithVal_of_lookup_sub hlook
          (by simp [Val.containsLoanShrWithVal]))
      refine ⟨L, rank, hw', hrs, rfl, hcons_shr, fun _ _ => rfl, ?_, ?_⟩
      · intro ℓ' τ' hb
        simp only [Val.containsBorrowShrResWithTy, Bool.and_eq_true, beq_iff_eq] at hb
        rcases hb with ⟨rfl, rfl⟩
        exact hL_eq.trans (valHLLCTy_eq_eraseTySharp_ty L (.loanShr ℓ v''))
      · rw [valHLLCTy, ← valHLLCTy_eq_eraseTySharp_ty L (.loanShr ℓ v'')]
        exact translatePlace_hasType hw hres hlook (Or.inl rfl)
    · obtain ⟨L', rank', hw', hL'_eq, hL'_ne⟩ :=
        hw.of_wrapLoanShr hlook hfresh hupd huniq (Or.inl hv₀_nb)
      have hrs_L : State.RvalStepHLLC L Ω Ω' := by
        rcases State.update_decomp hlook hupd with
          ⟨_, id_u, ro, rn, hget_ro, rfl, hr, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩
        · intro id
          by_cases hid : id = id_u
          · subst hid
            exact Or.inr ⟨ro, rn, hget_ro, by simp,
              Val.RvalStepHLLC.of_valReplaced (.wrapShr v₀ ℓ hv₀_nb) hr⟩
          · cases hg : Ω id with
            | none => exact Or.inl ⟨rfl, by simp [hid, hg]⟩
            | some u => exact Or.inr ⟨u, u, rfl, by simp [hid, hg], .refl u⟩
        · exact State.RvalStepHLLC.refl L Ω
      have hrs : State.RvalStepHLLC L' Ω Ω' := by
        intro id
        rcases hrs_L id with hnone | ⟨u₀, u₁, hg₀, hg₁, hstep⟩
        · exact Or.inl hnone
        · refine Or.inr ⟨u₀, u₁, hg₀, hg₁, hstep.congr_L (fun ℓ' hℓ' => hL'_ne ℓ' ?_)⟩
          rintro rfl
          exact hfresh (Or.inl ⟨id, u₀, hg₀, Val.containsLoan_of_containsBorrowShrRes hℓ'⟩)
      refine ⟨L', rank', hw', hrs, rfl, hcons_shr, fun _ _ => rfl, ?_, ?_⟩
      · intro ℓ' τ' hb
        simp only [Val.containsBorrowShrResWithTy, Bool.and_eq_true, beq_iff_eq] at hb
        rcases hb with ⟨rfl, rfl⟩
        exact hL'_eq.trans (valHLLCTy_eq_eraseTySharp_ty L v₀)
      · rw [valHLLCTy, ← valHLLCTy_eq_eraseTySharp_ty L v₀]
        exact translatePlace_hasType hw hres hlook (Or.inl hv₀_nb)
  | @reservedBorrow _ p h v₀ v' ℓ hres hlook hvalid hloan hupd =>
    have hna := (resolvePlace_mut_props hres).2.1
    have huniq := Hole.uniqueAbsIn_of_not_insideAbs (Ω := Ω) hna
    have hv₀_nb := isBot_false_of_valContainsBot_false (valContainsBot_false_of_canTakeImmBor hvalid)
    have hcons_res : (Val.borrowRes ℓ v₀.ty).SymConsistentHLLC Ω' Γ := by
      refine ⟨fun _ _ _ hs _ => ?_, fun _ _ hs => ?_⟩ <;> simp [Val.containsSymWithTy] at hs
    rcases hloan with ⟨v'', rfl, rfl⟩ | ⟨_, hfresh, rfl⟩
    · have hw' : EnvWellTypedWith Ω' Γ L rank :=
        hw.of_update_keepLoans hlook hupd (fun _ h => h)
          (fun _ hc => ⟨hc, rfl⟩)
          (fun _ => ⟨rfl, fun _ h => h⟩)
          (fun σ τ hs => hw.sym_wt σ τ (State.containsSymWithTy_of_lookup hlook hs))
          (fun ℓ' w hls => hw.shr_wt ℓ' w (State.containsLoanShrWithVal_of_lookup_sub hlook hls))
          (fun _ => ⟨huniq, rfl, rfl, rfl⟩)
      have hrs : State.RvalStepHLLC L Ω Ω' := by
        rcases State.update_decomp hlook hupd with
          ⟨_, id_u, ro, rn, hget_ro, rfl, hr, _⟩ | ⟨hia, _⟩
        · rw [hr.eq_of_eq]
          intro id
          by_cases hid : id = id_u
          · subst hid; exact Or.inr ⟨ro, ro, hget_ro, by simp, .refl ro⟩
          · cases hg : Ω id with
            | none => exact Or.inl ⟨rfl, by simp [hid, hg]⟩
            | some u => exact Or.inr ⟨u, u, rfl, by simp [hid, hg], .refl u⟩
        · rw [hna] at hia; cases hia
      have hL_eq : L ℓ = valHLLCTy L (.loanShr ℓ v'') :=
        hw.shr_wt ℓ v'' (State.containsLoanShrWithVal_of_lookup_sub hlook
          (by simp [Val.containsLoanShrWithVal]))
      refine ⟨L, rank, hw', hrs, rfl, hcons_res, fun _ _ => rfl, ?_, ?_⟩
      · intro ℓ' τ' hb
        simp only [Val.containsBorrowShrResWithTy, Bool.and_eq_true, beq_iff_eq] at hb
        rcases hb with ⟨rfl, rfl⟩
        exact hL_eq.trans (valHLLCTy_eq_eraseTySharp_ty L (.loanShr ℓ v''))
      · rw [valHLLCTy, ← valHLLCTy_eq_eraseTySharp_ty L (.loanShr ℓ v'')]
        exact translatePlace_hasType hw hres hlook (Or.inl rfl)
    · obtain ⟨L', rank', hw', hL'_eq, hL'_ne⟩ :=
        hw.of_wrapLoanShr hlook hfresh hupd huniq (Or.inl hv₀_nb)
      have hrs_L : State.RvalStepHLLC L Ω Ω' := by
        rcases State.update_decomp hlook hupd with
          ⟨_, id_u, ro, rn, hget_ro, rfl, hr, _⟩ | ⟨hia, _⟩
        · intro id
          by_cases hid : id = id_u
          · subst hid
            exact Or.inr ⟨ro, rn, hget_ro, by simp,
              Val.RvalStepHLLC.of_valReplaced (.wrapShr v₀ ℓ hv₀_nb) hr⟩
          · cases hg : Ω id with
            | none => exact Or.inl ⟨rfl, by simp [hid, hg]⟩
            | some u => exact Or.inr ⟨u, u, rfl, by simp [hid, hg], .refl u⟩
        · rw [hna] at hia; cases hia
      have hrs : State.RvalStepHLLC L' Ω Ω' := by
        intro id
        rcases hrs_L id with hnone | ⟨u₀, u₁, hg₀, hg₁, hstep⟩
        · exact Or.inl hnone
        · refine Or.inr ⟨u₀, u₁, hg₀, hg₁, hstep.congr_L (fun ℓ' hℓ' => hL'_ne ℓ' ?_)⟩
          rintro rfl
          exact hfresh (Or.inl ⟨id, u₀, hg₀, Val.containsLoan_of_containsBorrowShrRes hℓ'⟩)
      refine ⟨L', rank', hw', hrs, rfl, hcons_res, fun _ _ => rfl, ?_, ?_⟩
      · intro ℓ' τ' hb
        simp only [Val.containsBorrowShrResWithTy, Bool.and_eq_true, beq_iff_eq] at hb
        rcases hb with ⟨rfl, rfl⟩
        exact hL'_eq.trans (valHLLCTy_eq_eraseTySharp_ty L v₀)
      · rw [valHLLCTy, ← valHLLCTy_eq_eraseTySharp_ty L v₀]
        exact translatePlace_hasType hw hres hlook (Or.inl hv₀_nb)
  | unOpNeg heval =>
    obtain ⟨hw', hbs, _, hty⟩ :=
      evalOp_preserves_and_hasType hw hw (.refl Ω) (.refl Ω') htys heval
    refine ⟨L, rank, hw', hbs.toRvalStep, rfl,
      ⟨fun _ _ _ hs _ => by simp [Val.containsSymWithTy] at hs,
       fun _ _ hs => by simp [Val.containsSymWithTy] at hs⟩,
      fun _ _ => rfl, fun _ _ hb => by simp [Val.containsBorrowShrResWithTy] at hb, .unop (hty Γ hw) .neg⟩
  | unOpNot heval =>
    obtain ⟨hw', hbs, _, hty⟩ :=
      evalOp_preserves_and_hasType hw hw (.refl Ω) (.refl Ω') htys heval
    refine ⟨L, rank, hw', hbs.toRvalStep, rfl,
      ⟨fun _ _ _ hs _ => by simp [Val.containsSymWithTy] at hs,
       fun _ _ hs => by simp [Val.containsSymWithTy] at hs⟩,
      fun _ _ => rfl, fun _ _ hb => by simp [Val.containsBorrowShrResWithTy] at hb, .unop (hty Γ hw) .not⟩
  | binOpAdd heval₀ heval₁ =>
    have hbe₀ := heval₀.struct_props.1
    have hbe₁ := heval₁.struct_props.1
    obtain ⟨hw₁, hbs₀, _, hty₀⟩ := evalOp_preserves_and_hasType hw hw (.refl Ω) hbe₁ htys heval₀
    obtain ⟨hw₂, hbs₁, _, hty₁⟩ := evalOp_preserves_and_hasType hw hw₁ hbe₀ (.refl Ω') htys heval₁
    refine ⟨L, rank, hw₂, (hbs₀.trans hbs₁).toRvalStep, rfl,
      ⟨fun _ _ _ hs _ => by simp [Val.containsSymWithTy] at hs,
       fun _ _ hs => by simp [Val.containsSymWithTy] at hs⟩,
      fun _ _ => rfl, fun _ _ hb => by simp [Val.containsBorrowShrResWithTy] at hb, .binop (hty₀ Γ hw) (hty₁ Γ hw) .add⟩
  | binOpSub heval₀ heval₁ =>
    have hbe₀ := heval₀.struct_props.1
    have hbe₁ := heval₁.struct_props.1
    obtain ⟨hw₁, hbs₀, _, hty₀⟩ := evalOp_preserves_and_hasType hw hw (.refl Ω) hbe₁ htys heval₀
    obtain ⟨hw₂, hbs₁, _, hty₁⟩ := evalOp_preserves_and_hasType hw hw₁ hbe₀ (.refl Ω') htys heval₁
    refine ⟨L, rank, hw₂, (hbs₀.trans hbs₁).toRvalStep, rfl,
      ⟨fun _ _ _ hs _ => by simp [Val.containsSymWithTy] at hs,
       fun _ _ hs => by simp [Val.containsSymWithTy] at hs⟩,
      fun _ _ => rfl, fun _ _ hb => by simp [Val.containsBorrowShrResWithTy] at hb, .binop (hty₀ Γ hw) (hty₁ Γ hw) .sub⟩
  | binOpMul heval₀ heval₁ =>
    have hbe₀ := heval₀.struct_props.1
    have hbe₁ := heval₁.struct_props.1
    obtain ⟨hw₁, hbs₀, _, hty₀⟩ := evalOp_preserves_and_hasType hw hw (.refl Ω) hbe₁ htys heval₀
    obtain ⟨hw₂, hbs₁, _, hty₁⟩ := evalOp_preserves_and_hasType hw hw₁ hbe₀ (.refl Ω') htys heval₁
    refine ⟨L, rank, hw₂, (hbs₀.trans hbs₁).toRvalStep, rfl,
      ⟨fun _ _ _ hs _ => by simp [Val.containsSymWithTy] at hs,
       fun _ _ hs => by simp [Val.containsSymWithTy] at hs⟩,
      fun _ _ => rfl, fun _ _ hb => by simp [Val.containsBorrowShrResWithTy] at hb, .binop (hty₀ Γ hw) (hty₁ Γ hw) .mul⟩
  | binOpLe heval₀ heval₁ =>
    have hbe₀ := heval₀.struct_props.1
    have hbe₁ := heval₁.struct_props.1
    obtain ⟨hw₁, hbs₀, _, hty₀⟩ := evalOp_preserves_and_hasType hw hw (.refl Ω) hbe₁ htys heval₀
    obtain ⟨hw₂, hbs₁, _, hty₁⟩ := evalOp_preserves_and_hasType hw hw₁ hbe₀ (.refl Ω') htys heval₁
    refine ⟨L, rank, hw₂, (hbs₀.trans hbs₁).toRvalStep, rfl,
      ⟨fun _ _ _ hs _ => by simp [Val.containsSymWithTy] at hs,
       fun _ _ hs => by simp [Val.containsSymWithTy] at hs⟩,
      fun _ _ => rfl, fun _ _ hb => by simp [Val.containsBorrowShrResWithTy] at hb, .binop (hty₀ Γ hw) (hty₁ Γ hw) .le⟩
  | binOpEq heval₀ heval₁ =>
    have hbe₀ := heval₀.struct_props.1
    have hbe₁ := heval₁.struct_props.1
    obtain ⟨hw₁, hbs₀, _, hty₀⟩ := evalOp_preserves_and_hasType hw hw (.refl Ω) hbe₁ htys heval₀
    obtain ⟨hw₂, hbs₁, _, hty₁⟩ := evalOp_preserves_and_hasType hw hw₁ hbe₀ (.refl Ω') htys heval₁
    refine ⟨L, rank, hw₂, (hbs₀.trans hbs₁).toRvalStep, rfl,
      ⟨fun _ _ _ hs _ => by simp [Val.containsSymWithTy] at hs,
       fun _ _ hs => by simp [Val.containsSymWithTy] at hs⟩,
      fun _ _ => rfl, fun _ _ hb => by simp [Val.containsBorrowShrResWithTy] at hb, .binop (hty₀ Γ hw) (hty₁ Γ hw) .eq⟩
  | unOpNegSym _ heval hfresh =>
    obtain ⟨hw', hbs, _, hty⟩ :=
      evalOp_preserves_and_hasType hw hw (.refl Ω) (.refl Ω') htys heval
    refine ⟨L, rank, hw', hbs.toRvalStep, rfl, ?_, fun _ _ => rfl,
      fun _ _ hb => by simp [Val.containsBorrowShrResWithTy] at hb, .unop (hty Γ hw) .neg⟩
    refine ⟨fun σ τ₁ τ₂ hs₁ hs₂ => ?_, fun σ τ hs => ?_⟩
    · simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs₁ hs₂
      rw [← hs₁.2, ← hs₂.2]
    · simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs
      rcases hs with ⟨rfl, rfl⟩; exact Or.inl hfresh
  | unOpNotSym _ heval hfresh =>
    obtain ⟨hw', hbs, _, hty⟩ :=
      evalOp_preserves_and_hasType hw hw (.refl Ω) (.refl Ω') htys heval
    refine ⟨L, rank, hw', hbs.toRvalStep, rfl, ?_, fun _ _ => rfl,
      fun _ _ hb => by simp [Val.containsBorrowShrResWithTy] at hb, .unop (hty Γ hw) .not⟩
    refine ⟨fun σ τ₁ τ₂ hs₁ hs₂ => ?_, fun σ τ hs => ?_⟩
    · simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs₁ hs₂
      rw [← hs₁.2, ← hs₂.2]
    · simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs
      rcases hs with ⟨rfl, rfl⟩; exact Or.inl hfresh
  | @binOpArithSym _ _ bop o₀ o₁ v₀ v₁ σ' _ hbop heval₀ heval₁ hv₀ hv₁ _ hfresh =>
    have hbe₀ := heval₀.struct_props.1
    have hbe₁ := heval₁.struct_props.1
    obtain ⟨hw₁, hbs₀, _, hty₀⟩ :=
      evalOp_preserves_and_hasType (prog_hllc := prog_hllc) hw hw (.refl Ω) hbe₁ htys heval₀
    obtain ⟨hw₂, hbs₁, _, hty₁⟩ :=
      evalOp_preserves_and_hasType (prog_hllc := prog_hllc) hw hw₁ hbe₀ (.refl Ω') htys heval₁
    have he₀ : HasType prog_hllc Γ (translateOperand Ω o₀) .int := by
      simpa [isIntOrSymInt_valHLLCTy hv₀] using hty₀ Γ hw
    have he₁ : HasType prog_hllc Γ (translateOperand Ω o₁) .int := by
      simpa [isIntOrSymInt_valHLLCTy hv₁] using hty₁ Γ hw
    have hcons : (Val.sym σ' .int).SymConsistentHLLC Ω' Γ := by
      refine ⟨fun σ τ₁ τ₂ hs₁ hs₂ => ?_, fun σ τ hs => ?_⟩
      · simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs₁ hs₂
        rw [← hs₁.2, ← hs₂.2]
      · simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs
        rcases hs with ⟨rfl, rfl⟩; exact Or.inl hfresh
    refine ⟨L, rank, hw₂, (hbs₀.trans hbs₁).toRvalStep, rfl, hcons, fun _ _ => rfl,
      fun _ _ hb => by simp [Val.containsBorrowShrResWithTy] at hb, ?_⟩
    rcases hbop with rfl | rfl | rfl
    · exact .binop he₀ he₁ .add
    · exact .binop he₀ he₁ .sub
    · exact .binop he₀ he₁ .mul
  | @binOpCmpSym _ _ bop o₀ o₁ v₀ v₁ σ' _ hbop heval₀ heval₁ hv₀ hv₁ _ hfresh =>
    have hbe₀ := heval₀.struct_props.1
    have hbe₁ := heval₁.struct_props.1
    obtain ⟨hw₁, hbs₀, _, hty₀⟩ :=
      evalOp_preserves_and_hasType (prog_hllc := prog_hllc) hw hw (.refl Ω) hbe₁ htys heval₀
    obtain ⟨hw₂, hbs₁, _, hty₁⟩ :=
      evalOp_preserves_and_hasType (prog_hllc := prog_hllc) hw hw₁ hbe₀ (.refl Ω') htys heval₁
    have he₀ : HasType prog_hllc Γ (translateOperand Ω o₀) .int := by
      simpa [isIntOrSymInt_valHLLCTy hv₀] using hty₀ Γ hw
    have he₁ : HasType prog_hllc Γ (translateOperand Ω o₁) .int := by
      simpa [isIntOrSymInt_valHLLCTy hv₁] using hty₁ Γ hw
    have hcons : (Val.sym σ' .bool).SymConsistentHLLC Ω' Γ := by
      refine ⟨fun σ τ₁ τ₂ hs₁ hs₂ => ?_, fun σ τ hs => ?_⟩
      · simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs₁ hs₂
        rw [← hs₁.2, ← hs₂.2]
      · simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs
        rcases hs with ⟨rfl, rfl⟩; exact Or.inl hfresh
    refine ⟨L, rank, hw₂, (hbs₀.trans hbs₁).toRvalStep, rfl, hcons, fun _ _ => rfl,
      fun _ _ hb => by simp [Val.containsBorrowShrResWithTy] at hb, ?_⟩
    rcases hbop with rfl | rfl
    · exact .binop he₀ he₁ .le
    · exact .binop he₀ he₁ .eq

/-! ## 5. Refinement Typing Preservation (`ToAbsHLLC`, `MergeAbsHLLC`, `StateRelHLLC`) -/

theorem lookup?_letTupleEnv_nodup {xs : List Var} {τs : List HLLC.Ty} (tmpBase : Nat) (Γ : TyEnv)
    (hlen : xs.length = τs.length)
    (hnodup : xs.Nodup)
    (hne_tmp : ∀ x ∈ xs, ∀ d, tmpVar (tmpBase + d) ≠ x)
    {x : Var} {τ : HLLC.Ty} (hmem : (x, τ) ∈ xs.zip τs) :
    TyEnv.lookup? (letTupleEnv xs τs tmpBase Γ) x = some τ := by
  refine lookup?_letTupleEnv_of_consistent tmpBase Γ hlen hne_tmp hmem (fun τ' hmem' => ?_)
  clear hne_tmp
  induction xs generalizing τs with
  | nil => cases hmem
  | cons x₀ rest ih =>
    cases τs with
    | nil => cases hmem
    | cons τ₀ τs_rest =>
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hnot, hnodup'⟩
      rw [List.zip_cons_cons, List.mem_cons] at hmem hmem'
      rcases hmem with h₀ | h₁ <;> rcases hmem' with h₀' | h₁'
      · simp only [Prod.mk.injEq] at h₀ h₀'
        exact h₀'.2.trans h₀.2.symm
      · simp only [Prod.mk.injEq] at h₀
        rcases h₀ with ⟨rfl, _⟩
        exact False.elim (hnot (List.of_mem_zip h₁').1)
      · simp only [Prod.mk.injEq] at h₀'
        rcases h₀' with ⟨rfl, _⟩
        exact False.elim (hnot (List.of_mem_zip h₁).1)
      · exact ih (Nat.succ.inj hlen) hnodup' h₁ h₁'

private theorem nodup_map_tmpVar_range (base n : Nat) :
    ((List.range n).map (fun i => tmpVar (base + i))).Nodup := by
  suffices ∀ (xs : List Nat), xs.Nodup → (xs.map (fun i => tmpVar (base + i))).Nodup from
    this _ List.nodup_range
  intro xs hn
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons, List.map_cons, List.mem_map] at hn ⊢
    refine ⟨?_, ih hn.2⟩
    rintro ⟨y, hy, hEq⟩
    have hxy : y = x := by have := tmpVar_inj.mp hEq; omega
    exact hn.1 (hxy ▸ hy)

private theorem mem_zip_swap_map_snd {α : Type _} {qs : List (α × HLLC.Ty)} {xs : List Var}
    {q : α × HLLC.Ty} {x : Var} (hmem : (q, x) ∈ qs.zip xs) :
    (x, q.2) ∈ xs.zip (qs.map Prod.snd) := by
  induction qs generalizing xs with
  | nil => simp at hmem
  | cons q₀ qs_tl ih =>
    cases xs with
    | nil => simp at hmem
    | cons x₀ xs_tl =>
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem ⊢
      rcases hmem with ⟨rfl, rfl⟩ | htl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (ih htl)

@[simp]
theorem Val.length_activeLoansMutTyped (v : Val) :
    v.activeLoansMutTyped.length = v.activeLoansMut.length := by
  induction v <;> simp [Val.activeLoansMutTyped, Val.activeLoansMut, *]

@[simp]
theorem Val.length_activeBorrowsMutTyped (v : Val) :
    v.activeBorrowsMutTyped.length = v.activeBorrowsMut.length := by
  induction v <;> simp [Val.activeBorrowsMutTyped, Val.activeBorrowsMut, *]

@[simp]
theorem RegionAbs.length_loansMutTyped (A : RegionAbs) :
    A.loansMutTyped.length = A.numLoansMut := by
  unfold RegionAbs.loansMutTyped RegionAbs.numLoansMut RegionAbs.loansMut
  generalize A.vals = vs
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih]

@[simp]
theorem RegionAbs.length_borrowsMutTyped (A : RegionAbs) :
    A.borrowsMutTyped.length = A.numBorrowsMut := by
  unfold RegionAbs.borrowsMutTyped RegionAbs.numBorrowsMut RegionAbs.borrowsMut
  generalize A.vals = vs
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih]

@[simp]
theorem RegionAbs.length_loanMutTys (A : RegionAbs) :
    A.loanMutTys.length = A.numLoansMut := by
  simp [RegionAbs.loanMutTys]

@[simp]
theorem RegionAbs.length_borrowMutTys (A : RegionAbs) :
    A.borrowMutTys.length = A.numBorrowsMut := by
  simp [RegionAbs.borrowMutTys]

theorem Val.activeBorrowsMutTyped_eq_nil_of_hasNoBorrows {v : Val}
    (h : v.hasNoBorrows = Bool.true) : v.activeBorrowsMutTyped = [] := by
  induction v <;> simp_all [Val.hasNoBorrows, Val.activeBorrowsMutTyped]

theorem Val.activeLoansMutTyped_eq_nil_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) : v.activeLoansMutTyped = [] := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.activeLoansMutTyped]

theorem Val.activeLoansMutTyped_eq_nil_of_isPlainVal {v : Val}
    (h : v.isPlainVal = Bool.true) : v.activeLoansMutTyped = [] := by
  induction v <;> simp_all [Val.isPlainVal, Val.activeLoansMutTyped]

theorem Val.activeBorrowsMutTyped_eq_nil_of_isPlainVal {v : Val}
    (h : v.isPlainVal = Bool.true) : v.activeBorrowsMutTyped = [] := by
  exact Val.activeBorrowsMutTyped_eq_nil_of_hasNoBorrows (hasNoBorrows_of_isPlainVal h)

theorem Val.isBot_false_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.isBot = Bool.false := by
  cases v <;> simp_all [Val.isPlainVal, Val.isBot]

theorem reconstructBorrowedVal_hasType {prog_hllc : HLLC.Prog} {Γ : TyEnv}
    {L : Loan → HLLC.Ty} (v : Val) {e_u : HLLC.Expr} {table : List ((Loan × HLLC.Ty) × Var)}
    (he : HasType prog_hllc Γ e_u (valHLLCTy L v))
    (htable : ∀ q x, (q, x) ∈ table → TyEnv.lookup? Γ x = some q.2) :
    HasType prog_hllc Γ (reconstructBorrowedVal v e_u table) (valHLLCTy L v) := by
  induction v generalizing e_u with
  | loanMut ℓ τ =>
    exact lookupLoanVarExpr_hasType htable (ℓ, eraseTySharp τ)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [reconstructBorrowedVal]
    split
    · exact he
    · exact .pair (ih₀ (.fst he)) (ih₁ (.snd he))
  | left v₀ τ₁ ih =>
    simp only [reconstructBorrowedVal]
    split
    · exact he
    · refine .inl (ih ?_)
      exact .matchSum he (.var (TyEnv.lookup?_cons_self _ _ _)) .panic
  | right v₀ τ₀ ih =>
    simp only [reconstructBorrowedVal]
    split
    · exact he
    · refine .inr (ih ?_)
      exact .matchSum he .panic (.var (TyEnv.lookup?_cons_self _ _ _))
  | borrowMut _ v₀ ih => exact ih he
  | loanShr _ v₀ ih => exact ih he
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => exact he

theorem argsHaveType_append {prog_hllc : HLLC.Prog} {Γ : TyEnv}
    {es₁ es₂ : List HLLC.Expr} {τs₁ τs₂ : List HLLC.Ty}
    (h₁ : ArgsHaveType prog_hllc Γ es₁ τs₁) (h₂ : ArgsHaveType prog_hllc Γ es₂ τs₂) :
    ArgsHaveType prog_hllc Γ (es₁ ++ es₂) (τs₁ ++ τs₂) := by
  induction es₁ generalizing τs₁ with
  | nil => cases h₁; exact h₂
  | cons _ _ ih =>
    cases h₁ with
    | cons he hrest => exact .cons he (ih hrest)

theorem extractBorrowsMutExprs_hasType {prog_hllc : HLLC.Prog} {Γ : TyEnv}
    {L : Loan → HLLC.Ty} (v : Val) {e_u : HLLC.Expr} {table : List ((Loan × HLLC.Ty) × Var)}
    (he : HasType prog_hllc Γ e_u (valHLLCTy L v))
    (htable : ∀ q x, (q, x) ∈ table → TyEnv.lookup? Γ x = some q.2) :
    ArgsHaveType prog_hllc Γ (extractBorrowsMutExprs v e_u table)
      (v.activeBorrowsMutTyped.map Prod.snd) := by
  induction v generalizing e_u with
  | borrowMut ℓ w =>
    simp only [extractBorrowsMutExprs, Val.activeBorrowsMutTyped, List.map_cons, List.map_nil]
    rw [← valHLLCTy_eq_eraseTySharp_ty L w]
    exact .cons (reconstructBorrowedVal_hasType w he htable) .nil
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [extractBorrowsMutExprs, Val.activeBorrowsMutTyped, List.map_append]
    exact argsHaveType_append (ih₀ (.fst he)) (ih₁ (.snd he))
  | left v₀ τ₁ ih =>
    simp only [extractBorrowsMutExprs, Val.activeBorrowsMutTyped]
    exact ih (.matchSum he (.var (TyEnv.lookup?_cons_self _ _ _)) .panic)
  | right v₀ τ₀ ih =>
    simp only [extractBorrowsMutExprs, Val.activeBorrowsMutTyped]
    exact ih (.matchSum he .panic (.var (TyEnv.lookup?_cons_self _ _ _)))
  | loanShr _ v₀ ih =>
    exact ih he
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    exact .nil

theorem ToAbs.struct_props {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    (v.hasNoBorrows = Bool.true →
      ∀ A ∈ As, ∀ u ∈ A.vals, u.hasNoBorrows = Bool.true) ∧
    (∀ A ∈ As, ∀ u ∈ A.vals, ∀ σ τ,
      u.containsSymWithTy σ τ = Bool.true → v.containsSymWithTy σ τ = Bool.true) ∧
    (∀ A ∈ As, ∀ u ∈ A.vals, ∀ ℓ w,
      u.containsLoanShrWithVal ℓ w = Bool.true → v.containsLoanShrWithVal ℓ w = Bool.true) ∧
    (∀ A ∈ As, ∀ u ∈ A.vals, ∀ ℓ τ,
      u.containsBorrowShrResWithTy ℓ τ = Bool.true → v.containsBorrowShrResWithTy ℓ τ = Bool.true) := by
  induction h with
  | empty _ =>
    exact ⟨fun _ _ hA => False.elim (List.not_mem_nil hA),
      fun _ hA => False.elim (List.not_mem_nil hA),
      fun _ hA => False.elim (List.not_mem_nil hA),
      fun _ hA => False.elim (List.not_mem_nil hA)⟩
  | plain absId regions _ =>
    refine ⟨fun hnb A hA u hu => ?_, fun A hA u hu _ _ hs => ?_,
      fun A hA u hu _ _ hls => ?_, fun A hA u hu _ _ hb => ?_⟩
    · rcases List.mem_singleton.mp hA with rfl
      rcases List.mem_singleton.mp hu with rfl; exact hnb
    · rcases List.mem_singleton.mp hA with rfl
      rcases List.mem_singleton.mp hu with rfl; exact hs
    · rcases List.mem_singleton.mp hA with rfl
      rcases List.mem_singleton.mp hu with rfl; exact hls
    · rcases List.mem_singleton.mp hA with rfl
      rcases List.mem_singleton.mp hu with rfl; exact hb
  | sumLeft _ ih =>
    obtain ⟨hnb, hsym, hshr, hbor⟩ := ih
    exact ⟨hnb, hsym, hshr, hbor⟩
  | sumRight _ ih =>
    obtain ⟨hnb, hsym, hshr, hbor⟩ := ih
    exact ⟨hnb, hsym, hshr, hbor⟩
  | pair _ _ _ ihl ihr =>
    obtain ⟨hnb_l, hsym_l, hshr_l, hbor_l⟩ := ihl
    obtain ⟨hnb_r, hsym_r, hshr_r, hbor_r⟩ := ihr
    refine ⟨fun hnb A hA u hu => ?_, fun A hA u hu σ τ hs => ?_,
      fun A hA u hu ℓ w hls => ?_, fun A hA u hu ℓ τ hb => ?_⟩
    · simp only [Val.hasNoBorrows, Bool.and_eq_true] at hnb
      rcases List.mem_append.mp hA with hAl | hAr
      · exact hnb_l hnb.1 A hAl u hu
      · exact hnb_r hnb.2 A hAr u hu
    · simp only [Val.containsSymWithTy, Bool.or_eq_true]
      rcases List.mem_append.mp hA with hAl | hAr
      · exact Or.inl (hsym_l A hAl u hu σ τ hs)
      · exact Or.inr (hsym_r A hAr u hu σ τ hs)
    · simp only [Val.containsLoanShrWithVal, Bool.or_eq_true]
      rcases List.mem_append.mp hA with hAl | hAr
      · exact Or.inl (hshr_l A hAl u hu ℓ w hls)
      · exact Or.inr (hshr_r A hAr u hu ℓ w hls)
    · simp only [Val.containsBorrowShrResWithTy, Bool.or_eq_true]
      rcases List.mem_append.mp hA with hAl | hAr
      · exact Or.inl (hbor_l A hAl u hu ℓ τ hb)
      · exact Or.inr (hbor_r A hAr u hu ℓ τ hb)
  | sharedBorrow _ _ _ _ =>
    refine ⟨fun hnb => by simp [Val.hasNoBorrows] at hnb,
      fun A hA u hu _ _ hs => ?_, fun A hA u hu _ _ hls => ?_, fun A hA u hu _ _ hb => ?_⟩
    · rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hu with rfl
      simp [Val.containsSymWithTy] at hs
    · rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hu with rfl
      simp [Val.containsLoanShrWithVal] at hls
    · rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hu with rfl; exact hb
  | sharedLoan absId regions ℓ v₀ =>
    refine ⟨fun hnb A hA u hu => ?_, fun A hA u hu _ _ hs => ?_,
      fun A hA u hu _ _ hls => ?_, fun A hA u hu _ _ hb => ?_⟩
    · rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hu with rfl; exact hnb
    · rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hu with rfl; exact hs
    · rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hu with rfl; exact hls
    · rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hu with rfl; exact hb
  | mutLoan _ _ _ _ =>
    refine ⟨fun _ A hA u hu => ?_, fun A hA u hu _ _ hs => ?_,
      fun A hA u hu _ _ hls => ?_, fun A hA u hu _ _ hb => ?_⟩
    · rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hu with rfl; rfl
    · rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hu with rfl
      simp [Val.containsSymWithTy] at hs
    · rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hu with rfl
      simp [Val.containsLoanShrWithVal] at hls
    · rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hu with rfl
      simp [Val.containsBorrowShrResWithTy] at hb
  | mutBorrow _ _ _ _ _ _ _ ih =>
    obtain ⟨_, hsym_in, hshr_in, hbor_in⟩ := ih
    refine ⟨fun hnb => by simp [Val.hasNoBorrows] at hnb,
      fun A hA u hu σ τ hs => ?_, fun A hA u hu ℓ' w hls => ?_, fun A hA u hu ℓ' τ' hb => ?_⟩
    · rcases List.mem_singleton.mp hA with rfl
      rcases List.mem_cons.mp hu with rfl | hmem
      · simp [Val.containsSymWithTy] at hs
      · obtain ⟨B, hB, huB⟩ := List.mem_flatMap.mp hmem
        exact hsym_in B hB u huB σ τ hs
    · rcases List.mem_singleton.mp hA with rfl
      rcases List.mem_cons.mp hu with rfl | hmem
      · simp [Val.containsLoanShrWithVal] at hls
      · obtain ⟨B, hB, huB⟩ := List.mem_flatMap.mp hmem
        exact hshr_in B hB u huB ℓ' w hls
    · rcases List.mem_singleton.mp hA with rfl
      rcases List.mem_cons.mp hu with rfl | hmem
      · simp [Val.containsBorrowShrResWithTy] at hb
      · obtain ⟨B, hB, huB⟩ := List.mem_flatMap.mp hmem
        exact hbor_in B hB u huB ℓ' τ' hb

/-- Typing transformer for `ToAbsHLLC e_u v As k idx k_out`: extends `Γ` with `backVar A.absId ↦ A.backFnTy`
    for all `A ∈ As` and temporary variables `tmpVar (idx + d)`, preserving all other bindings in `Γ`. -/
theorem toAbsHLLC_hasType {prog_hllc : HLLC.Prog} {L : Loan → HLLC.Ty}
    {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs} {k k_out : HLLC.Expr} {idx : Nat}
    (hto : ToAbsHLLC e_u v As k idx k_out)
    {Γ : TyEnv} {τ_out : HLLC.Ty}
    (he : ∀ Γ',
      (∀ x, (∀ d, x ≠ tmpVar (idx + d)) → (∀ A ∈ As, x ≠ backVar A.absId) →
        TyEnv.lookup? Γ' x = TyEnv.lookup? Γ x) →
      HasType prog_hllc Γ' e_u (valHLLCTy L v))
    (hk : ∀ Γ',
      (∀ x, (∀ d, x ≠ tmpVar (idx + d)) → (∀ A ∈ As, x ≠ backVar A.absId) →
        TyEnv.lookup? Γ' x = TyEnv.lookup? Γ x) →
      (∀ A ∈ As, TyEnv.lookup? Γ' (backVar A.absId) = some A.backFnTy) →
      HasType prog_hllc Γ' k τ_out) :
    HasType prog_hllc Γ k_out τ_out := by
  induction hto generalizing Γ with
  | empty _ =>
    exact hk Γ (fun _ _ _ => rfl) (fun _ h => by cases h)
  | @plain _ absId regions v₀ _ _ hplain =>
    let A : RegionAbs := { absId := absId, regions := regions, vals := [v₀] }
    have hbfn : A.backFnTy = .fn .unit .unit := by
      simp [A, RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
        RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped,
        Val.activeLoansMutTyped_eq_nil_of_isPlainVal hplain,
        Val.activeBorrowsMutTyped_eq_nil_of_isPlainVal hplain, mkTupleTy]
    refine .letIn (τ₁ := A.backFnTy) (by rw [hbfn]; exact .val (.lam (.val .litUnit))) ?_
    refine hk ((backVar absId, A.backFnTy) :: Γ) (fun x _ hneA => ?_) (fun B hB => ?_)
    · exact HLLC.TyEnv.lookup?_cons_ne (hneA A (List.mem_singleton.mpr rfl)).symm
    · rcases List.mem_singleton.mp hB with rfl
      exact TyEnv.lookup?_cons_self _ _ _
  | sharedBorrow absId regions ℓ τ =>
    let A : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ τ] }
    have hbfn : A.backFnTy = .fn .unit .unit := rfl
    refine .letIn (τ₁ := A.backFnTy) (by rw [hbfn]; exact .val (.lam (.val .litUnit))) ?_
    refine hk ((backVar absId, A.backFnTy) :: Γ) (fun x _ hneA => ?_) (fun B hB => ?_)
    · exact HLLC.TyEnv.lookup?_cons_ne (hneA A (List.mem_singleton.mpr rfl)).symm
    · rcases List.mem_singleton.mp hB with rfl
      exact TyEnv.lookup?_cons_self _ _ _
  | @sharedLoan e_u absId regions ℓ v₀ _ idx =>
    let A : RegionAbs := { absId := absId, regions := regions, vals := [.loanShr ℓ v₀] }
    let loansTyped := v₀.activeLoansMutTyped
    let q := loansTyped.length
    let param := tmpVar idx
    let loanVars := (List.range q).map (fun i => tmpVar (idx + 1 + i))
    let table := loansTyped.zip loanVars
    have hbfn : A.backFnTy = .fn (mkTupleTy (loansTyped.map Prod.snd))
        (mkTupleTy (v₀.activeBorrowsMutTyped.map Prod.snd)) := by
      simp [A, RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
        RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped,
        Val.activeLoansMutTyped, Val.activeBorrowsMutTyped, loansTyped]
    unfold synthesizeToAbsSharedLoan
    dsimp only []
    change HasType prog_hllc Γ
      (.letIn (backVar absId)
        (.lam param (letTuple loanVars (.var param)
          (mkTupleExpr (extractBorrowsMutExprs v₀ e_u table)) (idx + 1 + q))) _) τ_out
    refine .letIn (τ₁ := A.backFnTy) ?_ ?_
    · rw [hbfn]
      refine .lam ?_
      refine hasType_letTuple (τs := loansTyped.map Prod.snd) (idx + 1 + q)
        (by simp [loanVars, q])
        (fun x hx d => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
          have hi_lt := List.mem_range.mp hi
          intro hEq; have := tmpVar_inj.mp hEq; omega)
        (.var (TyEnv.lookup?_cons_self _ _ _))
        ?_
      refine hasType_mkTupleExpr (extractBorrowsMutExprs_hasType (L := L) v₀ ?_ (fun p_q x hmem => ?_))
      · change HasType prog_hllc _ e_u (valHLLCTy L (.loanShr ℓ v₀))
        refine he _ (fun x htmp _ => ?_)
        rw [lookup?_letTupleEnv_of_ne loanVars (loansTyped.map Prod.snd) (idx + 1 + q) _
          (fun y hy => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
            have := htmp (1 + i)
            simpa [Nat.add_assoc] using this.symm)
          (fun d => by
            have := htmp (1 + q + d)
            simpa [Nat.add_assoc] using this.symm)]
        exact HLLC.TyEnv.lookup?_cons_ne (by simpa [param] using (htmp 0).symm)
      · exact lookup?_letTupleEnv_nodup (idx + 1 + q) _
          (by simp [q])
          (nodup_map_tmpVar_range (idx + 1) q)
          (fun y hy d => by
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
            have hi_lt := List.mem_range.mp hi
            intro hEq; have := tmpVar_inj.mp hEq; omega)
          (mem_zip_swap_map_snd hmem)
    · refine hk ((backVar absId, A.backFnTy) :: Γ) (fun x _ hneA => ?_) (fun B hB => ?_)
      · exact HLLC.TyEnv.lookup?_cons_ne (hneA A (List.mem_singleton.mpr rfl)).symm
      · rcases List.mem_singleton.mp hB with rfl
        exact TyEnv.lookup?_cons_self _ _ _
  | mutLoan absId regions ℓ τ =>
    let A : RegionAbs := { absId := absId, regions := regions, vals := [.loanMut ℓ τ] }
    have hbfn : A.backFnTy = .fn (eraseTySharp τ) .unit := rfl
    refine .letIn (τ₁ := A.backFnTy) (by rw [hbfn]; exact .val (.lam (.val .litUnit))) ?_
    refine hk ((backVar absId, A.backFnTy) :: Γ) (fun x _ hneA => ?_) (fun B hB => ?_)
    · exact HLLC.TyEnv.lookup?_cons_ne (hneA A (List.mem_singleton.mpr rfl)).symm
    · rcases List.mem_singleton.mp hB with rfl
      exact TyEnv.lookup?_cons_self _ _ _
  | @sumLeft e_u v' τ₁ As _ _ idx _ ih =>
    have hm : HasType prog_hllc Γ
        (.matchSum e_u (tmpVar (idx + 1)) (.var (tmpVar (idx + 1))) (tmpVar (idx + 1)) .panic)
        (valHLLCTy L v') :=
      .matchSum (he Γ (fun _ _ _ => rfl)) (.var (TyEnv.lookup?_cons_self _ _ _)) .panic
    refine .letIn hm (ih (fun Γ' hΓ' => .var ?_) (fun Γ' hΓ' habs => hk Γ' (fun x htmp hneA => ?_) habs))
    · rw [hΓ' (tmpVar idx)
        (fun d hd => by have := tmpVar_inj.mp hd; omega)
        (fun A _ => (backVar_ne_tmpVar A.absId idx).symm)]
      exact TyEnv.lookup?_cons_self _ _ _
    · rw [hΓ' x (fun d => by have := htmp (2 + d); simpa [Nat.add_assoc] using this) hneA]
      exact HLLC.TyEnv.lookup?_cons_ne (by simpa using (htmp 0).symm)
  | @sumRight e_u v' τ₀ As _ _ idx _ ih =>
    have hm : HasType prog_hllc Γ
        (.matchSum e_u (tmpVar (idx + 1)) .panic (tmpVar (idx + 1)) (.var (tmpVar (idx + 1))))
        (valHLLCTy L v') :=
      .matchSum (he Γ (fun _ _ _ => rfl)) .panic (.var (TyEnv.lookup?_cons_self _ _ _))
    refine .letIn hm (ih (fun Γ' hΓ' => .var ?_) (fun Γ' hΓ' habs => hk Γ' (fun x htmp hneA => ?_) habs))
    · rw [hΓ' (tmpVar idx)
        (fun d hd => by have := tmpVar_inj.mp hd; omega)
        (fun A _ => (backVar_ne_tmpVar A.absId idx).symm)]
      exact TyEnv.lookup?_cons_self _ _ _
    · rw [hΓ' x (fun d => by have := htmp (2 + d); simpa [Nat.add_assoc] using this) hneA]
      exact HLLC.TyEnv.lookup?_cons_ne (by simpa using (htmp 0).symm)
  | @pair e_u v_l v_r As_l As_r _ _ _ idx _ _ hdisj ihl ihr =>
    have he_fst : HasType prog_hllc Γ (.fst e_u) (valHLLCTy L v_l) :=
      .fst (he Γ (fun _ _ _ => rfl))
    let Γ₁ := (tmpVar idx, valHLLCTy L v_l) :: Γ
    have he_snd : HasType prog_hllc Γ₁ (.snd e_u) (valHLLCTy L v_r) := by
      refine .snd (he Γ₁ (fun x htmp _ => ?_))
      exact HLLC.TyEnv.lookup?_cons_ne (by simpa using (htmp 0).symm)
    let Γ₂ := (tmpVar (idx + 1), valHLLCTy L v_r) :: Γ₁
    refine .letIn he_fst (.letIn he_snd ?_)
    refine ihl (Γ := Γ₂)
      (fun Γ' hΓ' => .var (by
        rw [hΓ' (tmpVar idx)
          (fun d hd => by have := tmpVar_inj.mp hd; omega)
          (fun A _ => (backVar_ne_tmpVar A.absId idx).symm)]
        rw [HLLC.TyEnv.lookup?_cons_ne (fun hEq => by have := tmpVar_inj.mp hEq; omega)]
        exact TyEnv.lookup?_cons_self _ _ _))
      (fun Γ_mid hΓ_mid habs_l => ?_)
    refine ihr (Γ := Γ_mid)
      (fun Γ' hΓ' => .var (by
        rw [hΓ' (tmpVar (idx + 1))
          (fun d hd => by have := tmpVar_inj.mp hd; omega)
          (fun A _ => (backVar_ne_tmpVar A.absId (idx + 1)).symm)]
        rw [hΓ_mid (tmpVar (idx + 1))
          (fun d hd => by have := tmpVar_inj.mp hd; omega)
          (fun A _ => (backVar_ne_tmpVar A.absId (idx + 1)).symm)]
        exact TyEnv.lookup?_cons_self _ _ _))
      (fun Γ_end hΓ_end habs_r => hk Γ_end (fun x htmp hneA => ?_) (fun A hA => ?_))
    · rw [hΓ_end x
        (fun d => by have := htmp (2 + d); simpa [Nat.add_assoc] using this)
        (fun A hA => hneA A (List.mem_append_right _ hA))]
      rw [hΓ_mid x
        (fun d => by have := htmp (2 + d); simpa [Nat.add_assoc] using this)
        (fun A hA => hneA A (List.mem_append_left _ hA))]
      rw [HLLC.TyEnv.lookup?_cons_ne (by simpa [Nat.add_comm] using (htmp 1).symm)]
      exact HLLC.TyEnv.lookup?_cons_ne (by simpa using (htmp 0).symm)
    · rcases List.mem_append.mp hA with hAl | hAr
      · rw [hΓ_end (backVar A.absId)
          (fun d => backVar_ne_tmpVar A.absId (idx + 2 + d))
          (fun B hB hEq => hdisj A.absId (List.mem_map_of_mem hAl)
            (backVar_inj.mp hEq ▸ List.mem_map_of_mem hB))]
        exact habs_l A hAl
      · exact habs_r A hAr
  | @mutBorrow e_u ℓ v₀ As_in absId regions τ _ idx hnoBorBot hinner _ _ hty =>
    let A_out : RegionAbs :=
      { absId := absId
        regions := regions
        vals := .borrowMut ℓ (.ignored τ) :: As_in.flatMap RegionAbs.vals }
    have hnb : v₀.hasNoBorrows = Bool.true := hasNoBorrows_of_hasNoBorrowsOrBot hnoBorBot
    have hbor_nil : ((As_in.flatMap RegionAbs.vals).flatMap Val.activeBorrowsMutTyped) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro u hu
      obtain ⟨B, hB, huB⟩ := List.mem_flatMap.mp hu
      exact Val.activeBorrowsMutTyped_eq_nil_of_hasNoBorrows (hinner.struct_props.1 hnb B hB u huB)
    let loansTyped := (As_in.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped
    let q := loansTyped.length
    let param := tmpVar idx
    let loanVars := (List.range q).map (fun i => tmpVar (idx + 1 + i))
    let table := loansTyped.zip loanVars
    have hbfn : A_out.backFnTy = .fn (mkTupleTy (loansTyped.map Prod.snd)) (eraseTySharp τ) := by
      simp [A_out, RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
        RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped,
        Val.activeLoansMutTyped, Val.activeBorrowsMutTyped, Val.ty, hbor_nil, mkTupleTy, loansTyped]
    have hv₀_ty : valHLLCTy L v₀ = eraseTySharp τ := by
      rw [valHLLCTy_eq_eraseTySharp_of_hasNoBorrows L hnb, hty]
    unfold synthesizeToAbsMutBorrow
    dsimp only []
    change HasType prog_hllc Γ
      (.letIn (backVar absId)
        (.lam param (letTuple loanVars (.var param) (reconstructBorrowedVal v₀ e_u table) (idx + 1 + q))) _) τ_out
    refine .letIn (τ₁ := A_out.backFnTy) ?_ ?_
    · rw [hbfn]
      refine .lam ?_
      refine hasType_letTuple (τs := loansTyped.map Prod.snd) (idx + 1 + q)
        (by simp [loanVars, q])
        (fun x hx d => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
          have hi_lt := List.mem_range.mp hi
          intro hEq; have := tmpVar_inj.mp hEq; omega)
        (.var (TyEnv.lookup?_cons_self _ _ _))
        ?_
      rw [← hv₀_ty]
      refine reconstructBorrowedVal_hasType v₀ ?_ (fun p_q x hmem => ?_)
      · change HasType prog_hllc _ e_u (valHLLCTy L (.borrowMut ℓ v₀))
        refine he _ (fun x htmp _ => ?_)
        rw [lookup?_letTupleEnv_of_ne loanVars (loansTyped.map Prod.snd) (idx + 1 + q) _
          (fun y hy => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
            have := htmp (1 + i)
            simpa [Nat.add_assoc] using this.symm)
          (fun d => by
            have := htmp (1 + q + d)
            simpa [Nat.add_assoc] using this.symm)]
        exact HLLC.TyEnv.lookup?_cons_ne (by simpa [param] using (htmp 0).symm)
      · exact lookup?_letTupleEnv_nodup (idx + 1 + q) _
          (by simp [q])
          (nodup_map_tmpVar_range (idx + 1) q)
          (fun y hy d => by
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
            have hi_lt := List.mem_range.mp hi
            intro hEq; have := tmpVar_inj.mp hEq; omega)
          (mem_zip_swap_map_snd hmem)
    · refine hk ((backVar absId, A_out.backFnTy) :: Γ) (fun x _ hneA => ?_) (fun B hB => ?_)
      · exact HLLC.TyEnv.lookup?_cons_ne (hneA A_out (List.mem_singleton.mpr rfl)).symm
      · rcases List.mem_singleton.mp hB with rfl
        exact TyEnv.lookup?_cons_self _ _ _

theorem MergeAbs.struct_props {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) :
    (∀ u ∈ A.vals, u ∈ A₀.vals ∨ u ∈ A₁.vals) ∧
    (∀ ℓ, (A₀.containsLoanShr ℓ = Bool.true ∨ A₁.containsLoanShr ℓ = Bool.true) →
      A.containsLoanShr ℓ = Bool.true) := by
  induction h with
  | union A₀ A₁ absId =>
    refine ⟨fun u hu => List.mem_append.mp hu, fun ℓ hls => ?_⟩
    simp only [RegionAbs.containsLoanShr, List.any_append, Bool.or_eq_true]
    exact hls
  | mutCancel hvals₀ hvals₁ _ ih =>
    obtain ⟨hsub, hkeep⟩ := ih
    refine ⟨fun u hu => ?_, fun ℓ hls => hkeep ℓ ?_⟩
    · rcases hsub u hu with h₀ | h₁
      · left; rw [hvals₀]
        rcases List.mem_append.mp h₀ with hp | hs
        · exact List.mem_append_left _ (List.mem_append_left _ hp)
        · exact List.mem_append_right _ hs
      · right; rw [hvals₁]
        rcases List.mem_append.mp h₁ with hp | hs
        · exact List.mem_append_left _ (List.mem_append_left _ hp)
        · exact List.mem_append_right _ hs
    · rcases hls with h₀ | h₁
      · left
        rw [RegionAbs.containsLoanShr, hvals₀] at h₀
        simp only [List.any_append, List.any_cons, List.any_nil, Val.containsLoanShr,
          Bool.or_false, Bool.or_eq_true] at h₀
        simp only [RegionAbs.containsLoanShr, List.any_append, Bool.or_eq_true]
        exact h₀
      · right
        rw [RegionAbs.containsLoanShr, hvals₁] at h₁
        simp only [List.any_append, List.any_cons, List.any_nil, Val.containsLoanShr,
          Bool.or_false, Bool.or_eq_true] at h₁
        simp only [RegionAbs.containsLoanShr, List.any_append, Bool.or_eq_true]
        exact h₁
  | sharedCancel _ hvals₁ _ ih =>
    obtain ⟨hsub, hkeep⟩ := ih
    refine ⟨fun u hu => ?_, fun ℓ hls => hkeep ℓ ?_⟩
    · rcases hsub u hu with h₀ | h₁
      · exact Or.inl h₀
      · right; rw [hvals₁]
        rcases List.mem_append.mp h₁ with hp | hs
        · exact List.mem_append_left _ (List.mem_append_left _ hp)
        · exact List.mem_append_right _ hs
    · rcases hls with h₀ | h₁
      · exact Or.inl h₀
      · right
        rw [RegionAbs.containsLoanShr, hvals₁] at h₁
        simp only [List.any_append, List.any_cons, List.any_nil, Val.containsLoanShr,
          Bool.or_false, Bool.or_eq_true] at h₁
        simp only [RegionAbs.containsLoanShr, List.any_append, Bool.or_eq_true]
        exact h₁

theorem synthesizeMergeAbsCont_hasType {prog_hllc : HLLC.Prog} {Γ : TyEnv}
    {A₀ A₁ A : RegionAbs} {k : HLLC.Expr} {τ_out : HLLC.Ty}
    (hA₀ : TyEnv.lookup? Γ (backVar A₀.absId) = some A₀.backFnTy)
    (hA₁ : TyEnv.lookup? Γ (backVar A₁.absId) = some A₁.backFnTy)
    (hk : HasType prog_hllc ((backVar A.absId, A.backFnTy) :: Γ) k τ_out) :
    HasType prog_hllc Γ (synthesizeMergeAbsCont A₀ A₁ A k) τ_out := by
  unfold synthesizeMergeAbsCont
  let m := A.numLoansMut
  let m₁ := A₁.numLoansMut
  let n₀ := A₀.numBorrowsMut
  let n₁ := A₁.numBorrowsMut
  let inVars := (List.range m).map (fun i => tmpVar (1 + i))
  let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
  let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
  let inTable := A.loansMutTyped.zip inVars
  let outTable₁ := A₁.borrowsMutTyped.zip outVars₁
  let outTable₀ := A₀.borrowsMutTyped.zip outVars₀
  let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
  refine .letIn (τ₁ := A.backFnTy) (.lam ?_) hk
  let Γ₀ : TyEnv := (tmpVar 0, mkTupleTy A.loanMutTys) :: Γ
  let Γ₁ : TyEnv := letTupleEnv inVars A.loanMutTys tmpScratch Γ₀
  let Γ₂ : TyEnv := letTupleEnv outVars₁ A₁.borrowMutTys (tmpScratch + inVars.length) Γ₁
  let Γ₃ : TyEnv := letTupleEnv outVars₀ A₀.borrowMutTys (tmpScratch + inVars.length + outVars₁.length) Γ₂
  have hin_lookup : ∀ q x, (q, x) ∈ inTable → TyEnv.lookup? Γ₁ x = some q.2 := by
    intro q x hmem
    exact lookup?_letTupleEnv_nodup tmpScratch Γ₀
      (by simp [m])
      (nodup_map_tmpVar_range 1 m)
      (fun y hy d => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
        have := List.mem_range.mp hi
        intro hEq; have := tmpVar_inj.mp hEq; omega)
      (mem_zip_swap_map_snd hmem)
  have hcall₁ : HasType prog_hllc Γ₁
      (.app (.var (backVar A₁.absId)) (mkTupleExpr (A₁.loansMutTyped.map (lookupLoanVarExpr inTable))))
      (mkTupleTy A₁.borrowMutTys) := by
    have hfn₁ : TyEnv.lookup? Γ₁ (backVar A₁.absId) = some A₁.backFnTy := by
      rw [lookup?_letTupleEnv_of_ne inVars A.loanMutTys tmpScratch Γ₀
        (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact (backVar_ne_tmpVar _ _).symm)
        (fun d => (backVar_ne_tmpVar _ _).symm)]
      rw [HLLC.TyEnv.lookup?_cons_ne (backVar_ne_tmpVar A₁.absId 0).symm]
      exact hA₁
    exact .app (.var hfn₁) (hasType_mkTupleExpr (argsHaveType_of_forall A₁.loansMutTyped
      (lookupLoanVarExpr inTable) Prod.snd (fun p _ => lookupLoanVarExpr_hasType hin_lookup p)))
  have hout₁_lookup : ∀ q x, (q, x) ∈ outTable₁ → TyEnv.lookup? Γ₂ x = some q.2 := by
    intro q x hmem
    exact lookup?_letTupleEnv_nodup (tmpScratch + inVars.length) Γ₁
      (by simp [n₁])
      (nodup_map_tmpVar_range (1 + m) n₁)
      (fun y hy d => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
        have := List.mem_range.mp hi
        intro hEq; have := tmpVar_inj.mp hEq; omega)
      (mem_zip_swap_map_snd hmem)
  have hin_lookup₂ : ∀ q x, (q, x) ∈ inTable → TyEnv.lookup? Γ₂ x = some q.2 := by
    intro q x hmem
    have hx_in : x ∈ inVars := (List.of_mem_zip hmem).2
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx_in
    have hi_lt := List.mem_range.mp hi
    rw [lookup?_letTupleEnv_of_ne outVars₁ A₁.borrowMutTys (tmpScratch + inVars.length) Γ₁
      (fun y hy => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
        intro hEq; have := tmpVar_inj.mp hEq; omega)
      (fun d => by intro hEq; have := tmpVar_inj.mp hEq; omega)]
    exact hin_lookup q (tmpVar (1 + i)) hmem
  have hcall₀ : HasType prog_hllc Γ₂
      (.app (.var (backVar A₀.absId)) (mkTupleExpr (A₀.loansMutTyped.map (lookupLoanVarExpr (outTable₁ ++ inTable)))))
      (mkTupleTy A₀.borrowMutTys) := by
    have hfn₀ : TyEnv.lookup? Γ₂ (backVar A₀.absId) = some A₀.backFnTy := by
      rw [lookup?_letTupleEnv_of_ne outVars₁ A₁.borrowMutTys (tmpScratch + inVars.length) Γ₁
        (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact (backVar_ne_tmpVar _ _).symm)
        (fun d => (backVar_ne_tmpVar _ _).symm)]
      rw [lookup?_letTupleEnv_of_ne inVars A.loanMutTys tmpScratch Γ₀
        (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact (backVar_ne_tmpVar _ _).symm)
        (fun d => (backVar_ne_tmpVar _ _).symm)]
      rw [HLLC.TyEnv.lookup?_cons_ne (backVar_ne_tmpVar A₀.absId 0).symm]
      exact hA₀
    refine .app (.var hfn₀) (hasType_mkTupleExpr (argsHaveType_of_forall A₀.loansMutTyped
      (lookupLoanVarExpr (outTable₁ ++ inTable)) Prod.snd (fun p _ => lookupLoanVarExpr_hasType ?_ p)))
    intro q x hmem
    rcases List.mem_append.mp hmem with h₁ | h₂
    · exact hout₁_lookup q x h₁
    · exact hin_lookup₂ q x h₂
  have hout₀_lookup : ∀ q x, (q, x) ∈ outTable₀ → TyEnv.lookup? Γ₃ x = some q.2 := by
    intro q x hmem
    exact lookup?_letTupleEnv_nodup (tmpScratch + inVars.length + outVars₁.length) Γ₂
      (by simp [n₀])
      (nodup_map_tmpVar_range (1 + m + n₁) n₀)
      (fun y hy d => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
        have := List.mem_range.mp hi
        intro hEq; have := tmpVar_inj.mp hEq; omega)
      (mem_zip_swap_map_snd hmem)
  have hout₁_lookup₃ : ∀ q x, (q, x) ∈ outTable₁ → TyEnv.lookup? Γ₃ x = some q.2 := by
    intro q x hmem
    have hx_out₁ : x ∈ outVars₁ := (List.of_mem_zip hmem).2
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx_out₁
    have hi_lt := List.mem_range.mp hi
    rw [lookup?_letTupleEnv_of_ne outVars₀ A₀.borrowMutTys (tmpScratch + inVars.length + outVars₁.length) Γ₂
      (fun y hy => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
        intro hEq; have := tmpVar_inj.mp hEq; omega)
      (fun d => by intro hEq; have := tmpVar_inj.mp hEq; omega)]
    exact hout₁_lookup q (tmpVar (1 + m + i)) hmem
  have hmerged : HasType prog_hllc Γ₃
      (mkTupleExpr (A.borrowsMutTyped.map (lookupLoanVarExpr (outTable₀ ++ outTable₁))))
      (mkTupleTy A.borrowMutTys) := by
    refine hasType_mkTupleExpr (argsHaveType_of_forall A.borrowsMutTyped
      (lookupLoanVarExpr (outTable₀ ++ outTable₁)) Prod.snd (fun p _ => lookupLoanVarExpr_hasType ?_ p))
    intro q x hmem
    rcases List.mem_append.mp hmem with h₀ | h₁
    · exact hout₀_lookup q x h₀
    · exact hout₁_lookup₃ q x h₁
  refine hasType_letTuple tmpScratch (by simp)
    (fun x hx d => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have := List.mem_range.mp hi
      intro hEq; have := tmpVar_inj.mp hEq; omega)
    (.var (TyEnv.lookup?_cons_self _ _ _)) ?_
  refine hasType_letTuple (tmpScratch + inVars.length) (by simp)
    (fun x hx d => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have := List.mem_range.mp hi
      intro hEq; have := tmpVar_inj.mp hEq; omega)
    hcall₁ ?_
  exact hasType_letTuple (tmpScratch + inVars.length + outVars₁.length) (by simp)
    (fun x hx d => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have := List.mem_range.mp hi
      intro hEq; have := tmpVar_inj.mp hEq; omega)
    hcall₀ hmerged

theorem synthesizeAbsPermCont_hasType {prog_hllc : HLLC.Prog} {Γ : TyEnv}
    {A : RegionAbs} {vals' : List Val} {k : HLLC.Expr} {τ_out : HLLC.Ty}
    (hA : TyEnv.lookup? Γ (backVar A.absId) = some A.backFnTy)
    (hk : HasType prog_hllc ((backVar A.absId, ({ A with vals := vals' } : RegionAbs).backFnTy) :: Γ) k τ_out) :
    HasType prog_hllc Γ (synthesizeAbsPermCont A vals' k) τ_out := by
  unfold synthesizeAbsPermCont
  let A' : RegionAbs := { A with vals := vals' }
  let m' := A'.loansMutTyped.length
  let n := A.borrowsMutTyped.length
  let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
  let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
  let inTable' := A'.loansMutTyped.zip inVars'
  let outTable := A.borrowsMutTyped.zip outVars
  let tmpScratch := 1 + m' + n + 1
  refine .letIn (τ₁ := A'.backFnTy) (.lam ?_) hk
  let Γ₀ : TyEnv := (tmpVar 0, mkTupleTy A'.loanMutTys) :: Γ
  let Γ₁ : TyEnv := letTupleEnv inVars' A'.loanMutTys tmpScratch Γ₀
  let Γ₂ : TyEnv := letTupleEnv outVars A.borrowMutTys (tmpScratch + inVars'.length) Γ₁
  have hin_lookup : ∀ q x, (q, x) ∈ inTable' → TyEnv.lookup? Γ₁ x = some q.2 := by
    intro q x hmem
    exact lookup?_letTupleEnv_nodup tmpScratch Γ₀
      (by simp [m', RegionAbs.loanMutTys])
      (nodup_map_tmpVar_range 1 m')
      (fun y hy d => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
        have := List.mem_range.mp hi
        intro hEq; have := tmpVar_inj.mp hEq; omega)
      (mem_zip_swap_map_snd hmem)
  have hcall : HasType prog_hllc Γ₁
      (.app (.var (backVar A.absId)) (mkTupleExpr (A.loansMutTyped.map (lookupLoanVarExpr inTable'))))
      (mkTupleTy A.borrowMutTys) := by
    have hfn : TyEnv.lookup? Γ₁ (backVar A.absId) = some A.backFnTy := by
      rw [lookup?_letTupleEnv_of_ne inVars' A'.loanMutTys tmpScratch Γ₀
        (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact (backVar_ne_tmpVar _ _).symm)
        (fun d => (backVar_ne_tmpVar _ _).symm)]
      rw [HLLC.TyEnv.lookup?_cons_ne (backVar_ne_tmpVar A.absId 0).symm]
      exact hA
    exact .app (.var hfn) (hasType_mkTupleExpr (argsHaveType_of_forall A.loansMutTyped
      (lookupLoanVarExpr inTable') Prod.snd (fun p _ => lookupLoanVarExpr_hasType hin_lookup p)))
  have hout_lookup : ∀ q x, (q, x) ∈ outTable → TyEnv.lookup? Γ₂ x = some q.2 := by
    intro q x hmem
    exact lookup?_letTupleEnv_nodup (tmpScratch + inVars'.length) Γ₁
      (by simp [n, RegionAbs.borrowMutTys])
      (nodup_map_tmpVar_range (1 + m') n)
      (fun y hy d => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
        have := List.mem_range.mp hi
        intro hEq; have := tmpVar_inj.mp hEq; omega)
      (mem_zip_swap_map_snd hmem)
  have hout_expr : HasType prog_hllc Γ₂
      (mkTupleExpr (A'.borrowsMutTyped.map (lookupLoanVarExpr outTable)))
      (mkTupleTy A'.borrowMutTys) :=
    hasType_mkTupleExpr (argsHaveType_of_forall A'.borrowsMutTyped
      (lookupLoanVarExpr outTable) Prod.snd (fun p _ => lookupLoanVarExpr_hasType hout_lookup p))
  refine hasType_letTuple tmpScratch (by simp [RegionAbs.loanMutTys]; rfl)
    (fun x hx d => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hi_lt := List.mem_range.mp hi
      intro hEq; have := tmpVar_inj.mp hEq
      dsimp only [tmpScratch, m', n, A'] at hi_lt this
      omega)
    (.var (TyEnv.lookup?_cons_self _ _ _)) ?_
  exact hasType_letTuple (tmpScratch + inVars'.length) (by simp [RegionAbs.borrowMutTys])
    (fun x hx d => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hi_lt := List.mem_range.mp hi
      intro hEq; have := tmpVar_inj.mp hEq
      dsimp only [tmpScratch, inVars', m', n, A'] at hi_lt this
      rw [List.length_map, List.length_range] at this
      omega)
    hcall hout_expr

theorem EnvWellTypedWith.of_updateAbsVals_sameBackFnTy {Ω : State} {Γ : TyEnv}
    {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank) {A : RegionAbs} {vals' : List Val}
    (hA : Ω.findAbs? A.absId = some A)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hbfn : ({ A with vals := vals' } : RegionAbs).backFnTy = A.backFnTy)
    (hsym : ∀ u ∈ vals', ∀ σ τ, u.containsSymWithTy σ τ = Bool.true →
      ∃ z ∈ A.vals, z.containsSymWithTy σ τ = Bool.true)
    (hshr : ∀ u ∈ vals', ∀ ℓ w, u.containsLoanShrWithVal ℓ w = Bool.true →
      ∃ z ∈ A.vals, z.containsLoanShrWithVal ℓ w = Bool.true)
    (hbor : ∀ u ∈ vals', ∀ ℓ τ, u.containsBorrowShrResWithTy ℓ τ = Bool.true →
      ∃ z ∈ A.vals, z.containsBorrowShrResWithTy ℓ τ = Bool.true) :
    EnvWellTypedWith (Ω.updateAbsVals A.absId vals') Γ L rank := by
  refine {
    env_wt := hw.env_wt
    sym_wt := fun σ τ hcon => ?_
    abs_wt := fun B' hB' => ?_
    shr_wt := fun ℓ w hcon => ?_
    bor_wt := fun ℓ τ hcon => ?_
  }
  · rcases hcon with ⟨id, u, hget, hs⟩ | ⟨B', hB', u, hu, hs⟩
    · exact hw.sym_wt σ τ (Or.inl ⟨id, u, hget, hs⟩)
    · simp only [State.updateAbsVals, List.mem_map] at hB'
      obtain ⟨B, hB, hB'_eq⟩ := hB'
      by_cases hid : B.absId == A.absId
      · simp only [hid, ↓reduceIte] at hB'_eq
        have hB_eq := State.eq_of_mem_of_findAbs?_of_uniqueAbsAt huniq hA hB (eq_of_beq hid)
        subst hB_eq; subst hB'_eq
        obtain ⟨z, hz, hsz⟩ := hsym u hu σ τ hs
        exact hw.sym_wt σ τ (Or.inr ⟨B, hB, z, hz, hsz⟩)
      · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hB'_eq
        subst hB'_eq
        exact hw.sym_wt σ τ (Or.inr ⟨B, hB, u, hu, hs⟩)
  · simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, hB'_eq⟩ := hB'
    by_cases hid : B.absId == A.absId
    · simp only [hid, ↓reduceIte] at hB'_eq
      have hB_eq := State.eq_of_mem_of_findAbs?_of_uniqueAbsAt huniq hA hB (eq_of_beq hid)
      subst hB_eq; subst hB'_eq
      rw [hbfn]
      exact hw.abs_wt B hB
    · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hB'_eq
      subst hB'_eq
      exact hw.abs_wt B hB
  · rcases hcon with ⟨id, u, hget, hls⟩ | ⟨B', hB', u, hu, hls⟩
    · exact hw.shr_wt ℓ w (Or.inl ⟨id, u, hget, hls⟩)
    · simp only [State.updateAbsVals, List.mem_map] at hB'
      obtain ⟨B, hB, hB'_eq⟩ := hB'
      by_cases hid : B.absId == A.absId
      · simp only [hid, ↓reduceIte] at hB'_eq
        have hB_eq := State.eq_of_mem_of_findAbs?_of_uniqueAbsAt huniq hA hB (eq_of_beq hid)
        subst hB_eq; subst hB'_eq
        obtain ⟨z, hz, hlsz⟩ := hshr u hu ℓ w hls
        exact hw.shr_wt ℓ w (Or.inr ⟨B, hB, z, hz, hlsz⟩)
      · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hB'_eq
        subst hB'_eq
        exact hw.shr_wt ℓ w (Or.inr ⟨B, hB, u, hu, hls⟩)
  · rcases hcon with ⟨id, u, hget, hb⟩ | ⟨B', hB', u, hu, hb⟩
    · exact hw.bor_wt ℓ τ (Or.inl ⟨id, u, hget, hb⟩)
    · simp only [State.updateAbsVals, List.mem_map] at hB'
      obtain ⟨B, hB, hB'_eq⟩ := hB'
      by_cases hid : B.absId == A.absId
      · simp only [hid, ↓reduceIte] at hB'_eq
        have hB_eq := State.eq_of_mem_of_findAbs?_of_uniqueAbsAt huniq hA hB (eq_of_beq hid)
        subst hB_eq; subst hB'_eq
        obtain ⟨z, hz, hbz⟩ := hbor u hu ℓ τ hb
        exact hw.bor_wt ℓ τ (Or.inr ⟨B, hB, z, hz, hbz⟩)
      · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hB'_eq
        subst hB'_eq
        exact hw.bor_wt ℓ τ (Or.inr ⟨B, hB, u, hu, hb⟩)

/-! ### Part A2: `EnvCoreWT`, Shared Reborrows, Loan Substitution, and `stateRelHLLC_hasType` -/

/-- Core alias for `EnvWellTypedWith` (unified now that `L` is unconstrained outside active loans/borrows). -/
abbrev EnvCoreWT (Ω : State) (Γ : TyEnv) (L : Loan → HLLC.Ty) (rank : Loan → Nat) : Prop :=
  EnvWellTypedWith Ω Γ L rank

theorem EnvWellTypedWith.toCore {Ω : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank) : EnvCoreWT Ω Γ L rank := hw

theorem EnvCoreWT.toEnvWellTyped {Ω' : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hc : EnvCoreWT Ω' Γ L rank) :
    EnvWellTyped Ω' Γ :=
  ⟨L, rank, hc⟩

theorem EnvCoreWT.congr_loans {Ω : State} {Γ : TyEnv} {L L' : Loan → HLLC.Ty} {rank rank' : Loan → Nat}
    (hc : EnvCoreWT Ω Γ L rank)
    (hag : ∀ ℓ, Ω.containsLoan ℓ → L' ℓ = L ℓ) :
    EnvCoreWT Ω Γ L' rank' where
  env_wt id v hget hbot := by
    rw [valHLLCTy_congr L' L v]
    exact hc.env_wt id v hget hbot
  sym_wt := hc.sym_wt
  abs_wt := hc.abs_wt
  shr_wt ℓ w hcon := by
    have hℓ_in : Ω.containsLoan ℓ :=
      State.containsLoan_of_containsLoanShr (State.containsLoanShr_of_containsLoanShrWithVal hcon)
    rw [hag ℓ hℓ_in, valHLLCTy_congr L' L w]
    exact hc.shr_wt ℓ w hcon
  bor_wt ℓ τ hbor := by
    have hℓ_in : Ω.containsLoan ℓ :=
      State.containsLoan_of_containsBorrowShrRes
        (State.containsBorrowShrRes_of_containsBorrowShrResWithTy hbor)
    rw [hag ℓ hℓ_in]
    exact hc.bor_wt ℓ τ hbor

theorem EnvCoreWT.of_update {Ω Ω' : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hc : EnvCoreWT Ω Γ L rank)
    {h : Hole} {v_old w_new : Val}
    (hlook : Ω.lookup h = some v_old)
    (hupd : Ω.update h w_new = some Ω')
    (hty_env : h.insideAbs = Bool.false →
      (w_new.isBot = Bool.false ∨ ∀ i, h ≠ .id i) →
      (v_old.isBot = Bool.false ∨ ∀ i, h ≠ .id i) ∧ valHLLCTy L w_new = valHLLCTy L v_old)
    (hty_shr : h.insideSharedValue = Bool.true →
      valHLLCTy L w_new = valHLLCTy L v_old)
    (hsym_new : ∀ σ τ, w_new.containsSymWithTy σ τ = Bool.true →
      TyEnv.lookup? Γ (symVar σ) = some (eraseTySharp τ))
    (hshr_new : ∀ ℓ w, w_new.containsLoanShrWithVal ℓ w = Bool.true →
      L ℓ = valHLLCTy L w)
    (habs_upd : h.insideAbs = Bool.true →
      h.UniqueAbsIn Ω ∧ eraseTySharp w_new.ty = eraseTySharp v_old.ty ∧
      w_new.activeLoansMutTyped = v_old.activeLoansMutTyped ∧
      w_new.activeBorrowsMutTyped.map Prod.snd = v_old.activeBorrowsMutTyped.map Prod.snd)
    (hbor_new : ∀ ℓ' τ', w_new.containsBorrowShrResWithTy ℓ' τ' = Bool.true →
      L ℓ' = eraseTySharp τ' := by
        intro ℓ' τ' hb
        first
          | (simp [Val.containsBorrowShrResWithTy] at hb; done)
          | exact hc.bor_wt ℓ' τ' (State.containsBorrowShrResWithTy_of_lookup hlook hb)) :
    EnvCoreWT Ω' Γ L rank :=
  EnvWellTypedWith.of_update_raw hc hlook hupd hty_env hty_shr hsym_new hshr_new habs_upd hbor_new

theorem ValReplaced.containsLoanShr_or_old {v_old w_new ro rn : Val} {b : Bool}
    (hr : ValReplaced v_old w_new b ro rn) {ℓ : Loan}
    (hls : ro.containsLoanShr ℓ = Bool.true) :
    rn.containsLoanShr ℓ = Bool.true ∨ v_old.containsLoanShr ℓ = Bool.true := by
  induction hr with
  | here => exact Or.inr hls
  | fst _ ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hls
    rcases hls with h₀ | h₁
    · exact (ih h₀).imp (fun h => by simp [Val.containsLoanShr, h]) id
    · exact Or.inl (by simp [Val.containsLoanShr, h₁])
  | snd _ ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hls
    rcases hls with h₀ | h₁
    · exact Or.inl (by simp [Val.containsLoanShr, h₀])
    · exact (ih h₁).imp (fun h => by simp [Val.containsLoanShr, h]) id
  | left _ ih | right _ ih | borrowMut _ ih => exact ih hls
  | loanShr _ ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hls
    rcases hls with hEq | hsub
    · exact Or.inl (by simp [Val.containsLoanShr, hEq])
    · exact (ih hsub).imp (fun h => by simp [Val.containsLoanShr, h]) id

theorem State.none_of_update_none {Ω Ω' : State} {h : Hole} {v_old w_new : Val} {id : Ident}
    (hlook : Ω.lookup h = some v_old) (hupd : Ω.update h w_new = some Ω')
    (hnone : Ω' id = none) : Ω id = none := by
  rcases State.update_decomp hlook hupd with
    ⟨_, id_u, _, rn, _, rfl, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩
  · by_cases hid : id = id_u
    · subst hid; simp at hnone
    · simpa [hid] using hnone
  · exact hnone

theorem State.abs_map_absId_of_update {Ω Ω' : State} {h : Hole} {v_old w_new : Val}
    (hlook : Ω.lookup h = some v_old) (hupd : Ω.update h w_new = some Ω') :
    Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  rcases State.update_decomp hlook hupd with
    ⟨_, _, _, _, _, rfl, _, _⟩ | ⟨_, absId, A, idx, _, rn, _, _, _, _, rfl, _⟩
  · rfl
  · exact State.abs_map_absId_updateAbsVals Ω absId (A.vals.set idx rn)

theorem EnvWellTypedWith.cons_fresh_ident {Ω : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank) {id_new : Ident} (hfresh : Ω id_new = none) (τ_new : HLLC.Ty) :
    EnvWellTypedWith Ω ((identToHLLC id_new, τ_new) :: Γ) L rank where
  env_wt id v hget hbot := by
    have hne : identToHLLC id_new ≠ identToHLLC id := by
      intro hEq
      have hid := identToHLLC_inj.mp hEq
      subst hid; rw [hfresh] at hget; cases hget
    rw [HLLC.TyEnv.lookup?_cons_ne hne]
    exact hw.env_wt id v hget hbot
  sym_wt σ τ hsym := by
    rw [HLLC.TyEnv.lookup?_cons_ne (identToHLLC_ne_symVar id_new σ)]
    exact hw.sym_wt σ τ hsym
  abs_wt B hB := by
    rw [HLLC.TyEnv.lookup?_cons_ne (identToHLLC_ne_backVar id_new B.absId)]
    exact hw.abs_wt B hB
  shr_wt := hw.shr_wt
  bor_wt := hw.bor_wt

theorem EnvWellTypedWith.cons_fresh_sym {Ω : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank) {σ_new : SymId} (hfresh : Ω.FreshSym σ_new) (τ_new : HLLC.Ty) :
    EnvWellTypedWith Ω ((symVar σ_new, τ_new) :: Γ) L rank where
  env_wt id v hget hbot := by
    rw [HLLC.TyEnv.lookup?_cons_ne (identToHLLC_ne_symVar id σ_new).symm]
    exact hw.env_wt id v hget hbot
  sym_wt σ τ hsym := by
    have hne : symVar σ_new ≠ symVar σ := by
      intro hEq
      have hσ := symVar_inj.mp hEq
      subst hσ
      exact State.not_containsSymWithTy_of_freshSym hfresh τ hsym
    rw [HLLC.TyEnv.lookup?_cons_ne hne]
    exact hw.sym_wt σ τ hsym
  abs_wt B hB := by
    rw [HLLC.TyEnv.lookup?_cons_ne (symVar_ne_backVar σ_new B.absId)]
    exact hw.abs_wt B hB
  shr_wt := hw.shr_wt
  bor_wt := hw.bor_wt

theorem Val.containsSymWithTy_false_of_isAnonClearable {v : Val}
    (h : v.isAnonClearable = Bool.true) (σ : SymId) (τ : Ty) :
    v.containsSymWithTy σ τ = Bool.false := by
  induction v <;> simp_all [Val.isAnonClearable, Val.containsSymWithTy]

theorem Val.containsLoanShrWithVal_false_of_isAnonClearable {v : Val}
    (h : v.isAnonClearable = Bool.true) (ℓ : Loan) (w : Val) :
    v.containsLoanShrWithVal ℓ w = Bool.false := by
  induction v <;> simp_all [Val.isAnonClearable, Val.containsLoanShrWithVal]

theorem Val.containsBorrowShrResWithTy_false_of_isAnonClearable {v : Val}
    (h : v.isAnonClearable = Bool.true) (ℓ : Loan) (τ : Ty) :
    v.containsBorrowShrResWithTy ℓ τ = Bool.false := by
  induction v <;> simp_all [Val.isAnonClearable, Val.containsBorrowShrResWithTy]

theorem find?_snd_of_nodup_map_snd {α β : Type _} [BEq β] [LawfulBEq β]
    {xs : List (α × β)} (hnodup : (xs.map Prod.snd).Nodup)
    {a : α} {b : β} (hmem : (a, b) ∈ xs) :
    xs.find? (fun p => p.2 == b) = some (a, b) := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [List.find?]
    · have hne : (hd.2 == b) = Bool.false :=
        beq_false_of_ne (fun hEq => hnodup.1 (hEq ▸ List.mem_map_of_mem (f := Prod.snd) htl))
      simp [List.find?, hne, ih hnodup.2 htl]

/-- Structural and typing properties of `SharedReborrowVal Ω v v_keep v_fresh splits`. -/
theorem SharedReborrowVal.struct_props {Ω : State} {v v_keep v_fresh : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_keep v_fresh splits) :
    (v.activeLoansMutTyped = [] ∧ v.activeBorrowsMutTyped = [] ∧
      v_keep.activeLoansMutTyped = [] ∧ v_keep.activeBorrowsMutTyped = [] ∧
      v_fresh.activeLoansMutTyped = [] ∧ v_fresh.activeBorrowsMutTyped = [] ∧
      v_keep.ty = v.ty ∧ v_fresh.ty = v.ty) ∧
    (∀ L L' : Loan → HLLC.Ty,
      (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → L' ℓ = L ℓ) →
      valHLLCTy L' v_keep = valHLLCTy L v ∧ valHLLCTy L' v_fresh = valHLLCTy L v) ∧
    (∀ ℓ', (v_keep.containsBorrowShrRes ℓ' = Bool.true ∨ v_fresh.containsBorrowShrRes ℓ' = Bool.true) →
      v.containsBorrowShrRes ℓ' = Bool.true) ∧
    (∀ σ τ, v_keep.containsSymWithTy σ τ = Bool.true → v.containsSymWithTy σ τ = Bool.true) ∧
    ((∀ σ τ, v_fresh.containsSymWithTy σ τ = Bool.true → Ω.FreshSym σ) ∧
      ∀ Γ, v_fresh.SymConsistentHLLC Ω Γ) ∧
    ((∀ ℓ, v.containsLoanShr ℓ = Bool.true →
        v_keep.containsLoanShr ℓ = Bool.true ∨ v_fresh.containsLoanShr ℓ = Bool.true) ∧
      ∀ p ∈ splits, v.containsLoanShr p.1 = Bool.true ∧
        (v_keep.containsLoanShr p.2 = Bool.true ∨ v_fresh.containsLoanShr p.2 = Bool.true)) ∧
    (∀ ℓ w, (v_keep.containsLoanShrWithVal ℓ w = Bool.true ∨ v_fresh.containsLoanShrWithVal ℓ w = Bool.true) →
      ∃ ℓ_src u_src,
        v.containsLoanShrWithVal ℓ_src u_src = Bool.true ∧
        (ℓ = ℓ_src ∨ (ℓ_src, ℓ) ∈ splits) ∧
        (∀ L L', (∀ ℓ', u_src.containsBorrowShrRes ℓ' = Bool.true → L' ℓ' = L ℓ') →
          valHLLCTy L' w = valHLLCTy L u_src) ∧
        (∀ ℓ', w.containsBorrowShrRes ℓ' = Bool.true → u_src.containsBorrowShrRes ℓ' = Bool.true)) := by
  induction h with
  | lit l =>
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ _ _ => by cases l <;> exact ⟨rfl, rfl⟩,
      fun _ h => h.elim id id,
      fun _ _ hs => hs,
      ⟨fun _ _ hs => by simp [Val.containsSymWithTy] at hs,
       fun _ => ⟨fun _ _ _ hs _ => by simp [Val.containsSymWithTy] at hs,
                 fun _ _ hs => by simp [Val.containsSymWithTy] at hs⟩⟩,
      ⟨fun _ hls => Or.inl hls, fun _ hp => nomatch hp⟩,
      fun _ _ hls => by rcases hls with h | h <;> simp [Val.containsLoanShrWithVal] at h⟩
  | borrowShr ℓ τ =>
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ _ _ => ⟨rfl, rfl⟩,
      fun _ h => h.elim id id,
      fun _ _ hs => hs,
      ⟨fun _ _ hs => by simp [Val.containsSymWithTy] at hs,
       fun _ => ⟨fun _ _ _ hs _ => by simp [Val.containsSymWithTy] at hs,
                 fun _ _ hs => by simp [Val.containsSymWithTy] at hs⟩⟩,
      ⟨fun _ hls => Or.inl hls, fun _ hp => nomatch hp⟩,
      fun _ _ hls => by rcases hls with h | h <;> simp [Val.containsLoanShrWithVal] at h⟩
  | @sym v₀ σ τ hplain hfresh _ hty =>
    have hnb : v₀.hasNoBorrows = Bool.true := hasNoBorrows_of_isPlainVal hplain
    have hlm := Val.activeLoansMutTyped_eq_nil_of_isPlainVal hplain
    have hbm := Val.activeBorrowsMutTyped_eq_nil_of_isPlainVal hplain
    refine ⟨⟨hlm, hbm, hlm, hbm, rfl, rfl, rfl, hty.symm⟩,
      fun L L' hL => ⟨Val.valHLLCTy_congr hL, ?_⟩,
      fun ℓ' h => ?_,
      fun _ _ hs => hs,
      ⟨fun σ' τ' hs => ?_, fun _ => ⟨fun σ' τ₁ τ₂ hs₁ hs₂ => ?_, fun σ' τ' hs => ?_⟩⟩,
      ⟨fun _ hls => Or.inl hls, fun _ hp => nomatch hp⟩,
      fun ℓ w hls => ?_⟩
    · simp only [valHLLCTy]
      rw [valHLLCTy_eq_eraseTySharp_of_hasNoBorrows L hnb, hty]
    · rcases h with hk | hf
      · exact hk
      · simp [Val.containsBorrowShrRes] at hf
    · simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs
      rcases hs with ⟨rfl, rfl⟩; exact hfresh
    · simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs₁ hs₂
      rw [← hs₁.2, ← hs₂.2]
    · simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs
      rcases hs with ⟨rfl, rfl⟩; exact Or.inl hfresh
    · rcases hls with hk | hf
      · rw [Val.containsLoanShrWithVal_false_of_isPlainVal hplain ℓ w] at hk; cases hk
      · simp [Val.containsLoanShrWithVal] at hf
  | left τ _ ih =>
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hty, hbor, hsym_k, hsym_f, hkeep, hsub⟩ := ih
    refine ⟨⟨h1, h2, h3, h4, h5, h6, by simp [Val.ty, h7], by simp [Val.ty, h8]⟩,
      fun L L' hL => by
        obtain ⟨hk, hf⟩ := hty L L' hL
        exact ⟨by simp [valHLLCTy, hk], by simp [valHLLCTy, hf]⟩,
      hbor, hsym_k, hsym_f, hkeep, hsub⟩
  | right τ _ ih =>
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hty, hbor, hsym_k, hsym_f, hkeep, hsub⟩ := ih
    refine ⟨⟨h1, h2, h3, h4, h5, h6, by simp [Val.ty, h7], by simp [Val.ty, h8]⟩,
      fun L L' hL => by
        obtain ⟨hk, hf⟩ := hty L L' hL
        exact ⟨by simp [valHLLCTy, hk], by simp [valHLLCTy, hf]⟩,
      hbor, hsym_k, hsym_f, hkeep, hsub⟩
  | @pair a a_k a_f b b_k b_f splits_a splits_b _ _ hdisj iha ihb =>
    obtain ⟨⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8⟩, hty_a, hbor_a, hsym_ka, ⟨hfr_a, hcons_a⟩,
      ⟨hkeep_a, hsp_a⟩, hsub_a⟩ := iha
    obtain ⟨⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩, hty_b, hbor_b, hsym_kb, ⟨hfr_b, hcons_b⟩,
      ⟨hkeep_b, hsp_b⟩, hsub_b⟩ := ihb
    have hfr_ab : ∀ σ τ, (Val.pair a_f b_f).containsSymWithTy σ τ = Bool.true → Ω.FreshSym σ := by
      intro σ τ hs
      simp only [Val.containsSymWithTy, Bool.or_eq_true] at hs
      exact hs.elim (hfr_a σ τ) (hfr_b σ τ)
    refine ⟨⟨by simp [Val.activeLoansMutTyped, ha1, hb1],
             by simp [Val.activeBorrowsMutTyped, ha2, hb2],
             by simp [Val.activeLoansMutTyped, ha3, hb3],
             by simp [Val.activeBorrowsMutTyped, ha4, hb4],
             by simp [Val.activeLoansMutTyped, ha5, hb5],
             by simp [Val.activeBorrowsMutTyped, ha6, hb6],
             by simp [Val.ty, ha7, hb7],
             by simp [Val.ty, ha8, hb8]⟩,
      fun L L' hL => ?_,
      fun ℓ' h => ?_,
      fun σ τ hs => ?_,
      ⟨hfr_ab, fun Γ => ⟨fun σ τ₁ τ₂ hs₁ hs₂ => ?_, fun σ τ hs => Or.inl (hfr_ab σ τ hs)⟩⟩,
      ⟨fun ℓ hls => ?_, fun p hp => ?_⟩,
      fun ℓ w hls => ?_⟩
    · obtain ⟨hka, hfa⟩ := hty_a L L' (fun ℓ hℓ => hL ℓ (by simp [Val.containsBorrowShrRes, hℓ]))
      obtain ⟨hkb, hfb⟩ := hty_b L L' (fun ℓ hℓ => hL ℓ (by simp [Val.containsBorrowShrRes, hℓ]))
      exact ⟨by simp [valHLLCTy, hka, hkb], by simp [valHLLCTy, hfa, hfb]⟩
    · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h ⊢
      rcases h with (hka | hkb) | (hfa | hfb)
      · exact Or.inl (hbor_a ℓ' (Or.inl hka))
      · exact Or.inr (hbor_b ℓ' (Or.inl hkb))
      · exact Or.inl (hbor_a ℓ' (Or.inr hfa))
      · exact Or.inr (hbor_b ℓ' (Or.inr hfb))
    · simp only [Val.containsSymWithTy, Bool.or_eq_true] at hs ⊢
      exact hs.imp (hsym_ka σ τ) (hsym_kb σ τ)
    · simp only [Val.containsSymWithTy, Bool.or_eq_true] at hs₁ hs₂
      rcases hs₁ with h₁a | h₁b <;> rcases hs₂ with h₂a | h₂b
      · exact (hcons_a []).1 σ τ₁ τ₂ h₁a h₂a
      · rcases hdisj σ with hna | hnb
        · rw [Val.containsSym_of_containsSymWithTy h₁a] at hna; cases hna
        · rw [Val.containsSym_of_containsSymWithTy h₂b] at hnb; cases hnb
      · rcases hdisj σ with hna | hnb
        · rw [Val.containsSym_of_containsSymWithTy h₂a] at hna; cases hna
        · rw [Val.containsSym_of_containsSymWithTy h₁b] at hnb; cases hnb
      · exact (hcons_b []).1 σ τ₁ τ₂ h₁b h₂b
    · simp only [Val.containsLoanShr, Bool.or_eq_true] at hls ⊢
      rcases hls with hla | hlb
      · exact (hkeep_a ℓ hla).imp Or.inl Or.inl
      · exact (hkeep_b ℓ hlb).imp Or.inr Or.inr
    · rcases List.mem_append.mp hp with hpa | hpb
      · obtain ⟨h1, h2⟩ := hsp_a p hpa
        exact ⟨by simp [Val.containsLoanShr, h1],
          h2.imp (fun h => by simp [Val.containsLoanShr, h]) (fun h => by simp [Val.containsLoanShr, h])⟩
      · obtain ⟨h1, h2⟩ := hsp_b p hpb
        exact ⟨by simp [Val.containsLoanShr, h1],
          h2.imp (fun h => by simp [Val.containsLoanShr, h]) (fun h => by simp [Val.containsLoanShr, h])⟩
    · simp only [Val.containsLoanShrWithVal, Bool.or_eq_true] at hls
      rcases hls with (hka | hkb) | (hfa | hfb)
      · obtain ⟨ℓ_s, u_s, hv_s, hsp_s, hty_s, hbor_s⟩ := hsub_a ℓ w (Or.inl hka)
        exact ⟨ℓ_s, u_s, by simp [Val.containsLoanShrWithVal, hv_s],
          hsp_s.imp id (List.mem_append_left _), hty_s, hbor_s⟩
      · obtain ⟨ℓ_s, u_s, hv_s, hsp_s, hty_s, hbor_s⟩ := hsub_b ℓ w (Or.inl hkb)
        exact ⟨ℓ_s, u_s, by simp [Val.containsLoanShrWithVal, hv_s],
          hsp_s.imp id (List.mem_append_right _), hty_s, hbor_s⟩
      · obtain ⟨ℓ_s, u_s, hv_s, hsp_s, hty_s, hbor_s⟩ := hsub_a ℓ w (Or.inr hfa)
        exact ⟨ℓ_s, u_s, by simp [Val.containsLoanShrWithVal, hv_s],
          hsp_s.imp id (List.mem_append_left _), hty_s, hbor_s⟩
      · obtain ⟨ℓ_s, u_s, hv_s, hsp_s, hty_s, hbor_s⟩ := hsub_b ℓ w (Or.inr hfb)
        exact ⟨ℓ_s, u_s, by simp [Val.containsLoanShrWithVal, hv_s],
          hsp_s.imp id (List.mem_append_right _), hty_s, hbor_s⟩
  | @loanShr_keep ℓ₀ u u_k u_f splits _ ih =>
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hty, hbor, hsym_k, hsym_f, ⟨hkeep, hsp⟩, hsub⟩ := ih
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hty, hbor, hsym_k, hsym_f,
      ⟨fun ℓ hls => ?_, fun p hp => ?_⟩, fun ℓ w hls => ?_⟩
    · simp only [Val.containsLoanShr, Bool.or_eq_true] at hls ⊢
      rcases hls with hEq | hu
      · exact Or.inl (Or.inl hEq)
      · exact (hkeep ℓ hu).imp Or.inr id
    · obtain ⟨hp1, hp2⟩ := hsp p hp
      exact ⟨by simp [Val.containsLoanShr, hp1],
        hp2.imp (fun h => by simp [Val.containsLoanShr, h]) id⟩
    · rcases hls with hk | hf
      · simp only [Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
        rcases hk with ⟨rfl, rfl⟩ | hk_sub
        · exact ⟨ℓ₀, u, by simp [Val.containsLoanShrWithVal], Or.inl rfl,
            fun L L' hL => (hty L L' hL).1, fun ℓ' hb => hbor ℓ' (Or.inl hb)⟩
        · obtain ⟨ℓ_s, u_s, hv_s, hsp_s, hty_s, hbor_s⟩ := hsub ℓ w (Or.inl hk_sub)
          exact ⟨ℓ_s, u_s, by simp [Val.containsLoanShrWithVal, hv_s], hsp_s, hty_s, hbor_s⟩
      · obtain ⟨ℓ_s, u_s, hv_s, hsp_s, hty_s, hbor_s⟩ := hsub ℓ w (Or.inr hf)
        exact ⟨ℓ_s, u_s, by simp [Val.containsLoanShrWithVal, hv_s], hsp_s, hty_s, hbor_s⟩
  | @loanShr_fresh ℓ₀ u u_k u_f splits _ ih =>
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hty, hbor, hsym_k, hsym_f, ⟨hkeep, hsp⟩, hsub⟩ := ih
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hty, hbor, hsym_k, hsym_f,
      ⟨fun ℓ hls => ?_, fun p hp => ?_⟩, fun ℓ w hls => ?_⟩
    · simp only [Val.containsLoanShr, Bool.or_eq_true] at hls ⊢
      rcases hls with hEq | hu
      · exact Or.inr (Or.inl hEq)
      · exact (hkeep ℓ hu).imp id Or.inr
    · obtain ⟨hp1, hp2⟩ := hsp p hp
      exact ⟨by simp [Val.containsLoanShr, hp1],
        hp2.imp id (fun h => by simp [Val.containsLoanShr, h])⟩
    · rcases hls with hk | hf
      · obtain ⟨ℓ_s, u_s, hv_s, hsp_s, hty_s, hbor_s⟩ := hsub ℓ w (Or.inl hk)
        exact ⟨ℓ_s, u_s, by simp [Val.containsLoanShrWithVal, hv_s], hsp_s, hty_s, hbor_s⟩
      · simp only [Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hf
        rcases hf with ⟨rfl, rfl⟩ | hf_sub
        · exact ⟨ℓ₀, u, by simp [Val.containsLoanShrWithVal], Or.inl rfl,
            fun L L' hL => (hty L L' hL).2, fun ℓ' hb => hbor ℓ' (Or.inr hb)⟩
        · obtain ⟨ℓ_s, u_s, hv_s, hsp_s, hty_s, hbor_s⟩ := hsub ℓ w (Or.inr hf_sub)
          exact ⟨ℓ_s, u_s, by simp [Val.containsLoanShrWithVal, hv_s], hsp_s, hty_s, hbor_s⟩
  | @loanShr_split_keep ℓ_a ℓ_r u u_k u_f splits _ ih =>
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hty, hbor, hsym_k, hsym_f, ⟨hkeep, hsp⟩, hsub⟩ := ih
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hty, hbor, hsym_k, hsym_f,
      ⟨fun ℓ hls => ?_, fun p hp => ?_⟩, fun ℓ w hls => ?_⟩
    · simp only [Val.containsLoanShr, Bool.or_eq_true] at hls ⊢
      rcases hls with hEq | hu
      · exact Or.inl (Or.inl hEq)
      · exact (hkeep ℓ hu).imp Or.inr Or.inr
    · rcases List.mem_cons.mp hp with rfl | htl
      · exact ⟨by simp [Val.containsLoanShr], Or.inr (by simp [Val.containsLoanShr])⟩
      · obtain ⟨hp1, hp2⟩ := hsp p htl
        exact ⟨by simp [Val.containsLoanShr, hp1],
          hp2.imp (fun h => by simp [Val.containsLoanShr, h]) (fun h => by simp [Val.containsLoanShr, h])⟩
    · rcases hls with hk | hf
      · simp only [Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
        rcases hk with ⟨rfl, rfl⟩ | hk_sub
        · exact ⟨ℓ_a, u, by simp [Val.containsLoanShrWithVal], Or.inl rfl,
            fun L L' hL => (hty L L' hL).1, fun ℓ' hb => hbor ℓ' (Or.inl hb)⟩
        · obtain ⟨ℓ_s, u_s, hv_s, hsp_s, hty_s, hbor_s⟩ := hsub ℓ w (Or.inl hk_sub)
          exact ⟨ℓ_s, u_s, by simp [Val.containsLoanShrWithVal, hv_s],
            hsp_s.imp id (List.mem_cons_of_mem _), hty_s, hbor_s⟩
      · simp only [Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hf
        rcases hf with ⟨rfl, rfl⟩ | hf_sub
        · exact ⟨ℓ_a, u, by simp [Val.containsLoanShrWithVal], Or.inr (.head _),
            fun L L' hL => (hty L L' hL).2, fun ℓ' hb => hbor ℓ' (Or.inr hb)⟩
        · obtain ⟨ℓ_s, u_s, hv_s, hsp_s, hty_s, hbor_s⟩ := hsub ℓ w (Or.inr hf_sub)
          exact ⟨ℓ_s, u_s, by simp [Val.containsLoanShrWithVal, hv_s],
            hsp_s.imp id (List.mem_cons_of_mem _), hty_s, hbor_s⟩
  | @loanShr_split_fresh ℓ_a ℓ_r u u_k u_f splits _ ih =>
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hty, hbor, hsym_k, hsym_f, ⟨hkeep, hsp⟩, hsub⟩ := ih
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hty, hbor, hsym_k, hsym_f,
      ⟨fun ℓ hls => ?_, fun p hp => ?_⟩, fun ℓ w hls => ?_⟩
    · simp only [Val.containsLoanShr, Bool.or_eq_true] at hls ⊢
      rcases hls with hEq | hu
      · exact Or.inr (Or.inl hEq)
      · exact (hkeep ℓ hu).imp Or.inr Or.inr
    · rcases List.mem_cons.mp hp with rfl | htl
      · exact ⟨by simp [Val.containsLoanShr], Or.inl (by simp [Val.containsLoanShr])⟩
      · obtain ⟨hp1, hp2⟩ := hsp p htl
        exact ⟨by simp [Val.containsLoanShr, hp1],
          hp2.imp (fun h => by simp [Val.containsLoanShr, h]) (fun h => by simp [Val.containsLoanShr, h])⟩
    · rcases hls with hk | hf
      · simp only [Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
        rcases hk with ⟨rfl, rfl⟩ | hk_sub
        · exact ⟨ℓ_a, u, by simp [Val.containsLoanShrWithVal], Or.inr (.head _),
            fun L L' hL => (hty L L' hL).1, fun ℓ' hb => hbor ℓ' (Or.inl hb)⟩
        · obtain ⟨ℓ_s, u_s, hv_s, hsp_s, hty_s, hbor_s⟩ := hsub ℓ w (Or.inl hk_sub)
          exact ⟨ℓ_s, u_s, by simp [Val.containsLoanShrWithVal, hv_s],
            hsp_s.imp id (List.mem_cons_of_mem _), hty_s, hbor_s⟩
      · simp only [Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hf
        rcases hf with ⟨rfl, rfl⟩ | hf_sub
        · exact ⟨ℓ_a, u, by simp [Val.containsLoanShrWithVal], Or.inl rfl,
            fun L L' hL => (hty L L' hL).2, fun ℓ' hb => hbor ℓ' (Or.inr hb)⟩
        · obtain ⟨ℓ_s, u_s, hv_s, hsp_s, hty_s, hbor_s⟩ := hsub ℓ w (Or.inr hf_sub)
          exact ⟨ℓ_s, u_s, by simp [Val.containsLoanShrWithVal, hv_s],
            hsp_s.imp id (List.mem_cons_of_mem _), hty_s, hbor_s⟩

theorem SharedReborrowVal.containsBorrowShrResWithTy {Ω : State} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_keep v_fresh splits)
    {ℓ : Loan} {τ : Ty}
    (hbor : v_keep.containsBorrowShrResWithTy ℓ τ = Bool.true ∨
            v_fresh.containsBorrowShrResWithTy ℓ τ = Bool.true) :
    v.containsBorrowShrResWithTy ℓ τ = Bool.true := by
  induction h with
  | lit _ | borrowShr _ _ => exact hbor.elim id id
  | left _ _ ih | right _ _ ih
  | loanShr_keep _ ih | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    exact ih hbor
  | sym =>
    rcases hbor with hk | hf
    · exact hk
    · simp [Val.containsBorrowShrResWithTy] at hf
  | pair _ _ _ iha ihb =>
    simp only [Val.containsBorrowShrResWithTy, Bool.or_eq_true] at hbor ⊢
    rcases hbor with (hka | hkb) | (hfa | hfb)
    · exact Or.inl (iha (Or.inl hka))
    · exact Or.inr (ihb (Or.inl hkb))
    · exact Or.inl (iha (Or.inr hfa))
    · exact Or.inr (ihb (Or.inr hfb))

private theorem update_borrowShrRes_preserves_props {Ω₁ Ω₂ : State} {Γ : TyEnv}
    {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    {ℓ₀ ℓ₁ : Loan} {τ : Ty} (hL : L ℓ₁ = L ℓ₀)
    {h : Hole} {b₀ b₁ : Val}
    (hb : (b₀ = .borrowShr ℓ₀ τ ∧ b₁ = .borrowShr ℓ₁ τ) ∨ (b₀ = .borrowRes ℓ₀ τ ∧ b₁ = .borrowRes ℓ₁ τ))
    (hlook : Ω₁.lookup h = some b₀)
    (hupd : Ω₁.update h b₁ = some Ω₂)
    (huniq : h.UniqueAbsIn Ω₁)
    (hc : EnvCoreWT Ω₁ Γ L rank) :
    EnvCoreWT Ω₂ Γ L rank ∧
    Ω₂.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId := by
  refine ⟨?_, State.abs_map_absId_of_update hlook hupd⟩
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hL₀ : L ℓ₀ = eraseTySharp τ :=
      hc.bor_wt ℓ₀ τ (State.containsBorrowShrResWithTy_of_lookup hlook
        (by simp [Val.containsBorrowShrResWithTy]))
    exact hc.of_update hlook hupd
      (fun _ _ => ⟨Or.inl rfl, rfl⟩)
      (fun _ => rfl)
      (fun _ _ hs => by simp [Val.containsSymWithTy] at hs)
      (fun _ _ hls => by simp [Val.containsLoanShrWithVal] at hls)
      (fun _ => ⟨huniq, rfl, rfl, rfl⟩)
      (fun ℓ' τ' hb' => by
        simp only [Val.containsBorrowShrResWithTy, Bool.and_eq_true, beq_iff_eq] at hb'
        rcases hb' with ⟨rfl, rfl⟩
        exact hL.trans hL₀)
  · have hL₀ : L ℓ₀ = eraseTySharp τ :=
      hc.bor_wt ℓ₀ τ (State.containsBorrowShrResWithTy_of_lookup hlook
        (by simp [Val.containsBorrowShrResWithTy]))
    exact hc.of_update hlook hupd
      (fun _ _ => ⟨Or.inl rfl, rfl⟩)
      (fun _ => rfl)
      (fun _ _ hs => by simp [Val.containsSymWithTy] at hs)
      (fun _ _ hls => by simp [Val.containsLoanShrWithVal] at hls)
      (fun _ => ⟨huniq, rfl, rfl, rfl⟩)
      (fun ℓ' τ' hb' => by
        simp only [Val.containsBorrowShrResWithTy, Bool.and_eq_true, beq_iff_eq] at hb'
        rcases hb' with ⟨rfl, rfl⟩
        exact hL.trans hL₀)

theorem RewriteBorrowShr.preserves_core {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁)
    {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hL : L ℓ₁ = L ℓ₀)
    (hc : EnvCoreWT Ω₀ Γ L rank) :
    EnvCoreWT Ω₁ Γ L rank ∧
    Ω₁.abs.map RegionAbs.absId = Ω₀.abs.map RegionAbs.absId := by
  induction hrew with
  | refl => exact ⟨hc, rfl⟩
  | step _ hlook hupd huniq ih =>
    obtain ⟨hc₁, habs₁⟩ := ih
    obtain ⟨hc₂, habs₂⟩ :=
      update_borrowShrRes_preserves_props hL (Or.inl ⟨rfl, rfl⟩) hlook hupd huniq hc₁
    exact ⟨hc₂, habs₂.trans habs₁⟩

theorem RewriteBorrowShrRes.preserves_core {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁)
    {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hL : L ℓ₁ = L ℓ₀)
    (hc : EnvCoreWT Ω₀ Γ L rank) :
    EnvCoreWT Ω₁ Γ L rank ∧
    Ω₁.abs.map RegionAbs.absId = Ω₀.abs.map RegionAbs.absId := by
  induction hrew with
  | refl => exact ⟨hc, rfl⟩
  | stepShr _ hlook hupd huniq ih =>
    obtain ⟨hc₁, habs₁⟩ := ih
    obtain ⟨hc₂, habs₂⟩ :=
      update_borrowShrRes_preserves_props hL (Or.inl ⟨rfl, rfl⟩) hlook hupd huniq hc₁
    exact ⟨hc₂, habs₂.trans habs₁⟩
  | stepRes _ hlook hupd huniq ih =>
    obtain ⟨hc₁, habs₁⟩ := ih
    obtain ⟨hc₂, habs₂⟩ :=
      update_borrowShrRes_preserves_props hL (Or.inr ⟨rfl, rfl⟩) hlook hupd huniq hc₁
    exact ⟨hc₂, habs₂.trans habs₁⟩

theorem RewriteBorrowShrList.preserves_core {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrList splits Ω₀ Ω₁)
    {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hsp : ∀ p ∈ splits, L p.2 = L p.1)
    (hc : EnvCoreWT Ω₀ Γ L rank) :
    EnvCoreWT Ω₁ Γ L rank ∧
    Ω₁.abs.map RegionAbs.absId = Ω₀.abs.map RegionAbs.absId := by
  induction hrew with
  | nil _ => exact ⟨hc, rfl⟩
  | cons hstep _ ih =>
    obtain ⟨hc₁, habs₁⟩ := hstep.preserves_core (hsp _ (.head _)) hc
    obtain ⟨hc₂, habs₂⟩ := ih (fun p hp => hsp p (.tail _ hp)) hc₁
    exact ⟨hc₂, habs₂.trans habs₁⟩

/-! ### `substLoan` Preservation of `EnvWellTyped` -/

private theorem Val.substLoan_props (ℓ_new ℓ_old : Loan) (u : Val) :
    (u.substLoan ℓ_new ℓ_old).isBot = u.isBot ∧
    (∀ σ τ, (u.substLoan ℓ_new ℓ_old).containsSymWithTy σ τ = u.containsSymWithTy σ τ) ∧
    (u.substLoan ℓ_new ℓ_old).activeLoansMutTyped.map Prod.snd = u.activeLoansMutTyped.map Prod.snd ∧
    (u.substLoan ℓ_new ℓ_old).activeBorrowsMutTyped.map Prod.snd = u.activeBorrowsMutTyped.map Prod.snd ∧
    (∀ ℓ' τ', (u.substLoan ℓ_new ℓ_old).containsBorrowShrResWithTy ℓ' τ' = Bool.true →
      ∃ ℓ₁, u.containsBorrowShrResWithTy ℓ₁ τ' = Bool.true ∧ ℓ' = (if ℓ₁ = ℓ_old then ℓ_new else ℓ₁)) ∧
    (∀ ℓ w', (u.substLoan ℓ_new ℓ_old).containsLoanShrWithVal ℓ w' = Bool.true →
      ∃ ℓ₀ w₀, u.containsLoanShrWithVal ℓ₀ w₀ = Bool.true ∧
        w' = w₀.substLoan ℓ_new ℓ_old ∧ ℓ = (if ℓ₀ = ℓ_old then ℓ_new else ℓ₀)) := by
  induction u with
  | lit _ | bot _ | sym _ _ | ignored _ =>
    refine ⟨rfl, fun _ _ => rfl, rfl, rfl, fun _ _ h => ?_, fun _ _ h => ?_⟩ <;>
      simp [Val.substLoan, Val.containsBorrowShrResWithTy, Val.containsLoanShrWithVal] at h
  | loanMut ℓ τ =>
    refine ⟨rfl, fun _ _ => rfl, rfl, rfl, fun _ _ h => ?_, fun _ _ h => ?_⟩ <;>
      simp [Val.substLoan, Val.containsBorrowShrResWithTy, Val.containsLoanShrWithVal] at h
  | borrowShr ℓ τ =>
    refine ⟨rfl, fun _ _ => rfl, rfl, rfl, fun ℓ' τ' h => ?_, fun _ _ h => ?_⟩
    · simp only [Val.substLoan, Val.containsBorrowShrResWithTy, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨hℓ, rfl⟩
      exact ⟨ℓ, by simp [Val.containsBorrowShrResWithTy], hℓ.symm⟩
    · simp [Val.substLoan, Val.containsLoanShrWithVal] at h
  | borrowRes ℓ τ =>
    refine ⟨rfl, fun _ _ => rfl, rfl, rfl, fun ℓ' τ' h => ?_, fun _ _ h => ?_⟩
    · simp only [Val.substLoan, Val.containsBorrowShrResWithTy, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨hℓ, rfl⟩
      exact ⟨ℓ, by simp [Val.containsBorrowShrResWithTy], hℓ.symm⟩
    · simp [Val.substLoan, Val.containsLoanShrWithVal] at h
  | left v τ₁ ih =>
    obtain ⟨_, hsym, hlm, hbm, hbor, hls⟩ := ih
    exact ⟨rfl, hsym, hlm, hbm, hbor, hls⟩
  | right v τ₀ ih =>
    obtain ⟨_, hsym, hlm, hbm, hbor, hls⟩ := ih
    exact ⟨rfl, hsym, hlm, hbm, hbor, hls⟩
  | borrowMut ℓ v ih =>
    obtain ⟨_, hsym, hlm, _, hbor, hls⟩ := ih
    refine ⟨rfl, hsym, hlm, ?_, hbor, hls⟩
    simp [Val.substLoan, Val.activeBorrowsMutTyped, Val.ty_substLoan]
  | loanShr ℓ₀ v ih =>
    obtain ⟨_, hsym, hlm, hbm, hbor, hls⟩ := ih
    refine ⟨rfl, hsym, hlm, hbm, hbor, fun ℓ w' h => ?_⟩
    simp only [Val.substLoan, Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hℓ, hw⟩ | hsub
    · exact ⟨ℓ₀, v, by simp [Val.containsLoanShrWithVal], hw.symm, hℓ.symm⟩
    · obtain ⟨ℓ₁, w₁, hv₁, hw₁, hℓ₁⟩ := hls ℓ w' hsub
      exact ⟨ℓ₁, w₁, by simp [Val.containsLoanShrWithVal, hv₁], hw₁, hℓ₁⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    obtain ⟨_, hsym₀, hlm₀, hbm₀, hbor₀, hls₀⟩ := ih₀
    obtain ⟨_, hsym₁, hlm₁, hbm₁, hbor₁, hls₁⟩ := ih₁
    refine ⟨rfl,
      fun σ τ => by simp [Val.substLoan, Val.containsSymWithTy, hsym₀, hsym₁],
      by simp [Val.substLoan, Val.activeLoansMutTyped, List.map_append, hlm₀, hlm₁],
      by simp [Val.substLoan, Val.activeBorrowsMutTyped, List.map_append, hbm₀, hbm₁],
      fun ℓ' τ' h => ?_, fun ℓ w' h => ?_⟩
    · simp only [Val.substLoan, Val.containsBorrowShrResWithTy, Bool.or_eq_true] at h
      rcases h with h₀ | h₁
      · obtain ⟨ℓ₁, hb₁, hEq⟩ := hbor₀ ℓ' τ' h₀
        exact ⟨ℓ₁, by simp [Val.containsBorrowShrResWithTy, hb₁], hEq⟩
      · obtain ⟨ℓ₁, hb₁, hEq⟩ := hbor₁ ℓ' τ' h₁
        exact ⟨ℓ₁, by simp [Val.containsBorrowShrResWithTy, hb₁], hEq⟩
    · simp only [Val.substLoan, Val.containsLoanShrWithVal, Bool.or_eq_true] at h
      rcases h with h₀ | h₁
      · obtain ⟨ℓ₁, w₁, hv₁, hw₁, hℓ₁⟩ := hls₀ ℓ w' h₀
        exact ⟨ℓ₁, w₁, by simp [Val.containsLoanShrWithVal, hv₁], hw₁, hℓ₁⟩
      · obtain ⟨ℓ₁, w₁, hv₁, hw₁, hℓ₁⟩ := hls₁ ℓ w' h₁
        exact ⟨ℓ₁, w₁, by simp [Val.containsLoanShrWithVal, hv₁], hw₁, hℓ₁⟩

private theorem valHLLCTy_substLoan {L : Loan → HLLC.Ty} {ℓ_new ℓ_old : Loan} {u : Val}
    (hno : u.containsBorrowShrRes ℓ_new = Bool.false) :
    valHLLCTy (fun ℓ => if ℓ = ℓ_new then L ℓ_old else L ℓ) (u.substLoan ℓ_new ℓ_old) = valHLLCTy L u := by
  induction u with
  | lit l => cases l <;> rfl
  | bot _ | loanMut _ _ | sym _ _ | ignored _ => rfl
  | borrowRes ℓ _ =>
    by_cases hEq : ℓ = ℓ_old <;> simp [Val.substLoan, valHLLCTy, hEq]
  | borrowShr ℓ _ =>
    simp only [Val.containsBorrowShrRes, beq_eq_false_iff_ne] at hno
    by_cases hEq : ℓ = ℓ_old
    · subst hEq; simp [Val.substLoan, valHLLCTy]
    · simp [Val.substLoan, valHLLCTy, beq_false_of_ne hEq]
  | left _ _ ih | right _ _ ih =>
    simp only [Val.substLoan, valHLLCTy]
    rw [ih hno]
  | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih hno
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hno
    simp only [Val.substLoan, valHLLCTy, ih₀ hno.1, ih₁ hno.2]

theorem EnvWellTyped.of_substLoan {Ω : State} {Γ : TyEnv} {ℓ_new ℓ_old : Loan}
    (hw₀ : EnvWellTyped Ω Γ)
    (hfresh : Ω.FreshLoan ℓ_new)
    (hvalid : Ω.ValidSubstLoan ℓ_old) :
    EnvWellTyped (Ω.substLoan ℓ_new ℓ_old) Γ := by
  obtain ⟨L, rank, hw⟩ := hw₀
  have hne_new_old : ℓ_new ≠ ℓ_old := by
    rintro rfl
    exact hfresh (State.containsLoan_of_validSubstLoan hvalid)
  let L' : Loan → HLLC.Ty := fun ℓ => if ℓ = ℓ_new then L ℓ_old else L ℓ
  let rank' : Loan → Nat := fun ℓ => if ℓ = ℓ_new then rank ℓ_old else rank ℓ
  have hno_bor_new : ∀ {u : Val},
      ((∃ id, Ω id = some u) ∨ (∃ A ∈ Ω.abs, u ∈ A.vals)) →
      u.containsBorrowShrRes ℓ_new = Bool.false := by
    intro u hsrc
    cases hb : u.containsBorrowShrRes ℓ_new
    · rfl
    · exfalso; apply hfresh
      rcases hsrc with ⟨id, hget⟩ | ⟨A, hA, hu⟩
      · exact Or.inl ⟨id, u, hget, Val.containsLoan_of_containsBorrowShrRes hb⟩
      · refine Or.inr ⟨A, hA, ?_⟩
        simp only [RegionAbs.containsLoan, List.any_eq_true]
        exact ⟨u, hu, Val.containsLoan_of_containsBorrowShrRes hb⟩
  have hc : EnvCoreWT (Ω.substLoan ℓ_new ℓ_old) Γ L' rank' := by
    refine {
      env_wt := fun id u' hget hbot => ?_
      sym_wt := fun σ τ hsym => ?_
      abs_wt := fun B' hB' => ?_
      shr_wt := fun ℓ w' hcon => ?_
      bor_wt := fun ℓ τ hcon => ?_
    }
    · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hget
      obtain ⟨u, hget_u, rfl⟩ := hget
      rw [(Val.substLoan_props ℓ_new ℓ_old u).1] at hbot
      rw [valHLLCTy_substLoan (hno_bor_new (Or.inl ⟨id, hget_u⟩))]
      exact hw.env_wt id u hget_u hbot
    · rcases hsym with ⟨id, u', hget, hs⟩ | ⟨B', hB', u', hu', hs⟩
      · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hget
        obtain ⟨u, hget_u, rfl⟩ := hget
        rw [(Val.substLoan_props ℓ_new ℓ_old u).2.1 σ τ] at hs
        exact hw.sym_wt σ τ (Or.inl ⟨id, u, hget_u, hs⟩)
      · simp only [State.substLoan, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        simp only [RegionAbs.substLoan, List.mem_map] at hu'
        obtain ⟨u, hu, rfl⟩ := hu'
        rw [(Val.substLoan_props ℓ_new ℓ_old u).2.1 σ τ] at hs
        exact hw.sym_wt σ τ (Or.inr ⟨B, hB, u, hu, hs⟩)
    · simp only [State.substLoan, List.mem_map] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'
      have hbfn : (B.substLoan ℓ_new ℓ_old).backFnTy = B.backFnTy := by
        have hlm : ∀ vs : List Val,
            ((vs.map (Val.substLoan ℓ_new ℓ_old)).flatMap Val.activeLoansMutTyped).map Prod.snd =
            (vs.flatMap Val.activeLoansMutTyped).map Prod.snd := by
          intro vs; induction vs with
          | nil => rfl
          | cons hd tl ih =>
            simp [List.flatMap_cons, List.map_append, (Val.substLoan_props ℓ_new ℓ_old hd).2.2.1, ih]
        have hbm : ∀ vs : List Val,
            ((vs.map (Val.substLoan ℓ_new ℓ_old)).flatMap Val.activeBorrowsMutTyped).map Prod.snd =
            (vs.flatMap Val.activeBorrowsMutTyped).map Prod.snd := by
          intro vs; induction vs with
          | nil => rfl
          | cons hd tl ih =>
            simp [List.flatMap_cons, List.map_append, (Val.substLoan_props ℓ_new ℓ_old hd).2.2.2.1, ih]
        simp [RegionAbs.substLoan, RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
          RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, hlm B.vals, hbm B.vals]
      rw [hbfn]
      exact hw.abs_wt B hB
    · have hsrc_ls : ∃ u,
          ((∃ id, Ω id = some u) ∨ (∃ B ∈ Ω.abs, u ∈ B.vals)) ∧
          (u.substLoan ℓ_new ℓ_old).containsLoanShrWithVal ℓ w' = Bool.true := by
        rcases hcon with ⟨id, u', hget, hls⟩ | ⟨B', hB', u', hu', hls⟩
        · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hget
          obtain ⟨u, hget_u, rfl⟩ := hget
          exact ⟨u, Or.inl ⟨id, hget_u⟩, hls⟩
        · simp only [State.substLoan, List.mem_map] at hB'
          obtain ⟨B, hB, rfl⟩ := hB'
          simp only [RegionAbs.substLoan, List.mem_map] at hu'
          obtain ⟨u, hu, rfl⟩ := hu'
          exact ⟨u, Or.inr ⟨B, hB, hu⟩, hls⟩
      obtain ⟨u, hsrc_u, hls_u'⟩ := hsrc_ls
      obtain ⟨ℓ₀, w₀, hls_u, rfl, rfl⟩ := (Val.substLoan_props ℓ_new ℓ_old u).2.2.2.2.2 ℓ w' hls_u'
      have hcon₀ : Ω.containsLoanShrWithVal ℓ₀ w₀ := by
        rcases hsrc_u with ⟨id, hget_u⟩ | ⟨B, hB, hu⟩
        · exact Or.inl ⟨id, u, hget_u, hls_u⟩
        · exact Or.inr ⟨B, hB, u, hu, hls_u⟩
      have hL₀ := hw.shr_wt ℓ₀ w₀ hcon₀
      have hne_ℓ₀ : ℓ₀ ≠ ℓ_new := by
        rintro rfl
        exact hfresh (State.containsLoan_of_containsLoanShr (State.containsLoanShr_of_containsLoanShrWithVal hcon₀))
      have hw₀_no_new : w₀.containsBorrowShrRes ℓ_new = Bool.false := by
        cases hb : w₀.containsBorrowShrRes ℓ_new
        · rfl
        · have hb_u := Val.containsBorrowShrRes_of_containsLoanShrWithVal hls_u hb
          rw [hno_bor_new hsrc_u] at hb_u; cases hb_u
      have hL'_lhs : L' (if ℓ₀ = ℓ_old then ℓ_new else ℓ₀) = L ℓ₀ := by
        by_cases hEq : ℓ₀ = ℓ_old
        · subst hEq; simp [L']
        · simp [L', hEq, hne_ℓ₀]
      rw [hL'_lhs, valHLLCTy_substLoan hw₀_no_new]
      exact hL₀
    · have hsrc_bor : ∃ u,
          ((∃ id, Ω id = some u) ∨ (∃ B ∈ Ω.abs, u ∈ B.vals)) ∧
          (u.substLoan ℓ_new ℓ_old).containsBorrowShrResWithTy ℓ τ = Bool.true := by
        rcases hcon with ⟨id, u', hget, hb⟩ | ⟨B', hB', u', hu', hb⟩
        · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hget
          obtain ⟨u, hget_u, rfl⟩ := hget
          exact ⟨u, Or.inl ⟨id, hget_u⟩, hb⟩
        · simp only [State.substLoan, List.mem_map] at hB'
          obtain ⟨B, hB, rfl⟩ := hB'
          simp only [RegionAbs.substLoan, List.mem_map] at hu'
          obtain ⟨u, hu, rfl⟩ := hu'
          exact ⟨u, Or.inr ⟨B, hB, hu⟩, hb⟩
      obtain ⟨u, hsrc_u, hb_u'⟩ := hsrc_bor
      obtain ⟨ℓ₁, hb_u, rfl⟩ := (Val.substLoan_props ℓ_new ℓ_old u).2.2.2.2.1 ℓ τ hb_u'
      have hcon₁ : Ω.containsBorrowShrResWithTy ℓ₁ τ := by
        rcases hsrc_u with ⟨id, hget_u⟩ | ⟨B, hB, hu⟩
        · exact Or.inl ⟨id, u, hget_u, hb_u⟩
        · exact Or.inr ⟨B, hB, u, hu, hb_u⟩
      have hne_ℓ₁ : ℓ₁ ≠ ℓ_new := by
        rintro rfl
        exact hfresh (State.containsLoan_of_containsBorrowShrRes
          (State.containsBorrowShrRes_of_containsBorrowShrResWithTy hcon₁))
      have hL'_lhs : L' (if ℓ₁ = ℓ_old then ℓ_new else ℓ₁) = L ℓ₁ := by
        by_cases hEq : ℓ₁ = ℓ_old
        · subst hEq; simp [L']
        · simp [L', hEq, hne_ℓ₁]
      rw [hL'_lhs]
      exact hw.bor_wt ℓ₁ τ hcon₁
  exact hc.toEnvWellTyped

/-! ### Main `StateRelHLLC` Typing Preservation Theorem -/

private theorem EnvCoreWT.pushAbs_fresh {Ω : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hc : EnvCoreWT Ω Γ L rank) {A : RegionAbs}
    (hfreshAbs : Ω.FreshAbsId A.absId)
    (hsym_A : ∀ u ∈ A.vals, ∀ σ τ, u.containsSymWithTy σ τ = Bool.true →
      TyEnv.lookup? Γ (symVar σ) = some (eraseTySharp τ))
    (hshr_A : ∀ u ∈ A.vals, ∀ ℓ w, u.containsLoanShrWithVal ℓ w = Bool.true →
      L ℓ = valHLLCTy L w)
    (hbor_A : ∀ u ∈ A.vals, ∀ ℓ τ, u.containsBorrowShrResWithTy ℓ τ = Bool.true →
      L ℓ = eraseTySharp τ) :
    EnvCoreWT (Ω.pushAbs A) ((backVar A.absId, A.backFnTy) :: Γ) L rank where
  env_wt id v hget hbot := by
    rw [HLLC.TyEnv.lookup?_cons_ne (identToHLLC_ne_backVar id A.absId).symm]
    exact hc.env_wt id v hget hbot
  sym_wt σ τ hsym := by
    rw [HLLC.TyEnv.lookup?_cons_ne (symVar_ne_backVar σ A.absId).symm]
    rcases hsym with ⟨id, u, hget, hs⟩ | ⟨B, hB, u, hu, hs⟩
    · exact hc.sym_wt σ τ (Or.inl ⟨id, u, hget, hs⟩)
    · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB_old | rfl
      · exact hc.sym_wt σ τ (Or.inr ⟨B, hB_old, u, hu, hs⟩)
      · exact hsym_A u hu σ τ hs
  abs_wt B hB := by
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB_old | rfl
    · have hne : backVar A.absId ≠ backVar B.absId := fun hEq =>
        hfreshAbs ⟨B, hB_old, (backVar_inj.mp hEq).symm⟩
      rw [HLLC.TyEnv.lookup?_cons_ne hne]
      exact hc.abs_wt B hB_old
    · exact TyEnv.lookup?_cons_self _ _ _
  shr_wt ℓ w hcon := by
    rcases hcon with ⟨id, u, hget, hls⟩ | ⟨B, hB, u, hu, hls⟩
    · exact hc.shr_wt ℓ w (Or.inl ⟨id, u, hget, hls⟩)
    · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB_old | rfl
      · exact hc.shr_wt ℓ w (Or.inr ⟨B, hB_old, u, hu, hls⟩)
      · exact hshr_A u hu ℓ w hls
  bor_wt ℓ τ hcon := by
    rcases hcon with ⟨id, u, hget, hb⟩ | ⟨B, hB, u, hu, hb⟩
    · exact hc.bor_wt ℓ τ (Or.inl ⟨id, u, hget, hb⟩)
    · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB_old | rfl
      · exact hc.bor_wt ℓ τ (Or.inr ⟨B, hB_old, u, hu, hb⟩)
      · exact hbor_A u hu ℓ τ hb

private theorem EnvWellTypedWith.of_moveOrMutLoan {Ω_l Ω₁ : State} {Γ₀ : TyEnv}
    {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω_l Γ₀ L rank)
    {h : Hole} {v w_hole w_anon : Val} {u : Unnamed} {τ : Ty}
    (hlook : Ω_l.lookup h = some v)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω_l.update h w_hole = some Ω₁)
    (hfresh : Ω₁ (.unnamed u) = none)
    (hnotBot : v.isBot = Bool.false ∨ ∀ i, h ≠ .id i)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (hw_hole_ty : valHLLCTy L w_hole = eraseTySharp τ)
    (hw_hole_no_bor : ∀ ℓ' τ', w_hole.containsBorrowShrResWithTy ℓ' τ' = Bool.false)
    (hw_hole_no_sym : ∀ σ τ', w_hole.containsSymWithTy σ τ' = Bool.false)
    (hw_hole_no_shr : ∀ ℓ' w', w_hole.containsLoanShrWithVal ℓ' w' = Bool.false)
    (hw_anon_ty : valHLLCTy L w_anon = valHLLCTy L v)
    (hw_anon_sym : ∀ σ τ', w_anon.containsSymWithTy σ τ' = v.containsSymWithTy σ τ')
    (hw_anon_shr : ∀ ℓ' w', w_anon.containsLoanShrWithVal ℓ' w' = v.containsLoanShrWithVal ℓ' w')
    (hw_anon_bor : ∀ ℓ' τ', w_anon.containsBorrowShrResWithTy ℓ' τ' = v.containsBorrowShrResWithTy ℓ' τ') :
    EnvWellTypedWith (Ω₁.set (.unnamed u) w_anon) ((anonVar u, valHLLCTy L v) :: Γ₀) L rank := by
  have hty_v : valHLLCTy L v = eraseTySharp τ :=
    (valHLLCTy_eq_stateValTy hw v).symm.trans (eraseTySharp_eq_of_eqUpToRegions hty)
  have hfresh₀ : Ω_l (.unnamed u) = none := State.none_of_update_none hlook hupd hfresh
  let Γ₁ : TyEnv := (anonVar u, valHLLCTy L v) :: Γ₀
  have hw₁ : EnvWellTypedWith Ω_l Γ₁ L rank :=
    hw.cons_fresh_ident (id_new := .unnamed u) hfresh₀ (valHLLCTy L v)
  have hc₁ : EnvCoreWT Ω₁ Γ₁ L rank :=
    hw₁.toCore.of_update hlook hupd
      (fun _ _ => ⟨hnotBot, hw_hole_ty.trans hty_v.symm⟩)
      (fun _ => hw_hole_ty.trans hty_v.symm)
      (fun σ τ' hs => by rw [hw_hole_no_sym σ τ'] at hs; cases hs)
      (fun ℓ' w' hls => by rw [hw_hole_no_shr ℓ' w'] at hls; cases hls)
      (fun hia => by rw [hnotInAbs] at hia; cases hia)
      (fun ℓ' τ' hb => by rw [hw_hole_no_bor ℓ' τ'] at hb; cases hb)
  exact hc₁.set_fresh_env hfresh
    (fun _ => by rw [hw_anon_ty]; exact TyEnv.lookup?_cons_self _ _ _)
    (fun σ τ' hs => by
      rw [hw_anon_sym] at hs
      exact hw₁.sym_wt σ τ' (State.containsSymWithTy_of_lookup hlook hs))
    (fun ℓ' w' hls => by
      rw [hw_anon_shr] at hls
      exact hw₁.shr_wt ℓ' w' (State.containsLoanShrWithVal_of_lookup_sub hlook hls))
    (fun ℓ' τ' hb => by
      rw [hw_anon_bor] at hb
      exact hw₁.bor_wt ℓ' τ' (State.containsBorrowShrResWithTy_of_lookup hlook hb))

private theorem hasType_reborrowShared {prog_hllc : HLLC.Prog}
    {Ω_l Ω₁ Ω_end : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_bor : Loan} {τ_bor : Ty}
    {v v_keep v_fresh w_upd w_abs : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {k_r e_v : HLLC.Expr} {τ_out : HLLC.Ty}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (he_v : HoleOrValToExprHLLC Ω_l h_loan v e_v)
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan w_upd = some Ω₁)
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hmode : (ℓ_bor = ℓ₁ ∧ τ_bor = v_fresh.ty ∧ w_upd = .loanShr ℓ₁ v_fresh ∧ w_abs = .loanShr ℓ₀ v_keep) ∨
             (ℓ_bor = ℓ₀ ∧ τ_bor = v_keep.ty ∧ w_upd = .loanShr ℓ₀ v_keep ∧ w_abs = .loanShr ℓ₁ v_fresh))
    (hrew_all : ∀ {Γ : TyEnv} {L' : Loan → HLLC.Ty} {rank' : Loan → Nat},
      L' ℓ₁ = L' ℓ₀ →
      (∀ p ∈ splits, L' p.2 = L' p.1) →
      EnvCoreWT Ω₁ Γ L' rank' →
      EnvCoreWT Ω_end Γ L' rank' ∧
        Ω_end.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId)
    (hk₁ : ∀ Γ₁, EnvWellTyped
      (Ω_end.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ_bor τ_bor, w_abs] }) Γ₁ →
      HasType prog_hllc Γ₁ k_r τ_out)
    {Γ₀ : TyEnv} (hw₀ : EnvWellTyped Ω_l Γ₀) :
    HasType prog_hllc Γ₀
      (bindValSyms v_fresh e_v
        (.letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r)) τ_out := by
  obtain ⟨L, rank, hw⟩ := hw₀
  obtain ⟨⟨hlm_v, hbm_v, hlm_k, hbm_k, hlm_f, hbm_f, hty_k, hty_f⟩,
    hty_part, _, hsym_k, ⟨_, hcons_f⟩, ⟨_, hsp_ls⟩, hsub_ls⟩ := hpart.struct_props
  have hv_ty_eq_vf : valHLLCTy L v_fresh = valHLLCTy L v :=
    (hty_part L L (fun _ _ => rfl)).2
  refine hasType_bindValSyms_subenv (L := L)
    (fun Δ hΔ => by
      rw [hv_ty_eq_vf]
      have hw_Δ := hw.append_sub_symEnv (hcons_f Γ₀) hΔ
      exact holeOrValToExprHLLC_hasType_gen hw_Δ hlook he_v rfl
        (fun _ _ hs => State.containsSymWithTy_of_lookup hlook hs))
    ?_
  refine .letIn (τ₁ := .fn .unit .unit) (.val (.lam (.val .litUnit))) ?_
  let Γ_sym : TyEnv := v_fresh.symEnv ++ Γ₀
  have hw_sym : EnvWellTypedWith Ω_l Γ_sym L rank :=
    hw.append_sub_symEnv (hcons_f Γ₀) (fun _ hp => hp)
  let lookupSplit : Loan → Option Loan := fun ℓ =>
    (splits.find? (fun p => p.2 == ℓ)).map Prod.fst
  let L' : Loan → HLLC.Ty := fun ℓ =>
    if ℓ = ℓ₁ then L ℓ₀ else match lookupSplit ℓ with | some ℓ_a => L ℓ_a | none => L ℓ
  have hag_Ωl : ∀ ℓ, Ω_l.containsLoan ℓ → L' ℓ = L ℓ := by
    intro ℓ hcon
    have hne₁ : ℓ ≠ ℓ₁ := by rintro rfl; exact hfreshLoan hcon
    have hnone : splits.find? (fun p => p.2 == ℓ) = none := by
      rw [List.find?_eq_none]
      intro p hp hEq
      have hp2 : p.2 = ℓ := eq_of_beq hEq
      subst hp2
      exact hfreshSplits p hp hcon
    simp [L', lookupSplit, hne₁, hnone]
  have hℓ₀_in : Ω_l.containsLoan ℓ₀ :=
    State.containsLoan_of_lookup hlook (by simp [Val.containsLoan])
  have hL'_ℓ₁ : L' ℓ₁ = L' ℓ₀ := by simp [L', hag_Ωl ℓ₀ hℓ₀_in]
  have hsp_eq : ∀ p ∈ splits, L' p.2 = L' p.1 := by
    intro ⟨ℓ_a, ℓ_r⟩ hp
    have hne₁ : ℓ_r ≠ ℓ₁ := hneSplits (ℓ_a, ℓ_r) hp
    have hfnd : splits.find? (fun p => p.2 == ℓ_r) = some (ℓ_a, ℓ_r) :=
      find?_snd_of_nodup_map_snd hnodupSplits hp
    have hℓa_in : Ω_l.containsLoan ℓ_a :=
      State.containsLoan_of_lookup hlook
        (Val.containsLoan_of_containsLoanShr (by simp [Val.containsLoanShr, (hsp_ls (ℓ_a, ℓ_r) hp).1]))
    simp [L', lookupSplit, hne₁, hfnd, hag_Ωl ℓ_a hℓa_in]
  have hc₀ : EnvCoreWT Ω_l Γ_sym L' rank := hw_sym.toCore.congr_loans hag_Ωl
  have hv_bor_in : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → Ω_l.containsLoan ℓ' :=
    fun ℓ' hb => State.containsLoan_of_lookup hlook (Val.containsLoan_of_containsBorrowShrRes hb)
  obtain ⟨hty_k_L', hty_f_L'⟩ := hty_part L L' (fun ℓ' hb => hag_Ωl ℓ' (hv_bor_in ℓ' hb))
  have hv_L' : valHLLCTy L' v = valHLLCTy L v :=
    Val.valHLLCTy_congr (fun ℓ' hb => hag_Ωl ℓ' (hv_bor_in ℓ' hb))
  have hL₀_eq : L ℓ₀ = valHLLCTy L v := hw.shr_wt ℓ₀ v
    (State.containsLoanShrWithVal_of_lookup_sub hlook (by simp [Val.containsLoanShrWithVal]))
  have hshr_inner : ∀ ℓ w,
      (v_keep.containsLoanShrWithVal ℓ w = Bool.true ∨ v_fresh.containsLoanShrWithVal ℓ w = Bool.true) →
      L' ℓ = valHLLCTy L' w := by
    intro ℓ w hls_kf
    obtain ⟨ℓ_s, u_s, hv_s, hsp_s, hty_s, _⟩ := hsub_ls ℓ w hls_kf
    have hcon_s : Ω_l.containsLoanShrWithVal ℓ_s u_s :=
      State.containsLoanShrWithVal_of_lookup_sub hlook (by simp [Val.containsLoanShrWithVal, hv_s])
    have hLs_eq := hw.shr_wt ℓ_s u_s hcon_s
    have hℓs_in : Ω_l.containsLoan ℓ_s :=
      State.containsLoan_of_containsLoanShr (State.containsLoanShr_of_containsLoanShrWithVal hcon_s)
    have hus_bor_in : ∀ ℓ', u_s.containsBorrowShrRes ℓ' = Bool.true → Ω_l.containsLoan ℓ' :=
      fun ℓ' hb => hv_bor_in ℓ' (Val.containsBorrowShrRes_of_containsLoanShrWithVal hv_s hb)
    have hw_ty : valHLLCTy L' w = valHLLCTy L u_s :=
      hty_s L L' (fun ℓ' hb => hag_Ωl ℓ' (hus_bor_in ℓ' hb))
    have hℓ_ag : L' ℓ = L ℓ_s := by
      rcases hsp_s with rfl | hmem_sp
      · exact hag_Ωl ℓ hℓs_in
      · exact (hsp_eq (ℓ_s, ℓ) hmem_sp).trans (hag_Ωl ℓ_s hℓs_in)
    rw [hℓ_ag, hw_ty]; exact hLs_eq
  have hshr_keep : ∀ ℓ w, (Val.loanShr ℓ₀ v_keep).containsLoanShrWithVal ℓ w = Bool.true →
      L' ℓ = valHLLCTy L' w := by
    intro ℓ w hls
    simp only [Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hls
    rcases hls with ⟨rfl, rfl⟩ | hk_sub
    · rw [hag_Ωl ℓ₀ hℓ₀_in, hty_k_L']; exact hL₀_eq
    · exact hshr_inner ℓ w (Or.inl hk_sub)
  have hshr_fresh : ∀ ℓ w, (Val.loanShr ℓ₁ v_fresh).containsLoanShrWithVal ℓ w = Bool.true →
      L' ℓ = valHLLCTy L' w := by
    intro ℓ w hls
    simp only [Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hls
    rcases hls with ⟨rfl, rfl⟩ | hf_sub
    · rw [hL'_ℓ₁, hag_Ωl ℓ₀ hℓ₀_in, hty_f_L']; exact hL₀_eq
    · exact hshr_inner ℓ w (Or.inr hf_sub)
  have hbor_inner : ∀ ℓ' τ',
      (v_keep.containsBorrowShrResWithTy ℓ' τ' = Bool.true ∨
       v_fresh.containsBorrowShrResWithTy ℓ' τ' = Bool.true) →
      L' ℓ' = eraseTySharp τ' := by
    intro ℓ' τ' hb_kf
    have hbv : v.containsBorrowShrResWithTy ℓ' τ' = Bool.true :=
      hpart.containsBorrowShrResWithTy hb_kf
    have hcon_b : Ω_l.containsBorrowShrResWithTy ℓ' τ' :=
      State.containsBorrowShrResWithTy_of_lookup hlook (by simp [Val.containsBorrowShrResWithTy, hbv])
    exact hc₀.bor_wt ℓ' τ' hcon_b
  have hsym_keep : ∀ σ τ, (Val.loanShr ℓ₀ v_keep).containsSymWithTy σ τ = Bool.true →
      TyEnv.lookup? Γ_sym (symVar σ) = some (eraseTySharp τ) :=
    fun σ τ hs => hw_sym.sym_wt σ τ (State.containsSymWithTy_of_lookup hlook (hsym_k σ τ hs))
  have hsym_fresh : ∀ σ τ, (Val.loanShr ℓ₁ v_fresh).containsSymWithTy σ τ = Bool.true →
      TyEnv.lookup? Γ_sym (symVar σ) = some (eraseTySharp τ) :=
    fun σ τ hs => lookup?_symEnv_of_symConsistent (hcons_f Γ₀) hs
  have hc₁ : EnvCoreWT Ω₁ Γ_sym L' rank := by
    rcases hmode with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩
    · exact hc₀.of_update hlook hupd
        (fun _ _ => ⟨Or.inl rfl, hty_f_L'.trans hv_L'.symm⟩)
        (fun _ => hty_f_L'.trans hv_L'.symm)
        hsym_fresh hshr_fresh
        (fun _ => ⟨huniq, by rw [Val.ty, Val.ty, hty_f], hlm_f.trans hlm_v.symm,
          by simp [Val.activeBorrowsMutTyped, hbm_f, hbm_v]⟩)
        (fun ℓ' τ' hb => hbor_inner ℓ' τ' (Or.inr hb))
    · exact hc₀.of_update hlook hupd
        (fun _ _ => ⟨Or.inl rfl, hty_k_L'.trans hv_L'.symm⟩)
        (fun _ => hty_k_L'.trans hv_L'.symm)
        hsym_keep hshr_keep
        (fun _ => ⟨huniq, by rw [Val.ty, Val.ty, hty_k], hlm_k.trans hlm_v.symm,
          by simp [Val.activeBorrowsMutTyped, hbm_k, hbm_v]⟩)
        (fun ℓ' τ' hb => hbor_inner ℓ' τ' (Or.inl hb))
  obtain ⟨hc_end, habs_end⟩ := hrew_all hL'_ℓ₁ hsp_eq hc₁
  let A : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ_bor τ_bor, w_abs] }
  have hbfn_A : A.backFnTy = .fn .unit .unit := by
    rcases hmode with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      simp [A, RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
        RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped,
        Val.activeLoansMutTyped, Val.activeBorrowsMutTyped, hlm_k, hbm_k, hlm_f, hbm_f, mkTupleTy]
  have hfreshAbs_end : Ω_end.FreshAbsId absId :=
    State.FreshAbsId.of_abs_map_eq
      (habs_end.trans (State.abs_map_absId_of_update hlook hupd)) hfreshAbs
  have hv_ty_era : valHLLCTy L v = eraseTySharp v.ty := valHLLCTy_eq_eraseTySharp_ty L v
  have hc_final : EnvCoreWT (Ω_end.pushAbs A) ((backVar absId, .fn .unit .unit) :: Γ_sym) L' rank := by
    rw [← hbfn_A]
    refine hc_end.pushAbs_fresh hfreshAbs_end
      (fun u hu σ τ hs => ?_) (fun u hu ℓ w hls => ?_) (fun u hu ℓ τ hb => ?_)
    · rcases List.mem_cons.mp hu with rfl | hu'
      · simp [Val.containsSymWithTy] at hs
      · rcases List.mem_singleton.mp hu' with rfl
        rcases hmode with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · exact hsym_keep σ τ hs
        · exact hsym_fresh σ τ hs
    · rcases List.mem_cons.mp hu with rfl | hu'
      · simp [Val.containsLoanShrWithVal] at hls
      · rcases List.mem_singleton.mp hu' with rfl
        rcases hmode with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · exact hshr_keep ℓ w hls
        · exact hshr_fresh ℓ w hls
    · rcases List.mem_cons.mp hu with rfl | hu'
      · simp only [Val.containsBorrowShrResWithTy, Bool.and_eq_true, beq_iff_eq] at hb
        rcases hb with ⟨hℓ_hb, hτ_hb⟩
        subst hℓ_hb; subst hτ_hb
        rcases hmode with ⟨hℓ_m, hτ_m, _, _⟩ | ⟨hℓ_m, hτ_m, _, _⟩
        · rw [hℓ_m, hτ_m, hL'_ℓ₁, hag_Ωl ℓ₀ hℓ₀_in, hL₀_eq, hv_ty_era, hty_f]
        · rw [hℓ_m, hτ_m, hag_Ωl ℓ₀ hℓ₀_in, hL₀_eq, hv_ty_era, hty_k]
      · rcases List.mem_singleton.mp hu' with rfl
        rcases hmode with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · exact hbor_inner ℓ τ (Or.inl hb)
        · exact hbor_inner ℓ τ (Or.inr hb)
  exact hk₁ ((backVar absId, .fn .unit .unit) :: Γ_sym) hc_final.toEnvWellTyped
/-- Unconditional typing preservation across all 21 constructors of `StateRelHLLC`:
    if `StateRelHLLC Ω₀ Ω₁ k₁ k₀` and `k₁` has type `τ_out` in every well-typed environment for `Ω₁`,
    then `k₀` has type `τ_out` in every well-typed environment for `Ω₀`. -/
theorem stateRelHLLC_hasType {prog_hllc : HLLC.Prog} {Ω₀ Ω₁ : State}
    {k₁ k₀ : HLLC.Expr} {τ_out : HLLC.Ty}
    (hrel : StateRelHLLC Ω₀ Ω₁ k₁ k₀)
    (hk₁ : ∀ Γ₁, EnvWellTyped Ω₁ Γ₁ → HasType prog_hllc Γ₁ k₁ τ_out)
    {Γ₀ : TyEnv} (hw₀ : EnvWellTyped Ω₀ Γ₀) :
    HasType prog_hllc Γ₀ k₀ τ_out := by
  induction hrel generalizing Γ₀ with
  | refl _ _ =>
    exact hk₁ Γ₀ hw₀
  | trans _ _ ih₀₁ ih₁₂ =>
    exact ih₀₁ (fun Γ₁ hw₁ => ih₁₂ hk₁ hw₁) hw₀
  | @toSymbolic Ω_l Ω_r h v σ τ k_r e_v hlook hplain hfresh hupd he_v _ hty huniq =>
    obtain ⟨L, rank, hw⟩ := hw₀
    have hv_ty : valHLLCTy L v = eraseTySharp τ := by
      rw [valHLLCTy_eq_eraseTySharp_of_hasNoBorrows L (hasNoBorrows_of_isPlainVal hplain), hty]
    have he : HasType prog_hllc Γ₀ e_v (eraseTySharp τ) := by
      rw [← hv_ty]
      exact holeOrValToExprHLLC_hasType hw hlook he_v
    refine .letIn he (hk₁ ((symVar σ, eraseTySharp τ) :: Γ₀) ?_)
    have hw₁ := hw.cons_fresh_sym hfresh (eraseTySharp τ)
    have hv_nb : v.isBot = Bool.false := by cases v <;> simp_all [Val.isPlainVal, Val.isBot]
    refine ⟨L, rank, hw₁.of_update_keepLoans hlook hupd
      (fun ℓ hls => by rw [Val.containsLoanShr_false_of_isPlainVal hplain ℓ] at hls; cases hls)
      (fun _ _ => ⟨Or.inl hv_nb, hv_ty.symm⟩)
      (fun _ => ⟨hv_ty.symm, fun _ hb => by simp [Val.containsBorrowShrRes] at hb⟩)
      (fun σ' τ' hs => by
        simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs
        rcases hs with ⟨rfl, rfl⟩
        exact TyEnv.lookup?_cons_self _ _ _)
      (fun _ _ hls => by simp [Val.containsLoanShrWithVal] at hls)
      (fun _ => ⟨huniq, by rw [Val.ty, hty],
        (Val.activeLoansMutTyped_eq_nil_of_isPlainVal hplain).symm,
        by simp [Val.activeBorrowsMutTyped, Val.activeBorrowsMutTyped_eq_nil_of_isPlainVal hplain]⟩)⟩
  | moveValue hlook _ _ hnotInAbs hupd hfresh he_v _ hnotBot hty =>
    obtain ⟨L, rank, hw⟩ := hw₀
    refine .letIn (holeOrValToExprHLLC_hasType hw hlook he_v) ?_
    exact hk₁ _ ⟨L, rank, hw.of_moveOrMutLoan hlook hnotInAbs hupd hfresh (Or.inl hnotBot) hty
      rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)⟩
  | @toAbs Ω_l u v As k_r k_l hlook htoAbs _ hfresh =>
    obtain ⟨L, rank, hw⟩ := hw₀
    cases hbot : v.isBot with
    | true =>
      have hv_bot : ∃ τ_b, v = .bot τ_b := by cases v <;> simp_all [Val.isBot]
      obtain ⟨τ_b, rfl⟩ := hv_bot
      cases htoAbs with
      | empty _ =>
        apply hk₁ Γ₀
        refine ⟨L, rank, {
          env_wt := fun id z hget hz_nb => by
            simp only [State.pushAbsList_apply, State.erase_apply] at hget
            split at hget
            · cases hget
            · exact hw.env_wt id z hget hz_nb
          sym_wt := fun σ τ hs => by
            apply hw.sym_wt σ τ
            rcases hs with ⟨id, z, hget, hsz⟩ | ⟨B, hB, z, hz, hsz⟩
            · simp only [State.pushAbsList_apply, State.erase_apply] at hget
              split at hget
              · cases hget
              · exact Or.inl ⟨id, z, hget, hsz⟩
            · simp only [State.pushAbsList, State.erase_abs, List.append_nil] at hB
              exact Or.inr ⟨B, hB, z, hz, hsz⟩
          abs_wt := fun B hB => by
            simp only [State.pushAbsList, State.erase_abs, List.append_nil] at hB
            exact hw.abs_wt B hB
          shr_wt := fun ℓ w hcon => by
            apply hw.shr_wt ℓ w
            rcases hcon with ⟨id, z, hget, hls⟩ | ⟨B, hB, z, hz, hls⟩
            · simp only [State.pushAbsList_apply, State.erase_apply] at hget
              split at hget
              · cases hget
              · exact Or.inl ⟨id, z, hget, hls⟩
            · simp only [State.pushAbsList, State.erase_abs, List.append_nil] at hB
              exact Or.inr ⟨B, hB, z, hz, hls⟩
          bor_wt := fun ℓ τ hb => by
            apply hw.bor_wt ℓ τ
            rcases hb with ⟨id, z, hget, hbz⟩ | ⟨B, hB, z, hz, hbz⟩
            · simp only [State.pushAbsList_apply, State.erase_apply] at hget
              split at hget
              · cases hget
              · exact Or.inl ⟨id, z, hget, hbz⟩
            · simp only [State.pushAbsList, State.erase_abs, List.append_nil] at hB
              exact Or.inr ⟨B, hB, z, hz, hbz⟩
        }⟩
      | plain _ _ hp => simp [Val.isPlainVal] at hp
    | false =>
      obtain ⟨_, hsym_As, hshr_As, hbor_As⟩ := htoAbs.toToAbs.struct_props
      refine toAbsHLLC_hasType (L := L) htoAbs
        (fun Γ' hΓ' => .var (by
          rw [hΓ' (anonVar u) (fun d => anonVar_ne_tmpVar u (0 + d))
            (fun A _ => anonVar_ne_backVar u A.absId)]
          exact hw.env_wt (.unnamed u) v hlook hbot))
        (fun Γ' hΓ' habs_As => hk₁ Γ' ⟨L, rank, ?_⟩)
      refine {
        env_wt := fun id z hget hz_nb => by
          simp only [State.pushAbsList_apply, State.erase_apply] at hget
          split at hget
          · cases hget
          · rw [hΓ' (identToHLLC id) (fun d => identToHLLC_ne_tmpVar id (0 + d))
              (fun A _ => identToHLLC_ne_backVar id A.absId)]
            exact hw.env_wt id z hget hz_nb
        sym_wt := fun σ τ hs => by
          rw [hΓ' (symVar σ) (fun d => symVar_ne_tmpVar σ (0 + d))
            (fun A _ => symVar_ne_backVar σ A.absId)]
          apply hw.sym_wt σ τ
          rcases hs with ⟨id, z, hget, hsz⟩ | ⟨B, hB, z, hz, hsz⟩
          · simp only [State.pushAbsList_apply, State.erase_apply] at hget
            split at hget
            · cases hget
            · exact Or.inl ⟨id, z, hget, hsz⟩
          · simp only [State.pushAbsList, State.erase_abs, List.mem_append] at hB
            rcases hB with hB_old | hB_As
            · exact Or.inr ⟨B, hB_old, z, hz, hsz⟩
            · exact Or.inl ⟨.unnamed u, v, hlook, hsym_As B hB_As z hz σ τ hsz⟩
        abs_wt := fun B hB => by
          simp only [State.pushAbsList, State.erase_abs, List.mem_append] at hB
          rcases hB with hB_old | hB_As
          · rw [hΓ' (backVar B.absId) (fun d => backVar_ne_tmpVar B.absId (0 + d))
              (fun A hA hEq => hfresh A hA ⟨B, hB_old, backVar_inj.mp hEq⟩)]
            exact hw.abs_wt B hB_old
          · exact habs_As B hB_As
        shr_wt := fun ℓ w hcon => by
          apply hw.shr_wt ℓ w
          rcases hcon with ⟨id, z, hget, hls⟩ | ⟨B, hB, z, hz, hls⟩
          · simp only [State.pushAbsList_apply, State.erase_apply] at hget
            split at hget
            · cases hget
            · exact Or.inl ⟨id, z, hget, hls⟩
          · simp only [State.pushAbsList, State.erase_abs, List.mem_append] at hB
            rcases hB with hB_old | hB_As
            · exact Or.inr ⟨B, hB_old, z, hz, hls⟩
            · exact Or.inl ⟨.unnamed u, v, hlook, hshr_As B hB_As z hz ℓ w hls⟩
        bor_wt := fun ℓ τ hcon => by
          apply hw.bor_wt ℓ τ
          rcases hcon with ⟨id, z, hget, hb⟩ | ⟨B, hB, z, hz, hb⟩
          · simp only [State.pushAbsList_apply, State.erase_apply] at hget
            split at hget
            · cases hget
            · exact Or.inl ⟨id, z, hget, hb⟩
          · simp only [State.pushAbsList, State.erase_abs, List.mem_append] at hB
            rcases hB with hB_old | hB_As
            · exact Or.inr ⟨B, hB_old, z, hz, hb⟩
            · exact Or.inl ⟨.unnamed u, v, hlook, hbor_As B hB_As z hz ℓ τ hb⟩
      }
  | @mergeAbs Ω_l A₀ A₁ A k_r _ hA₀ hA₁ _ hmerge _ _ hfreshAbs _ _ =>
    obtain ⟨L, rank, hw⟩ := hw₀
    cases hmerge with
    | mk hm =>
      have hA₀_mem : A₀ ∈ Ω_l.abs := List.mem_of_find?_eq_some hA₀
      have hA₁_mem : A₁ ∈ Ω_l.abs := List.mem_of_find?_eq_some hA₁
      obtain ⟨hsub_A, _⟩ := hm.struct_props
      refine synthesizeMergeAbsCont_hasType (hw.abs_wt A₀ hA₀_mem) (hw.abs_wt A₁ hA₁_mem) ?_
      apply hk₁ ((backVar A.absId, A.backFnTy) :: Γ₀)
      let Ω_rem := (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId
      have hrem_mem : ∀ {B}, B ∈ Ω_rem.abs → B ∈ Ω_l.abs := by
        intro B hB
        simp only [Ω_rem, State.removeAbs, List.mem_filter] at hB
        exact hB.1.1
      have hc_rem : EnvCoreWT Ω_rem Γ₀ L rank := {
        env_wt := hw.env_wt
        sym_wt := fun σ τ hs => hw.sym_wt σ τ (hs.imp id (fun ⟨B, hB, u, hu, hsu⟩ => ⟨B, hrem_mem hB, u, hu, hsu⟩))
        abs_wt := fun B hB => hw.abs_wt B (hrem_mem hB)
        shr_wt := fun ℓ w hc => hw.shr_wt ℓ w (hc.imp id (fun ⟨B, hB, u, hu, hlsu⟩ => ⟨B, hrem_mem hB, u, hu, hlsu⟩))
        bor_wt := fun ℓ τ hb => hw.bor_wt ℓ τ (hb.imp id (fun ⟨B, hB, u, hu, hbu⟩ => ⟨B, hrem_mem hB, u, hu, hbu⟩))
      }
      have hc_push := hc_rem.pushAbs_fresh hfreshAbs
        (fun u hu σ τ hs => by
          rcases hsub_A u hu with hu₀ | hu₁
          · exact hw.sym_wt σ τ (Or.inr ⟨A₀, hA₀_mem, u, hu₀, hs⟩)
          · exact hw.sym_wt σ τ (Or.inr ⟨A₁, hA₁_mem, u, hu₁, hs⟩))
        (fun u hu ℓ w hls => by
          rcases hsub_A u hu with hu₀ | hu₁
          · exact hw.shr_wt ℓ w (Or.inr ⟨A₀, hA₀_mem, u, hu₀, hls⟩)
          · exact hw.shr_wt ℓ w (Or.inr ⟨A₁, hA₁_mem, u, hu₁, hls⟩))
        (fun u hu ℓ τ hb => by
          rcases hsub_A u hu with hu₀ | hu₁
          · exact hw.bor_wt ℓ τ (Or.inr ⟨A₀, hA₀_mem, u, hu₀, hb⟩)
          · exact hw.bor_wt ℓ τ (Or.inr ⟨A₁, hA₁_mem, u, hu₁, hb⟩))
      exact hc_push.toEnvWellTyped
  | @clearAbs Ω_l A _ _ _ _ =>
    obtain ⟨L, rank, hw⟩ := hw₀
    apply hk₁ Γ₀
    exact ⟨L, rank, {
      env_wt := hw.env_wt
      sym_wt := fun σ τ hs => hw.sym_wt σ τ (hs.imp id (fun ⟨B, hB, u, hu, hsu⟩ => by
        simp only [State.removeAbs, List.mem_filter] at hB
        exact ⟨B, hB.1, u, hu, hsu⟩))
      abs_wt := fun B hB => by
        simp only [State.removeAbs, List.mem_filter] at hB
        exact hw.abs_wt B hB.1
      shr_wt := fun ℓ w hc => hw.shr_wt ℓ w (hc.imp id (fun ⟨B, hB, u, hu, hlsu⟩ => by
        simp only [State.removeAbs, List.mem_filter] at hB
        exact ⟨B, hB.1, u, hu, hlsu⟩))
      bor_wt := fun ℓ τ hb => hw.bor_wt ℓ τ (hb.imp id (fun ⟨B, hB, u, hu, hbu⟩ => by
        simp only [State.removeAbs, List.mem_filter] at hB
        exact ⟨B, hB.1, u, hu, hbu⟩))
    }⟩
  | @freshMutLoan Ω_l Ω₁ h v ℓ τ u _ e_v hlook _ hupd hfreshAnon he_v _ _ hnotInAbs hty =>
    obtain ⟨L, rank, hw⟩ := hw₀
    refine .letIn (holeOrValToExprHLLC_hasType hw hlook he_v) ?_
    cases h with
    | abs _ _ => simp [Hole.insideAbs] at hnotInAbs
    | step h' δ =>
      exact hk₁ _ ⟨L, rank, hw.of_moveOrMutLoan hlook hnotInAbs hupd hfreshAnon
        (Or.inr (fun _ hEq => by cases hEq)) hty
        rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)⟩
    | id id_root =>
      dsimp only []
      cases hbot : v.isBot with
      | false =>
        exact hk₁ _ ⟨L, rank, hw.of_moveOrMutLoan hlook hnotInAbs hupd hfreshAnon
          (Or.inl hbot) hty
          rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)⟩
      | true =>
        simp only [↓reduceIte]
        refine .letIn (.val (defaultHLLCVal_hasType prog_hllc τ)) (hk₁ _ ?_)
        have hv_bot : ∃ τ₀, v = .bot τ₀ := by cases v <;> simp_all [Val.isBot]
        obtain ⟨τ₀, rfl⟩ := hv_bot
        simp only [State.update, Option.some.injEq] at hupd
        subst hupd
        have hne_u : id_root ≠ .unnamed u := by
          rintro rfl; simp at hfreshAnon
        have hfresh₀ : Ω_l (.unnamed u) = none := by
          simpa [State.set_apply, Ne.symm hne_u] using hfreshAnon
        let Γ₁ : TyEnv := (anonVar u, valHLLCTy L (.bot τ₀)) :: Γ₀
        have hw₁ : EnvWellTypedWith Ω_l Γ₁ L rank :=
          hw.cons_fresh_ident (id_new := .unnamed u) hfresh₀ (valHLLCTy L (.bot τ₀))
        let Γ₂ : TyEnv := (identToHLLC id_root, eraseTySharp τ) :: Γ₁
        have hw_Ω₁ : EnvWellTypedWith (Ω_l.set id_root (.loanMut ℓ τ)) Γ₂ L rank := {
          env_wt := fun id' z hget hz_nb => by
            simp only [State.set_apply, beq_iff_eq] at hget
            by_cases hid : id' = id_root
            · subst hid; simp only [↓reduceIte, Option.some.injEq] at hget
              subst hget; exact TyEnv.lookup?_cons_self _ _ _
            · simp only [hid, ↓reduceIte] at hget
              rw [HLLC.TyEnv.lookup?_cons_ne (fun hEq => hid (identToHLLC_inj.mp hEq).symm)]
              exact hw₁.env_wt id' z hget hz_nb
          sym_wt := fun σ τ' hs => by
            rw [HLLC.TyEnv.lookup?_cons_ne (identToHLLC_ne_symVar id_root σ)]
            rcases hs with ⟨id', z, hget, hsz⟩ | habs
            · simp only [State.set_apply] at hget
              split at hget
              · injection hget with hz; subst hz; simp [Val.containsSymWithTy] at hsz
              · exact hw₁.sym_wt σ τ' (Or.inl ⟨id', z, hget, hsz⟩)
            · exact hw₁.sym_wt σ τ' (Or.inr habs)
          abs_wt := fun B hB => by
            rw [HLLC.TyEnv.lookup?_cons_ne (identToHLLC_ne_backVar id_root B.absId)]
            exact hw₁.abs_wt B hB
          shr_wt := fun ℓ' w' hc => by
            rcases hc with ⟨id', z, hget, hls⟩ | habs
            · simp only [State.set_apply] at hget
              split at hget
              · injection hget with hz; subst hz; simp [Val.containsLoanShrWithVal] at hls
              · exact hw₁.shr_wt ℓ' w' (Or.inl ⟨id', z, hget, hls⟩)
            · exact hw₁.shr_wt ℓ' w' (Or.inr habs)
          bor_wt := fun ℓ' τ' hb => by
            rcases hb with ⟨id', z, hget, hbz⟩ | habs
            · simp only [State.set_apply] at hget
              split at hget
              · injection hget with hz; subst hz; simp [Val.containsBorrowShrResWithTy] at hbz
              · exact hw₁.bor_wt ℓ' τ' (Or.inl ⟨id', z, hget, hbz⟩)
            · exact hw₁.bor_wt ℓ' τ' (Or.inr habs)
        }
        exact ⟨L, rank, hw_Ω₁.set_fresh_env hfreshAnon
          (fun _ => by
            rw [HLLC.TyEnv.lookup?_cons_ne (fun hEq => hne_u (identToHLLC_inj.mp hEq))]
            exact TyEnv.lookup?_cons_self _ _ _)
          (fun _ _ hs => by simp [Val.containsSymWithTy] at hs)
          (fun _ _ hls => by simp [Val.containsLoanShrWithVal] at hls)
          (fun _ _ hb => by simp [Val.containsBorrowShrResWithTy] at hb)⟩
  | freshSharedLoan hlook hfreshLoan hupd _ huniq _ hcan =>
    obtain ⟨L, rank, hw⟩ := hw₀
    have hnotBot := Val.isBot_false_of_canTakeImmBor hcan
    obtain ⟨L', rank', hw', _, _⟩ := hw.of_wrapLoanShr hlook hfreshLoan hupd huniq (Or.inl hnotBot)
    exact hk₁ Γ₀ ⟨L', rank', hw'⟩
  | @reborrowMutBorrow Ω_l Ω₁ h ℓ₀ ℓ₁ v τ u _ e_v hlook _ hupd hfreshAnon he_v _ huniq hty =>
    obtain ⟨L, rank, hw⟩ := hw₀
    have hty_v : valHLLCTy L v = eraseTySharp τ :=
      (valHLLCTy_eq_stateValTy hw v).symm.trans (eraseTySharp_eq_of_eqUpToRegions hty)
    have he : HasType prog_hllc Γ₀ e_v (eraseTySharp τ) := by
      rw [← hty_v]
      exact holeOrValToExprHLLC_hasType_gen hw hlook he_v rfl
        (fun _ _ hs => State.containsSymWithTy_of_lookup hlook hs)
    refine .letIn he (hk₁ ((anonVar u, eraseTySharp τ) :: Γ₀) ?_)
    have hfresh₀ : Ω_l (.unnamed u) = none := State.none_of_update_none hlook hupd hfreshAnon
    have hw₁ := hw.cons_fresh_ident (id_new := .unnamed u) hfresh₀ (eraseTySharp τ)
    have hw_Ω₁ := hw₁.of_update_keepLoans hlook hupd
      (fun _ hls => hls)
      (fun _ _ => ⟨Or.inl rfl, rfl⟩)
      (fun _ => ⟨rfl, fun ℓ' hb => hb⟩)
      (fun σ τ' hs => hw₁.sym_wt σ τ' (State.containsSymWithTy_of_lookup hlook hs))
      (fun ℓ' w' hls => hw₁.shr_wt ℓ' w' (State.containsLoanShrWithVal_of_lookup_sub hlook hls))
      (fun _ => ⟨huniq, rfl, rfl, rfl⟩)
      (fun ℓ' τ' hb => hw₁.bor_wt ℓ' τ' (State.containsBorrowShrResWithTy_of_lookup hlook hb))
    exact ⟨L, rank, hw_Ω₁.set_fresh_env hfreshAnon
      (fun _ => TyEnv.lookup?_cons_self _ _ _)
      (fun _ _ hs => by simp [Val.containsSymWithTy] at hs)
      (fun _ _ hls => by simp [Val.containsLoanShrWithVal] at hls)⟩
  | @freshSharedBorrow Ω_l h ℓ v u τ _ e_v hlook hfreshAnon he_v hty =>
    obtain ⟨L, rank, hw⟩ := hw₀
    have hL_eq : L ℓ = valHLLCTy L v :=
      hw.shr_wt ℓ v (State.containsLoanShrWithVal_of_lookup_sub hlook
        (by simp [Val.containsLoanShrWithVal]))
    have hL_era : L ℓ = eraseTySharp τ :=
      hL_eq.trans ((valHLLCTy_eq_eraseTySharp_ty L v).trans (eraseTySharp_eq_of_eqUpToRegions hty))
    have he : HasType prog_hllc Γ₀ e_v (eraseTySharp τ) := by
      rw [← hL_era, hL_eq]
      exact holeOrValToExprHLLC_hasType_gen hw hlook he_v rfl
        (fun _ _ hs => State.containsSymWithTy_of_lookup hlook hs)
    refine .letIn he (hk₁ ((anonVar u, eraseTySharp τ) :: Γ₀) ?_)
    have hw₁ := hw.cons_fresh_ident (id_new := .unnamed u) hfreshAnon (eraseTySharp τ)
    exact ⟨L, rank, hw₁.set_fresh_env hfreshAnon
      (fun _ => TyEnv.lookup?_cons_self _ _ _)
      (fun _ _ hs => by simp [Val.containsSymWithTy] at hs)
      (fun _ _ hls => by simp [Val.containsLoanShrWithVal] at hls)
      (fun ℓ' τ' hb => by
        simp only [Val.containsBorrowShrResWithTy, Bool.and_eq_true, beq_iff_eq] at hb
        rcases hb with ⟨rfl, rfl⟩
        exact hL_era)⟩
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd _ hrew he_v _ _ _ huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact hasType_reborrowShared hlook he_v hpart hfreshLoan hfreshAbs hupd huniq
      hfreshSplits hneSplits hnodupSplits (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      (fun hL₁ hsp hc₁ => by
        obtain ⟨hc₂, habs₂⟩ := hrew.preserves_core hL₁ hc₁
        obtain ⟨hc₃, habs₃⟩ := hrewSplits.preserves_core hsp hc₂
        exact ⟨hc₃, habs₃.trans habs₂⟩)
      hk₁ hw₀
  | @absEndSharedLoan Ω_l Ω_r h ℓ v _ hinAbs hlook _ hupd _ huniq =>
    obtain ⟨L, rank, hw⟩ := hw₀
    have hc_r : EnvCoreWT Ω_r Γ₀ L rank :=
      hw.toCore.of_update hlook hupd
        (fun hna => by rw [hinAbs] at hna; cases hna)
        (fun _ => rfl)
        (fun σ τ hs => hw.sym_wt σ τ (State.containsSymWithTy_of_lookup hlook hs))
        (fun ℓ' w' hls => hw.shr_wt ℓ' w' (State.containsLoanShrWithVal_of_lookup_sub hlook
          (by simp [Val.containsLoanShrWithVal, hls])))
        (fun _ => ⟨huniq, rfl, rfl, rfl⟩)
        (fun ℓ' τ' hb => hw.bor_wt ℓ' τ' (State.containsBorrowShrResWithTy_of_lookup hlook
          (by simp [Val.containsBorrowShrResWithTy, hb])))
    exact hk₁ Γ₀ hc_r.toEnvWellTyped
  | absEndDupSharedBorrow hA hvals _ huniq =>
    obtain ⟨L, rank, hw⟩ := hw₀
    apply hk₁ Γ₀
    refine ⟨L, rank, hw.of_updateAbsVals_sameBackFnTy hA huniq ?_ ?_ ?_ ?_⟩
    · simp [RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
        RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, hvals,
        Val.activeLoansMutTyped, Val.activeBorrowsMutTyped]
    · intro u hu σ τ hs
      refine ⟨u, ?_, hs⟩
      rw [hvals]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
      rcases hu with (hp | rfl) | hsuf
      · exact Or.inl (Or.inl hp)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr hsuf
    · intro u hu ℓ' w hls
      refine ⟨u, ?_, hls⟩
      rw [hvals]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
      rcases hu with (hp | rfl) | hsuf
      · exact Or.inl (Or.inl hp)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr hsuf
    · intro u hu ℓ' τ' hb
      refine ⟨u, ?_, hb⟩
      rw [hvals]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
      rcases hu with (hp | rfl) | hsuf
      · exact Or.inl (Or.inl hp)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr hsuf
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew he_v _ _ huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact hasType_reborrowShared hloan he_v hpart hfreshLoan hfreshAbs hupd huniq
      hfreshSplits hneSplits hnodupSplits (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
      (fun hL₁ hsp hc₁ => by
        obtain ⟨hc₂, habs₂⟩ := hrew.preserves_core hL₁ hc₁
        obtain ⟨hc₃, habs₃⟩ := hrewSplits.preserves_core hsp hc₂
        exact ⟨hc₃, habs₃.trans habs₂⟩)
      hk₁ hw₀
  | absClearValue hA hplain hvals huniq =>
    obtain ⟨L, rank, hw⟩ := hw₀
    apply hk₁ Γ₀
    refine ⟨L, rank, hw.of_updateAbsVals_sameBackFnTy hA huniq ?_ ?_ ?_ ?_⟩
    · simp [RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
        RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, hvals,
        Val.activeLoansMutTyped_eq_nil_of_hasNoLoansOrBorrows hplain,
        Val.activeBorrowsMutTyped_eq_nil_of_hasNoBorrows (hasNoBorrows_of_hasNoLoansOrBorrows hplain)]
    · intro u hu σ τ hs
      refine ⟨u, ?_, hs⟩
      rw [hvals]
      rcases List.mem_append.mp hu with hp | hsuf
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hsuf
    · intro u hu ℓ' w hls
      refine ⟨u, ?_, hls⟩
      rw [hvals]
      rcases List.mem_append.mp hu with hp | hsuf
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hsuf
    · intro u hu ℓ' τ' hb
      refine ⟨u, ?_, hb⟩
      rw [hvals]
      rcases List.mem_append.mp hu with hp | hsuf
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hsuf
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    obtain ⟨L, rank, hw⟩ := hw₀
    apply hk₁ Γ₀
    refine ⟨L, rank, hw.of_updateAbsVals_sameBackFnTy hA huniq ?_ ?_ ?_ ?_⟩
    · simp [RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
        RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, hvals,
        Val.activeLoansMutTyped, Val.activeBorrowsMutTyped,
        Val.activeBorrowsMutTyped_eq_nil_of_hasNoBorrows hplain₀,
        Val.activeBorrowsMutTyped_eq_nil_of_hasNoBorrows hplain₁]
    · intro u hu σ τ hs
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with (hp | (rfl | rfl)) | hsuf
      · exact ⟨u, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp), hs⟩
      · refine ⟨_, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)), ?_⟩
        simp [Val.containsSymWithTy, hs]
      · refine ⟨_, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)), ?_⟩
        simp [Val.containsSymWithTy, hs]
      · exact ⟨u, by rw [hvals]; exact List.mem_append_right _ hsuf, hs⟩
    · intro u hu ℓ' w hls
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with (hp | (rfl | rfl)) | hsuf
      · exact ⟨u, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp), hls⟩
      · refine ⟨_, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)), ?_⟩
        simp [Val.containsLoanShrWithVal, hls]
      · refine ⟨_, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)), ?_⟩
        simp [Val.containsLoanShrWithVal, hls]
      · exact ⟨u, by rw [hvals]; exact List.mem_append_right _ hsuf, hls⟩
    · intro u hu ℓ' τ' hb
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with (hp | (rfl | rfl)) | hsuf
      · exact ⟨u, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp), hb⟩
      · refine ⟨_, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)), ?_⟩
        simp [Val.containsBorrowShrResWithTy, hb]
      · refine ⟨_, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)), ?_⟩
        simp [Val.containsBorrowShrResWithTy, hb]
      · exact ⟨u, by rw [hvals]; exact List.mem_append_right _ hsuf, hb⟩
  | absDeconstructSum hA hw_sum hvals _ huniq =>
    obtain ⟨L, rank, hw⟩ := hw₀
    apply hk₁ Γ₀
    refine ⟨L, rank, hw.of_updateAbsVals_sameBackFnTy hA huniq ?_ ?_ ?_ ?_⟩
    · rcases hw_sum with rfl | rfl <;>
        simp [RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
          RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, hvals,
          Val.activeLoansMutTyped, Val.activeBorrowsMutTyped]
    · intro u hu σ τ hs
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with (hp | rfl) | hsuf
      · exact ⟨u, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp), hs⟩
      · refine ⟨_, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)), ?_⟩
        rcases hw_sum with rfl | rfl <;> exact hs
      · exact ⟨u, by rw [hvals]; exact List.mem_append_right _ hsuf, hs⟩
    · intro u hu ℓ' w' hls
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with (hp | rfl) | hsuf
      · exact ⟨u, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp), hls⟩
      · refine ⟨_, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)), ?_⟩
        rcases hw_sum with rfl | rfl <;> exact hls
      · exact ⟨u, by rw [hvals]; exact List.mem_append_right _ hsuf, hls⟩
    · intro u hu ℓ' τ' hb
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with (hp | rfl) | hsuf
      · exact ⟨u, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp), hb⟩
      · refine ⟨_, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)), ?_⟩
        rcases hw_sum with rfl | rfl <;> exact hb
      · exact ⟨u, by rw [hvals]; exact List.mem_append_right _ hsuf, hb⟩
  | @anonValue Ω_l u v _ e_v hfreshAnon hclear he_v =>
    obtain ⟨L, rank, hw⟩ := hw₀
    have he : HasType prog_hllc Γ₀ e_v (valHLLCTy L v) :=
      translateValHLLC_hasType hw he_v
        (fun σ τ hs => by rw [Val.containsSymWithTy_false_of_isAnonClearable hclear σ τ] at hs; cases hs)
        (fun ℓ τ hb => by rw [Val.containsBorrowShrResWithTy_false_of_isAnonClearable hclear ℓ τ] at hb; cases hb)
    refine .letIn he (hk₁ ((anonVar u, valHLLCTy L v) :: Γ₀) ?_)
    have hw₁ := hw.cons_fresh_ident (id_new := .unnamed u) hfreshAnon (valHLLCTy L v)
    exact ⟨L, rank, hw₁.set_fresh_env hfreshAnon
      (fun _ => TyEnv.lookup?_cons_self _ _ _)
      (fun σ τ hs => by rw [Val.containsSymWithTy_false_of_isAnonClearable hclear σ τ] at hs; cases hs)
      (fun ℓ w hls => by rw [Val.containsLoanShrWithVal_false_of_isAnonClearable hclear ℓ w] at hls; cases hls)
      (fun ℓ τ hb => by rw [Val.containsBorrowShrResWithTy_false_of_isAnonClearable hclear ℓ τ] at hb; cases hb)⟩
  | @absPerm Ω_l A vals' _ hA hperm huniq =>
    obtain ⟨L, rank, hw⟩ := hw₀
    have hA_mem : A ∈ Ω_l.abs := List.mem_of_find?_eq_some hA
    refine synthesizeAbsPermCont_hasType (hw.abs_wt A hA_mem) ?_
    apply hk₁ ((backVar A.absId, ({ A with vals := vals' } : RegionAbs).backFnTy) :: Γ₀)
    exact ⟨L, rank, {
      env_wt := fun id z hget hz_nb => by
        rw [HLLC.TyEnv.lookup?_cons_ne (identToHLLC_ne_backVar id A.absId).symm]
        exact hw.env_wt id z hget hz_nb
      sym_wt := fun σ τ hs => by
        rw [HLLC.TyEnv.lookup?_cons_ne (symVar_ne_backVar σ A.absId).symm]
        rcases hs with ⟨id, z, hget, hsz⟩ | ⟨B', hB', z, hz, hsz⟩
        · exact hw.sym_wt σ τ (Or.inl ⟨id, z, hget, hsz⟩)
        · simp only [State.updateAbsVals, List.mem_map] at hB'
          obtain ⟨B, hB, hB'_eq⟩ := hB'
          by_cases hid : B.absId == A.absId
          · simp only [hid, ↓reduceIte] at hB'_eq
            have hB_eq := State.eq_of_mem_of_findAbs?_of_uniqueAbsAt huniq hA hB (eq_of_beq hid)
            subst hB_eq; subst hB'_eq
            exact hw.sym_wt σ τ (Or.inr ⟨B, hB, z, hperm.symm.subset hz, hsz⟩)
          · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hB'_eq
            subst hB'_eq
            exact hw.sym_wt σ τ (Or.inr ⟨B, hB, z, hz, hsz⟩)
      abs_wt := fun B' hB' => by
        simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, hB'_eq⟩ := hB'
        by_cases hid : B.absId == A.absId
        · simp only [hid, ↓reduceIte] at hB'_eq
          have hB_eq := State.eq_of_mem_of_findAbs?_of_uniqueAbsAt huniq hA hB (eq_of_beq hid)
          subst hB_eq; subst hB'_eq
          exact TyEnv.lookup?_cons_self _ _ _
        · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hB'_eq
          subst hB'_eq
          have hne : backVar A.absId ≠ backVar B.absId := fun hEq => by
            have := (backVar_inj.mp hEq).symm
            simp [this] at hid
          rw [HLLC.TyEnv.lookup?_cons_ne hne]
          exact hw.abs_wt B hB
      shr_wt := fun ℓ w hcon => by
        rcases hcon with ⟨id, z, hget, hls⟩ | ⟨B', hB', z, hz, hls⟩
        · exact hw.shr_wt ℓ w (Or.inl ⟨id, z, hget, hls⟩)
        · simp only [State.updateAbsVals, List.mem_map] at hB'
          obtain ⟨B, hB, hB'_eq⟩ := hB'
          by_cases hid : B.absId == A.absId
          · simp only [hid, ↓reduceIte] at hB'_eq
            have hB_eq := State.eq_of_mem_of_findAbs?_of_uniqueAbsAt huniq hA hB (eq_of_beq hid)
            subst hB_eq; subst hB'_eq
            exact hw.shr_wt ℓ w (Or.inr ⟨B, hB, z, hperm.symm.subset hz, hls⟩)
          · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hB'_eq
            subst hB'_eq
            exact hw.shr_wt ℓ w (Or.inr ⟨B, hB, z, hz, hls⟩)
      bor_wt := fun ℓ τ hcon => by
        rcases hcon with ⟨id, z, hget, hb⟩ | ⟨B', hB', z, hz, hb⟩
        · exact hw.bor_wt ℓ τ (Or.inl ⟨id, z, hget, hb⟩)
        · simp only [State.updateAbsVals, List.mem_map] at hB'
          obtain ⟨B, hB, hB'_eq⟩ := hB'
          by_cases hid : B.absId == A.absId
          · simp only [hid, ↓reduceIte] at hB'_eq
            have hB_eq := State.eq_of_mem_of_findAbs?_of_uniqueAbsAt huniq hA hB (eq_of_beq hid)
            subst hB_eq; subst hB'_eq
            exact hw.bor_wt ℓ τ (Or.inr ⟨B, hB, z, hperm.symm.subset hz, hb⟩)
          · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hB'_eq
            subst hB'_eq
            exact hw.bor_wt ℓ τ (Or.inr ⟨B, hB, z, hz, hb⟩)
    }⟩
  | substLoan hfresh hvalid =>
    exact hk₁ Γ₀ (hw₀.of_substLoan hfresh hvalid)
  | @botCongr Ω_l Ω_r h τ₁ τ₂ _ hlook hupd hty huniq =>
    obtain ⟨L, rank, hw⟩ := hw₀
    have hty_eq : eraseTySharp τ₂ = eraseTySharp τ₁ :=
      (eraseTySharp_eq_of_eqUpToRegions hty).symm
    refine hk₁ Γ₀ ⟨L, rank, hw.of_update_keepLoans hlook hupd
      (fun _ hls => by simp [Val.containsLoanShr] at hls)
      (fun _ hcond => ⟨Or.inr (hcond.resolve_left (by simp [Val.isBot])), hty_eq⟩)
      (fun _ => ⟨hty_eq, fun _ hb => by simp [Val.containsBorrowShrRes] at hb⟩)
      (fun _ _ hs => by simp [Val.containsSymWithTy] at hs)
      (fun _ _ hls => by simp [Val.containsLoanShrWithVal] at hls)
      (fun _ => ⟨huniq, hty_eq, rfl, rfl⟩)⟩
  | @borrowCongr Ω_l Ω_r h ℓ τ₁ τ₂ v₁ v₂ _ hv hlook hupd hty huniq =>
    obtain ⟨L, rank, hw⟩ := hw₀
    have hty_eq : eraseTySharp τ₂ = eraseTySharp τ₁ :=
      (eraseTySharp_eq_of_eqUpToRegions hty).symm
    refine hk₁ Γ₀ ⟨L, rank, ?_⟩
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hL₁ : L ℓ = eraseTySharp τ₁ :=
        hw.bor_wt ℓ τ₁ (State.containsBorrowShrResWithTy_of_lookup hlook
          (by simp [Val.containsBorrowShrResWithTy]))
      exact hw.of_update_keepLoans hlook hupd
        (fun _ hls => by simp [Val.containsLoanShr] at hls)
        (fun _ _ => ⟨Or.inl rfl, hty_eq⟩)
        (fun _ => ⟨hty_eq, fun _ hb => hb⟩)
        (fun _ _ hs => by simp [Val.containsSymWithTy] at hs)
        (fun _ _ hls => by simp [Val.containsLoanShrWithVal] at hls)
        (fun _ => ⟨huniq, hty_eq, rfl, rfl⟩)
        (fun ℓ' τ' hb => by
          simp only [Val.containsBorrowShrResWithTy, Bool.and_eq_true, beq_iff_eq] at hb
          rcases hb with ⟨rfl, rfl⟩
          exact hL₁.trans hty_eq.symm)
    · have hL₁ : L ℓ = eraseTySharp τ₁ :=
        hw.bor_wt ℓ τ₁ (State.containsBorrowShrResWithTy_of_lookup hlook
          (by simp [Val.containsBorrowShrResWithTy]))
      exact hw.of_update_keepLoans hlook hupd
        (fun _ hls => by simp [Val.containsLoanShr] at hls)
        (fun _ _ => ⟨Or.inl rfl, hty_eq⟩)
        (fun _ => ⟨hty_eq, fun _ hb => hb⟩)
        (fun _ _ hs => by simp [Val.containsSymWithTy] at hs)
        (fun _ _ hls => by simp [Val.containsLoanShrWithVal] at hls)
        (fun _ => ⟨huniq, hty_eq, rfl, rfl⟩)
        (fun ℓ' τ' hb => by
          simp only [Val.containsBorrowShrResWithTy, Bool.and_eq_true, beq_iff_eq] at hb
          rcases hb with ⟨rfl, rfl⟩
          exact hL₁.trans hty_eq.symm)

/-! ## 6. Reorganization Typing (`ReorgHLLCM` & `ReorgHLLC`) -/

theorem Hole.insideSharedValue_false_of_insideBorrowedValue_false {h : Hole}
    (hnb : h.insideBorrowedValue = Bool.false) :
    h.insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h₀ δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hnb
    simp only [Hole.insideSharedValue, ih hnb.2, Bool.or_false]
    cases δ <;> simp_all [ValStep.isBorrowed, ValStep.isShared]

theorem ReleaseAbsValsHLLC.struct_props {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) :
    vs.flatMap Val.activeLoansMutTyped = [] ∧
    (∀ q ∈ shrPairs, Val.borrowShr q.2.1 q.2.2 ∈ vs) ∧
    pairs.length = ((vs.flatMap Val.activeBorrowsMutTyped).map Prod.snd).length ∧
    (pairs.map (fun p => p.2.1)).Nodup ∧
    (∀ p ∈ pairs, Ω.FreshSym p.2.1) ∧
    (pairs.map Prod.fst ++ shrPairs.map Prod.fst).Nodup ∧
    (∀ u ∈ pairs.map Prod.fst ++ shrPairs.map Prod.fst, Ω (.unnamed u) = none) := by
  induction hrel with
  | nil _ => simp
  | plain hplain _ ih =>
    obtain ⟨hlm, hshr_in, hlen, hnd_s, hfr_s, hnd_u, hfr_u⟩ := ih
    refine ⟨?_, fun q hq => .tail _ (hshr_in q hq), ?_, hnd_s, hfr_s, hnd_u, hfr_u⟩
    · simp [Val.activeLoansMutTyped_eq_nil_of_hasNoLoansOrBorrows hplain, hlm]
    · simp [Val.activeBorrowsMutTyped_eq_nil_of_hasNoBorrows
        (hasNoBorrows_of_hasNoLoansOrBorrows hplain), hlen]
  | @sharedBorrow Ω₀ _ ℓ τ vs u pairs shrPairs hfresh _ ih =>
    obtain ⟨hlm, hshr_in, hlen, hnd_s, hfr_s, hnd_u, hfr_u⟩ := ih
    have hfr_u₀ : ∀ w ∈ pairs.map Prod.fst ++ shrPairs.map Prod.fst, w ≠ u ∧ Ω₀ (.unnamed w) = none := by
      intro w hw
      have hnone := hfr_u w hw
      by_cases hEq : w = u
      · subst hEq; simp at hnone
      · exact ⟨hEq, by simpa [hEq] using hnone⟩
    refine ⟨by simpa [Val.activeLoansMutTyped] using hlm, ?_,
      by simpa [Val.activeBorrowsMutTyped] using hlen, hnd_s, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | htl
      · exact .head _
      · exact .tail _ (hshr_in q htl)
    · intro p hp σ_con
      apply hfr_s p hp
      rcases σ_con with ⟨id, z, hget, hs⟩ | ⟨B, hB, hs⟩
      · have hne : id ≠ .unnamed u := by rintro rfl; rw [hfresh] at hget; cases hget
        exact Or.inl ⟨id, z, by simp [hne, hget], hs⟩
      · exact Or.inr ⟨B, hB, hs⟩
    · rw [List.nodup_append] at hnd_u
      rw [List.map_cons, List.nodup_append]
      obtain ⟨hnd_p, hnd_s', hdisj_ps⟩ := hnd_u
      refine ⟨hnd_p, List.nodup_cons.mpr ⟨fun hu => (hfr_u₀ u (List.mem_append_right _ hu)).1 rfl, hnd_s'⟩, ?_⟩
      intro a ha b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact (hfr_u₀ a (List.mem_append_left _ ha)).1
      · exact hdisj_ps a ha b hb'
    · intro w hw
      rw [List.map_cons] at hw
      rcases List.mem_append.mp hw with hp | hs
      · exact (hfr_u₀ w (List.mem_append_left _ hp)).2
      · rcases List.mem_cons.mp hs with rfl | htl
        · exact hfresh
        · exact (hfr_u₀ w (List.mem_append_right _ htl)).2
  | @mutBorrow Ω₀ _ ℓ v' vs u σ τ pairs shrPairs hfreshAnon hfreshSym _ _ hty hv' ih =>
    obtain ⟨hlm, hshr_in, hlen, hnd_s, hfr_s, hnd_u, hfr_u⟩ := ih
    have hv'_nlb := Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv'
    have hfr_u₀ : ∀ w ∈ pairs.map Prod.fst ++ shrPairs.map Prod.fst, w ≠ u ∧ Ω₀ (.unnamed w) = none := by
      intro w hw
      have hnone := hfr_u w hw
      by_cases hEq : w = u
      · subst hEq; simp at hnone
      · exact ⟨hEq, by simpa [hEq] using hnone⟩
    have hfr_s₀ : ∀ p ∈ pairs, p.2.1 ≠ σ ∧ Ω₀.FreshSym p.2.1 := by
      intro p hp
      have hfs := hfr_s p hp
      refine ⟨fun hEq => hfs (Or.inl ⟨.unnamed u, .borrowMut ℓ (.sym σ τ), by simp,
        by simp [Val.containsSym, hEq]⟩), fun hcon => hfs ?_⟩
      rcases hcon with ⟨id, z, hget, hs⟩ | ⟨B, hB, hs⟩
      · have hne : id ≠ .unnamed u := by rintro rfl; rw [hfreshAnon] at hget; cases hget
        exact Or.inl ⟨id, z, by simp [hne, hget], hs⟩
      · exact Or.inr ⟨B, hB, hs⟩
    refine ⟨by simp [Val.activeLoansMutTyped, Val.activeLoansMutTyped_eq_nil_of_hasNoLoansOrBorrows hv'_nlb, hlm],
      fun q hq => .tail _ (hshr_in q hq), ?_, ?_, ?_, ?_, ?_⟩
    · simp [Val.activeBorrowsMutTyped, hlen]
    · simp only [List.map_cons, List.nodup_cons, List.mem_map]
      exact ⟨fun ⟨p, hp, hEq⟩ => (hfr_s₀ p hp).1 hEq, hnd_s⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact hfreshSym
      · exact (hfr_s₀ p htl).2
    · simp only [List.map_cons, List.cons_append, List.nodup_cons]
      exact ⟨fun hu => (hfr_u₀ u hu).1 rfl, hnd_u⟩
    · intro w hw
      simp only [List.map_cons, List.cons_append, List.mem_cons] at hw
      rcases hw with rfl | htl
      · exact hfreshAnon
      · exact (hfr_u₀ w htl).2

theorem ReleaseAbsValsHLLC.envWellTypedWith {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs)
    {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank)
    (hpairs : ∀ p τ, (p, τ) ∈ pairs.zip ((vs.flatMap Val.activeBorrowsMutTyped).map Prod.snd) →
      TyEnv.lookup? Γ (symVar p.2.1) = some τ ∧ TyEnv.lookup? Γ (anonVar p.1) = some τ)
    (hshr : ∀ q ∈ shrPairs, TyEnv.lookup? Γ (anonVar q.1) = some (eraseTySharp q.2.2))
    (hshr_wt : ∀ q ∈ shrPairs, L q.2.1 = eraseTySharp q.2.2) :
    EnvWellTypedWith Ω' Γ L rank := by
  induction hrel with
  | nil _ => exact hw
  | plain hplain _ ih =>
    apply ih hw _ hshr hshr_wt
    simpa [Val.activeBorrowsMutTyped_eq_nil_of_hasNoBorrows
      (hasNoBorrows_of_hasNoLoansOrBorrows hplain)] using hpairs
  | @sharedBorrow _ _ ℓ τ vs u _ _ hfresh _ ih =>
    refine ih (hw.set_fresh_env hfresh (fun _ => hshr (u, ℓ, τ) (.head _))
      (fun _ _ hs => by simp [Val.containsSymWithTy] at hs)
      (fun _ _ hls => by simp [Val.containsLoanShrWithVal] at hls)
      (fun ℓ' τ' hb => by
        simp only [Val.containsBorrowShrResWithTy, Bool.and_eq_true, beq_iff_eq] at hb
        rcases hb with ⟨rfl, rfl⟩
        exact hshr_wt (u, ℓ, τ) (.head _)))
      ?_ (fun q hq => hshr q (.tail _ hq)) (fun q hq => hshr_wt q (.tail _ hq))
    simpa [Val.activeBorrowsMutTyped] using hpairs
  | @mutBorrow _ _ ℓ v' vs u σ τ _ _ hfreshAnon _ _ _ hty hv' ih =>
    have hhead_eq : (((Val.borrowMut ℓ v' :: vs).flatMap Val.activeBorrowsMutTyped).map Prod.snd) =
        eraseTySharp τ :: ((vs.flatMap Val.activeBorrowsMutTyped).map Prod.snd) := by
      simp [Val.activeBorrowsMutTyped, hty]
    rw [hhead_eq] at hpairs
    obtain ⟨hsym_u, hanon_u⟩ := hpairs (u, σ, τ) (eraseTySharp τ) (.head _)
    refine ih (hw.set_fresh_env hfreshAnon (fun _ => hanon_u)
      (fun σ' τ' hs => by
        simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs
        rcases hs with ⟨rfl, rfl⟩; exact hsym_u)
      (fun _ _ hls => by simp [Val.containsLoanShrWithVal] at hls)
      (fun _ _ hb => by simp [Val.containsBorrowShrResWithTy] at hb))
      (fun p τ' hp => hpairs p τ' (.tail _ hp)) hshr hshr_wt

private theorem foldr_aliasBindings_hasType {prog_hllc : HLLC.Prog} {Ω_rem : State}
    {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (ps : List (Unnamed × SymId × Ty)) (τs : List HLLC.Ty) (Γ₀ : TyEnv) (τ_out : HLLC.Ty)
    (hlen : ps.length = τs.length)
    (hnd : (ps.map Prod.fst).Nodup)
    (hfr : ∀ u ∈ ps.map Prod.fst, Ω_rem (.unnamed u) = none)
    (hw₀ : EnvWellTypedWith Ω_rem Γ₀ L rank)
    (hsym : ∀ p τ, (p, τ) ∈ ps.zip τs → TyEnv.lookup? Γ₀ (symVar p.2.1) = some τ) :
    ∃ Γ₁, EnvWellTypedWith Ω_rem Γ₁ L rank ∧
      (∀ x, (∀ w ∈ ps.map Prod.fst, x ≠ anonVar w) → TyEnv.lookup? Γ₁ x = TyEnv.lookup? Γ₀ x) ∧
      (∀ p τ, (p, τ) ∈ ps.zip τs →
        TyEnv.lookup? Γ₁ (symVar p.2.1) = some τ ∧ TyEnv.lookup? Γ₁ (anonVar p.1) = some τ) ∧
      (∀ body, HasType prog_hllc Γ₁ body τ_out →
        HasType prog_hllc Γ₀ (ps.foldr (fun (u, σ, _) acc => .letIn (anonVar u) (.var (symVar σ)) acc) body) τ_out) := by
  induction ps generalizing τs Γ₀ with
  | nil => exact ⟨Γ₀, hw₀, fun _ _ => rfl, fun _ _ h => by simp at h, fun _ h => h⟩
  | cons hd tl ih =>
    rcases hd with ⟨u, σ, τ_p⟩
    cases τs with
    | nil => simp at hlen
    | cons τ τs' =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hsym_hd : TyEnv.lookup? Γ₀ (symVar σ) = some τ := hsym (u, σ, τ_p) τ (.head _)
      let Γ' : TyEnv := (anonVar u, τ) :: Γ₀
      have hw' : EnvWellTypedWith Ω_rem Γ' L rank :=
        hw₀.cons_fresh_ident (id_new := .unnamed u) (hfr u (.head _)) τ
      obtain ⟨Γ₁, hw₁, hpres₁, hp₁, hbody₁⟩ := ih τs' Γ' (Nat.succ.inj hlen) hnd.2
        (fun w hw => hfr w (.tail _ hw)) hw'
        (fun p τ' hp => by
          rw [HLLC.TyEnv.lookup?_cons_ne (anonVar_ne_symVar u p.2.1)]
          exact hsym p τ' (.tail _ hp))
      refine ⟨Γ₁, hw₁, ?_, ?_, fun body hb => .letIn (.var hsym_hd) (hbody₁ body hb)⟩
      · intro x hx
        rw [hpres₁ x (fun w hw => hx w (.tail _ hw)),
            HLLC.TyEnv.lookup?_cons_ne (hx u (.head _)).symm]
      · intro p τ' hp
        rcases List.mem_cons.mp hp with hhead | htl
        · cases hhead
          refine ⟨?_, ?_⟩
          · rw [hpres₁ (symVar σ) (fun w _ => (anonVar_ne_symVar w σ).symm),
                HLLC.TyEnv.lookup?_cons_ne (anonVar_ne_symVar u σ)]
            exact hsym_hd
          · rw [hpres₁ (anonVar u) (fun w hw hEq => hnd.1 (anonVar_inj.mp hEq ▸ hw))]
            exact TyEnv.lookup?_cons_self _ _ _
        · exact hp₁ p τ' htl

private theorem bindShrReleasesHLLC_hasType {prog_hllc : HLLC.Prog} {Ω_rem : State}
    {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    {sps : List (Unnamed × Loan × Ty)} {k k_shr : HLLC.Expr}
    (hbind : BindShrReleasesHLLC Ω_rem sps k k_shr)
    (Γ₀ : TyEnv) (τ_out : HLLC.Ty)
    (hnd : (sps.map Prod.fst).Nodup)
    (hfr : ∀ u ∈ sps.map Prod.fst, Ω_rem (.unnamed u) = none)
    (hw₀ : EnvWellTypedWith Ω_rem Γ₀ L rank)
    (hshr_wt : ∀ q ∈ sps, L q.2.1 = eraseTySharp q.2.2) :
    ∃ Γ₁, EnvWellTypedWith Ω_rem Γ₁ L rank ∧
      (∀ x, (∀ w ∈ sps.map Prod.fst, x ≠ anonVar w) → TyEnv.lookup? Γ₁ x = TyEnv.lookup? Γ₀ x) ∧
      (∀ q ∈ sps, TyEnv.lookup? Γ₁ (anonVar q.1) = some (eraseTySharp q.2.2)) ∧
      (HasType prog_hllc Γ₁ k τ_out → HasType prog_hllc Γ₀ k_shr τ_out) := by
  induction hbind generalizing Γ₀ with
  | nil _ =>
    refine ⟨Γ₀, hw₀, fun _ _ => rfl, ?_, fun h => h⟩
    rintro _ ⟨⟩
  | @cons u ℓ τ tl _ _ e_shr he_tr _ ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have he_shr : HasType prog_hllc Γ₀ e_shr (eraseTySharp τ) :=
      translateValHLLC_hasType hw₀ he_tr
        (fun _ _ hs => by simp [Val.containsSymWithTy] at hs)
        (fun ℓ' τ' hb => by
          simp only [Val.containsBorrowShrResWithTy, Bool.and_eq_true, beq_iff_eq] at hb
          rcases hb with ⟨rfl, rfl⟩
          exact hshr_wt (u, ℓ, τ) (.head _))
    let Γ' : TyEnv := (anonVar u, eraseTySharp τ) :: Γ₀
    have hw' : EnvWellTypedWith Ω_rem Γ' L rank :=
      hw₀.cons_fresh_ident (id_new := .unnamed u) (hfr u (.head _)) (eraseTySharp τ)
    obtain ⟨Γ₁, hw₁, hpres₁, hq₁, hk₁⟩ := ih Γ' hnd.2 (fun w hw => hfr w (.tail _ hw)) hw'
      (fun q hq => hshr_wt q (.tail _ hq))
    refine ⟨Γ₁, hw₁, ?_, ?_, fun hk => .letIn he_shr (hk₁ hk)⟩
    · intro x hx
      rw [hpres₁ x (fun w hw => hx w (.tail _ hw)),
          HLLC.TyEnv.lookup?_cons_ne (hx u (.head _)).symm]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | htl
      · rw [hpres₁ (anonVar u) (fun w hw hEq => hnd.1 (anonVar_inj.mp hEq ▸ hw))]
        exact TyEnv.lookup?_cons_self _ _ _
      · exact hq₁ q htl

private theorem applyReorgEndAbs_hasType {prog_hllc : HLLC.Prog} {Ω Ω' : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {k k_shr : HLLC.Expr} {τ_out : HLLC.Ty} {Γ₀ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ₀ L rank)
    (hA : Ω.findAbs? A.absId = some A)
    (_huniq : Ω.UniqueAbsAt A.absId)
    (hrel : ReleaseAbsValsHLLC (Ω.removeAbs A.absId) A.vals Ω' pairs shrPairs)
    (hshr : BindShrReleasesHLLC (Ω.removeAbs A.absId) shrPairs k k_shr)
    (hk₁ : ∀ Γ₁, EnvWellTyped Ω' Γ₁ → HasType prog_hllc Γ₁ k τ_out) :
    HasType prog_hllc Γ₀ (applyReorgEndAbs A pairs k_shr) τ_out := by
  let Ω_rem := Ω.removeAbs A.absId
  obtain ⟨hlm, hshr_in, hlen, hnd_s, hfr_s, hnd_u, hfr_u⟩ := hrel.struct_props
  obtain ⟨hnd_p, hnd_sp, hdisj_u⟩ := List.nodup_append.mp hnd_u
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hshr_wt : ∀ q ∈ shrPairs, L q.2.1 = eraseTySharp q.2.2 := fun q hq =>
    hw.bor_wt q.2.1 q.2.2 (Or.inr ⟨A, hA_mem, .borrowShr q.2.1 q.2.2, hshr_in q hq,
      by simp [Val.containsBorrowShrResWithTy]⟩)
  have hw_rem : EnvWellTypedWith Ω_rem Γ₀ L rank := {
    env_wt := hw.env_wt
    sym_wt := fun σ τ hs => hw.sym_wt σ τ (hs.imp id (fun ⟨B, hB, u, hu, hsu⟩ => ⟨B, (List.mem_filter.mp hB).1, u, hu, hsu⟩))
    abs_wt := fun B hB => hw.abs_wt B (List.mem_filter.mp hB).1
    shr_wt := fun ℓ w hc => hw.shr_wt ℓ w (hc.imp id (fun ⟨B, hB, u, hu, hlsu⟩ => ⟨B, (List.mem_filter.mp hB).1, u, hu, hlsu⟩))
    bor_wt := fun ℓ τ hc => hw.bor_wt ℓ τ (hc.imp id (fun ⟨B, hB, u, hu, hbu⟩ => ⟨B, (List.mem_filter.mp hB).1, u, hu, hbu⟩))
  }
  have hA_fn : TyEnv.lookup? Γ₀ (backVar A.absId) = some (.fn .unit (mkTupleTy A.borrowMutTys)) := by
    have hbfn : A.backFnTy = .fn .unit (mkTupleTy A.borrowMutTys) := by
      simp [RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped, hlm, mkTupleTy]
    rw [← hbfn]; exact hw.abs_wt A hA_mem
  unfold applyReorgEndAbs
  let symVars := pairs.map (fun (_, σ, _) => symVar σ)
  have hlen_sv : symVars.length = A.borrowMutTys.length := by
    simp [symVars, RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, hlen]
  have hnd_sv : symVars.Nodup := by
    have heq : symVars = (pairs.map (fun p => p.2.1)).map symVar := by simp [symVars, List.map_map]
    rw [heq]; exact List.Pairwise.map symVar (fun _ _ h hEq => h (symVar_inj.mp hEq)) hnd_s
  let Γ_syms := letTupleEnv symVars A.borrowMutTys 1 Γ₀
  have hw_syms : EnvWellTypedWith Ω_rem Γ_syms L rank := {
    env_wt := fun id v hget hbot => by
      rw [lookup?_letTupleEnv_of_ne symVars A.borrowMutTys 1 Γ₀
        (fun x hx => by obtain ⟨⟨_, σ, _⟩, _, rfl⟩ := List.mem_map.mp hx; exact (identToHLLC_ne_symVar id σ).symm)
        (fun d => (identToHLLC_ne_tmpVar id (1 + d)).symm)]
      exact hw_rem.env_wt id v hget hbot
    sym_wt := fun σ τ hcon => by
      rw [lookup?_letTupleEnv_of_ne symVars A.borrowMutTys 1 Γ₀
        (fun x hx hEq => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          have hσ := symVar_inj.mp hEq; subst hσ
          apply hfr_s p hp
          rcases hcon with ⟨id, u, hget, hs⟩ | ⟨B, hB, u, hu, hs⟩
          · exact Or.inl ⟨id, u, hget, Val.containsSym_of_containsSymWithTy hs⟩
          · exact Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨u, hu, Val.containsSym_of_containsSymWithTy hs⟩⟩)
        (fun d => (symVar_ne_tmpVar σ (1 + d)).symm)]
      exact hw_rem.sym_wt σ τ hcon
    abs_wt := fun B hB => by
      rw [lookup?_letTupleEnv_of_ne symVars A.borrowMutTys 1 Γ₀
        (fun x hx => by obtain ⟨⟨_, σ, _⟩, _, rfl⟩ := List.mem_map.mp hx; exact symVar_ne_backVar σ B.absId)
        (fun d => (backVar_ne_tmpVar B.absId (1 + d)).symm)]
      exact hw_rem.abs_wt B hB
    shr_wt := hw_rem.shr_wt
    bor_wt := hw_rem.bor_wt
  }
  have hsym_lookup : ∀ p τ, (p, τ) ∈ pairs.zip A.borrowMutTys → TyEnv.lookup? Γ_syms (symVar p.2.1) = some τ := by
    intro p τ hp
    have hmem : (symVar p.2.1, τ) ∈ symVars.zip A.borrowMutTys := by
      have hmap : symVars.zip A.borrowMutTys = (pairs.zip A.borrowMutTys).map (fun (q, t) => (symVar q.2.1, t)) := by
        simp [symVars, List.zip_map_left]
      rw [hmap]; exact List.mem_map_of_mem hp
    exact lookup?_letTupleEnv_nodup 1 Γ₀ hlen_sv hnd_sv
      (fun x hx d => by obtain ⟨⟨_, σ, _⟩, _, rfl⟩ := List.mem_map.mp hx; exact (symVar_ne_tmpVar σ (1 + d)).symm) hmem
  obtain ⟨Γ_alias, hw_alias, _, hpairs_alias, halias_fn⟩ :=
    foldr_aliasBindings_hasType pairs A.borrowMutTys Γ_syms τ_out
      (by simpa [RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped] using hlen)
      hnd_p (fun u hu => hfr_u u (List.mem_append_left _ hu)) hw_syms hsym_lookup
  obtain ⟨Γ_final, hw_final, hpres_final, hshr_final, hshr_fn⟩ :=
    bindShrReleasesHLLC_hasType hshr Γ_alias τ_out
      hnd_sp (fun u hu => hfr_u u (List.mem_append_right _ hu)) hw_alias hshr_wt
  refine hasType_letTuple 1 hlen_sv
    (fun x hx d => by obtain ⟨⟨_, σ, _⟩, _, rfl⟩ := List.mem_map.mp hx; exact symVar_ne_tmpVar σ (1 + d))
    (.app (.var hA_fn) (.val .litUnit)) (halias_fn _ (hshr_fn (hk₁ Γ_final ⟨L, rank, ?_⟩)))
  refine hrel.envWellTypedWith hw_final (fun p τ hp => ?_) hshr_final hshr_wt
  obtain ⟨hs_p, ha_p⟩ := hpairs_alias p τ hp
  have hp_mem : p.1 ∈ pairs.map Prod.fst := List.mem_map_of_mem (List.of_mem_zip hp).1
  exact ⟨(hpres_final (symVar p.2.1) (fun w _ => (anonVar_ne_symVar w p.2.1).symm)).trans hs_p,
    (hpres_final (anonVar p.1) (fun w hw hEq => hdisj_u p.1 hp_mem w hw (anonVar_inj.mp hEq))).trans ha_p⟩

private theorem applyReorgEndMut_abs_hasType {prog_hllc : HLLC.Prog} {Ω Ω₁ Ω' : State}
    {h_loan h_borrow : Hole} {absId : AbsId} {idx₀ : Nat} {ℓ : Loan} {τ : Ty} {v : Val}
    {e_v k : HLLC.Expr} {τ_out : HLLC.Ty} {Γ₀ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ₀ L rank)
    (hw₁ : EnvWellTypedWith Ω₁ Γ₀ L rank)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hloan₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ))
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hroot : h_loan.root = .abs absId idx₀)
    (huniq : h_loan.UniqueAbsIn Ω)
    (hv_plain : v.hasPlainTy τ = Bool.true)
    (hty_v : valHLLCTy L v = eraseTySharp τ)
    (he_v : holeToExprStateHLLC Ω h_borrow = some e_v)
    (hk₁ : ∀ Γ₁, EnvWellTyped Ω' Γ₁ → HasType prog_hllc Γ₁ k τ_out) :
    HasType prog_hllc Γ₀ (applyReorgEndMut Ω h_loan h_borrow k) τ_out := by
  have habs₁ : Ω₁.abs = Ω.abs := by
    rcases State.update_decomp hbor hupd₁ with ⟨_, _, _, _, _, rfl, _, _⟩ | ⟨hia, _⟩
    · rfl
    · rw [hnotInAbs] at hia; cases hia
  have habsId_loan : h_loan.absId? = some absId := by
    rw [Hole.absId?_eq_root_absId?, hroot]; rfl
  rcases State.update_decomp hloan₁ hupd₂ with ⟨hna, _⟩ |
    ⟨_, absId', A, idx, ro, rn, habsId', hfind₁, _, hidx, rfl, hr⟩
  · exfalso
    have : ∀ h : Hole, h.insideAbs = Bool.false → ∀ a i, h.root ≠ .abs a i := by
      intro h; induction h with
      | id _ => rintro _ _ _ ⟨⟩
      | abs _ _ => simp [Hole.insideAbs]
      | step _ _ ih => exact ih
    exact this h_loan hna absId idx₀ hroot
  · have hEq_abs : absId' = absId := Option.some.inj (habsId'.symm.trans habsId_loan)
    subst absId'
    have hfind : Ω.findAbs? absId = some A := by simpa [State.findAbs?, habs₁] using hfind₁
    have hA_id : A.absId = absId := eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == absId) hfind)
    have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hfind
    have huniqA : Ω.UniqueAbsAt absId := by simpa [Hole.UniqueAbsIn, habsId_loan] using huniq
    have huniqA₁ : Ω₁.UniqueAbsAt absId := by simpa [State.UniqueAbsAt, habs₁] using huniqA
    let A' : RegionAbs := { A with vals := A.vals.set idx rn }
    have hfind' : (Ω₁.updateAbsVals absId (A.vals.set idx rn)).findAbs? absId = some A' := by
      have hf : Ω₁.findAbs? A.absId = some A := hA_id ▸ hfind₁
      simpa [hA_id, A'] using State.findAbs?_updateAbsVals_self hf (A.vals.set idx rn)
    unfold applyReorgEndMut
    rw [he_v, hroot]; dsimp only
    rw [hfind, hloan, hbor]; dsimp only
    rw [hupd₁]; dsimp only
    rw [hupd₂]; dsimp only
    rw [hfind']; dsimp only
    have hv_nlb : v.hasNoLoansOrBorrows = Bool.true :=
      Val.hasNoLoansOrBorrows_of_isPlainOrIgnored (by cases v <;> simp_all [Val.isPlainOrIgnored, Val.isPlainVal_of_hasPlainTy hv_plain])
    have hbm_eq : A'.borrowMutTys = A.borrowMutTys := by
      simp only [A', RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped]
      exact List.map_flatMap_set_eq_of_eq Val.activeBorrowsMutTyped Prod.snd hidx
        (hr.activeBorrowsMutTyped_snd_eq ((valHLLCTy_eq_eraseTySharp_ty L v).symm.trans hty_v)
          (by simp [Val.activeBorrowsMutTyped_eq_nil_of_hasNoBorrows (hasNoBorrows_of_hasNoLoansOrBorrows hv_nlb),
                Val.activeBorrowsMutTyped]))
    let m' := A'.numLoansMut
    let remVars := (List.range m').map (fun j => tmpVar (1 + j))
    let remTable := (A'.loansMutTyped.zip remVars).map (fun (q, x) => (q, HLLC.Expr.var x))
    let fullTable := ((ℓ, eraseTySharp τ), e_v) :: remTable
    refine .letIn (τ₁ := A'.backFnTy) (.lam ?_) (hk₁ ((backVar absId, A'.backFnTy) :: Γ₀) ?_)
    · let Γ_lam := (tmpVar 0, mkTupleTy A'.loanMutTys) :: Γ₀
      let Γ_inner := letTupleEnv remVars A'.loanMutTys (1 + m') Γ_lam
      have hw_inner : EnvWellTypedWith Ω Γ_inner L rank :=
        (hw.cons_tmpVar 0 _).letTuple_tmpVars remVars A'.loanMutTys (1 + m')
          (fun x hx => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + j, rfl⟩)
      have hfn : TyEnv.lookup? Γ_inner (backVar absId) = some (.fn (mkTupleTy A.loanMutTys) (mkTupleTy A'.borrowMutTys)) := by
        rw [← hA_id, hbm_eq]; exact hw_inner.abs_wt A hA_mem
      have htable : ∀ q e, (q, e) ∈ fullTable → HasType prog_hllc Γ_inner e q.2 := by
        intro q e hmem
        rcases List.mem_cons.mp hmem with hhd | htl
        · cases hhd; exact hty_v ▸ holeToExprStateHLLC_hasType hw_inner hbor e_v he_v
        · obtain ⟨⟨q', x⟩, hqx, hEq⟩ := List.mem_map.mp htl
          cases hEq
          exact .var (lookup?_letTupleEnv_nodup (1 + m') Γ_lam
            (by dsimp only [remVars, m']; simp [RegionAbs.numLoansMut, RegionAbs.loanMutTys])
            (nodup_map_tmpVar_range 1 m')
            (fun y hy d => by obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy; have := List.mem_range.mp hj; intro hE; have := tmpVar_inj.mp hE; omega)
            (mem_zip_swap_map_snd hqx))
      exact hasType_letTuple (1 + m')
        (by simp [RegionAbs.numLoansMut, RegionAbs.loanMutTys])
        (fun x hx d => by obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hj; intro hE; have := tmpVar_inj.mp hE; omega)
        (.var (TyEnv.lookup?_cons_self _ _ _))
        (.app (.var hfn) (hasType_mkTupleExpr (argsHaveType_of_forall A.loansMutTyped
          (lookupLoanExpr fullTable) Prod.snd (fun p _ => lookupLoanExpr_hasType htable p))))
    · have hro_mem : ro ∈ A.vals := List.mem_of_getElem? hidx
      exact ⟨L, rank, {
        env_wt := fun id z hget hz_nb => by
          rw [HLLC.TyEnv.lookup?_cons_ne (identToHLLC_ne_backVar id absId).symm]
          exact hw₁.env_wt id z hget hz_nb
        sym_wt := fun σ τ' hs => by
          rw [HLLC.TyEnv.lookup?_cons_ne (symVar_ne_backVar σ absId).symm]
          rcases hs with ⟨id, z, hget, hsz⟩ | ⟨B', hB', z, hz, hsz⟩
          · exact hw₁.sym_wt σ τ' (Or.inl ⟨id, z, hget, hsz⟩)
          · obtain ⟨B, hB, hB'_eq⟩ := List.mem_map.mp hB'
            by_cases hid : B.absId == absId
            · simp only [hid, ↓reduceIte] at hB'_eq
              have hB_eq := State.eq_of_mem_of_findAbs?_of_uniqueAbsAt huniqA₁ hfind₁ hB (eq_of_beq hid)
              subst hB_eq; subst hB'_eq
              rcases List.mem_set_cases hz with rfl | hz_old
              · rcases hr.containsSymWithTy hsz with hs_ro | hs_v
                · exact hw₁.sym_wt σ τ' (Or.inr ⟨B, hB, ro, hro_mem, hs_ro⟩)
                · exact hw.sym_wt σ τ' (State.containsSymWithTy_of_lookup hbor hs_v)
              · exact hw₁.sym_wt σ τ' (Or.inr ⟨B, hB, z, hz_old, hsz⟩)
            · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hB'_eq
              subst hB'_eq; exact hw₁.sym_wt σ τ' (Or.inr ⟨B, hB, z, hz, hsz⟩)
        abs_wt := fun B' hB' => by
          obtain ⟨B, hB, hB'_eq⟩ := List.mem_map.mp hB'
          by_cases hid : B.absId == absId
          · simp only [hid, ↓reduceIte] at hB'_eq
            have hB_eq := State.eq_of_mem_of_findAbs?_of_uniqueAbsAt huniqA₁ hfind₁ hB (eq_of_beq hid)
            subst hB_eq; subst hB'_eq; rw [hA_id]
            exact TyEnv.lookup?_cons_self _ _ _
          · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hB'_eq
            subst hB'_eq
            rw [HLLC.TyEnv.lookup?_cons_ne (fun hEq => by simp [(backVar_inj.mp hEq).symm] at hid)]
            exact hw₁.abs_wt B hB
        shr_wt := fun ℓ' w' hcon => by
          rcases hcon with ⟨id, z, hget, hls⟩ | ⟨B', hB', z, hz, hls⟩
          · exact hw₁.shr_wt ℓ' w' (Or.inl ⟨id, z, hget, hls⟩)
          · obtain ⟨B, hB, hB'_eq⟩ := List.mem_map.mp hB'
            by_cases hid : B.absId == absId
            · simp only [hid, ↓reduceIte] at hB'_eq
              have hB_eq := State.eq_of_mem_of_findAbs?_of_uniqueAbsAt huniqA₁ hfind₁ hB (eq_of_beq hid)
              subst hB_eq; subst hB'_eq
              rcases List.mem_set_cases hz with rfl | hz_old
              · rcases hr.containsLoanShrWithVal hls with hls_ro | hls_v | ⟨_, w_old, _, hw_old, hr_w⟩
                · exact hw₁.shr_wt ℓ' w' (Or.inr ⟨B, hB, ro, hro_mem, hls_ro⟩)
                · have hc := Val.containsLoanShr_false_of_hasNoLoansOrBorrows hv_nlb ℓ'
                  rw [Val.containsLoanShr_of_containsLoanShrWithVal hls_v] at hc; cases hc
                · have hL_eq := hw₁.shr_wt ℓ' w_old (Or.inr ⟨B, hB, ro, hro_mem, hw_old⟩)
                  exact hL_eq.trans (hr_w.valHLLCTy_eq hty_v (fun _ _ => rfl)).symm
              · exact hw₁.shr_wt ℓ' w' (Or.inr ⟨B, hB, z, hz_old, hls⟩)
            · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hB'_eq
              subst hB'_eq; exact hw₁.shr_wt ℓ' w' (Or.inr ⟨B, hB, z, hz, hls⟩)
        bor_wt := fun ℓ' τ' hcon => by
          rcases hcon with ⟨id, z, hget, hb⟩ | ⟨B', hB', z, hz, hb⟩
          · exact hw₁.bor_wt ℓ' τ' (Or.inl ⟨id, z, hget, hb⟩)
          · obtain ⟨B, hB, hB'_eq⟩ := List.mem_map.mp hB'
            by_cases hid : B.absId == absId
            · simp only [hid, ↓reduceIte] at hB'_eq
              have hB_eq := State.eq_of_mem_of_findAbs?_of_uniqueAbsAt huniqA₁ hfind₁ hB (eq_of_beq hid)
              subst hB_eq; subst hB'_eq
              rcases List.mem_set_cases hz with rfl | hz_old
              · rcases hr.containsBorrowShrResWithTy hb with hb_ro | hb_v
                · exact hw₁.bor_wt ℓ' τ' (Or.inr ⟨B, hB, ro, hro_mem, hb_ro⟩)
                · exact hw.bor_wt ℓ' τ' (State.containsBorrowShrResWithTy_of_lookup hbor hb_v)
              · exact hw₁.bor_wt ℓ' τ' (Or.inr ⟨B, hB, z, hz_old, hb⟩)
            · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hB'_eq
              subst hB'_eq; exact hw₁.bor_wt ℓ' τ' (Or.inr ⟨B, hB, z, hz, hb⟩)
      }⟩

theorem reorgHLLCM_hasType {prog_hllc : HLLC.Prog} {m : SymMode} {Ω₀ Ω₁ : State}
    {k₁ k₀ : HLLC.Expr} {τ_out : HLLC.Ty}
    (hreorg : ReorgHLLCM m Ω₀ Ω₁ k₁ k₀)
    (hk₁ : ∀ Γ₁, EnvWellTyped Ω₁ Γ₁ → HasType prog_hllc Γ₁ k₁ τ_out)
    {Γ₀ : TyEnv} (hw₀ : EnvWellTyped Ω₀ Γ₀) :
    HasType prog_hllc Γ₀ k₀ τ_out := by
  induction hreorg generalizing Γ₀ with
  | none =>
    exact hk₁ Γ₀ hw₀
  | seq _ _ ih₁ ih₂ =>
    exact ih₁ (fun _ hw₁ => ih₂ hk₁ hw₁) hw₀
  | endAbstraction _ hA hrel hshr huniq =>
    obtain ⟨L, rank, hw⟩ := hw₀
    exact applyReorgEndAbs_hasType hw hA huniq hrel hshr hk₁
  | @endSharedReservedBorrow Ω Ω' h _ ℓ v _ _ hlook hv hnotInBor hnotInAbs _ hupd =>
    obtain ⟨L, rank, hw⟩ := hw₀
    apply hk₁ Γ₀
    obtain ⟨τ_b, hv_eq⟩ := hv
    have hnotInShr := Hole.insideSharedValue_false_of_insideBorrowedValue_false hnotInBor
    have hv_nb : v.isBot = Bool.false := by rcases hv_eq with rfl | rfl <;> rfl
    have hv_nols : ∀ ℓ', v.containsLoanShr ℓ' = Bool.false := by rcases hv_eq with rfl | rfl <;> intro _ <;> rfl
    exact ⟨L, rank, hw.of_update_keepLoans hlook hupd
      (fun ℓ' hls => by rw [hv_nols ℓ'] at hls; cases hls)
      (fun _ _ => ⟨Or.inl hv_nb, (valHLLCTy_eq_eraseTySharp_ty L v).symm⟩)
      (fun hsh => by rw [hnotInShr] at hsh; cases hsh)
      (fun _ _ hs => by simp [Val.containsSymWithTy] at hs)
      (fun _ _ hls => by simp [Val.containsLoanShrWithVal] at hls)
      (fun hia => by rw [hnotInAbs] at hia; cases hia)
      (fun _ _ hb => by simp [Val.containsBorrowShrResWithTy] at hb)⟩
  | @expandPair Ω Ω' h σ σ₀ σ₁ τ₀ τ₁ _ _ hlook hfresh₀ hfresh₁ hne hupd huniq =>
    obtain ⟨L, rank, hw⟩ := hw₀
    have hσ_ty : TyEnv.lookup? Γ₀ (symVar σ) = some (.pair (eraseTySharp τ₀) (eraseTySharp τ₁)) :=
      hw.sym_wt σ (.pair τ₀ τ₁) (State.containsSymWithTy_of_lookup hlook (by simp [Val.containsSymWithTy]))
    have he_h : (holeToExprStateHLLC Ω h).getD (.val (.lit .unit)) = .var (symVar σ) := by
      simp [holeToExprStateHLLC, hlook, Val.stripLoans]
    have hne_σ₀ : symVar σ₀ ≠ symVar σ := fun hEq =>
      hfresh₀ (by
        have hcon_σ : Ω.containsSymWithTy σ (.pair τ₀ τ₁) :=
          State.containsSymWithTy_of_lookup hlook (by simp [Val.containsSymWithTy])
        have := symVar_inj.mp hEq; subst σ₀
        rcases hcon_σ with ⟨id, u, hg, hs⟩ | ⟨B, hB, u, hu, hs⟩
        · exact Or.inl ⟨id, u, hg, Val.containsSym_of_containsSymWithTy hs⟩
        · exact Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨u, hu, Val.containsSym_of_containsSymWithTy hs⟩⟩)
    unfold applyReorgExpandPair
    rw [he_h]
    refine .letIn (.fst (.var hσ_ty)) (.letIn (.snd (.var (by rw [HLLC.TyEnv.lookup?_cons_ne hne_σ₀]; exact hσ_ty))) ?_)
    let Γ₂ := (symVar σ₁, eraseTySharp τ₁) :: (symVar σ₀, eraseTySharp τ₀) :: Γ₀
    have hw₂ : EnvWellTypedWith Ω Γ₂ L rank :=
      (hw.cons_fresh_sym hfresh₀ (eraseTySharp τ₀)).cons_fresh_sym hfresh₁ (eraseTySharp τ₁)
    refine hk₁ Γ₂ ⟨L, rank, hw₂.of_update_keepLoans hlook hupd
      (fun _ hls => by simp [Val.containsLoanShr] at hls)
      (fun _ _ => ⟨Or.inl rfl, rfl⟩)
      (fun _ => ⟨rfl, fun _ hb => by simp [Val.containsBorrowShrRes] at hb⟩)
      (fun σ' τ' hs => by
        simp only [Val.containsSymWithTy, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [HLLC.TyEnv.lookup?_cons_ne (fun hEq => hne (symVar_inj.mp hEq).symm)]
          exact TyEnv.lookup?_cons_self _ _ _
        · exact TyEnv.lookup?_cons_self _ _ _)
      (fun _ _ hls => by simp [Val.containsLoanShrWithVal] at hls)
      (fun _ => ⟨huniq, rfl, rfl, rfl⟩)⟩
  | @endSharedLoan Ω Ω' h ℓ v _ hlook _ hupd _ huniq =>
    obtain ⟨L, rank, hw⟩ := hw₀
    exact hk₁ Γ₀ ⟨L, rank, hw.of_update_raw hlook hupd
      (fun _ _ => ⟨Or.inl rfl, rfl⟩)
      (fun _ => rfl)
      (fun σ τ hs => hw.sym_wt σ τ (State.containsSymWithTy_of_lookup hlook hs))
      (fun ℓ' w' hls => hw.shr_wt ℓ' w' (State.containsLoanShrWithVal_of_lookup_sub hlook
        (by simp [Val.containsLoanShrWithVal, hls])))
      (fun _ => ⟨huniq, rfl, rfl, rfl⟩)
      (fun ℓ' τ' hb => hw.bor_wt ℓ' τ' (State.containsBorrowShrResWithTy_of_lookup hlook hb))⟩
  | @activateReserved Ω Ω₁ Ω₂ Ω₃ Ω' h_loan h_borrow ℓ τ τ_b v _ hloan hbor hloanNotAbs hborNotAbs
      hvalid hnotInShr _ _ _ hupd₁ hupd₂ _ hty =>
    obtain ⟨L, rank, hw⟩ := hw₀
    apply hk₁ Γ₀
    have hdisj : h_borrow.Disjoint h_loan := by
      rcases Hole.trichotomy_of_lookup_isAtomic hbor (Val.isAtomic_borrowRes ℓ) hloan with ⟨vh, heq⟩ | hd
      · exfalso
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hloan] at hbor; cases hbor
        · rw [heq, State.lookup_append hloan, Val.lookup_prepend] at hbor
          cases δ <;> try (simp [Val.lookup] at hbor)
          have hc := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hbor)
          simp [Val.canEndMutBor] at hc
      · exact hd
    have hloan₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v) :=
      (State.lookup_of_update_disjoint hdisj hupd₁).trans hloan
    have hL_eq : L ℓ = valHLLCTy L v :=
      hw.shr_wt ℓ v (State.containsLoanShrWithVal_of_lookup_sub hloan
        (by simp [Val.containsLoanShrWithVal]))
    have hL_bor : L ℓ = eraseTySharp τ_b :=
      hw.bor_wt ℓ τ_b (State.containsBorrowShrResWithTy_of_lookup hbor
        (by simp [Val.containsBorrowShrResWithTy]))
    have hty_v : valHLLCTy L v = eraseTySharp τ :=
      (valHLLCTy_eq_stateValTy hw v).symm.trans (eraseTySharp_eq_of_eqUpToRegions hty)
    have hw₃ : EnvWellTypedWith Ω₃ Γ₀ L rank :=
      hw.of_update_raw hbor hupd₁
        (fun _ _ => ⟨Or.inl rfl, hL_eq.symm.trans hL_bor⟩)
        (fun _ => hL_eq.symm.trans hL_bor)
        (fun σ τ' hs => hw.sym_wt σ τ' (State.containsSymWithTy_of_lookup hloan hs))
        (fun ℓ' w' hls => by
          have := Val.containsLoanShr_of_canEndMutBor hvalid ℓ'
          simp only [Val.containsLoanShrWithVal] at hls
          rw [Val.containsLoanShr_of_containsLoanShrWithVal hls] at this; cases this)
        (fun hia => by rw [hborNotAbs] at hia; cases hia)
        (fun ℓ' τ' hb => hw.bor_wt ℓ' τ' (State.containsBorrowShrResWithTy_of_lookup hloan hb))
    exact ⟨L, rank, hw₃.of_update_raw hloan₃ hupd₂
      (fun _ _ => ⟨Or.inl rfl, hty_v.symm⟩)
      (fun hsh => by rw [hnotInShr] at hsh; cases hsh)
      (fun _ _ hs => by simp [Val.containsSymWithTy] at hs)
      (fun _ _ hls => by simp [Val.containsLoanShrWithVal] at hls)
      (fun hia => by rw [hloanNotAbs] at hia; cases hia)
      (fun _ _ hb => by simp [Val.containsBorrowShrResWithTy] at hb)⟩
  | @endMutBorrow Ω Ω₁ Ω' h_loan h_borrow ℓ τ v _ hloan hbor hnotInBor hnotInAbs
      hvalid hupd₁ hupd₂ _ hplain_abs huniq hty =>
    obtain ⟨L, rank, hw⟩ := hw₀
    have hdisj : h_borrow.Disjoint h_loan := (disjoint_loan_bor_of_endMutBorrow hloan hbor hvalid).symm
    have hloan₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ) :=
      (State.lookup_of_update_disjoint hdisj hupd₁).trans hloan
    have hnotInShr_bor := Hole.insideSharedValue_false_of_insideBorrowedValue_false hnotInBor
    have hty_v : valHLLCTy L v = eraseTySharp τ :=
      (valHLLCTy_eq_stateValTy hw v).symm.trans (eraseTySharp_eq_of_eqUpToRegions hty)
    have hw₁ : EnvWellTypedWith Ω₁ Γ₀ L rank :=
      hw.of_update_keepLoans hbor hupd₁
        (fun ℓ' hls => by
          simp only [Val.containsLoanShr] at hls
          rw [Val.containsLoanShr_of_canEndMutBor hvalid ℓ'] at hls; cases hls)
        (fun _ _ => ⟨Or.inl rfl, (valHLLCTy_eq_eraseTySharp_ty L v).symm⟩)
        (fun hsh => by rw [hnotInShr_bor] at hsh; cases hsh)
        (fun _ _ hs => by simp [Val.containsSymWithTy] at hs)
        (fun _ _ hls => by simp [Val.containsLoanShrWithVal] at hls)
        (fun hia => by rw [hnotInAbs] at hia; cases hia)
        (fun _ _ hb => by simp [Val.containsBorrowShrResWithTy] at hb)
    obtain ⟨e_v, he_v⟩ : ∃ e_v, holeToExprStateHLLC Ω h_borrow = some e_v := by
      unfold holeToExprStateHLLC; rw [hbor]; dsimp only [Option.map, Val.stripLoans]
      cases v with
      | sym σ τ' => exact ⟨_, rfl⟩
      | _ =>
        obtain ⟨e', he', _⟩ := holeToExprHLLC_hasType (prog_hllc := prog_hllc)
          (hw.holeHasType_of_lookup hnotInAbs hbor (Or.inl rfl))
        exact ⟨e', he'⟩
    cases hroot : h_loan.root with
    | abs absId idx₀ =>
      have hia_loan : h_loan.insideAbs = Bool.true := by
        have : ∀ h : Hole, h.insideAbs = Bool.false → ∀ a i, h.root ≠ .abs a i := by
          intro h; induction h with
          | id _ => rintro _ _ _ ⟨⟩
          | abs _ _ => simp [Hole.insideAbs]
          | step _ _ ih => exact ih
        cases hb : h_loan.insideAbs
        · exact False.elim (this h_loan hb absId idx₀ hroot)
        · rfl
      exact applyReorgEndMut_abs_hasType hw hw₁ hloan hbor hloan₁ hnotInAbs hupd₁ hupd₂
        hroot huniq (hplain_abs hia_loan) hty_v he_v hk₁
    | id id_root =>
      have hna_loan : h_loan.insideAbs = Bool.false := by
        have : ∀ h : Hole, h.insideAbs = Bool.true → ∀ x, h.root ≠ .id x := by
          intro h; induction h with
          | id _ => simp [Hole.insideAbs]
          | abs _ _ => rintro _ _ ⟨⟩
          | step _ _ ih => exact ih
        cases hb : h_loan.insideAbs
        · rfl
        · exact False.elim (this h_loan hb id_root hroot)
      have hh_loan : HoleHasType Γ₀ h_loan (eraseTySharp τ) :=
        hw₁.holeHasType_of_lookup hna_loan hloan₁ (Or.inl rfl)
      have he_v_ty : HasType prog_hllc Γ₀ e_v (eraseTySharp τ) :=
        hty_v ▸ holeToExprStateHLLC_hasType hw hbor e_v he_v
      obtain ⟨x_root, e_upd, τ_root, hupd_expr, hlook_root, he_upd_ty⟩ :=
        holeUpdateExprHLLC_hasType hh_loan he_v_ty
      unfold applyReorgEndMut
      rw [he_v, hroot]
      dsimp only
      rw [hupd_expr]
      refine .letIn he_upd_ty (hk₁ ((x_root, τ_root) :: Γ₀) ?_)
      have hsub_same : ∀ y, TyEnv.lookup? ((x_root, τ_root) :: Γ₀) y = TyEnv.lookup? Γ₀ y := by
        intro y; by_cases hy : x_root = y
        · subst hy; rw [TyEnv.lookup?_cons_self, hlook_root]
        · exact HLLC.TyEnv.lookup?_cons_ne hy
      have hw₁_cons : EnvWellTypedWith Ω₁ ((x_root, τ_root) :: Γ₀) L rank :=
        hw₁.weaken (fun y τ_y hy => (hsub_same y).trans hy)
      exact ⟨L, rank, hw₁_cons.of_update_raw hloan₁ hupd₂
        (fun _ _ => ⟨Or.inl rfl, hty_v⟩)
        (fun _ => hty_v)
        (fun σ τ' hs => (hsub_same (symVar σ)).trans
          (hw.sym_wt σ τ' (State.containsSymWithTy_of_lookup hbor hs)))
        (fun ℓ' w' hls => by
          have := Val.containsLoanShr_of_canEndMutBor hvalid ℓ'
          rw [Val.containsLoanShr_of_containsLoanShrWithVal hls] at this; cases this)
        (fun hia => by rw [hna_loan] at hia; cases hia)
        (fun ℓ' τ' hb => hw.bor_wt ℓ' τ' (State.containsBorrowShrResWithTy_of_lookup hbor hb))⟩

theorem reorgHLLC_hasType {prog_hllc : HLLC.Prog} {Ω₀ Ω₁ : State}
    {k₁ k₀ : HLLC.Expr} {τ_out : HLLC.Ty}
    (hreorg : ReorgHLLC Ω₀ Ω₁ k₁ k₀)
    (hk₁ : ∀ Γ₁, EnvWellTyped Ω₁ Γ₁ → HasType prog_hllc Γ₁ k₁ τ_out)
    {Γ₀ : TyEnv} (hw₀ : EnvWellTyped Ω₀ Γ₀) :
    HasType prog_hllc Γ₀ k₀ τ_out :=
  reorgHLLCM_hasType hreorg hk₁ hw₀

/-! ## 7. Statement, Function, and Program Typing -/

/-- Signature compatibility between an LLBC# program `prog` and its translated HLLC program `prog_hllc`. -/
def ProgSigsMatch (prog : Prog) (prog_hllc : HLLC.Prog) : Prop :=
  ∀ fn fd, prog.findFun? fn = some fd →
    ∃ fd_hllc, prog_hllc.findFun? fn = some fd_hllc ∧
      fd_hllc.params.map Prod.snd = fd.params.map (fun (_, τ) => eraseTySharp τ) ∧
      fd_hllc.retTy = eraseReturnTy fd

private def badExpr : HLLC.Expr := .call "" []

private inductive WrapsExpr (k : HLLC.Expr) : HLLC.Expr → Prop where
  | refl : WrapsExpr k k
  | letIn {x : Var} {e₁ e₂ : HLLC.Expr} : WrapsExpr k e₂ → WrapsExpr k (.letIn x e₁ e₂)

private theorem WrapsExpr.not_hasType_badExpr {Γ : TyEnv} {e : HLLC.Expr} {τ : HLLC.Ty}
    (hw : WrapsExpr badExpr e) (ht : HasType [] Γ e τ) : False := by
  induction hw generalizing Γ τ with
  | refl => cases ht with | call hf _ => simp [HLLC.Prog.findFun?] at hf
  | letIn _ ih => cases ht with | letIn _ h₂ => exact ih h₂

private theorem WrapsExpr.letTuple {k : HLLC.Expr} (xs : List Var) (rhs body : HLLC.Expr) (d : Nat)
    (hbody : WrapsExpr k body) : WrapsExpr k (letTuple xs rhs body d) := by
  induction xs generalizing rhs d with
  | nil => exact .letIn hbody
  | cons x rest ih =>
    cases rest with
    | nil => exact .letIn hbody
    | cons x₂ rest' => exact .letIn (.letIn (ih _ (d + 1)))

private theorem WrapsExpr.bindValSyms {k : HLLC.Expr} (v : Val) (rhs body : HLLC.Expr)
    (hbody : WrapsExpr k body) : WrapsExpr k (bindValSyms v rhs body) := by
  induction v generalizing rhs body with
  | sym _ _ => exact .letIn hbody
  | pair _ _ ih₀ ih₁ => exact ih₀ _ _ (ih₁ _ _ hbody)
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih _ _ hbody
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact hbody

private theorem ToAbsHLLC.replace_cont {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs}
    {k : HLLC.Expr} {idx : Nat} {k_out : HLLC.Expr}
    (h : ToAbsHLLC e_u v As k idx k_out) :
    ∀ {k' : HLLC.Expr}, WrapsExpr badExpr k' → ∃ k_out', ToAbsHLLC e_u v As k' idx k_out' ∧ WrapsExpr badExpr k_out' := by
  induction h with
  | empty hp => intro k' hk'; exact ⟨k', .empty hp, hk'⟩
  | plain a r hp => intro k' hk'; exact ⟨_, .plain a r hp, .letIn hk'⟩
  | sumLeft _ ih => intro k' hk'; obtain ⟨ko, ho, hw⟩ := ih hk'; exact ⟨_, .sumLeft ho, .letIn hw⟩
  | sumRight _ ih => intro k' hk'; obtain ⟨ko, ho, hw⟩ := ih hk'; exact ⟨_, .sumRight ho, .letIn hw⟩
  | pair _ _ hd ihl ihr =>
    intro k' hk'; obtain ⟨kr, hr', hwr⟩ := ihr hk'; obtain ⟨ko, hl', hwl⟩ := ihl hwr
    exact ⟨_, .pair hl' hr' hd, .letIn (.letIn hwl)⟩
  | sharedBorrow a r ℓ τ => intro k' hk'; exact ⟨_, .sharedBorrow a r ℓ τ, .letIn hk'⟩
  | sharedLoan a r ℓ v => intro k' hk'; exact ⟨_, .sharedLoan a r ℓ v, .letIn hk'⟩
  | mutLoan a r ℓ τ => intro k' hk'; exact ⟨_, .mutLoan a r ℓ τ, .letIn hk'⟩
  | mutBorrow a r hn hi hm hs ht => intro k' hk'; exact ⟨_, .mutBorrow a r hn hi hm hs ht, .letIn hk'⟩

private theorem StateRelHLLC.replace_cont {Ω₀ Ω₁ : State} {k₁ k₀ : HLLC.Expr}
    (hrel : StateRelHLLC Ω₀ Ω₁ k₁ k₀) :
    ∀ {k₁' : HLLC.Expr}, WrapsExpr badExpr k₁' → ∃ k₀', StateRelHLLC Ω₀ Ω₁ k₁' k₀' ∧ WrapsExpr badExpr k₀' := by
  induction hrel with
  | refl Ω _ => intro k' hk'; exact ⟨k', .refl Ω k', hk'⟩
  | trans _ _ ih₀₁ ih₁₂ =>
    intro k' hk'; obtain ⟨km, hm, hwm⟩ := ih₁₂ hk'; obtain ⟨ko, ho, hwo⟩ := ih₀₁ hwm
    exact ⟨ko, .trans ho hm, hwo⟩
  | toSymbolic hl hp hf hu he hs ht hq => intro k' hk'; exact ⟨_, .toSymbolic hl hp hf hu he hs ht hq, .letIn hk'⟩
  | moveValue hl ho hb ha hu hf he hs hnb ht => intro k' hk'; exact ⟨_, .moveValue hl ho hb ha hu hf he hs hnb ht, .letIn hk'⟩
  | toAbs hl hta hnd hf =>
    intro k' hk'; obtain ⟨ko, hta', hw⟩ := hta.replace_cont hk'; exact ⟨ko, .toAbs hl hta' hnd hf, hw⟩
  | mergeAbs hA₀ hA₁ hne hm hu₀ hu₁ hf hs hmt =>
    intro k' hk'; cases hm with | mk hmg => exact ⟨_, .mergeAbs hA₀ hA₁ hne (.mk hmg) hu₀ hu₁ hf hs hmt, .letIn hk'⟩
  | clearAbs hA he hu => intro k' hk'; exact ⟨k', .clearAbs hA he hu, hk'⟩
  | @freshMutLoan _ _ h v _ _ _ _ _ hl hfl hu hfa he hs hns hna ht =>
    intro k' hk'
    refine ⟨_, .freshMutLoan hl hfl hu hfa he hs hns hna ht, .letIn ?_⟩
    cases h with
    | id _ =>
      dsimp only
      split
      · exact .letIn hk'
      · exact hk'
    | _ => exact hk'
  | freshSharedLoan hl hf hu hnl huq hns hcan => intro k' hk'; exact ⟨k', .freshSharedLoan hl hf hu hnl huq hns hcan, hk'⟩
  | reborrowMutBorrow hl hfl hu hfa he hs huq ht => intro k' hk'; exact ⟨_, .reborrowMutBorrow hl hfl hu hfa he hs huq ht, .letIn hk'⟩
  | freshSharedBorrow hl hf he ht => intro k' hk'; exact ⟨_, .freshSharedBorrow hl hf he ht, .letIn hk'⟩
  | reborrowSharedLoan hl hp hfl hfa hu hnl hr he hm hni hui huq hfs hns hnds hrs =>
    intro k' hk'; exact ⟨_, .reborrowSharedLoan hl hp hfl hfa hu hnl hr he hm hni hui huq hfs hns hnds hrs,
      WrapsExpr.bindValSyms _ _ _ (.letIn hk')⟩
  | absEndSharedLoan hi hl hnb hu hf huq => intro k' hk'; exact ⟨k', .absEndSharedLoan hi hl hnb hu hf huq, hk'⟩
  | absEndDupSharedBorrow hA hv hl huq => intro k' hk'; exact ⟨k', .absEndDupSharedBorrow hA hv hl huq, hk'⟩
  | reborrowSharedBorrow hl hp hfl hfa hu hr he hni hui huq hfs hns hnds hrs =>
    intro k' hk'; exact ⟨_, .reborrowSharedBorrow hl hp hfl hfa hu hr he hni hui huq hfs hns hnds hrs,
      WrapsExpr.bindValSyms _ _ _ (.letIn hk')⟩
  | absClearValue hA hp hv huq => intro k' hk'; exact ⟨k', .absClearValue hA hp hv huq, hk'⟩
  | absDeconstructPair hA hv hp₀ hp₁ huq => intro k' hk'; exact ⟨k', .absDeconstructPair hA hv hp₀ hp₁ huq, hk'⟩
  | absDeconstructSum hA hw hv hp huq => intro k' hk'; exact ⟨k', .absDeconstructSum hA hw hv hp huq, hk'⟩
  | anonValue hf hc he => intro k' hk'; exact ⟨_, .anonValue hf hc he, .letIn hk'⟩
  | absPerm hA hp huq => intro k' hk'; exact ⟨_, .absPerm hA hp huq, .letIn hk'⟩
  | substLoan hf hv => intro k' hk'; exact ⟨k', .substLoan hf hv, hk'⟩
  | botCongr hl hu ht huq => intro k' hk'; exact ⟨k', .botCongr hl hu ht huq, hk'⟩
  | borrowCongr hv hl hu ht huq => intro k' hk'; exact ⟨k', .borrowCongr hv hl hu ht huq, hk'⟩

theorem stateRelHLLC_preserves_envWellTyped {Ω₀ Ω₁ : State} {k₁ k₀ : HLLC.Expr}
    (hrel : StateRelHLLC Ω₀ Ω₁ k₁ k₀) (hw₀ : ∃ Γ₀, EnvWellTyped Ω₀ Γ₀) :
    ∃ Γ₁, EnvWellTyped Ω₁ Γ₁ := by
  obtain ⟨Γ₀, hΓ₀⟩ := hw₀
  obtain ⟨k₀', hrel', hw_bad⟩ := hrel.replace_cont .refl
  exact Classical.byContradiction fun hno =>
    hw_bad.not_hasType_badExpr
      (stateRelHLLC_hasType (prog_hllc := []) (τ_out := .unit) hrel' (fun Γ₁ h₁ => False.elim (hno ⟨Γ₁, h₁⟩)) hΓ₀)

private theorem WrapsExpr.applyReorgEndMut {k : HLLC.Expr} (Ω : State) (h_loan h_borrow : Hole)
    (hk : WrapsExpr k body) : WrapsExpr k (applyReorgEndMut Ω h_loan h_borrow body) := by
  unfold LeanDev.LLBCSharp.applyReorgEndMut
  cases holeToExprStateHLLC Ω h_borrow with
  | none => exact hk
  | some e_v =>
    cases h_loan.root with
    | abs absId _ =>
      dsimp only
      split
      · split
        · split
          · split
            · exact .letIn hk
            · exact hk
          · exact hk
        · exact hk
      · exact hk
    | id _ =>
      dsimp only
      cases holeUpdateExprHLLC h_loan e_v with
      | some p => exact .letIn hk
      | none => exact hk

private theorem BindShrReleasesHLLC.replace_cont {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {k k_shr : HLLC.Expr}
    (hshr : BindShrReleasesHLLC Ω_rem shrPairs k k_shr) :
    ∀ {k' : HLLC.Expr}, WrapsExpr badExpr k' →
      ∃ k_shr', BindShrReleasesHLLC Ω_rem shrPairs k' k_shr' ∧ WrapsExpr badExpr k_shr' := by
  induction hshr with
  | nil _ => intro k' hk'; exact ⟨k', .nil k', hk'⟩
  | cons he _ ih =>
    intro k' hk'
    obtain ⟨kr, hr, hwr⟩ := ih hk'
    exact ⟨_, .cons he hr, .letIn hwr⟩

private theorem ReorgHLLCM.replace_cont {m : SymMode} {Ω₀ Ω₁ : State} {k₁ k₀ : HLLC.Expr}
    (hreorg : ReorgHLLCM m Ω₀ Ω₁ k₁ k₀) :
    ∀ {k₁' : HLLC.Expr}, WrapsExpr badExpr k₁' → ∃ k₀', ReorgHLLCM m Ω₀ Ω₁ k₁' k₀' ∧ WrapsExpr badExpr k₀' := by
  induction hreorg with
  | none => intro k' hk'; exact ⟨k', .none, hk'⟩
  | seq _ _ ih₁ ih₂ =>
    intro k' hk'; obtain ⟨km, hm, hwm⟩ := ih₂ hk'; obtain ⟨ko, ho, hwo⟩ := ih₁ hwm
    exact ⟨ko, .seq ho hm, hwo⟩
  | endMutBorrow hl hb hnb hna hv hu₁ hu₂ hs hp huq ht =>
    intro k' hk'
    exact ⟨_, .endMutBorrow hl hb hnb hna hv hu₁ hu₂ hs hp huq ht,
      WrapsExpr.applyReorgEndMut _ _ _ hk'⟩
  | endSharedReservedBorrow hl hv hnb hna hln hu =>
    intro k' hk'; exact ⟨k', .endSharedReservedBorrow hl hv hnb hna hln hu, hk'⟩
  | endSharedLoan hl hnb hu hf huq =>
    intro k' hk'; exact ⟨k', .endSharedLoan hl hnb hu hf huq, hk'⟩
  | activateReserved hl hb hlna hbna hv hns hc₁ hc₂ hnl hu₁ hu₂ hs ht =>
    intro k' hk'; exact ⟨k', .activateReserved hl hb hlna hbna hv hns hc₁ hc₂ hnl hu₁ hu₂ hs ht, hk'⟩
  | expandPair hm hl hf₀ hf₁ hne hu huq =>
    intro k' hk'; exact ⟨_, .expandPair hm hl hf₀ hf₁ hne hu huq, .letIn (.letIn hk')⟩
  | endAbstraction hm hA hrel hshr huq =>
    intro k' hk'
    obtain ⟨k_shr', hshr', hw_shr⟩ := hshr.replace_cont hk'
    refine ⟨_, .endAbstraction hm hA hrel hshr' huq, WrapsExpr.letTuple _ _ _ _ ?_⟩
    have halias : ∀ (l : List (Unnamed × SymId × Ty)) {b}, WrapsExpr badExpr b →
        WrapsExpr badExpr (l.foldr (fun (u, σ, _) acc => HLLC.Expr.letIn (anonVar u) (.var (symVar σ)) acc) b) := by
      intro l; induction l with | nil => exact id | cons _ _ ih => intro _ hb; exact .letIn (ih hb)
    exact halias _ hw_shr

theorem reorgHLLCM_preserves_envWellTyped {m : SymMode} {Ω₀ Ω₁ : State} {k₁ k₀ : HLLC.Expr}
    (hreorg : ReorgHLLCM m Ω₀ Ω₁ k₁ k₀) (hw₀ : ∃ Γ₀, EnvWellTyped Ω₀ Γ₀) :
    ∃ Γ₁, EnvWellTyped Ω₁ Γ₁ := by
  obtain ⟨Γ₀, hΓ₀⟩ := hw₀
  obtain ⟨k₀', hreorg', hw_bad⟩ := hreorg.replace_cont .refl
  exact Classical.byContradiction fun hno =>
    hw_bad.not_hasType_badExpr
      (reorgHLLCM_hasType (prog_hllc := []) (τ_out := .unit) hreorg' (fun Γ₁ h₁ => False.elim (hno ⟨Γ₁, h₁⟩)) hΓ₀)

theorem reorgHLLC_preserves_envWellTyped {Ω₀ Ω₁ : State} {k₁ k₀ : HLLC.Expr}
    (hreorg : ReorgHLLC Ω₀ Ω₁ k₁ k₀) (hw₀ : ∃ Γ₀, EnvWellTyped Ω₀ Γ₀) :
    ∃ Γ₁, EnvWellTyped Ω₁ Γ₁ :=
  reorgHLLCM_preserves_envWellTyped hreorg hw₀

private theorem valHLLCTy_eq_eraseTySharp_ty_of_isPlainVal {L : Loan → HLLC.Ty} {w : Val}
    (hw : w.isPlainVal = Bool.true) : valHLLCTy L w = eraseTySharp w.ty := by
  induction w with
  | lit l => cases l <;> rfl
  | sym _ _ => rfl
  | pair _ _ ih₀ ih₁ => simp_all [Val.isPlainVal, valHLLCTy, Val.ty]
  | left _ _ ih | right _ _ ih => simp_all [Val.isPlainVal, valHLLCTy, Val.ty]
  | _ => simp [Val.isPlainVal] at hw

private theorem Val.substSym_plain_props {L : Loan → HLLC.Ty} {σ : SymId} {w u : Val}
    (hw : w.isPlainVal = Bool.true) :
    (Val.substSym σ w u).isBot = u.isBot ∧
    (∀ ℓ, (Val.substSym σ w u).containsLoanShr ℓ = u.containsLoanShr ℓ) ∧
    (∀ ℓ τ', (Val.substSym σ w u).containsBorrowShrResWithTy ℓ τ' = u.containsBorrowShrResWithTy ℓ τ') ∧
    (Val.substSym σ w u).activeLoansMutTyped = u.activeLoansMutTyped ∧
    ((∀ τ', u.containsSymWithTy σ τ' = Bool.true → eraseTySharp w.ty = eraseTySharp τ') →
      valHLLCTy L (Val.substSym σ w u) = valHLLCTy L u ∧
      eraseTySharp (Val.substSym σ w u).ty = eraseTySharp u.ty ∧
      (Val.substSym σ w u).activeBorrowsMutTyped = u.activeBorrowsMutTyped) ∧
    (∀ σ' τ', (Val.substSym σ w u).containsSymWithTy σ' τ' = Bool.true →
      u.containsSymWithTy σ' τ' = Bool.true ∨ w.containsSymWithTy σ' τ' = Bool.true) ∧
    (∀ ℓ z, (Val.substSym σ w u).containsLoanShrWithVal ℓ z = Bool.true →
      ∃ z₀, u.containsLoanShrWithVal ℓ z₀ = Bool.true ∧ z = Val.substSym σ w z₀) := by
  have hw_nb : w.isBot = Bool.false := by cases w <;> simp_all [Val.isPlainVal, Val.isBot]
  have hw_nlb : w.hasNoLoansOrBorrows = Bool.true :=
    Val.hasNoLoansOrBorrows_of_isPlainOrIgnored (by cases w <;> simp_all [Val.isPlainOrIgnored])
  have hw_ls : ∀ ℓ, w.containsLoanShr ℓ = Bool.false := Val.containsLoanShr_false_of_hasNoLoansOrBorrows hw_nlb
  have hw_br : ∀ ℓ τ', w.containsBorrowShrResWithTy ℓ τ' = Bool.false := fun ℓ τ' => by
    clear hw_nb hw_nlb hw_ls
    induction w with
    | pair _ _ ih₀ ih₁ =>
      simp only [Val.isPlainVal, Bool.and_eq_true] at hw
      simp [Val.containsBorrowShrResWithTy, ih₀ hw.1, ih₁ hw.2]
    | left _ _ ih | right _ _ ih => simp only [Val.isPlainVal] at hw; exact ih hw
    | _ => simp [Val.isPlainVal, Val.containsBorrowShrResWithTy] at hw ⊢
  have hw_lm : w.activeLoansMutTyped = [] := by
    clear hw_nb hw_nlb hw_ls hw_br
    induction w with
    | pair _ _ ih₀ ih₁ =>
      simp only [Val.isPlainVal, Bool.and_eq_true] at hw
      simp [Val.activeLoansMutTyped, ih₀ hw.1, ih₁ hw.2]
    | left _ _ ih | right _ _ ih => simp only [Val.isPlainVal] at hw; exact ih hw
    | _ => simp [Val.isPlainVal, Val.activeLoansMutTyped] at hw ⊢
  have hw_bm : w.activeBorrowsMutTyped = [] :=
    Val.activeBorrowsMutTyped_eq_nil_of_hasNoBorrows (hasNoBorrows_of_hasNoLoansOrBorrows hw_nlb)
  have hw_lsv : ∀ ℓ z, w.containsLoanShrWithVal ℓ z = Bool.false := fun ℓ z => by
    cases hb : w.containsLoanShrWithVal ℓ z
    · rfl
    · have hc := hw_ls ℓ; rw [Val.containsLoanShr_of_containsLoanShrWithVal hb] at hc; cases hc
  induction u with
  | sym σ₀ τ₀ =>
    simp only [Val.substSym]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, _⟩
      refine ⟨hw_nb, hw_ls, hw_br, hw_lm, fun hσ => ?_, fun _ _ hs => Or.inr hs,
        fun ℓ z hz => by rw [hw_lsv] at hz; cases hz⟩
      have hty := hσ τ₀ (by simp [Val.containsSymWithTy])
      exact ⟨(valHLLCTy_eq_eraseTySharp_ty_of_isPlainVal hw).trans hty, hty, hw_bm⟩
    · exact ⟨rfl, fun _ => rfl, fun _ _ => rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩,
        fun _ _ hs => Or.inl hs, fun _ _ hz => by simp [Val.containsLoanShrWithVal] at hz⟩
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    exact ⟨rfl, fun _ => rfl, fun _ _ => rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩,
      fun _ _ hs => Or.inl hs, fun _ _ hz => by simp [Val.substSym, Val.containsLoanShrWithVal] at hz⟩
  | left u₀ τ₁ ih =>
    obtain ⟨hb, hls, hbr, hlm, hty, hsym, hlsv⟩ := ih
    refine ⟨rfl, hls, hbr, hlm, fun hσ => ?_, hsym, hlsv⟩
    obtain ⟨h₁, h₂, h₃⟩ := hty hσ
    exact ⟨by simp [Val.substSym, valHLLCTy, h₁], by simp [Val.substSym, Val.ty, h₂], h₃⟩
  | right u₀ τ₀ ih =>
    obtain ⟨hb, hls, hbr, hlm, hty, hsym, hlsv⟩ := ih
    refine ⟨rfl, hls, hbr, hlm, fun hσ => ?_, hsym, hlsv⟩
    obtain ⟨h₁, h₂, h₃⟩ := hty hσ
    exact ⟨by simp [Val.substSym, valHLLCTy, h₁], by simp [Val.substSym, Val.ty, h₂], h₃⟩
  | borrowMut ℓ₀ u₀ ih =>
    obtain ⟨hb, hls, hbr, hlm, hty, hsym, hlsv⟩ := ih
    refine ⟨rfl, hls, hbr, hlm, fun hσ => ?_, hsym, hlsv⟩
    obtain ⟨h₁, h₂, h₃⟩ := hty hσ
    exact ⟨h₁, h₂, by simp [Val.substSym, Val.activeBorrowsMutTyped, h₂]⟩
  | loanShr ℓ₀ u₀ ih =>
    obtain ⟨hb, hls, hbr, hlm, hty, hsym, hlsv⟩ := ih
    refine ⟨rfl, fun ℓ => by simp [Val.substSym, Val.containsLoanShr, hls ℓ],
      hbr, hlm, hty, hsym, fun ℓ z hz => ?_⟩
    simp only [Val.substSym, Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hz
    rcases hz with ⟨rfl, rfl⟩ | hz₀
    · exact ⟨u₀, by simp [Val.containsLoanShrWithVal], rfl⟩
    · obtain ⟨z₀, hz_in, rfl⟩ := hlsv ℓ z hz₀
      exact ⟨z₀, by simp [Val.containsLoanShrWithVal, hz_in], rfl⟩
  | pair u₀ u₁ ih₀ ih₁ =>
    obtain ⟨_, hls₀, hbr₀, hlm₀, hty₀, hsym₀, hlsv₀⟩ := ih₀
    obtain ⟨_, hls₁, hbr₁, hlm₁, hty₁, hsym₁, hlsv₁⟩ := ih₁
    refine ⟨rfl, fun ℓ => by simp [Val.substSym, Val.containsLoanShr, hls₀ ℓ, hls₁ ℓ],
      fun ℓ τ' => by simp [Val.substSym, Val.containsBorrowShrResWithTy, hbr₀ ℓ τ', hbr₁ ℓ τ'],
      by simp [Val.substSym, Val.activeLoansMutTyped, hlm₀, hlm₁],
      fun hσ => ?_, fun σ' τ' hs => ?_, fun ℓ z hz => ?_⟩
    · obtain ⟨ha₁, ha₂, ha₃⟩ := hty₀ (fun τ' hs => hσ τ' (by simp [Val.containsSymWithTy, hs]))
      obtain ⟨hb₁, hb₂, hb₃⟩ := hty₁ (fun τ' hs => hσ τ' (by simp [Val.containsSymWithTy, hs]))
      exact ⟨by simp [Val.substSym, valHLLCTy, ha₁, hb₁],
        by simp [Val.substSym, Val.ty, ha₂, hb₂],
        by simp [Val.substSym, Val.activeBorrowsMutTyped, ha₃, hb₃]⟩
    · simp only [Val.substSym, Val.containsSymWithTy, Bool.or_eq_true] at hs ⊢
      rcases hs with hs₀ | hs₁
      · exact (hsym₀ σ' τ' hs₀).imp Or.inl id
      · exact (hsym₁ σ' τ' hs₁).imp Or.inr id
    · simp only [Val.substSym, Val.containsLoanShrWithVal, Bool.or_eq_true] at hz
      rcases hz with hz₀ | hz₁
      · obtain ⟨z₀, h, rfl⟩ := hlsv₀ ℓ z hz₀; exact ⟨z₀, by simp [Val.containsLoanShrWithVal, h], rfl⟩
      · obtain ⟨z₀, h, rfl⟩ := hlsv₁ ℓ z hz₁; exact ⟨z₀, by simp [Val.containsLoanShrWithVal, h], rfl⟩

private theorem List.flatMap_map_eq_of_mem_eq {α β : Type _} (g : α → α) (f : α → List β) {xs : List α}
    (h : ∀ x ∈ xs, f (g x) = f x) :
    (xs.map g).flatMap f = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp [h hd (.head _), ih (fun x hx => h x (.tail _ hx))]

theorem EnvWellTypedWith.of_substSym {Ω : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank) {σ : SymId} {w : Val}
    (hw_plain : w.isPlainVal = Bool.true)
    (hw_sym : ∀ σ' τ', w.containsSymWithTy σ' τ' = Bool.true →
      TyEnv.lookup? Γ (symVar σ') = some (eraseTySharp τ'))
    (hσ : ∀ τ', Ω.containsSymWithTy σ τ' → eraseTySharp w.ty = eraseTySharp τ') :
    EnvWellTypedWith (Ω.substSym σ w) Γ L rank := by
  have hp (u : Val) := Val.substSym_plain_props (L := L) (σ := σ) (u := u) hw_plain
  refine {
    env_wt := fun id u' hget hbot => ?_
    sym_wt := fun σ' τ' hsym => ?_
    abs_wt := fun B' hB' => ?_
    shr_wt := fun ℓ z hcon => ?_
    bor_wt := fun ℓ τ' hbor => ?_
  }
  · simp only [State.substSym_apply, Option.map_eq_some_iff] at hget
    obtain ⟨u, hget_u, rfl⟩ := hget
    have hty := ((hp u).2.2.2.2.1 (fun τ' hs => hσ τ' (Or.inl ⟨id, u, hget_u, hs⟩))).1
    rw [hty]
    exact hw.env_wt id u hget_u ((hp u).1.symm.trans hbot)
  · rcases hsym with ⟨id, u', hget, hs⟩ | ⟨B', hB', u', hu', hs⟩
    · simp only [State.substSym_apply, Option.map_eq_some_iff] at hget
      obtain ⟨u, hget_u, rfl⟩ := hget
      rcases (hp u).2.2.2.2.2.1 σ' τ' hs with hs_u | hs_w
      · exact hw.sym_wt σ' τ' (Or.inl ⟨id, u, hget_u, hs_u⟩)
      · exact hw_sym σ' τ' hs_w
    · simp only [State.substSym, List.mem_map] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'
      simp only [RegionAbs.substSym, List.mem_map] at hu'
      obtain ⟨u, hu, rfl⟩ := hu'
      rcases (hp u).2.2.2.2.2.1 σ' τ' hs with hs_u | hs_w
      · exact hw.sym_wt σ' τ' (Or.inr ⟨B, hB, u, hu, hs_u⟩)
      · exact hw_sym σ' τ' hs_w
  · simp only [State.substSym, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    have hbfn : (B.substSym σ w).backFnTy = B.backFnTy := by
      simp only [RegionAbs.substSym, RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
        RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped]
      rw [List.flatMap_map_eq_of_mem_eq _ _ (fun u _ => (hp u).2.2.2.1),
          List.flatMap_map_eq_of_mem_eq _ _ (fun u hu =>
            ((hp u).2.2.2.2.1 (fun τ' hs => hσ τ' (Or.inr ⟨B, hB, u, hu, hs⟩))).2.2)]
    rw [hbfn]; exact hw.abs_wt B hB
  · have hshr_u : ∀ {u : Val},
        (∀ τ', u.containsSymWithTy σ τ' = Bool.true → eraseTySharp w.ty = eraseTySharp τ') →
        (∀ z₀, u.containsLoanShrWithVal ℓ z₀ = Bool.true → Ω.containsLoanShrWithVal ℓ z₀) →
        (Val.substSym σ w u).containsLoanShrWithVal ℓ z = Bool.true →
        L ℓ = valHLLCTy L z := by
      intro u hu_σ hu_con hls
      obtain ⟨z₀, hz₀, rfl⟩ := (hp u).2.2.2.2.2.2 ℓ z hls
      have hL_eq := hw.shr_wt ℓ z₀ (hu_con z₀ hz₀)
      have hty := ((hp z₀).2.2.2.2.1 (fun τ' hs =>
        hu_σ τ' (Val.containsSymWithTy_of_containsLoanShrWithVal hz₀ hs))).1
      exact hL_eq.trans hty.symm
    rcases hcon with ⟨id, u', hget, hls⟩ | ⟨B', hB', u', hu', hls⟩
    · simp only [State.substSym_apply, Option.map_eq_some_iff] at hget
      obtain ⟨u, hget_u, rfl⟩ := hget
      exact hshr_u (fun τ' hs => hσ τ' (Or.inl ⟨id, u, hget_u, hs⟩))
        (fun z₀ hz₀ => Or.inl ⟨id, u, hget_u, hz₀⟩) hls
    · simp only [State.substSym, List.mem_map] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'
      simp only [RegionAbs.substSym, List.mem_map] at hu'
      obtain ⟨u, hu, rfl⟩ := hu'
      exact hshr_u (fun τ' hs => hσ τ' (Or.inr ⟨B, hB, u, hu, hs⟩))
        (fun z₀ hz₀ => Or.inr ⟨B, hB, u, hu, hz₀⟩) hls
  · rcases hbor with ⟨id, u', hget, hb⟩ | ⟨B', hB', u', hu', hb⟩
    · simp only [State.substSym_apply, Option.map_eq_some_iff] at hget
      obtain ⟨u, hget_u, rfl⟩ := hget
      exact hw.bor_wt ℓ τ' (Or.inl ⟨id, u, hget_u, ((hp u).2.2.1 ℓ τ').symm.trans hb⟩)
    · simp only [State.substSym, List.mem_map] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'
      simp only [RegionAbs.substSym, List.mem_map] at hu'
      obtain ⟨u, hu, rfl⟩ := hu'
      exact hw.bor_wt ℓ τ' (Or.inr ⟨B, hB, u, hu, ((hp u).2.2.1 ℓ τ').symm.trans hb⟩)

private theorem EnvWellTypedWith.of_overwrite_and_save
    {Ω₁ Ω₂ : State} {Γ₃ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw₁ : EnvWellTypedWith Ω₁ Γ₃ L rank)
    {p : Place} {h : Hole} {v v_p : Val} {u : Unnamed} {τ_root : HLLC.Ty}
    (hres : ResolvePlace Ω₁ .mut p h)
    (hlook : Ω₁.lookup h = some v_p)
    (hupd : Ω₁.update h v = some Ω₂)
    (hfresh : Ω₂ (.unnamed u) = none)
    (hv_sym : ∀ σ τ, v.containsSymWithTy σ τ = Bool.true →
      TyEnv.lookup? Γ₃ (symVar σ) = some (eraseTySharp τ))
    (hv_shr : ∀ ℓ w, v.containsLoanShrWithVal ℓ w = Bool.true →
      L ℓ = valHLLCTy L w)
    (hv_bor : ∀ ℓ τ, v.containsBorrowShrResWithTy ℓ τ = Bool.true →
      L ℓ = eraseTySharp τ)
    (hvp_wt : v_p.isBot = Bool.false → TyEnv.lookup? Γ₃ (anonVar u) = some (valHLLCTy L v_p))
    (hcases_root :
      (h = .id (.var p.rootVar) ∧ τ_root = valHLLCTy L v) ∨
      ((∀ i, h ≠ .id i) ∧ valHLLCTy L v = valHLLCTy L v_p ∧
        TyEnv.lookup? Γ₃ (progVar p.rootVar) = some τ_root)) :
    EnvWellTypedWith (Ω₂.set (.unnamed u) v_p) ((progVar p.rootVar, τ_root) :: Γ₃) L rank := by
  let Γ₄ : TyEnv := (progVar p.rootVar, τ_root) :: Γ₃
  obtain ⟨_, hna, hns, _⟩ := resolvePlace_mut_props hres
  have hcore₂ : EnvCoreWT Ω₂ Γ₄ L rank := by
    rcases hcases_root with ⟨rfl, rfl⟩ | ⟨hne_all, hty_eq, hlk_root⟩
    · simp only [State.update, Option.some.injEq] at hupd
      subst hupd
      refine ⟨fun id w hget hbot => ?_, fun σ τ hs => ?_, fun B hB => ?_, fun ℓ w hc => ?_, fun ℓ τ hb => ?_⟩
      · by_cases hid : id = .var p.rootVar
        · subst hid; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
          subst hget; exact TyEnv.lookup?_cons_self _ _ _
        · simp only [State.set_apply, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hget
          have hne_var : progVar p.rootVar ≠ identToHLLC id :=
            fun e => hid (identToHLLC_inj.mp e.symm)
          rw [show Γ₄ = (progVar p.rootVar, valHLLCTy L v) :: Γ₃ from rfl,
              HLLC.TyEnv.lookup?_cons_ne hne_var]
          exact hw₁.env_wt id w hget hbot
      · rw [HLLC.TyEnv.lookup?_cons_ne (progVar_ne_symVar p.rootVar σ)]
        rcases hs with ⟨id, w, hget, hsw⟩ | ⟨B, hB, w, hw, hsw⟩
        · by_cases hid : id = .var p.rootVar
          · subst hid; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
            subst hget; exact hv_sym σ τ hsw
          · simp only [State.set_apply, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hget
            exact hw₁.sym_wt σ τ (Or.inl ⟨id, w, hget, hsw⟩)
        · exact hw₁.sym_wt σ τ (Or.inr ⟨B, hB, w, hw, hsw⟩)
      · rw [HLLC.TyEnv.lookup?_cons_ne (progVar_ne_backVar p.rootVar B.absId)]
        exact hw₁.abs_wt B hB
      · rcases hc with ⟨id, z, hget, hls⟩ | ⟨B, hB, z, hz, hls⟩
        · by_cases hid : id = .var p.rootVar
          · subst hid; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
            subst hget; exact hv_shr ℓ w hls
          · simp only [State.set_apply, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hget
            exact hw₁.shr_wt ℓ w (Or.inl ⟨id, z, hget, hls⟩)
        · exact hw₁.shr_wt ℓ w (Or.inr ⟨B, hB, z, hz, hls⟩)
      · rcases hb with ⟨id, z, hget, hbz⟩ | ⟨B, hB, z, hz, hbz⟩
        · by_cases hid : id = .var p.rootVar
          · subst hid; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
            subst hget; exact hv_bor ℓ τ hbz
          · simp only [State.set_apply, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hget
            exact hw₁.bor_wt ℓ τ (Or.inl ⟨id, z, hget, hbz⟩)
        · exact hw₁.bor_wt ℓ τ (Or.inr ⟨B, hB, z, hz, hbz⟩)
    · have hΓ₄_eq : ∀ y, TyEnv.lookup? Γ₄ y = TyEnv.lookup? Γ₃ y := fun y => by
        by_cases hy : progVar p.rootVar = y
        · subst hy; exact (TyEnv.lookup?_cons_self _ _ _).trans hlk_root.symm
        · exact HLLC.TyEnv.lookup?_cons_ne hy
      obtain ⟨he₂, hs₂, ha₂, hsh₂, hb₂⟩ := hw₁.of_update_raw hlook hupd
        (fun _ _ => ⟨Or.inr hne_all, hty_eq⟩)
        (fun his => by rw [hns] at his; cases his)
        hv_sym hv_shr (fun hia => by rw [hna] at hia; cases hia) hv_bor
      exact ⟨fun id w hg hb => (hΓ₄_eq _).trans (he₂ id w hg hb),
        fun σ τ hs => (hΓ₄_eq _).trans (hs₂ σ τ hs),
        fun B hB => (hΓ₄_eq _).trans (ha₂ B hB), hsh₂, hb₂⟩
  refine {
    env_wt := fun id z hget hbot => ?_
    sym_wt := fun σ τ hs => ?_
    abs_wt := hcore₂.abs_wt
    shr_wt := fun ℓ w hc => ?_
    bor_wt := fun ℓ τ hb => ?_
  }
  · by_cases hid : id = .unnamed u
    · subst hid; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
      subst hget
      change TyEnv.lookup? ((progVar p.rootVar, τ_root) :: Γ₃) (anonVar u) = _
      rw [HLLC.TyEnv.lookup?_cons_ne (progVar_ne_anonVar p.rootVar u)]
      exact hvp_wt hbot
    · simp only [State.set_apply, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hget
      exact hcore₂.env_wt id z hget hbot
  · rcases hs with ⟨id, z, hget, hsz⟩ | ⟨B, hB, z, hz, hsz⟩
    · by_cases hid : id = .unnamed u
      · subst hid; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
        subst hget
        rw [HLLC.TyEnv.lookup?_cons_ne (progVar_ne_symVar p.rootVar σ)]
        exact hw₁.sym_wt σ τ (State.containsSymWithTy_of_lookup hlook hsz)
      · simp only [State.set_apply, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hget
        exact hcore₂.sym_wt σ τ (Or.inl ⟨id, z, hget, hsz⟩)
    · exact hcore₂.sym_wt σ τ (Or.inr ⟨B, hB, z, hz, hsz⟩)
  · rcases hc with ⟨id, z, hget, hls⟩ | ⟨B, hB, z, hz, hls⟩
    · by_cases hid : id = .unnamed u
      · subst hid; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
        subst hget; exact hw₁.shr_wt ℓ w (State.containsLoanShrWithVal_of_lookup_sub hlook hls)
      · simp only [State.set_apply, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hget
        exact hcore₂.shr_wt ℓ w (Or.inl ⟨id, z, hget, hls⟩)
    · exact hcore₂.shr_wt ℓ w (Or.inr ⟨B, hB, z, hz, hls⟩)
  · rcases hb with ⟨id, z, hget, hbz⟩ | ⟨B, hB, z, hz, hbz⟩
    · by_cases hid : id = .unnamed u
      · subst hid; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
        subst hget; exact hw₁.bor_wt ℓ τ (State.containsBorrowShrResWithTy_of_lookup hlook hbz)
      · simp only [State.set_apply, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hget
        exact hcore₂.bor_wt ℓ τ (Or.inl ⟨id, z, hget, hbz⟩)
    · exact hcore₂.bor_wt ℓ τ (Or.inr ⟨B, hB, z, hz, hbz⟩)

private def Rval.isSymAssignable : Rval → Bool
  | .op _ | .unop _ _ | .binop _ _ _ => Bool.true
  | _ => Bool.false

private theorem applyAssignHLLC_eq (Ω : State) (p : Place) (rv : Rval) (v v_p : Val)
    (u : Unnamed) (k : HLLC.Expr) :
    applyAssignHLLC Ω p rv v v_p u k =
      let k_upd : HLLC.Expr :=
        .letIn (progVar p.rootVar) (translatePlaceUpdate Ω p (.var (tmpVar 98))) k
      let k_sym : HLLC.Expr :=
        if rv.isSymAssignable then bindValSyms v (.var (tmpVar 98)) k_upd else k_upd
      let k_eval : HLLC.Expr := .letIn (tmpVar 98) (translateRval Ω rv) k_sym
      if v_p.isBot then k_eval else .letIn (anonVar u) (translatePlace Ω p) k_eval := by
  cases rv <;> rfl

private theorem applyAssignHLLC_hasType {prog_hllc : HLLC.Prog}
    {Ω Ω' Ω'' : State} {p : Place} {rv : Rval} {h : Hole} {v v_p : Val} {u : Unnamed} {k : HLLC.Expr}
    (hrv : EvalRval .llbcSharp Ω rv v Ω')
    (hres : ResolvePlace Ω' .mut p h)
    (hlook : Ω'.lookup h = some v_p)
    (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω'' (.unnamed u) = none)
    (htys_rv : Ω.envTypesPreserved Ω' = Bool.true)
    (hty_v : EqUpToRegions (stateValTy Ω' v) p.ty)
    (hty_p : (v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) →
      eraseTySharp (stateValTy Ω' v_p) = eraseTySharp p.ty)
    {Γ₀ : TyEnv} (hw₀_ex : EnvWellTyped Ω Γ₀) :
    (∃ Γ_out, EnvWellTyped (Ω''.set (.unnamed u) v_p) Γ_out) ∧
    ∀ {τ_out : HLLC.Ty},
      (∀ Γ_out, EnvWellTyped (Ω''.set (.unnamed u) v_p) Γ_out → HasType prog_hllc Γ_out k τ_out) →
      HasType prog_hllc Γ₀ (applyAssignHLLC Ω p rv v v_p u k) τ_out := by
  obtain ⟨L₀, rank₀, hw₀⟩ := hw₀_ex
  have hfresh' : Ω' (.unnamed u) = none := State.none_of_update_none hlook hupd hfresh
  have hfresh₀ : Ω (.unnamed u) = none := by
    obtain ⟨_, _, _, hrs₀, _⟩ := evalRval_preserves_and_hasType (prog_hllc := prog_hllc) hw₀ htys_rv hrv
    rcases hrs₀ (.unnamed u) with ⟨hn, _⟩ | ⟨_, _, _, hg₁, _⟩
    · exact hn
    · rw [hfresh'] at hg₁; cases hg₁
  let τ_vp := eraseTySharp (stateValTy Ω' v_p)
  let Γ₁ : TyEnv := if v_p.isBot then Γ₀ else (anonVar u, τ_vp) :: Γ₀
  have hw₁ : EnvWellTypedWith Ω Γ₁ L₀ rank₀ := by
    dsimp only [Γ₁]; cases v_p.isBot
    · exact hw₀.cons_fresh_ident (id_new := .unnamed u) hfresh₀ τ_vp
    · exact hw₀
  obtain ⟨L', rank', hw', hrs, _, hcons, hv_nls, hv_bor, he_rv⟩ :=
    evalRval_preserves_and_hasType (prog_hllc := prog_hllc) hw₁ htys_rv hrv
  obtain ⟨_, hna, hns, _⟩ := resolvePlace_mut_props hres
  have hres₀ := hrs.resolvePlace_mut_back hres
  obtain ⟨u₀, hlook₀, hstep_p⟩ := hrs.lookup_env_back hna hns hlook
  have hu₀_ty : valHLLCTy L₀ u₀ = τ_vp :=
    (valHLLCTy_eq_stateValTy hw₀ u₀).symm.trans
      (congrArg eraseTySharp (stateValTy_lookup_eq_of_envTypesPreserved htys_rv hna hlook₀ hlook).symm)
  have hvp_ty : valHLLCTy L' v_p = τ_vp := (valHLLCTy_eq_stateValTy hw' v_p).symm
  let Γ₂ : TyEnv := (tmpVar 98, valHLLCTy L' v) :: Γ₁
  have hw₂' : EnvWellTypedWith Ω' Γ₂ L' rank' := hw'.cons_tmpVar _ _
  have hcons₂ : v.SymConsistentHLLC Ω' Γ₂ :=
    ⟨hcons.1, fun σ τ hs => (hcons.2 σ τ hs).imp id fun hlk => by
      rw [HLLC.TyEnv.lookup?_cons_ne (symVar_ne_tmpVar σ 98).symm]; exact hlk⟩
  let Γ₃ : TyEnv := if rv.isSymAssignable then v.symEnv ++ Γ₂ else Γ₂
  have hw₃' : EnvWellTypedWith Ω' Γ₃ L' rank' := by
    dsimp only [Γ₃]; cases rv.isSymAssignable
    · exact hw₂'
    · exact hw₂'.append_sub_symEnv hcons₂ (fun _ h => h)
  have hv_sym₃ : ∀ σ τ, v.containsSymWithTy σ τ = Bool.true →
      TyEnv.lookup? Γ₃ (symVar σ) = some (eraseTySharp τ) := by
    intro σ τ hs; dsimp only [Γ₃]
    cases rv with
    | op _ | unop _ _ | binop _ _ _ =>
      exact lookup?_symEnv_of_symConsistent hcons₂ hs
    | mutBorrow _ =>
      cases hrv with
      | mutBorrow _ hlk_m _ _ _ _ =>
        change TyEnv.lookup? Γ₂ (symVar σ) = _
        rw [HLLC.TyEnv.lookup?_cons_ne (symVar_ne_tmpVar σ 98).symm]
        exact hw₁.sym_wt σ τ (State.containsSymWithTy_of_lookup hlk_m hs)
    | sharedBorrow _ | reservedBorrow _ =>
      cases hrv <;> simp [Val.containsSymWithTy] at hs
    | rawPtr _ => cases hrv
  have hΓ₃_nonSym : ∀ y, (∀ σ, symVar σ ≠ y) → y ≠ tmpVar 98 → TyEnv.lookup? Γ₃ y = TyEnv.lookup? Γ₁ y := by
    intro y hnsym hntmp
    have h₂ : TyEnv.lookup? Γ₂ y = TyEnv.lookup? Γ₁ y := HLLC.TyEnv.lookup?_cons_ne hntmp.symm
    dsimp only [Γ₃]; cases rv.isSymAssignable
    · exact h₂
    · simp only [↓reduceIte]
      rw [lookup?_append_of_forall_ne (fun p hp => by
        obtain ⟨σ, hσ⟩ := mem_symEnv_is_symVar hp; rw [hσ]; exact hnsym σ)]; exact h₂
  have hroot_eq : TyEnv.lookup? Γ₃ (progVar p.rootVar) = TyEnv.lookup? Γ₀ (progVar p.rootVar) := by
    rw [hΓ₃_nonSym _ (fun σ => (progVar_ne_symVar _ σ).symm) (progVar_ne_tmpVar _ 98)]
    dsimp only [Γ₁]; cases v_p.isBot
    · exact HLLC.TyEnv.lookup?_cons_ne (progVar_ne_anonVar _ u).symm
    · rfl
  have hvp_wt₃ : v_p.isBot = Bool.false → TyEnv.lookup? Γ₃ (anonVar u) = some (valHLLCTy L' v_p) := by
    intro hnb
    rw [hΓ₃_nonSym _ (fun σ => (anonVar_ne_symVar u σ).symm) (anonVar_ne_tmpVar u 98), hvp_ty]
    simp [Γ₁, hnb]
  have htmp₃ : TyEnv.lookup? Γ₃ (tmpVar 98) = some (valHLLCTy L' v) := by
    dsimp only [Γ₃]; cases rv.isSymAssignable
    · exact TyEnv.lookup?_cons_self _ _ _
    · simp only [↓reduceIte]
      rw [lookup?_append_of_forall_ne (fun p hp => by
        obtain ⟨σ, hσ⟩ := mem_symEnv_is_symVar hp; rw [hσ]; exact symVar_ne_tmpVar σ 98)]
      exact TyEnv.lookup?_cons_self _ _ _
  obtain ⟨v_root, hget_root, hcases_upd⟩ := translatePlaceUpdate_hasType (prog_hllc := prog_hllc) hw₀ hroot_eq hres₀ hlook₀
  have ⟨τ_root, he_upd, hw_final⟩ :
      ∃ τ_root, HasType prog_hllc Γ₃ (translatePlaceUpdate Ω p (.var (tmpVar 98))) τ_root ∧
        EnvWellTyped (Ω''.set (.unnamed u) v_p) ((progVar p.rootVar, τ_root) :: Γ₃) := by
    rcases hcases_upd with ⟨_, _, hh_eq, _, hupd_id⟩ | ⟨hne_all, hvr_nb, hupd_wt⟩
    · refine ⟨valHLLCTy L' v, by rw [hupd_id]; exact .var htmp₃, L', rank', ?_⟩
      exact hw₃'.of_overwrite_and_save hres hlook hupd hfresh hv_sym₃
        (fun ℓ w hls => by rw [hv_nls] at hls; cases hls) hv_bor hvp_wt₃ (Or.inl ⟨hh_eq, rfl⟩)
    · have hv_ty_eq : valHLLCTy L' v = τ_vp :=
        ((valHLLCTy_eq_stateValTy hw' v).symm.trans (eraseTySharp_eq_of_eqUpToRegions hty_v)).trans
          (hty_p (Or.inr hne_all)).symm
      refine ⟨valHLLCTy L₀ v_root,
        hupd_wt _ (.var (htmp₃.trans (congrArg some (hv_ty_eq.trans hu₀_ty.symm)))), L', rank', ?_⟩
      exact hw₃'.of_overwrite_and_save hres hlook hupd hfresh hv_sym₃
        (fun ℓ w hls => by rw [hv_nls] at hls; cases hls) hv_bor hvp_wt₃
        (Or.inr ⟨hne_all, hv_ty_eq.trans hvp_ty.symm,
          hroot_eq.trans (hw₀.env_wt (.var p.rootVar) v_root hget_root hvr_nb)⟩)
  refine ⟨⟨_, hw_final⟩, ?_⟩
  intro τ_out hk
  have hk_upd : HasType prog_hllc Γ₃ (.letIn (progVar p.rootVar) (translatePlaceUpdate Ω p (.var (tmpVar 98))) k) τ_out :=
    .letIn he_upd (hk _ hw_final)
  dsimp only [Γ₃] at hk_upd
  have hk_sym : HasType prog_hllc Γ₂
      (if rv.isSymAssignable then
        bindValSyms v (.var (tmpVar 98))
          (.letIn (progVar p.rootVar) (translatePlaceUpdate Ω p (.var (tmpVar 98))) k)
       else .letIn (progVar p.rootVar) (translatePlaceUpdate Ω p (.var (tmpVar 98))) k) τ_out := by
    cases hsym_rv : rv.isSymAssignable
    · simpa [hsym_rv] using hk_upd
    · simp only [hsym_rv, ↓reduceIte] at hk_upd ⊢
      refine hasType_bindValSyms_subenv (L := L') (fun Δ hΔ => .var ?_) hk_upd
      rw [lookup?_append_of_forall_ne (fun p hp => by
        obtain ⟨σ, hσ⟩ := mem_symEnv_is_symVar (hΔ p hp); rw [hσ]; exact symVar_ne_tmpVar σ 98)]
      exact TyEnv.lookup?_cons_self _ _ _
  have hk_eval : HasType prog_hllc (if v_p.isBot then Γ₀ else (anonVar u, τ_vp) :: Γ₀)
      (.letIn (tmpVar 98) (translateRval Ω rv) _) τ_out := .letIn he_rv hk_sym
  rw [applyAssignHLLC_eq]
  cases hbot : v_p.isBot
  · rw [hbot] at hk_eval
    simp only [Bool.false_eq_true, ↓reduceIte] at hk_eval ⊢
    have he_pl : HasType prog_hllc Γ₀ (translatePlace Ω p) τ_vp := by
      rw [← hu₀_ty]
      exact translatePlace_hasType hw₀ hres₀ hlook₀ (Or.inl (hstep_p.isBot_false hbot))
    exact .letIn he_pl hk_eval
  · rw [hbot] at hk_eval
    simpa using hk_eval

private theorem Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false (ρ : RegionVar) {τ : Ty}
    (h : τ.hasBorrows = Bool.false) : τ.mutBorrowTysAt ρ = [] := by
  induction τ <;> simp_all [Ty.hasBorrows, Ty.mutBorrowTysAt]

private theorem Ty.mutBorrowTysAt_eq_nil_of_hasMutBorrows_false (ρ : RegionVar) {τ : Ty}
    (h : τ.hasMutBorrows = Bool.false) : τ.mutBorrowTysAt ρ = [] := by
  induction τ <;> simp_all [Ty.hasMutBorrows, Ty.mutBorrowTysAt]

private theorem Ty.mutBorrowTysAt_eq_nil_of_containsRegion_false {ρ : RegionVar} {τ : Ty}
    (h : τ.containsRegion ρ = Bool.false) : τ.mutBorrowTysAt ρ = [] := by
  induction τ with
  | bool | int | unit => rfl
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    simp [Ty.mutBorrowTysAt, ih₀ h.1, ih₁ h.2]
  | ref ρ' τ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    exact ih h.2
  | refMut ρ' τ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp [Ty.mutBorrowTysAt, beq_false_of_ne h.1.symm, ih h.2]

private def Ty.NoNestedRef : Ty → Prop
  | .bool | .int | .unit => True
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.NoNestedRef ∧ τ₁.NoNestedRef
  | .ref _ τ | .refMut _ τ => τ.hasBorrows = Bool.false

private theorem Ty.NoNestedRef.of_hasBorrows_false {τ : Ty} (h : τ.hasBorrows = Bool.false) :
    τ.NoNestedRef := by
  induction τ <;> simp_all [Ty.hasBorrows, Ty.NoNestedRef]

private theorem WellTypedArg.valHLLCTy_eq {Ω : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    {regions : List RegionVar} {v : Val} {τ : Ty}
    (_hw : EnvWellTypedWith Ω Γ L rank) (harg : WellTypedArg Ω regions v τ) :
    valHLLCTy L v = eraseTySharp τ := by
  induction harg with
  | symbolic _ hplain _ hty =>
    rw [valHLLCTy_eq_eraseTySharp_ty_of_isPlainVal hplain, hty]
  | pair _ _ ih₀ ih₁ => simp [valHLLCTy, eraseTySharp, ih₀, ih₁]
  | shared => rfl
  | «mut» _ _ hplain _ hty =>
    simp only [valHLLCTy, eraseTySharp]
    rw [valHLLCTy_eq_eraseTySharp_ty_of_isPlainVal hplain, hty]

private theorem WellTypedArg.bor_wt {Ω : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    {regions : List RegionVar} {v : Val} {τ : Ty}
    (hw : EnvWellTypedWith Ω Γ L rank) (harg : WellTypedArg Ω regions v τ)
    {ℓ' : Loan} {τ' : Ty} (hb : v.containsBorrowShrResWithTy ℓ' τ' = Bool.true) :
    Ω.containsLoan ℓ' ∧ L ℓ' = eraseTySharp τ' := by
  have hplain_false : ∀ {w : Val}, w.isPlainVal = Bool.true → w.containsBorrowShrResWithTy ℓ' τ' = Bool.false := by
    intro w hpw; induction w with
    | pair _ _ ih₀ ih₁ =>
      simp only [Val.isPlainVal, Bool.and_eq_true] at hpw
      simp [Val.containsBorrowShrResWithTy, ih₀ hpw.1, ih₁ hpw.2]
    | left _ _ ih | right _ _ ih => simp only [Val.isPlainVal] at hpw; exact ih hpw
    | _ => simp [Val.isPlainVal, Val.containsBorrowShrResWithTy] at hpw ⊢
  induction harg with
  | symbolic _ hplain _ _ => rw [hplain_false hplain] at hb; cases hb
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrResWithTy, Bool.or_eq_true] at hb
    exact hb.elim ih₀ ih₁
  | @shared ℓ_s _ _ _ v_shr _ _ hloan hplain _ hty =>
    simp only [Val.containsBorrowShrResWithTy, Bool.and_eq_true, beq_iff_eq] at hb
    rcases hb with ⟨rfl, rfl⟩
    have hls : Ω.containsLoanShrWithVal ℓ_s v_shr :=
      State.containsLoanShrWithVal_of_lookup_sub hloan (by simp [Val.containsLoanShrWithVal])
    refine ⟨State.containsLoan_of_containsLoanShr (State.containsLoanShr_of_containsLoanShrWithVal hls), ?_⟩
    rw [hw.shr_wt _ _ hls, valHLLCTy_eq_eraseTySharp_ty_of_isPlainVal hplain, hty]
  | «mut» _ _ hplain _ _ =>
    simp only [Val.containsBorrowShrResWithTy] at hb
    rw [hplain_false hplain] at hb; cases hb

private theorem ProjInput.bor_sub {ρ : RegionVar} {v : Val} {τ : Ty} {v' : Val}
    (hproj : ProjInput ρ v τ v') {u : Val} (hu : u ∈ v'.flattenProjInput)
    {ℓ' : Loan} {τ' : Ty} (hb : u.containsBorrowShrResWithTy ℓ' τ' = Bool.true) :
    v.containsBorrowShrResWithTy ℓ' τ' = Bool.true := by
  induction hproj with
  | ignore _ => simp [Val.flattenProjInput] at hu
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.flattenProjInput, List.mem_append] at hu
    simp only [Val.containsBorrowShrResWithTy, Bool.or_eq_true]
    exact hu.imp ih₀ ih₁
  | shared _ => simp only [Val.flattenProjInput, List.mem_singleton] at hu; exact hu ▸ hb
  | «mut» _ =>
    simp only [Val.flattenProjInput, List.mem_singleton] at hu; subst hu
    simp [Val.containsBorrowShrResWithTy] at hb

private theorem ProjInputs.bor_wt {Ω : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    {regions : List RegionVar} {ρ : RegionVar} {vs vs' : List Val} {τs : List Ty}
    (hw : EnvWellTypedWith Ω Γ L rank)
    (htyped : List.Forall₂ (WellTypedArg Ω regions) vs τs)
    (hin : ProjInputs ρ vs τs vs')
    {u : Val} (hu : u ∈ vs'.flatMap Val.flattenProjInput)
    {ℓ' : Loan} {τ' : Ty} (hb : u.containsBorrowShrResWithTy ℓ' τ' = Bool.true) :
    Ω.containsLoan ℓ' ∧ L ℓ' = eraseTySharp τ' := by
  induction hin with
  | nil => simp at hu
  | cons hhead _ ih =>
    cases htyped with
    | cons harg htyped_tl =>
      rcases List.mem_append.mp hu with hu_hd | hu_tl
      · exact harg.bor_wt hw (hhead.bor_sub hu_hd hb)
      · exact ih htyped_tl hu_tl

private theorem WellTypedArg.noNestedRef {Ω : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (harg : WellTypedArg Ω regions v τ) : τ.NoNestedRef := by
  induction harg with
  | symbolic hnoBor _ _ _ => exact Ty.NoNestedRef.of_hasBorrows_false hnoBor
  | pair _ _ ih₀ ih₁ => exact ⟨ih₀, ih₁⟩
  | shared _ hnoBor _ _ _ _ | «mut» _ hnoBor _ _ _ => exact hnoBor

private theorem WellTypedArg.map_valHLLCTy_eq {Ω : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    {regions : List RegionVar} {vs : List Val} {τs : List Ty}
    (hw : EnvWellTypedWith Ω Γ L rank) (htyped : List.Forall₂ (WellTypedArg Ω regions) vs τs) :
    vs.map (valHLLCTy L) = τs.map eraseTySharp := by
  induction htyped with
  | nil => rfl
  | cons hhead _ ih => simp [hhead.valHLLCTy_eq hw, ih]

private def AbsInputValClean (u : Val) : Prop :=
  (∀ σ τ', u.containsSymWithTy σ τ' = Bool.false) ∧
  (∀ ℓ w, u.containsLoanShrWithVal ℓ w = Bool.false) ∧
  (∀ ℓ, u.containsLoanShr ℓ = Bool.false)

private theorem ProjInput.props {ρ : RegionVar} {v : Val} {τ : Ty} {v' : Val}
    (hnn : τ.NoNestedRef) (hproj : ProjInput ρ v τ v') :
    (v'.flattenProjInput.flatMap Val.activeLoansMutTyped) = [] ∧
    ((v'.flattenProjInput.flatMap Val.activeBorrowsMutTyped).map Prod.snd) = τ.mutBorrowTysAt ρ ∧
    (∀ u ∈ v'.flattenProjInput, AbsInputValClean u) := by
  induction hproj with
  | ignore hnoReg =>
    simp [Val.flattenProjInput, Ty.mutBorrowTysAt_eq_nil_of_containsRegion_false hnoReg]
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨hl₀, hb₀, hc₀⟩ := ih₀ hnn.1
    obtain ⟨hl₁, hb₁, hc₁⟩ := ih₁ hnn.2
    refine ⟨by simp [Val.flattenProjInput, hl₀, hl₁],
      by simp [Val.flattenProjInput, Ty.mutBorrowTysAt, hb₀, hb₁], ?_⟩
    intro u hu; simp only [Val.flattenProjInput, List.mem_append] at hu
    exact hu.elim (hc₀ u) (hc₁ u)
  | shared hnoBor =>
    refine ⟨rfl, by simp [Val.flattenProjInput, Val.activeBorrowsMutTyped, Ty.mutBorrowTysAt,
      Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false ρ hnoBor], ?_⟩
    intro u hu; simp only [Val.flattenProjInput, List.mem_singleton] at hu; subst hu
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | «mut» _ =>
    refine ⟨rfl, by simp [Val.flattenProjInput, Val.activeBorrowsMutTyped, Val.ty, Ty.mutBorrowTysAt,
      Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false ρ hnn], ?_⟩
    intro u hu; simp only [Val.flattenProjInput, List.mem_singleton] at hu; subst hu
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

private theorem ProjInputs.props {Ω : State} {regions : List RegionVar} {ρ : RegionVar}
    {vs vs' : List Val} {τs : List Ty}
    (htyped : List.Forall₂ (WellTypedArg Ω regions) vs τs)
    (hin : ProjInputs ρ vs τs vs') :
    let flat := vs'.flatMap Val.flattenProjInput
    (flat.flatMap Val.activeLoansMutTyped) = [] ∧
    ((flat.flatMap Val.activeBorrowsMutTyped).map Prod.snd) =
      τs.flatMap (fun τ => τ.mutBorrowTysAt ρ) ∧
    (∀ u ∈ flat, AbsInputValClean u) := by
  induction hin with
  | nil => simp
  | cons hhead _ ih =>
    cases htyped with
    | cons harg htyped_tl =>
      obtain ⟨hl₀, hb₀, hc₀⟩ := hhead.props harg.noNestedRef
      obtain ⟨hl₁, hb₁, hc₁⟩ := ih htyped_tl
      refine ⟨by simp [hl₀, hl₁], by simp [hb₀, hb₁], ?_⟩
      intro u hu; simp only [List.flatMap_cons, List.mem_append] at hu
      exact hu.elim (hc₀ u) (hc₁ u)

private theorem InitExtern.props {Ω : State} {τ : Ty} {A : RegionVar → List Val}
    (hext : InitExtern Ω τ A) (ρ : RegionVar) :
    ((A ρ).flatMap Val.activeLoansMutTyped) = [] ∧
    (((A ρ).flatMap Val.activeBorrowsMutTyped).map Prod.snd) = τ.mutBorrowTysAt ρ ∧
    (∀ u ∈ A ρ, AbsInputValClean u) := by
  induction hext with
  | symbolic hnoBor => simp [Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false ρ hnoBor]
  | pair _ _ _ ih₀ ih₁ =>
    obtain ⟨hl₀, hb₀, hc₀⟩ := ih₀
    obtain ⟨hl₁, hb₁, hc₁⟩ := ih₁
    refine ⟨by simp [hl₀, hl₁], by simp [Ty.mutBorrowTysAt, hb₀, hb₁], ?_⟩
    intro u hu; exact (List.mem_append.mp hu).elim (hc₀ u) (hc₁ u)
  | @shared ρ₀ τ₀ ℓ₀ hnoBor _ =>
    by_cases hρ : ρ == ρ₀
    · simp only [hρ, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Val.activeLoansMutTyped, Val.activeBorrowsMutTyped, List.map_nil, Ty.mutBorrowTysAt,
        Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false ρ hnoBor, true_and]
      intro u hu; simp only [List.mem_singleton] at hu; subst hu
      exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
    · simp [hρ, Ty.mutBorrowTysAt, Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false ρ hnoBor]
  | @«mut» ρ₀ τ₀ ℓ₀ hnoBor _ =>
    by_cases hρ : ρ == ρ₀
    · have hρ' : (ρ₀ == ρ) = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hρ).symm
      simp only [hρ, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Val.activeLoansMutTyped, Val.activeBorrowsMutTyped, Val.ty, List.map_cons, List.map_nil,
        Ty.mutBorrowTysAt, hρ', Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false ρ hnoBor,
        List.append_nil, true_and]
      intro u hu; simp only [List.mem_singleton] at hu; subst hu
      exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
    · have hρ' : (ρ₀ == ρ) = Bool.false :=
        beq_false_of_ne (fun hEq => by simp [hEq] at hρ)
      simp [hρ, Ty.mutBorrowTysAt, hρ', Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false ρ hnoBor]

private theorem InitExternList.props {Ω : State} {τs : List Ty} {A : RegionVar → List Val}
    (hext : InitExternList Ω τs A) (ρ : RegionVar) :
    ((A ρ).flatMap Val.activeLoansMutTyped) = [] ∧
    (((A ρ).flatMap Val.activeBorrowsMutTyped).map Prod.snd) =
      τs.flatMap (fun τ => τ.mutBorrowTysAt ρ) ∧
    (∀ u ∈ A ρ, AbsInputValClean u) := by
  induction hext with
  | nil => simp
  | cons hhead _ _ ih =>
    obtain ⟨hl₀, hb₀, hc₀⟩ := hhead.props ρ
    obtain ⟨hl₁, hb₁, hc₁⟩ := ih
    refine ⟨by simp [hl₀, hl₁], by simp [hb₀, hb₁], ?_⟩
    intro u hu; exact (List.mem_append.mp hu).elim (hc₀ u) (hc₁ u)

private def ProjSymMem (v : Val) (A : RegionVar → List Val) (σ : SymId) (τ : Ty) : Prop :=
  v.containsSymWithTy σ τ = Bool.true ∨ ∃ ρ, ∃ u ∈ A ρ, u.containsSymWithTy σ τ = Bool.true

private def ProjShrMem (A : RegionVar → List Val) (ℓ : Loan) (w : Val) : Prop :=
  ∃ ρ, ∃ u ∈ A ρ, u.containsLoanShrWithVal ℓ w = Bool.true

private theorem ProjSymMem.to_or_containsSym {v : Val} {A : RegionVar → List Val} {σ : SymId} {τ : Ty}
    (h : ProjSymMem v A σ τ) : v.containsSym σ = Bool.true ∨ AbsMap.containsSym A σ :=
  h.imp Val.containsSym_of_containsSymWithTy fun ⟨ρ, u, hu, hs⟩ =>
    ⟨ρ, u, hu, Val.containsSym_of_containsSymWithTy hs⟩

private theorem ProjShrMem.to_containsLoan {A : RegionVar → List Val} {ℓ : Loan} {w : Val}
    (h : ProjShrMem A ℓ w) : AbsMap.containsLoan A ℓ := by
  obtain ⟨ρ, u, hu, hls⟩ := h
  exact ⟨ρ, u, hu, Val.containsLoan_of_containsLoanShr (Val.containsLoanShr_of_containsLoanShrWithVal hls)⟩

private theorem ProjOutput.structural {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (hproj : ProjOutput Ω τ v A) :
    v.isBot = Bool.false ∧
    (∀ ℓ w, v.containsLoanShrWithVal ℓ w = Bool.false) ∧
    (∀ ρ, ((A ρ).flatMap Val.activeBorrowsMutTyped) = [] ∧
      (((A ρ).flatMap Val.activeLoansMutTyped).map Prod.snd) = τ.mutBorrowTysAt ρ) ∧
    (∀ σ τ', ProjSymMem v A σ τ' → Ω.FreshSym σ) ∧
    (∀ σ τ₁ τ₂, ProjSymMem v A σ τ₁ → ProjSymMem v A σ τ₂ → τ₁ = τ₂) ∧
    (∀ ℓ w, ProjShrMem A ℓ w → Ω.FreshLoan ℓ ∧ ∃ σ₀ τ₀, w = .sym σ₀ τ₀ ∧ τ₀.hasBorrows = Bool.false) ∧
    (∀ ℓ, AbsMap.containsLoan A ℓ → Ω.FreshLoan ℓ) ∧
    (∀ ℓ w₁ w₂, ProjShrMem A ℓ w₁ → ProjShrMem A ℓ w₂ → w₁ = w₂) := by
  induction hproj with
  | symbolic hnoBor hfresh =>
    refine ⟨rfl, fun _ _ => rfl,
      fun ρ => ⟨rfl, (Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false ρ hnoBor).symm⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rintro σ' τ' (hs | ⟨_, _, ⟨⟩, _⟩)
      simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs; exact hs.1 ▸ hfresh
    · rintro σ' τ₁ τ₂ (hs₁ | ⟨_, _, ⟨⟩, _⟩) (hs₂ | ⟨_, _, ⟨⟩, _⟩)
      simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs₁ hs₂; exact hs₁.2.symm.trans hs₂.2
    · rintro _ _ ⟨_, _, ⟨⟩, _⟩
    · rintro _ ⟨_, _, ⟨⟩, _⟩
    · rintro _ _ _ ⟨_, _, ⟨⟩, _⟩
  | @pair _ _ v₀ v₁ A₀ A₁ _ _ hdisj ih₀ ih₁ =>
    obtain ⟨hb₀, hls₀, hm₀, hfs₀, hcs₀, hsh₀, hfl₀, huq₀⟩ := ih₀
    obtain ⟨hb₁, hls₁, hm₁, hfs₁, hcs₁, hsh₁, hfl₁, huq₁⟩ := ih₁
    have hsplit_sym : ∀ {σ τ'}, ProjSymMem (.pair v₀ v₁) (fun ρ => A₀ ρ ++ A₁ ρ) σ τ' →
        ProjSymMem v₀ A₀ σ τ' ∨ ProjSymMem v₁ A₁ σ τ' := by
      rintro σ τ' (hs | ⟨ρ, u, hu, hs⟩)
      · simp only [Val.containsSymWithTy, Bool.or_eq_true] at hs
        exact hs.imp Or.inl Or.inl
      · exact (List.mem_append.mp hu).imp (fun h => Or.inr ⟨ρ, u, h, hs⟩) (fun h => Or.inr ⟨ρ, u, h, hs⟩)
    have hsplit_shr : ∀ {ℓ w}, ProjShrMem (fun ρ => A₀ ρ ++ A₁ ρ) ℓ w →
        ProjShrMem A₀ ℓ w ∨ ProjShrMem A₁ ℓ w := by
      rintro ℓ w ⟨ρ, u, hu, hls⟩
      exact (List.mem_append.mp hu).imp (fun h => ⟨ρ, u, h, hls⟩) (fun h => ⟨ρ, u, h, hls⟩)
    refine ⟨rfl, fun ℓ w => by simp [Val.containsLoanShrWithVal, hls₀, hls₁],
      fun ρ => ⟨by simp [(hm₀ ρ).1, (hm₁ ρ).1], by simp [Ty.mutBorrowTysAt, (hm₀ ρ).2, (hm₁ ρ).2]⟩,
      fun σ τ' hs => (hsplit_sym hs).elim (hfs₀ σ τ') (hfs₁ σ τ'), ?_,
      fun ℓ w hs => (hsplit_shr hs).elim (hsh₀ ℓ w) (hsh₁ ℓ w), ?_, ?_⟩
    · intro σ τ₁ τ₂ h₁ h₂
      rcases hsplit_sym h₁ with h₁₀ | h₁₁ <;> rcases hsplit_sym h₂ with h₂₀ | h₂₁
      · exact hcs₀ σ τ₁ τ₂ h₁₀ h₂₀
      · exfalso; obtain ⟨hnv, hna⟩ := hdisj.1 σ h₁₀.to_or_containsSym
        exact h₂₁.to_or_containsSym.elim (fun h => by rw [hnv] at h; cases h) hna
      · exfalso; obtain ⟨hnv, hna⟩ := hdisj.1 σ h₂₀.to_or_containsSym
        exact h₁₁.to_or_containsSym.elim (fun h => by rw [hnv] at h; cases h) hna
      · exact hcs₁ σ τ₁ τ₂ h₁₁ h₂₁
    · rintro ℓ ⟨ρ, u, hu, hc⟩
      exact (List.mem_append.mp hu).elim (fun h => hfl₀ ℓ ⟨ρ, u, h, hc⟩) (fun h => hfl₁ ℓ ⟨ρ, u, h, hc⟩)
    · intro ℓ w₁ w₂ h₁ h₂
      rcases hsplit_shr h₁ with h₁₀ | h₁₁ <;> rcases hsplit_shr h₂ with h₂₀ | h₂₁
      · exact huq₀ ℓ w₁ w₂ h₁₀ h₂₀
      · exact False.elim ((hdisj.2 ℓ (Or.inr h₁₀.to_containsLoan)).2 h₂₁.to_containsLoan)
      · exact False.elim ((hdisj.2 ℓ (Or.inr h₂₀.to_containsLoan)).2 h₁₁.to_containsLoan)
      · exact huq₁ ℓ w₁ w₂ h₁₁ h₂₁
  | @shared ρ₀ τ₀ σ₀ ℓ₀ hnoBor hfreshSym hfreshLoan =>
    have hmem_iff : ∀ {ρ' u}, u ∈ (if ρ' == ρ₀ then [Val.loanShr ℓ₀ (.sym σ₀ τ₀)] else []) →
        ρ' = ρ₀ ∧ u = .loanShr ℓ₀ (.sym σ₀ τ₀) := by
      intro ρ' u hu; by_cases hρ : ρ' == ρ₀ <;> simp_all
    refine ⟨rfl, fun _ _ => rfl, fun ρ => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases hρ : ρ == ρ₀ <;>
        simp [hρ, Val.activeBorrowsMutTyped, Val.activeLoansMutTyped, Ty.mutBorrowTysAt,
          Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false ρ hnoBor]
    · rintro σ' τ' (hs | ⟨ρ', u, hu, hs⟩)
      · simp [Val.containsSymWithTy] at hs
      · obtain ⟨_, rfl⟩ := hmem_iff hu
        simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs; exact hs.1 ▸ hfreshSym
    · rintro σ' τ₁ τ₂ (hs₁ | ⟨ρ₁, u₁, hu₁, hs₁⟩) (hs₂ | ⟨ρ₂, u₂, hu₂, hs₂⟩)
      · simp [Val.containsSymWithTy] at hs₁
      · simp [Val.containsSymWithTy] at hs₁
      · simp [Val.containsSymWithTy] at hs₂
      · obtain ⟨_, rfl⟩ := hmem_iff hu₁; obtain ⟨_, rfl⟩ := hmem_iff hu₂
        simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs₁ hs₂; exact hs₁.2.symm.trans hs₂.2
    · rintro ℓ' w ⟨ρ', u, hu, hls⟩
      obtain ⟨_, rfl⟩ := hmem_iff hu
      simp only [Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hls
      rcases hls with ⟨rfl, rfl⟩ | hls; · exact ⟨hfreshLoan, σ₀, τ₀, rfl, hnoBor⟩
      simp at hls
    · rintro ℓ' ⟨ρ', u, hu, hc⟩
      obtain ⟨_, rfl⟩ := hmem_iff hu
      simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with rfl | hc; · exact hfreshLoan
      simp at hc
    · rintro ℓ' w₁ w₂ ⟨ρ₁, u₁, hu₁, hls₁⟩ ⟨ρ₂, u₂, hu₂, hls₂⟩
      obtain ⟨_, rfl⟩ := hmem_iff hu₁; obtain ⟨_, rfl⟩ := hmem_iff hu₂
      simp [Val.containsLoanShrWithVal] at hls₁ hls₂; exact hls₁.2.symm.trans hls₂.2
  | @«mut» ρ₀ τ₀ σ₀ ℓ₀ hnoBor hfreshSym hfreshLoan =>
    have hmem_iff : ∀ {ρ' u}, u ∈ (if ρ' == ρ₀ then [Val.loanMut ℓ₀ τ₀] else []) →
        ρ' = ρ₀ ∧ u = .loanMut ℓ₀ τ₀ := by
      intro ρ' u hu; by_cases hρ : ρ' == ρ₀ <;> simp_all
    refine ⟨rfl, fun _ _ => rfl, fun ρ => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases hρ : ρ == ρ₀
      · have hρ' : (ρ₀ == ρ) = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hρ).symm
        simp [hρ, Val.activeBorrowsMutTyped, Val.activeLoansMutTyped, Ty.mutBorrowTysAt, hρ',
          Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false ρ hnoBor]
      · have hρ' : (ρ₀ == ρ) = Bool.false := beq_false_of_ne (fun hEq => by simp [hEq] at hρ)
        simp [hρ, Ty.mutBorrowTysAt, hρ', Ty.mutBorrowTysAt_eq_nil_of_hasBorrows_false ρ hnoBor]
    · rintro σ' τ' (hs | ⟨ρ', u, hu, hs⟩)
      · simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs; exact hs.1 ▸ hfreshSym
      · obtain ⟨_, rfl⟩ := hmem_iff hu; simp [Val.containsSymWithTy] at hs
    · rintro σ' τ₁ τ₂ (hs₁ | ⟨ρ₁, u₁, hu₁, hs₁⟩) (hs₂ | ⟨ρ₂, u₂, hu₂, hs₂⟩)
      · simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs₁ hs₂; exact hs₁.2.symm.trans hs₂.2
      · obtain ⟨_, rfl⟩ := hmem_iff hu₂; simp [Val.containsSymWithTy] at hs₂
      · obtain ⟨_, rfl⟩ := hmem_iff hu₁; simp [Val.containsSymWithTy] at hs₁
      · obtain ⟨_, rfl⟩ := hmem_iff hu₁; simp [Val.containsSymWithTy] at hs₁
    · rintro ℓ' w ⟨ρ', u, hu, hls⟩
      obtain ⟨_, rfl⟩ := hmem_iff hu; simp [Val.containsLoanShrWithVal] at hls
    · rintro ℓ' ⟨ρ', u, hu, hc⟩
      obtain ⟨_, rfl⟩ := hmem_iff hu
      simp only [Val.containsLoan, beq_iff_eq] at hc; exact hc ▸ hfreshLoan
    · rintro ℓ' w₁ w₂ ⟨ρ₁, u₁, hu₁, hls₁⟩ _; obtain ⟨_, rfl⟩ := hmem_iff hu₁
      simp [Val.containsLoanShrWithVal] at hls₁

private theorem findSharedLoan?_As_eq_of_unique {As : List RegionAbs} {ℓ : Loan} {w : Val}
    (hex : ∃ B ∈ As, Val.loanShr ℓ w ∈ B.vals)
    (huq : ∀ B ∈ As, ∀ u ∈ B.vals, ∀ w', u.containsLoanShrWithVal ℓ w' = Bool.true → w' = w) :
    As.findSome? (fun B => B.vals.findSome? (Val.findSharedLoan? ℓ)) = some w := by
  cases hf : As.findSome? (fun B => B.vals.findSome? (Val.findSharedLoan? ℓ)) with
  | none =>
    exfalso
    obtain ⟨B₀, hB₀, hu₀⟩ := hex
    have hB_none := List.findSome?_eq_none_iff.mp hf B₀ hB₀
    have hu_none := List.findSome?_eq_none_iff.mp hB_none _ hu₀
    simp [Val.findSharedLoan?] at hu_none
  | some w' =>
    obtain ⟨B', hB', hfB'⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨u', hu', hfu'⟩ := List.exists_of_findSome?_eq_some hfB'
    exact congrArg some (huq B' hB' u' hu' w' (Val.findSharedLoan?_some_implies hfu'))

private theorem mem_zip_right_of_length_eq {α β : Type} {xs : List α} {ys : List β} {y : β}
    (hlen : xs.length = ys.length) (hy : y ∈ ys) : ∃ x, (x, y) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at hlen hy
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y₀ ys =>
      rcases List.mem_cons.mp hy with rfl | hys
      · exact ⟨x, List.mem_cons_self ..⟩
      · obtain ⟨x', hx'⟩ := ih (Nat.succ.inj hlen) hys
        exact ⟨x', List.mem_cons_of_mem _ hx'⟩

private theorem ProjOutput.not_containsBorrow {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (hproj : ProjOutput Ω τ v A) (ρ : RegionVar) {u : Val} (hu : u ∈ A ρ) (ℓ' : Loan) (τ' : Ty) :
    u.containsBorrowShrResWithTy ℓ' τ' = Bool.false := by
  induction hproj with
  | symbolic _ _ => nomatch hu
  | pair _ _ _ ih₀ ih₁ => exact (List.mem_append.mp hu).elim ih₀ ih₁
  | @shared ρ₀ _ _ _ _ _ _ =>
    by_cases hρ : ρ == ρ₀ <;> simp_all [Val.containsBorrowShrResWithTy]
  | @«mut» ρ₀ _ _ _ _ _ _ =>
    by_cases hρ : ρ == ρ₀ <;> simp_all [Val.containsBorrowShrResWithTy]

private theorem ProjOutput.expand_props {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (hproj : ProjOutput Ω τ v A) (As : List RegionAbs) (L' : Loan → HLLC.Ty)
    (hfind : ∀ ρ ∈ τ.allRegions, ∀ ℓ σ₀ τ₀, Val.loanShr ℓ (.sym σ₀ τ₀) ∈ A ρ →
      As.findSome? (fun B => B.vals.findSome? (Val.findSharedLoan? ℓ)) = some (.sym σ₀ τ₀))
    (hL' : ∀ ρ ∈ τ.allRegions, ∀ ℓ σ₀ τ₀, Val.loanShr ℓ (.sym σ₀ τ₀) ∈ A ρ →
      L' ℓ = eraseTySharp τ₀) :
    valHLLCTy L' v = eraseTySharp τ ∧
    valHLLCTy L' (v.expandShrLoans As) = eraseTySharp τ ∧
    (∀ σ' τ', (v.expandShrLoans As).containsSymWithTy σ' τ' = Bool.true ↔ ProjSymMem v A σ' τ') ∧
    (∀ ℓ' τ', v.containsBorrowShrResWithTy ℓ' τ' = Bool.true → L' ℓ' = eraseTySharp τ') := by
  induction hproj with
  | symbolic _ _ =>
    refine ⟨rfl, rfl, fun σ' τ' => ⟨Or.inl, ?_⟩, fun _ _ hb => by simp [Val.containsBorrowShrResWithTy] at hb⟩
    rintro (hs | ⟨_, _, ⟨⟩, _⟩); exact hs
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ _ _ _ ih₀ ih₁ =>
    obtain ⟨hv₀, he₀, hs₀, hb₀⟩ := ih₀
      (fun ρ hρ ℓ σ₀ τ_s hm => hfind ρ (by simp [Ty.allRegions, hρ]) ℓ σ₀ τ_s (List.mem_append_left _ hm))
      (fun ρ hρ ℓ σ₀ τ_s hm => hL' ρ (by simp [Ty.allRegions, hρ]) ℓ σ₀ τ_s (List.mem_append_left _ hm))
    obtain ⟨hv₁, he₁, hs₁, hb₁⟩ := ih₁
      (fun ρ hρ ℓ σ₀ τ_s hm => hfind ρ (by simp [Ty.allRegions, hρ]) ℓ σ₀ τ_s (List.mem_append_right _ hm))
      (fun ρ hρ ℓ σ₀ τ_s hm => hL' ρ (by simp [Ty.allRegions, hρ]) ℓ σ₀ τ_s (List.mem_append_right _ hm))
    refine ⟨by simp [valHLLCTy, eraseTySharp, hv₀, hv₁],
      by simp [Val.expandShrLoans, valHLLCTy, eraseTySharp, he₀, he₁], fun σ' τ' => ?_,
      fun ℓ' τ' hb => by simp only [Val.containsBorrowShrResWithTy, Bool.or_eq_true] at hb; exact hb.elim (hb₀ ℓ' τ') (hb₁ ℓ' τ')⟩
    simp only [Val.expandShrLoans, Val.containsSymWithTy, Bool.or_eq_true, hs₀, hs₁]
    constructor
    · rintro ((h | ⟨ρ, u, hu, h⟩) | (h | ⟨ρ, u, hu, h⟩))
      · exact Or.inl (by simp [Val.containsSymWithTy, h])
      · exact Or.inr ⟨ρ, u, List.mem_append_left _ hu, h⟩
      · exact Or.inl (by simp [Val.containsSymWithTy, h])
      · exact Or.inr ⟨ρ, u, List.mem_append_right _ hu, h⟩
    · rintro (h | ⟨ρ, u, hu, h⟩)
      · simp only [Val.containsSymWithTy, Bool.or_eq_true] at h
        exact h.imp Or.inl Or.inl
      · exact (List.mem_append.mp hu).imp (fun hm => Or.inr ⟨ρ, u, hm, h⟩) (fun hm => Or.inr ⟨ρ, u, hm, h⟩)
  | @shared ρ₀ τ₀ σ₀ ℓ₀ _ _ _ =>
    have hρ_mem : ρ₀ ∈ (Ty.ref ρ₀ τ₀).allRegions := by simp [Ty.allRegions]
    have hl_mem : Val.loanShr ℓ₀ (.sym σ₀ τ₀) ∈ (if ρ₀ == ρ₀ then [Val.loanShr ℓ₀ (.sym σ₀ τ₀)] else []) := by simp
    have hf := hfind ρ₀ hρ_mem ℓ₀ σ₀ τ₀ hl_mem
    have hL := hL' ρ₀ hρ_mem ℓ₀ σ₀ τ₀ hl_mem
    refine ⟨rfl, by simp [Val.expandShrLoans, hf, valHLLCTy, eraseTySharp], fun σ' τ' => ?_, ?_⟩
    · simp only [Val.expandShrLoans, hf]
      constructor
      · intro hs; exact Or.inr ⟨ρ₀, .loanShr ℓ₀ (.sym σ₀ τ₀), hl_mem, hs⟩
      · rintro (hs | ⟨ρ', u, hu, hs⟩)
        · simp [Val.containsSymWithTy] at hs
        · by_cases hρ : ρ' == ρ₀ <;> simp_all [Val.containsSymWithTy]
    · intro ℓ' τ' hb
      simp only [Val.containsBorrowShrResWithTy, Bool.and_eq_true, beq_iff_eq] at hb
      rcases hb with ⟨rfl, rfl⟩; exact hL
  | @«mut» ρ₀ τ₀ σ₀ ℓ₀ _ _ _ =>
    refine ⟨rfl, rfl, fun σ' τ' => ⟨Or.inl, ?_⟩, fun _ _ hb => by simp [Val.containsBorrowShrResWithTy] at hb⟩
    rintro (hs | ⟨ρ', u, hu, hs⟩)
    · exact hs
    · by_cases hρ : ρ' == ρ₀ <;> simp_all [Val.containsSymWithTy]

private theorem map_zip_snd_eq {α β γ : Type} {xs : List α} {ys : List β} (f : β → γ)
    (hlen : xs.length = ys.length) :
    (xs.zip ys).map (fun (_, y) => f y) = ys.map f := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at hlen ⊢
  | cons _ xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys => simp [ih (Nat.succ.inj hlen)]

private theorem map_zip_fst_eq {α β γ : Type} {xs : List α} {ys : List β} (f : α → γ)
    (hlen : xs.length = ys.length) :
    (xs.zip ys).map (fun (x, _) => f x) = xs.map f := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at hlen ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons _ ys => simp [ih (Nat.succ.inj hlen)]

private theorem InstSig.sig_props {Ω_n : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    {fd : FunDecl} {argVals : List Val} {As : List RegionAbs} {v_out : Val}
    (hw_n : EnvWellTypedWith Ω_n Γ L rank)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out) :
    (As.map RegionAbs.absId).Nodup ∧
    (∀ A ∈ As, Ω_n.FreshAbsId A.absId) ∧
    argVals.map (valHLLCTy L) = fd.params.map (fun (_, τ) => eraseTySharp τ) ∧
    eraseReturnTy fd = mkTupleTy (eraseTySharp fd.retTy ::
      if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then As.map RegionAbs.backFnTy else []) ∧
    ((fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.false → fd.retTy.hasMutBorrows = Bool.false) →
      fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.false → ∀ A ∈ As, A.loanMutTys = []) := by
  cases hinst with
  | @mk A_in A_out absIds _ hlen hnodupAbs hfreshAbs htyped hin hout _ _ =>
    obtain ⟨_, _, hm_out, _⟩ := hout.structural
    have habsIds : ((absIds.zip fd.regions).map (fun (id, ρ) =>
        ({ absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ } : RegionAbs))).map
        RegionAbs.absId = absIds := by
      rw [List.map_map]
      exact (List.map_congr_left (g := Prod.fst) fun ⟨_, _⟩ _ => rfl).trans (by simpa using map_zip_fst_eq id hlen)
    have hbackTys : ((absIds.zip fd.regions).map (fun (id, ρ) =>
        ({ absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ } : RegionAbs))).map
        RegionAbs.backFnTy =
        fd.regions.map (fun ρ => HLLC.Ty.fn (mkTupleTy (fd.retTy.mutBorrowTysAt ρ))
          (mkTupleTy ((fd.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowTysAt ρ)))) := by
      rw [List.map_map, ← map_zip_snd_eq (xs := absIds) _ hlen]
      refine List.map_congr_left fun ⟨id, ρ⟩ hmem => ?_
      have hρ : ρ ∈ fd.regions := (List.of_mem_zip hmem).2
      obtain ⟨hl_in, hb_in, _⟩ := (hin ρ hρ).props htyped
      simp [RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
        RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, hl_in, hb_in, (hm_out ρ).1, (hm_out ρ).2]
    refine ⟨by rw [habsIds]; exact hnodupAbs, ?_, ?_, ?_, ?_⟩
    · intro A hA
      obtain ⟨⟨id, ρ⟩, hmem, rfl⟩ := List.mem_map.mp hA
      exact hfreshAbs id (List.of_mem_zip hmem).1
    · rw [WellTypedArg.map_valHLLCTy_eq hw_n htyped, List.map_map]; rfl
    · unfold eraseReturnTy
      cases hmut : fd.params.any (fun (_, τ) => τ.hasMutBorrows)
      · simp [mkTupleTy]
      · simp only [↓reduceIte, hbackTys]
        cases fd.regions <;> rfl
    · intro hnoMut hfalse A hA
      obtain ⟨⟨id, ρ⟩, hmem, rfl⟩ := List.mem_map.mp hA
      obtain ⟨hl_in, _, _⟩ := (hin ρ (List.of_mem_zip hmem).2).props htyped
      simp [RegionAbs.loanMutTys, RegionAbs.loansMutTyped, hl_in, (hm_out ρ).2,
        Ty.mutBorrowTysAt_eq_nil_of_hasMutBorrows_false ρ (hnoMut hfalse)]

private theorem InstSig.pushAbsList_wt {Ω_n : State} {Γ_n : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    {fd : FunDecl} {argVals : List Val} {As : List RegionAbs} {v_out : Val}
    (hw_n : EnvWellTypedWith Ω_n Γ_n L rank)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
    (hret_regs : ∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions) :
    let v_exp := v_out.expandShrLoans As
    ∃ L' rank',
      (∀ ℓ, Ω_n.containsLoan ℓ → L' ℓ = L ℓ) ∧
      v_out.isBot = Bool.false ∧
      (∀ ℓ w, v_out.containsLoanShrWithVal ℓ w = Bool.false) ∧
      (∀ ℓ' τ', v_out.containsBorrowShrResWithTy ℓ' τ' = Bool.true → L' ℓ' = eraseTySharp τ') ∧
      valHLLCTy L' v_out = eraseTySharp fd.retTy ∧
      valHLLCTy L' v_exp = eraseTySharp fd.retTy ∧
      (∀ σ' τ₁ τ₂, v_exp.containsSymWithTy σ' τ₁ = Bool.true →
        v_exp.containsSymWithTy σ' τ₂ = Bool.true → τ₁ = τ₂) ∧
      (∀ σ' τ', v_exp.containsSymWithTy σ' τ' = Bool.true → Ω_n.FreshSym σ') ∧
      (∀ σ' τ', v_out.containsSymWithTy σ' τ' = Bool.true → v_exp.containsSymWithTy σ' τ' = Bool.true) ∧
      (∀ {Γ_abs : TyEnv},
        (∀ id v, Ω_n id = some v → v.isBot = Bool.false →
          TyEnv.lookup? Γ_abs (identToHLLC id) = TyEnv.lookup? Γ_n (identToHLLC id)) →
        (∀ σ τ, Ω_n.containsSymWithTy σ τ →
          TyEnv.lookup? Γ_abs (symVar σ) = TyEnv.lookup? Γ_n (symVar σ)) →
        (∀ B ∈ Ω_n.abs, TyEnv.lookup? Γ_abs (backVar B.absId) = TyEnv.lookup? Γ_n (backVar B.absId)) →
        (∀ σ' τ', v_exp.containsSymWithTy σ' τ' = Bool.true →
          TyEnv.lookup? Γ_abs (symVar σ') = some (eraseTySharp τ')) →
        (∀ A ∈ As, TyEnv.lookup? Γ_abs (backVar A.absId) = some A.backFnTy) →
        EnvWellTypedWith (Ω_n.pushAbsList As) Γ_abs L' rank') := by
  cases hinst with
  | @mk A_in A_out absIds _ hlen _ _ htyped hin hout _ _ =>
    obtain ⟨hnb, hls_out, _, hfs_out, hcs_out, hsh_out, _, huq_out⟩ := hout.structural
    let As_list : List RegionAbs := (absIds.zip fd.regions).map (fun (id, ρ) =>
      { absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ })
    have hAs_shr : ∀ B ∈ As_list, ∀ u ∈ B.vals, ∀ ℓ w,
        u.containsLoanShrWithVal ℓ w = Bool.true → ProjShrMem A_out ℓ w := by
      intro B hB u hu ℓ w hls
      obtain ⟨⟨id, ρ⟩, hmem, rfl⟩ := List.mem_map.mp hB
      obtain ⟨_, _, hcl⟩ := (hin ρ (List.of_mem_zip hmem).2).props htyped
      rcases List.mem_append.mp hu with hu_in | hu_out
      · rw [(hcl u hu_in).2.1 ℓ w] at hls; cases hls
      · exact ⟨ρ, u, hu_out, hls⟩
    let optW (ℓ : Loan) : Option Val := As_list.findSome? (fun B => B.vals.findSome? (Val.findSharedLoan? ℓ))
    let L' (ℓ : Loan) : HLLC.Ty := match optW ℓ with | some w => valHLLCTy L w | none => L ℓ
    let rank' (ℓ : Loan) : Nat := match optW ℓ with | some _ => 1 | none => rank ℓ
    have hoptW_some : ∀ {ℓ w}, optW ℓ = some w → ProjShrMem A_out ℓ w := by
      intro ℓ w hf
      obtain ⟨B, hB, hfB⟩ := List.exists_of_findSome?_eq_some hf
      obtain ⟨u, hu, hfu⟩ := List.exists_of_findSome?_eq_some hfB
      exact hAs_shr B hB u hu ℓ w (Val.findSharedLoan?_some_implies hfu)
    have hag : ∀ ℓ, Ω_n.containsLoan ℓ → L' ℓ = L ℓ := by
      intro ℓ hcon; dsimp only [L']
      cases hf : optW ℓ with
      | none => rfl
      | some w => exact False.elim ((hsh_out ℓ w (hoptW_some hf)).1 hcon)
    have hfind_out : ∀ ρ ∈ fd.retTy.allRegions, ∀ ℓ σ₀ τ₀, Val.loanShr ℓ (.sym σ₀ τ₀) ∈ A_out ρ →
        optW ℓ = some (.sym σ₀ τ₀) := by
      intro ρ hρ ℓ σ₀ τ₀ hm
      obtain ⟨id, hid⟩ := mem_zip_right_of_length_eq hlen (hret_regs ρ hρ)
      refine findSharedLoan?_As_eq_of_unique ⟨_, List.mem_map_of_mem hid, List.mem_append_right _ hm⟩ ?_
      intro B' hB' u' hu' w' hls'
      exact huq_out ℓ w' (.sym σ₀ τ₀) (hAs_shr B' hB' u' hu' ℓ w' hls')
        ⟨ρ, _, hm, by simp [Val.containsLoanShrWithVal]⟩
    obtain ⟨hty_v, hty_exp, hsym_iff, hbor_v⟩ := hout.expand_props As_list L' hfind_out (fun ρ hρ ℓ σ₀ τ₀ hm => by
      dsimp only [L']; rw [hfind_out ρ hρ ℓ σ₀ τ₀ hm]; rfl)
    refine ⟨L', rank', hag, hnb, hls_out, hbor_v, hty_v, hty_exp,
      fun σ' τ₁ τ₂ h₁ h₂ => hcs_out σ' τ₁ τ₂ ((hsym_iff σ' τ₁).mp h₁) ((hsym_iff σ' τ₂).mp h₂),
      fun σ' τ' h => hfs_out σ' τ' ((hsym_iff σ' τ').mp h),
      fun σ' τ' h => (hsym_iff σ' τ').mpr (Or.inl h), ?_⟩
    intro Γ_abs henv hsym habs hexp hAs_wt
    have hc_n := hw_n.toCore.congr_loans (rank' := rank') hag
    refine ⟨fun id v hg hb => (henv id v hg hb).trans (hc_n.env_wt id v hg hb), ?_, ?_, ?_, ?_⟩
    · rintro σ τ (⟨id, v, hg, hs⟩ | ⟨B, hB, u, hu, hs⟩)
      · exact (hsym σ τ (Or.inl ⟨id, v, hg, hs⟩)).trans (hw_n.sym_wt σ τ (Or.inl ⟨id, v, hg, hs⟩))
      · rcases List.mem_append.mp hB with hB_n | hB_As
        · exact (hsym σ τ (Or.inr ⟨B, hB_n, u, hu, hs⟩)).trans (hw_n.sym_wt σ τ (Or.inr ⟨B, hB_n, u, hu, hs⟩))
        · obtain ⟨⟨id, ρ⟩, hmem, rfl⟩ := List.mem_map.mp hB_As
          obtain ⟨_, _, hcl⟩ := (hin ρ (List.of_mem_zip hmem).2).props htyped
          rcases List.mem_append.mp hu with hu_in | hu_out
          · rw [(hcl u hu_in).1 σ τ] at hs; cases hs
          · exact hexp σ τ ((hsym_iff σ τ).mpr (Or.inr ⟨ρ, u, hu_out, hs⟩))
    · intro B hB; exact (List.mem_append.mp hB).elim
        (fun h => (habs B h).trans (hw_n.abs_wt B h)) (hAs_wt B)
    · rintro ℓ w (⟨id, v, hg, hls⟩ | ⟨B, hB, u, hu, hls⟩)
      · exact hc_n.shr_wt ℓ w (Or.inl ⟨id, v, hg, hls⟩)
      · rcases List.mem_append.mp hB with hB_n | hB_As
        · exact hc_n.shr_wt ℓ w (Or.inr ⟨B, hB_n, u, hu, hls⟩)
        · have hmem_out := hAs_shr B hB_As u hu ℓ w hls
          have hopt_eq : optW ℓ = some w := by
            cases hf : optW ℓ with
            | none =>
              have hB_none := List.findSome?_eq_none_iff.mp hf B hB_As
              have hu_none := List.findSome?_eq_none_iff.mp hB_none u hu
              have hc := Val.containsLoanShr_of_containsLoanShrWithVal hls
              rw [Val.findSharedLoan?_eq_none_iff.mp hu_none] at hc; cases hc
            | some w' => exact congrArg some (huq_out ℓ w' w (hoptW_some hf) hmem_out)
          dsimp only [L']; rw [hopt_eq]
          exact valHLLCTy_congr L L' w
    · rintro ℓ' τ' (⟨id, v, hg, hb⟩ | ⟨B, hB, u, hu, hb⟩)
      · exact hc_n.bor_wt ℓ' τ' (Or.inl ⟨id, v, hg, hb⟩)
      · rcases List.mem_append.mp hB with hB_n | hB_As
        · exact hc_n.bor_wt ℓ' τ' (Or.inr ⟨B, hB_n, u, hu, hb⟩)
        · obtain ⟨⟨id, ρ⟩, hmem, rfl⟩ := List.mem_map.mp hB_As
          rcases List.mem_append.mp hu with hu_in | hu_out
          · obtain ⟨hcon, hL_eq⟩ := (hin ρ (List.of_mem_zip hmem).2).bor_wt hw_n htyped hu_in hb
            exact (hag ℓ' hcon).trans hL_eq
          · rw [hout.not_containsBorrow ρ hu_out ℓ' τ'] at hb; cases hb

private theorem State.lookup_pushAbsList_of_not_insideAbs (Ω : State) (As : List RegionAbs) {h : Hole}
    (hna : h.insideAbs = Bool.false) : (Ω.pushAbsList As).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | step _ δ ih => simp only [Hole.insideAbs] at hna; cases δ <;> simp [State.lookup, ih hna]
  | abs _ _ => cases hna

private def foldTrivialBacksEnv : List RegionAbs → TyEnv → TyEnv
  | [], Γ => Γ
  | A :: As, Γ => foldTrivialBacksEnv As ((backVar A.absId, A.backFnTy) :: Γ)

private theorem lookup?_foldTrivialBacksEnv_of_ne (As : List RegionAbs) (Γ : TyEnv) {y : Var}
    (hne : ∀ A ∈ As, backVar A.absId ≠ y) :
    TyEnv.lookup? (foldTrivialBacksEnv As Γ) y = TyEnv.lookup? Γ y := by
  induction As generalizing Γ with
  | nil => rfl
  | cons A As ih =>
    rw [foldTrivialBacksEnv, ih _ (fun B hB => hne B (List.mem_cons_of_mem _ hB)),
      HLLC.TyEnv.lookup?_cons_ne (hne A List.mem_cons_self)]

private theorem lookup?_foldTrivialBacksEnv_mem {As : List RegionAbs} (Γ : TyEnv)
    (hnodup : (As.map RegionAbs.absId).Nodup) {A : RegionAbs} (hA : A ∈ As) :
    TyEnv.lookup? (foldTrivialBacksEnv As Γ) (backVar A.absId) = some A.backFnTy := by
  induction As generalizing Γ with
  | nil => nomatch hA
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hA with rfl | hBs
    · rw [foldTrivialBacksEnv, lookup?_foldTrivialBacksEnv_of_ne Bs _ (fun C hC hEq =>
        hnodup.1 (by rw [← backVar_inj.mp hEq]; exact List.mem_map_of_mem hC))]
      exact TyEnv.lookup?_cons_self _ _ _
    · exact ih _ hnodup.2 hBs

private theorem hasType_foldTrivialBacks {prog_hllc : HLLC.Prog} {As : List RegionAbs}
    (hloanNil : ∀ A ∈ As, A.loanMutTys = []) {Γ : TyEnv} {k : HLLC.Expr} {τ_out : HLLC.Ty}
    (hk : HasType prog_hllc (foldTrivialBacksEnv As Γ) k τ_out) :
    HasType prog_hllc Γ
      (As.foldr (fun A acc =>
        HLLC.Expr.letIn (backVar A.absId)
          (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc) k) τ_out := by
  induction As generalizing Γ with
  | nil => exact hk
  | cons A As ih =>
    have hfn : A.backFnTy = .fn .unit (mkTupleTy A.borrowMutTys) := by
      simp [RegionAbs.backFnTy, hloanNil A List.mem_cons_self, mkTupleTy]
    have hlam : HasType prog_hllc Γ
        (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) A.backFnTy := by
      rw [hfn]; exact .val (.lam (.val (defaultValOfHLLCTy_hasType _ _)))
    exact .letIn hlam (ih (fun B hB => hloanNil B (List.mem_cons_of_mem _ hB)) hk)

private theorem nodup_tmpVar0_cons_backVars {As : List RegionAbs}
    (hnodup : (As.map RegionAbs.absId).Nodup) :
    (tmpVar 0 :: As.map (fun A => backVar A.absId)).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, ?_⟩
  · rintro hm; obtain ⟨A, _, hEq⟩ := List.mem_map.mp hm; exact backVar_ne_tmpVar A.absId 0 hEq
  · induction As with
    | nil => simp
    | cons A As ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup ⊢
      refine ⟨?_, ih hnodup.2⟩
      rintro ⟨B, hB, hEq⟩
      exact hnodup.1 ⟨B, hB, backVar_inj.mp hEq⟩

private theorem mem_zip_map_pair {α β γ : Type} (xs : List α) (f : α → β) (g : α → γ)
    {a : α} (ha : a ∈ xs) : (f a, g a) ∈ (xs.map f).zip (xs.map g) := by
  induction xs with
  | nil => nomatch ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih hxs)

private theorem lookup?_foldTrivialBacksEnv_comm_cons {As : List RegionAbs}
    (hnodup : (As.map RegionAbs.absId).Nodup)
    {x : Var} (τ : HLLC.Ty) (Γ : TyEnv) (hne : ∀ A ∈ As, backVar A.absId ≠ x) (z : Var) :
    TyEnv.lookup? (foldTrivialBacksEnv As ((x, τ) :: Γ)) z =
      TyEnv.lookup? ((x, τ) :: foldTrivialBacksEnv As Γ) z := by
  by_cases hz : ∃ A ∈ As, backVar A.absId = z
  · obtain ⟨A, hA, rfl⟩ := hz
    rw [lookup?_foldTrivialBacksEnv_mem _ hnodup hA,
      HLLC.TyEnv.lookup?_cons_ne (hne A hA).symm,
      lookup?_foldTrivialBacksEnv_mem _ hnodup hA]
  · have hz' : ∀ A ∈ As, backVar A.absId ≠ z := fun A hA h => hz ⟨A, hA, h⟩
    rw [lookup?_foldTrivialBacksEnv_of_ne As _ hz']
    by_cases hxz : x == z
    · simp [TyEnv.lookup?, hxz]
    · simp [TyEnv.lookup?, hxz, lookup?_foldTrivialBacksEnv_of_ne As _ hz']

private theorem applyCallSymbolicHLLC_hasType {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω₀ Ω_n Ω_abs Ω' : State} {dest : Place} {fnName : FunName} {args : List Operand}
    {fd : FunDecl} {argVals : List Val} {As : List RegionAbs} {v_out v_p : Val}
    {h : Hole} {u : Unnamed} {k : HLLC.Expr}
    (hfd : prog.findFun? fnName = some fd)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p)
    (hupd : Ω_abs.update h v_out = some Ω')
    (hfresh : Ω' (.unnamed u) = none)
    (htys_args : Ω₀.envTypesPreserved Ω_n = Bool.true)
    (hret_regs : ∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions)
    (hret_noMut : fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.false →
      fd.retTy.hasMutBorrows = Bool.false)
    (hty_out : EqUpToRegions (stateValTy Ω_abs v_out) dest.ty)
    (hty_p : (v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) →
      eraseTySharp (stateValTy Ω_abs v_p) = eraseTySharp dest.ty)
    {Γ₀ : TyEnv} (hw₀_ex : EnvWellTyped Ω₀ Γ₀) :
    (∃ Γ_out, EnvWellTyped (Ω'.set (.unnamed u) v_p) Γ_out) ∧
    (ProgSigsMatch prog prog_hllc → ∀ {τ_out : HLLC.Ty},
      (∀ Γ_out, EnvWellTyped (Ω'.set (.unnamed u) v_p) Γ_out → HasType prog_hllc Γ_out k τ_out) →
      HasType prog_hllc Γ₀ (applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k) τ_out) := by
  subst habs
  obtain ⟨L₀, rank₀, hw₀⟩ := hw₀_ex
  have hfresh_abs : (Ω_n.pushAbsList As) (.unnamed u) = none := State.none_of_update_none hlook hupd hfresh
  have hfresh_n : Ω_n (.unnamed u) = none := hfresh_abs
  have hfresh₀ : Ω₀ (.unnamed u) = none := by
    obtain ⟨_, hbs₀, _⟩ := evalArgs_preserves_and_hasType (prog_hllc := prog_hllc) hw₀ hw₀ (.refl Ω₀) htys_args hargs
    rcases hbs₀.toRvalStep (.unnamed u) with ⟨hn, _⟩ | ⟨_, _, _, hg₁, _⟩
    · exact hn
    · rw [hfresh_n] at hg₁; cases hg₁
  let τ_vp := eraseTySharp (stateValTy (Ω_n.pushAbsList As) v_p)
  let Γ₁ : TyEnv := if v_p.isBot then Γ₀ else (anonVar u, τ_vp) :: Γ₀
  have hw₁ : EnvWellTypedWith Ω₀ Γ₁ L₀ rank₀ := by
    dsimp only [Γ₁]; cases v_p.isBot
    · exact hw₀.cons_fresh_ident (id_new := .unnamed u) hfresh₀ τ_vp
    · exact hw₀
  obtain ⟨hw_n, hbs, hargs_wt⟩ :=
    evalArgs_preserves_and_hasType (prog_hllc := prog_hllc) hw₁ hw₁ (.refl Ω₀) htys_args hargs
  obtain ⟨hnodup_As, hfresh_As, hargTys, hretTy_eq, hloanNil⟩ := InstSig.sig_props hw_n hinst
  obtain ⟨L', rank', _hag, _, hvo_nls, hvo_bor, hty_vo, hty_vexp, hcs_exp, hfs_exp, hvo_sub_exp, hmk_wt⟩ :=
    InstSig.pushAbsList_wt hw_n hinst hret_regs
  let hasMut := fd.params.any (fun (_, τ) => τ.hasMutBorrows)
  let backVars : List Var := if hasMut then As.map (fun A => backVar A.absId) else []
  let backTys : List HLLC.Ty := if hasMut then As.map RegionAbs.backFnTy else []
  let v_exp := v_out.expandShrLoans As
  let Γ₂ : TyEnv := letTupleEnv (tmpVar 0 :: backVars) (eraseTySharp fd.retTy :: backTys) 1 Γ₁
  let Γ₃ : TyEnv := v_exp.symEnv ++ Γ₂
  let Γ₃_backs : TyEnv := if hasMut then Γ₃ else foldTrivialBacksEnv As Γ₃
  have hlen_tup : (tmpVar 0 :: backVars).length = (eraseTySharp fd.retTy :: backTys).length := by
    dsimp only [backVars, backTys]; cases hasMut <;> simp
  have hnodup_tup : (tmpVar 0 :: backVars).Nodup := by
    dsimp only [backVars]; cases hasMut
    · simp
    · exact nodup_tmpVar0_cons_backVars hnodup_As
  have hne_tup_tmp : ∀ x ∈ tmpVar 0 :: backVars, ∀ d, tmpVar (1 + d) ≠ x := by
    intro x hx d
    rcases List.mem_cons.mp hx with rfl | hbv
    · intro hEq; have := tmpVar_inj.mp hEq; omega
    · dsimp only [backVars] at hbv; split at hbv
      · obtain ⟨A, _, rfl⟩ := List.mem_map.mp hbv; exact (backVar_ne_tmpVar A.absId (1 + d)).symm
      · nomatch hbv
  have hΓ₂_ne : ∀ y, y ≠ tmpVar 0 → (∀ A ∈ As, backVar A.absId ≠ y) → (∀ d, tmpVar (1 + d) ≠ y) →
      TyEnv.lookup? Γ₂ y = TyEnv.lookup? Γ₁ y := by
    intro y hne0 hneB hneT
    refine lookup?_letTupleEnv_of_ne _ _ 1 Γ₁ (fun x hx => ?_) hneT
    rcases List.mem_cons.mp hx with rfl | hbv
    · exact hne0.symm
    · dsimp only [backVars] at hbv; split at hbv
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hbv; exact hneB A hA
      · nomatch hbv
  have hcons_exp : v_exp.SymConsistentHLLC Ω_n Γ₂ :=
    ⟨fun σ τ₁ τ₂ h₁ h₂ => congrArg eraseTySharp (hcs_exp σ τ₁ τ₂ h₁ h₂),
     fun σ τ h => Or.inl (hfs_exp σ τ h)⟩
  have hΓ₃_nonSym : ∀ y, (∀ σ, symVar σ ≠ y) → y ≠ tmpVar 0 →
      (∀ A ∈ As, backVar A.absId ≠ y) → (∀ d, tmpVar (1 + d) ≠ y) →
      TyEnv.lookup? Γ₃ y = TyEnv.lookup? Γ₁ y := by
    intro y hns hne0 hneB hneT
    rw [lookup?_symEnv_append_of_ne_symVar v_exp Γ₂ (fun σ => (hns σ).symm)]
    exact hΓ₂_ne y hne0 hneB hneT
  have hΓ₃_backs_nb : ∀ y, (∀ A ∈ As, backVar A.absId ≠ y) → TyEnv.lookup? Γ₃_backs y = TyEnv.lookup? Γ₃ y := by
    intro y hnb; dsimp only [Γ₃_backs]
    cases hasMut
    · exact lookup?_foldTrivialBacksEnv_of_ne As Γ₃ hnb
    · rfl
  have hw₃_abs : EnvWellTypedWith (Ω_n.pushAbsList As) Γ₃_backs L' rank' := by
    refine hmk_wt (fun id _ _ _ => ?_) (fun σ τ hs => ?_) (fun B hB => ?_) (fun σ' τ' hs => ?_) (fun A hA => ?_)
    · have hnb : ∀ A ∈ As, backVar A.absId ≠ identToHLLC id := fun A _ => (identToHLLC_ne_backVar id A.absId).symm
      exact (hΓ₃_backs_nb _ hnb).trans (hΓ₃_nonSym _ (fun σ => (identToHLLC_ne_symVar id σ).symm)
        (identToHLLC_ne_tmpVar id 0) hnb (fun d => (identToHLLC_ne_tmpVar id (1 + d)).symm))
    · have hnb : ∀ A ∈ As, backVar A.absId ≠ symVar σ := fun A _ => (symVar_ne_backVar σ A.absId).symm
      have hnot_exp : ∀ τ_e, (symVar σ, τ_e) ∉ v_exp.symEnv := by
        intro τ_e hm
        obtain ⟨σ', τ', hEq, _, hτ'⟩ := mem_symEnv_iff.mp hm
        exact State.not_containsSymWithTy_of_freshSym (hfs_exp σ τ' (symVar_inj.mp hEq ▸ hτ')) τ hs
      exact (hΓ₃_backs_nb _ hnb).trans ((lookup?_symEnv_append_of_not_mem v_exp Γ₂ hnot_exp).trans
        (hΓ₂_ne _ (symVar_ne_tmpVar σ 0) hnb (fun d => (symVar_ne_tmpVar σ (1 + d)).symm)))
    · have hnb : ∀ A ∈ As, backVar A.absId ≠ backVar B.absId :=
        fun A hA hEq => hfresh_As A hA ⟨B, hB, (backVar_inj.mp hEq).symm⟩
      exact (hΓ₃_backs_nb _ hnb).trans (hΓ₃_nonSym _ (fun σ => symVar_ne_backVar σ B.absId)
        (backVar_ne_tmpVar B.absId 0) hnb (fun d => (backVar_ne_tmpVar B.absId (1 + d)).symm))
    · exact (hΓ₃_backs_nb _ (fun A _ => (symVar_ne_backVar σ' A.absId).symm)).trans
        (lookup?_symEnv_of_symConsistent hcons_exp hs)
    · dsimp only [Γ₃_backs]; cases hmut_eq : hasMut
      · exact lookup?_foldTrivialBacksEnv_mem Γ₃ hnodup_As hA
      · simp only [↓reduceIte]
        rw [lookup?_symEnv_append_of_ne_symVar v_exp Γ₂ (fun σ => (symVar_ne_backVar σ A.absId).symm)]
        refine lookup?_letTupleEnv_nodup 1 Γ₁ hlen_tup hnodup_tup hne_tup_tmp ?_
        dsimp only [backVars, backTys]; simp only [hmut_eq, ↓reduceIte, List.zip_cons_cons]
        exact List.mem_cons_of_mem _ (mem_zip_map_pair As (fun B => backVar B.absId) RegionAbs.backFnTy hA)
  obtain ⟨_, hna, hns, _⟩ := resolvePlace_mut_props hres
  have hrs : State.RvalStepHLLC L₀ Ω₀ (Ω_n.pushAbsList As) := hbs.toRvalStep
  have hres₀ := hrs.resolvePlace_mut_back hres
  obtain ⟨u₀, hlook₀, hstep_p⟩ := hrs.lookup_env_back hna hns hlook
  have hvp_ty : valHLLCTy L' v_p = τ_vp := (valHLLCTy_eq_stateValTy hw₃_abs v_p).symm
  have hu₀_ty : valHLLCTy L₀ u₀ = τ_vp := by
    rw [hstep_p.valHLLCTy_eq, ← hvp_ty]
    exact valHLLCTy_congr L₀ L' v_p
  have hroot_eq₃ : TyEnv.lookup? Γ₃ (progVar dest.rootVar) = TyEnv.lookup? Γ₀ (progVar dest.rootVar) := by
    rw [hΓ₃_nonSym _ (fun σ => (progVar_ne_symVar _ σ).symm) (progVar_ne_tmpVar _ 0)
      (fun A _ => (progVar_ne_backVar _ A.absId).symm) (fun d => (progVar_ne_tmpVar _ (1 + d)).symm)]
    dsimp only [Γ₁]; cases v_p.isBot
    · exact HLLC.TyEnv.lookup?_cons_ne (progVar_ne_anonVar _ u).symm
    · rfl
  have hroot_eq_b : TyEnv.lookup? Γ₃_backs (progVar dest.rootVar) = TyEnv.lookup? Γ₀ (progVar dest.rootVar) :=
    (hΓ₃_backs_nb _ (fun A _ => (progVar_ne_backVar _ A.absId).symm)).trans hroot_eq₃
  have hvp_wt_b : v_p.isBot = Bool.false → TyEnv.lookup? Γ₃_backs (anonVar u) = some (valHLLCTy L' v_p) := by
    intro hnb_vp
    rw [hΓ₃_backs_nb _ (fun A _ => (anonVar_ne_backVar u A.absId).symm),
      hΓ₃_nonSym _ (fun σ => (anonVar_ne_symVar u σ).symm) (anonVar_ne_tmpVar u 0)
        (fun A _ => (anonVar_ne_backVar u A.absId).symm) (fun d => (anonVar_ne_tmpVar u (1 + d)).symm),
      hvp_ty]
    simp [Γ₁, hnb_vp]
  have hv_sym_b : ∀ σ τ, v_out.containsSymWithTy σ τ = Bool.true →
      TyEnv.lookup? Γ₃_backs (symVar σ) = some (eraseTySharp τ) := fun σ τ hs =>
    (hΓ₃_backs_nb _ (fun A _ => (symVar_ne_backVar σ A.absId).symm)).trans
      (lookup?_symEnv_of_symConsistent hcons_exp (hvo_sub_exp σ τ hs))
  have htmp0_₂ : TyEnv.lookup? Γ₂ (tmpVar 0) = some (eraseTySharp fd.retTy) :=
    lookup?_letTupleEnv_nodup 1 Γ₁ hlen_tup hnodup_tup hne_tup_tmp (List.mem_cons_self ..)
  have htmp0_₃ : TyEnv.lookup? Γ₃ (tmpVar 0) = some (valHLLCTy L' v_out) := by
    rw [lookup?_symEnv_append_of_ne_symVar v_exp Γ₂ (fun σ => (symVar_ne_tmpVar σ 0).symm), hty_vo]
    exact htmp0_₂
  obtain ⟨v_root, hget_root, hcases_upd⟩ :=
    translatePlaceUpdate_hasType (prog_hllc := prog_hllc) hw₀ hroot_eq₃ hres₀ hlook₀
  have ⟨τ_root, he_upd, hw_final_b⟩ :
      ∃ τ_root, HasType prog_hllc Γ₃ (translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))) τ_root ∧
        EnvWellTypedWith (Ω'.set (.unnamed u) v_p) ((progVar dest.rootVar, τ_root) :: Γ₃_backs) L' rank' := by
    rcases hcases_upd with ⟨_, _, hh_eq, _, hupd_id⟩ | ⟨hne_all, hvr_nb, hupd_wt⟩
    · refine ⟨valHLLCTy L' v_out, by rw [hupd_id]; exact .var htmp0_₃, ?_⟩
      exact hw₃_abs.of_overwrite_and_save hres hlook hupd hfresh hv_sym_b
        (fun ℓ w hls => by rw [hvo_nls] at hls; cases hls) hvo_bor hvp_wt_b (Or.inl ⟨hh_eq, rfl⟩)
    · have hv_ty_eq : valHLLCTy L' v_out = τ_vp :=
        ((valHLLCTy_eq_stateValTy hw₃_abs v_out).symm.trans (eraseTySharp_eq_of_eqUpToRegions hty_out)).trans
          (hty_p (Or.inr hne_all)).symm
      refine ⟨valHLLCTy L₀ v_root,
        hupd_wt _ (.var (htmp0_₃.trans (congrArg some (hv_ty_eq.trans hu₀_ty.symm)))), ?_⟩
      exact hw₃_abs.of_overwrite_and_save hres hlook hupd hfresh hv_sym_b
        (fun ℓ w hls => by rw [hvo_nls] at hls; cases hls) hvo_bor hvp_wt_b
        (Or.inr ⟨hne_all, hv_ty_eq.trans hvp_ty.symm,
          hroot_eq_b.trans (hw₀.env_wt (.var dest.rootVar) v_root hget_root hvr_nb)⟩)
  refine ⟨⟨_, L', rank', hw_final_b⟩, ?_⟩
  intro hsig τ_out hk
  obtain ⟨fd_hllc, hfind_hllc, hparams_eq, hret_eq⟩ := hsig fnName fd hfd
  let k_backs_e : HLLC.Expr :=
    if hasMut then k
    else As.foldr (fun A acc =>
      HLLC.Expr.letIn (backVar A.absId)
        (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc) k
  have hk_backs : HasType prog_hllc ((progVar dest.rootVar, τ_root) :: Γ₃) k_backs_e τ_out := by
    dsimp only [k_backs_e]
    cases hmut_eq : hasMut
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine hasType_foldTrivialBacks (hloanNil hret_noMut hmut_eq) (hk _ ⟨L', rank', hw_final_b.weaken ?_⟩)
      intro z τ_z hz
      rw [lookup?_foldTrivialBacksEnv_comm_cons hnodup_As τ_root Γ₃
        (fun A _ => (progVar_ne_backVar _ A.absId).symm) z]
      simpa [Γ₃_backs, hmut_eq] using hz
    · simpa [Γ₃_backs, hmut_eq] using hk _ ⟨L', rank', hw_final_b⟩
  let k_upd_e : HLLC.Expr := bindValSyms v_exp (.var (tmpVar 0))
    (.letIn (progVar dest.rootVar) (translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))) k_backs_e)
  have hk_upd : HasType prog_hllc Γ₂ k_upd_e τ_out := by
    refine hasType_bindValSyms_subenv (L := L') (fun Δ hΔ => .var ?_) (.letIn he_upd hk_backs)
    rw [lookup?_append_of_forall_ne (fun p hp => by
      obtain ⟨σ, hσ⟩ := mem_symEnv_is_symVar (hΔ p hp); rw [hσ]; exact symVar_ne_tmpVar σ 0), hty_vexp]
    exact htmp0_₂
  have hcall_wt : HasType prog_hllc Γ₁ (HLLC.Expr.call fnName (args.map (translateOperand Ω₀)))
      (mkTupleTy (eraseTySharp fd.retTy :: backTys)) := by
    rw [← hretTy_eq, ← hret_eq]
    refine .call hfind_hllc ?_
    rw [hparams_eq, ← hargTys]; exact hargs_wt
  have hk_call : HasType prog_hllc Γ₁
      (buildCallExpr Ω₀ (tmpVar 0) fnName args backVars k_upd_e) τ_out :=
    hasType_letTuple 1 hlen_tup (fun x hx d => (hne_tup_tmp x hx d).symm) hcall_wt hk_upd
  unfold applyCallSymbolicHLLC
  cases hbot : v_p.isBot
  · dsimp only [Γ₁] at hk_call; rw [hbot] at hk_call
    simp only [Bool.false_eq_true, ↓reduceIte] at hk_call ⊢
    have he_pl : HasType prog_hllc Γ₀ (translatePlace Ω₀ dest) τ_vp := by
      rw [← hu₀_ty]
      exact translatePlace_hasType hw₀ hres₀ hlook₀ (Or.inl (hstep_p.isBot_false hbot))
    exact .letIn he_pl hk_call
  · dsimp only [Γ₁] at hk_call; rw [hbot] at hk_call
    simpa using hk_call

private theorem containsSymWithTy_of_stripLoans_eq_sym {v : Val} {σ : SymId} {τ_s : Ty}
    (hsym : v.stripLoans = .sym σ τ_s) :
    v.containsSymWithTy σ τ_s = Bool.true ∧ v.isBot = Bool.false := by
  induction v with
  | sym σ' τ' =>
    simp only [Val.stripLoans, Val.sym.injEq] at hsym
    rcases hsym with ⟨rfl, rfl⟩
    exact ⟨by simp [Val.containsSymWithTy], rfl⟩
  | loanShr _ _ ih => exact ⟨(ih hsym).1, rfl⟩
  | _ => simp [Val.stripLoans] at hsym

private theorem ifSymbolic_wt_and_cond {prog_hllc : HLLC.Prog}
    {Ω Ω' : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank) {op : Operand} {v : Val} {σ : SymId}
    (hcond : EvalOp .llbcSharp Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
    (htys : Ω.envTypesPreserved Ω' = Bool.true) :
    EnvWellTypedWith (Ω'.substSym σ .true) Γ L rank ∧
    EnvWellTypedWith (Ω'.substSym σ .false) Γ L rank ∧
    HasType prog_hllc Γ (translateOperand Ω op) .bool := by
  obtain ⟨hw', _, hcons, hty_op⟩ :=
    evalOp_preserves_and_hasType (prog_hllc := prog_hllc) hw hw (.refl Ω) (.refl Ω') htys hcond
  have hsym_v := (containsSymWithTy_of_stripLoans_eq_sym hsym).1
  have hσ_ty : ∀ τ', Ω'.containsSymWithTy σ τ' → eraseTySharp .bool = eraseTySharp τ' := by
    intro τ' hcon
    rcases hcons.2 σ .bool hsym_v with hfr | hlk
    · exact False.elim (State.not_containsSymWithTy_of_freshSym hfr τ' hcon)
    · exact Option.some.inj (hlk.symm.trans (hw'.sym_wt σ τ' hcon))
  have hcond_ty : HasType prog_hllc Γ (translateOperand Ω op) .bool := by
    have h := hty_op Γ hw
    rwa [← valHLLCTy_stripLoans L v, hsym] at h
  exact ⟨hw'.of_substSym rfl (fun _ _ hs => by simp [Val.containsSymWithTy] at hs) hσ_ty,
    hw'.of_substSym rfl (fun _ _ hs => by simp [Val.containsSymWithTy] at hs) hσ_ty,
    hcond_ty⟩

private theorem matchSymbolic_wt_and_scrut {prog_hllc : HLLC.Prog}
    {Ω : State} {Γ : TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank) {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hread : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) :
    EnvWellTypedWith (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)) ((symVar σ₀, eraseTySharp τ₀) :: Γ) L rank ∧
    EnvWellTypedWith (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)) ((symVar σ₁, eraseTySharp τ₁) :: Γ) L rank ∧
    HasType prog_hllc Γ (translatePlace Ω p) (.sum (eraseTySharp τ₀) (eraseTySharp τ₁)) := by
  cases hread with
  | mk hres hlook _ =>
    obtain ⟨hsym_v, hv_nb⟩ := containsSymWithTy_of_stripLoans_eq_sym hsym
    have hlk_σ := hw.sym_wt σ (.sum τ₀ τ₁) (State.containsSymWithTy_of_lookup hlook hsym_v)
    have hσ_ty : ∀ τ', Ω.containsSymWithTy σ τ' → eraseTySharp (.sum τ₀ τ₁) = eraseTySharp τ' :=
      fun τ' hcon => Option.some.inj (hlk_σ.symm.trans (hw.sym_wt σ τ' hcon))
    have hpl : HasType prog_hllc Γ (translatePlace Ω p) (.sum (eraseTySharp τ₀) (eraseTySharp τ₁)) := by
      have h := translatePlace_hasType (prog_hllc := prog_hllc) hw hres hlook (Or.inl hv_nb)
      rwa [← valHLLCTy_stripLoans L v, hsym] at h
    refine ⟨(hw.cons_fresh_sym hfresh₀ (eraseTySharp τ₀)).of_substSym rfl (fun σ' τ' hs => ?_) hσ_ty,
      (hw.cons_fresh_sym hfresh₁ (eraseTySharp τ₁)).of_substSym rfl (fun σ' τ' hs => ?_) hσ_ty, hpl⟩
    · simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs
      rcases hs with ⟨rfl, rfl⟩; exact TyEnv.lookup?_cons_self _ _ _
    · simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs
      rcases hs with ⟨rfl, rfl⟩; exact TyEnv.lookup?_cons_self _ _ _

mutual

theorem symEvalStmtHLLC_preserves_envWellTyped {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (heval : SymEvalStmtHLLC prog prog_hllc Ω s S K e) (hw : ∃ Γ, EnvWellTyped Ω Γ) :
    ∀ r Ω', (r, Ω') ∈ S → ∃ Γ', EnvWellTyped Ω' Γ' :=
  match heval with
  | .reorg hreorg heval₁ =>
    symEvalStmtHLLC_preserves_envWellTyped heval₁ (reorgHLLC_preserves_envWellTyped hreorg hw)
  | .skip _ _ | .output _ _ | .ret _ _ | .panic _ _ | .brk _ _ _ | .cont _ _ _ => by
    rintro _ _ hmem; simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact hw
  | .seq heval₀ hcont =>
    symEvalContHLLC_preserves_envWellTyped hcont (symEvalStmtHLLC_preserves_envWellTyped heval₀ hw)
  | .ifTrue hcond heval₁ htys | .ifFalse hcond heval₁ htys => by
    obtain ⟨Γ, L, rank, hw₀⟩ := hw
    obtain ⟨hw', _, _, _⟩ :=
      evalOp_preserves_and_hasType (prog_hllc := prog_hllc) hw₀ hw₀ (.refl _) (.refl _) htys hcond
    exact symEvalStmtHLLC_preserves_envWellTyped heval₁ ⟨Γ, L, rank, hw'⟩
  | .ifSymbolic hcond hsym heval₀ heval₁ htys => by
    obtain ⟨Γ, L, rank, hw₀⟩ := hw
    obtain ⟨hw_t, hw_f, _⟩ := ifSymbolic_wt_and_cond (prog_hllc := prog_hllc) hw₀ hcond hsym htys
    rintro r Ω' hmem; rw [List.mem_append] at hmem; rcases hmem with hm₀ | hm₁
    · exact symEvalStmtHLLC_preserves_envWellTyped heval₀ ⟨Γ, L, rank, hw_t⟩ r Ω' hm₀
    · exact symEvalStmtHLLC_preserves_envWellTyped heval₁ ⟨Γ, L, rank, hw_f⟩ r Ω' hm₁
  | .matchSum _ _ heval₁ => symEvalStmtHLLC_preserves_envWellTyped heval₁ hw
  | .matchSymbolic hread hsym hf₀ hf₁ heval₀ heval₁ => by
    obtain ⟨Γ, L, rank, hw₀⟩ := hw
    obtain ⟨hw_l, hw_r, _⟩ := matchSymbolic_wt_and_scrut (prog_hllc := prog_hllc) hw₀ hread hsym hf₀ hf₁
    rintro r Ω' hmem; rw [List.mem_append] at hmem; rcases hmem with hm₀ | hm₁
    · exact symEvalStmtHLLC_preserves_envWellTyped heval₀ ⟨_, L, rank, hw_l⟩ r Ω' hm₀
    · exact symEvalStmtHLLC_preserves_envWellTyped heval₁ ⟨_, L, rank, hw_r⟩ r Ω' hm₁
  | .assign hrv hres hlook _ hupd hfresh _ _ htys_rv hty_v hty_p _ => by
    obtain ⟨Γ, hw₀⟩ := hw
    rintro _ _ hmem; simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    exact (applyAssignHLLC_hasType (prog_hllc := prog_hllc) (k := .panic)
      hrv hres hlook hupd hfresh htys_rv hty_v hty_p hw₀).1
  | .loop hbody hcont =>
    symEvalLoopContHLLC_preserves_envWellTyped hcont (symEvalStmtHLLC_preserves_envWellTyped hbody hw)
  | .callSymbolic hfd hargs hinst habs hres hlook _ hupd hfresh _ _ htys_args hret_regs hret_noMut hty_out hty_p _ => by
    obtain ⟨Γ, hw₀⟩ := hw
    rintro _ _ hmem; simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    exact (applyCallSymbolicHLLC_hasType (prog_hllc := prog_hllc) (k := .panic)
      hfd hargs hinst habs hres hlook hupd hfresh htys_args hret_regs hret_noMut hty_out hty_p hw₀).1
  | .join heval₀ _ _ _ hback => by
    have ih := symEvalStmtHLLC_preserves_envWellTyped heval₀ hw
    rintro r Ω₁ hmem; obtain ⟨Ω₀', _, _, hm₀, hrel⟩ := hback r Ω₁ hmem
    exact stateRelHLLC_preserves_envWellTyped hrel (ih r Ω₀' hm₀)
  | .loopFixpoint hinit hbody _ _ hexit hcont => by
    have hw_body := symEvalStmtHLLC_preserves_envWellTyped hbody
      (stateRelHLLC_preserves_envWellTyped hinit hw)
    exact symEvalLoopContHLLC_preserves_envWellTyped hcont (fun r Ω' hm => hw_body r Ω' (hexit r Ω' hm))
  | .postReorg heval₀ _ _ _ hback => by
    have ih := symEvalStmtHLLC_preserves_envWellTyped heval₀ hw
    rintro r Ω₁ hmem; obtain ⟨Ω₀', _, _, hm₀, hrg⟩ := hback r Ω₁ hmem
    exact reorgHLLC_preserves_envWellTyped hrg (ih r Ω₀' hm₀)

theorem symEvalContHLLC_preserves_envWellTyped {prog : Prog} {prog_hllc : HLLC.Prog}
    {S₀ S : List (Outcome × State)} {s₁ : Stmt} {K K₀ : List HLLC.Expr}
    (hcont : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀)
    (hw₀ : ∀ r Ω', (r, Ω') ∈ S₀ → ∃ Γ', EnvWellTyped Ω' Γ') :
    ∀ r Ω', (r, Ω') ∈ S → ∃ Γ', EnvWellTyped Ω' Γ' :=
  match hcont with
  | .nil _ => by rintro _ _ ⟨⟩
  | .consUnit heval₁ hrest => by
    rintro r Ω' hmem; rw [List.mem_append] at hmem; rcases hmem with hm₁ | hm_rest
    · exact symEvalStmtHLLC_preserves_envWellTyped heval₁ (hw₀ .unit _ (.head _)) r Ω' hm₁
    · exact symEvalContHLLC_preserves_envWellTyped hrest (fun r' Ω'' hm => hw₀ r' Ω'' (.tail _ hm)) r Ω' hm_rest
  | .consNonUnit _ hrest => by
    rintro r Ω' hmem; rw [List.mem_cons] at hmem; rcases hmem with hhd | hm_rest
    · simp only [Prod.mk.injEq] at hhd; rcases hhd with ⟨rfl, rfl⟩; exact hw₀ _ _ (.head _)
    · exact symEvalContHLLC_preserves_envWellTyped hrest (fun r' Ω'' hm => hw₀ r' Ω'' (.tail _ hm)) r Ω' hm_rest

theorem symEvalLoopContHLLC_preserves_envWellTyped {prog : Prog} {prog_hllc : HLLC.Prog}
    {S_exit S : List (Outcome × State)} {s : Stmt} {K K_exit : List HLLC.Expr}
    (hcont : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit)
    (hw₀ : ∀ r Ω', (r, Ω') ∈ S_exit → ∃ Γ', EnvWellTyped Ω' Γ') :
    ∀ r Ω', (r, Ω') ∈ S → ∃ Γ', EnvWellTyped Ω' Γ' :=
  match hcont with
  | .nil _ => by rintro _ _ ⟨⟩
  | .consBreakInner hrest | .consBreakOuter hrest | .consContinueOuter hrest
  | .consPanic hrest | .consReturn hrest => by
    rintro r Ω' hmem; rw [List.mem_cons] at hmem; rcases hmem with hhd | hm_rest
    · simp only [Prod.mk.injEq] at hhd; rcases hhd with ⟨_, rfl⟩; exact hw₀ _ _ (.head _)
    · exact symEvalLoopContHLLC_preserves_envWellTyped hrest (fun r' Ω'' hm => hw₀ r' Ω'' (.tail _ hm)) r Ω' hm_rest
  | .consContinueInner hloop hrest => by
    rintro r Ω' hmem; rw [List.mem_append] at hmem; rcases hmem with hml | hm_rest
    · exact symEvalStmtHLLC_preserves_envWellTyped hloop (hw₀ (.cont 0) _ (.head _)) r Ω' hml
    · exact symEvalLoopContHLLC_preserves_envWellTyped hrest (fun r' Ω'' hm => hw₀ r' Ω'' (.tail _ hm)) r Ω' hm_rest

end

open scoped Classical in
private noncomputable def stateAccVarTy (Ω : State) (x : Var) : HLLC.Ty :=
  if h : ∃ Γ, EnvWellTyped Ω Γ then (TyEnv.lookup? (Classical.choose h) x).getD .unit else .unit

private noncomputable def stateAccTys (Ω : State) : List HLLC.Ty :=
  Ω.loopAccVars.map (stateAccVarTy Ω)

private theorem loopAccVars_ne_tmpVar (Ω : State) :
    ∀ x ∈ Ω.loopAccVars, ∀ idx, x ≠ tmpVar idx := by
  intro x hx idx
  simp only [State.loopAccVars, List.mem_append, List.mem_filterMap, List.mem_map] at hx
  rcases hx with (⟨⟨id, v⟩, _, hif⟩ | ⟨σ, _, rfl⟩) | ⟨A, _, rfl⟩
  · split at hif <;> simp only [Option.some.injEq, reduceCtorEq] at hif
    subst hif; exact identToHLLC_ne_tmpVar id idx
  · exact symVar_ne_tmpVar σ idx
  · exact backVar_ne_tmpVar A.absId idx

private theorem accTupleExpr_hasType {prog_hllc : HLLC.Prog} {Ω : State} {Γ : TyEnv}
    (hw_ex : EnvWellTyped Ω Γ) :
    HasType prog_hllc Γ (accTupleExpr Ω.loopAccVars) (mkTupleTy (stateAccTys Ω)) := by
  have hex : ∃ Γ', EnvWellTyped Ω Γ' := ⟨Γ, hw_ex⟩
  obtain ⟨L_w, _, hw_w⟩ := Classical.choose_spec hex
  obtain ⟨L, _, hw⟩ := hw_ex
  refine hasType_mkTupleExpr (argsHaveType_of_forall Ω.loopAccVars HLLC.Expr.var (stateAccVarTy Ω) ?_)
  intro x hx; apply HasType.var
  simp only [stateAccVarTy, dite_eq_left_of_eq_true (eq_true hex)]
  simp only [State.loopAccVars, List.mem_append, List.mem_filterMap, List.mem_map] at hx
  rcases hx with (⟨⟨id, v⟩, hpair, hif⟩ | ⟨σ, hσ, rfl⟩) | ⟨A, hA, rfl⟩
  · cases hbot : v.isBot <;> simp only [hbot, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, reduceCtorEq] at hif
    subst hif
    have hget : Ω id = some v :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hpair
    rw [hw_w.env_wt id v hget hbot, Option.getD_some,
        ← valHLLCTy_eq_stateValTy hw_w v, valHLLCTy_eq_stateValTy hw v]
    exact hw.env_wt id v hget hbot
  · obtain ⟨τ, hcon⟩ := State.exists_containsSymWithTy_of_containsSym (State.containsSym_iff_mem_allSyms.mpr hσ)
    rw [hw_w.sym_wt σ τ hcon, Option.getD_some]
    exact hw.sym_wt σ τ hcon
  · rw [hw_w.abs_wt A hA, Option.getD_some]
    exact hw.abs_wt A hA

private theorem envWellTyped_letTupleEnv_loopAccVars {Ω : State} (hex : ∃ Γ, EnvWellTyped Ω Γ)
    (Γ_outer : TyEnv) :
    EnvWellTyped Ω (letTupleEnv Ω.loopAccVars (stateAccTys Ω) 1 Γ_outer) := by
  obtain ⟨L_w, rank_w, hw_w⟩ := Classical.choose_spec hex
  have hlk_mem : ∀ {x : Var}, x ∈ Ω.loopAccVars →
      TyEnv.lookup? (letTupleEnv Ω.loopAccVars (stateAccTys Ω) 1 Γ_outer) x = some (stateAccVarTy Ω x) :=
    fun hx => lookup?_letTupleEnv_map Ω.loopAccVars (stateAccVarTy Ω) 1 Γ_outer
      (fun y hy d => (loopAccVars_ne_tmpVar Ω y hy (1 + d)).symm) hx
  refine ⟨L_w, rank_w, {
    env_wt := fun id v hget hbot => ?_
    sym_wt := fun σ τ hcon => ?_
    abs_wt := fun A hA => ?_
    shr_wt := hw_w.shr_wt
    bor_wt := hw_w.bor_wt
  }⟩
  · have hmem : identToHLLC id ∈ Ω.loopAccVars := by
      simp only [State.loopAccVars, List.mem_append, List.mem_filterMap]
      exact Or.inl (Or.inl ⟨(id, v),
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget,
        by simp [hbot]⟩)
    rw [hlk_mem hmem]; simp [stateAccVarTy, dite_eq_left_of_eq_true (eq_true hex), hw_w.env_wt id v hget hbot]
  · have hcon_sym : Ω.containsSym σ := by
      rcases hcon with ⟨id, v, hg, hs⟩ | ⟨A, hA, v, hv, hs⟩
      · exact Or.inl ⟨id, v, hg, Val.containsSym_of_containsSymWithTy hs⟩
      · refine Or.inr ⟨A, hA, ?_⟩
        simp only [RegionAbs.containsSym, List.any_eq_true]
        exact ⟨v, hv, Val.containsSym_of_containsSymWithTy hs⟩
    have hmem : symVar σ ∈ Ω.loopAccVars := by
      simp only [State.loopAccVars, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨σ, State.containsSym_iff_mem_allSyms.mp hcon_sym, rfl⟩)
    rw [hlk_mem hmem]; simp [stateAccVarTy, dite_eq_left_of_eq_true (eq_true hex), hw_w.sym_wt σ τ hcon]
  · have hmem : backVar A.absId ∈ Ω.loopAccVars := by
      simp only [State.loopAccVars, List.mem_append, List.mem_map]
      exact Or.inr ⟨A, hA, rfl⟩
    rw [hlk_mem hmem]; simp [stateAccVarTy, dite_eq_left_of_eq_true (eq_true hex), hw_w.abs_wt A hA]

private def exitSumTy : List HLLC.Ty → HLLC.Ty
  | [] => .unit
  | [τ] => τ
  | τ :: τs => .sum τ (exitSumTy τs)

private theorem sumInj_hasType {prog_hllc : HLLC.Prog} {Γ : TyEnv} {e : HLLC.Expr}
    {τs : List HLLC.Ty} {j : Nat} (hj : j < τs.length)
    (he : HasType prog_hllc Γ e (τs[j]'hj)) :
    HasType prog_hllc Γ (sumInj j τs.length e) (exitSumTy τs) := by
  induction τs generalizing j with
  | nil => cases hj
  | cons τ rest ih =>
    cases rest with
    | nil =>
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0; simpa [sumInj, exitSumTy] using he
    | cons τ₂ rest' =>
      have hlen : ¬ ((τ :: τ₂ :: rest').length ≤ 1) := by simp
      cases j with
      | zero =>
        simp only [sumInj, hlen, ↓reduceIte, exitSumTy]; exact .inl he
      | succ j' =>
        simp only [sumInj, hlen, ↓reduceIte, exitSumTy]
        have hsub : (τ :: τ₂ :: rest').length - 1 = (τ₂ :: rest').length := by simp
        rw [hsub]
        exact .inr (ih (by simp at hj ⊢; omega) he)

private theorem bindExitVars_ne_nil (vl : List (List Var)) (k : HLLC.Expr) (ks : List HLLC.Expr) (d : Nat) :
    ∃ hd tl, bindExitVars vl (k :: ks) d = hd :: tl := by
  cases ks <;> exact ⟨_, _, rfl⟩

private theorem matchExit_bindExitVars_hasType {prog_hllc : HLLC.Prog} {τ_out : HLLC.Ty}
    {varsList : List (List Var)} {K : List HLLC.Expr} {τs : List HLLC.Ty}
    (hlen_v : varsList.length = K.length) (hlen_τ : τs.length = K.length)
    (hbranch : ∀ (j : Nat) (hj : j < K.length) (Γ_outer : TyEnv) (e_scrut : HLLC.Expr),
      HasType prog_hllc Γ_outer e_scrut (τs[j]'(by omega)) →
      HasType prog_hllc Γ_outer (letTuple (varsList[j]'(by omega)) e_scrut (K[j]'hj) 1) τ_out)
    (d : Nat) {Γ : TyEnv} (hscrut : TyEnv.lookup? Γ (exitScrutVar d) = some (exitSumTy τs)) :
    HasType prog_hllc Γ (matchExit (.var (exitScrutVar d)) (bindExitVars varsList K d) d) τ_out := by
  induction K generalizing varsList τs d Γ with
  | nil => exact .panic
  | cons k rest ih =>
    cases varsList with
    | nil => simp at hlen_v
    | cons vars vs =>
      cases τs with
      | nil => simp at hlen_τ
      | cons τ ts =>
        cases rest with
        | nil =>
          cases vs <;> cases ts <;> try (simp at hlen_v hlen_τ)
          exact hbranch 0 (by simp) Γ _ (.var hscrut)
        | cons k₂ ks =>
          cases vs with
          | nil => simp at hlen_v
          | cons vars₂ vs' =>
            cases ts with
            | nil => simp at hlen_τ
            | cons τ₂ ts' =>
              have hbe : bindExitVars (vars :: vars₂ :: vs') (k :: k₂ :: ks) d =
                  (letTuple vars (.var (tmpVar (100 + 2 * d))) k 1) ::
                  bindExitVars (vars₂ :: vs') (k₂ :: ks) (d + 1) := rfl
              obtain ⟨hd_r, tl_r, hne⟩ := bindExitVars_ne_nil (vars₂ :: vs') k₂ ks (d + 1)
              rw [hbe, hne]
              dsimp only [matchExit]
              rw [← hne]
              refine .matchSum (.var hscrut)
                (hbranch 0 (by simp) _ _ (.var (TyEnv.lookup?_cons_self _ _ _))) ?_
              exact ih (by simpa using hlen_v) (by simpa using hlen_τ)
                (fun j hj Γ' e' he => hbranch (j + 1) (Nat.succ_lt_succ hj) Γ' e' he)
                (d + 1) (TyEnv.lookup?_cons_self _ _ _)

private theorem buildLoopExpr_hasType {prog_hllc : HLLC.Prog} {Ω_inv : State}
    {S_exit : List (Outcome × State)} {e_body : HLLC.Expr} {K_exit : List HLLC.Expr} {τ_out : HLLC.Ty}
    (hlen_exit : S_exit.length = K_exit.length)
    (hw_exit : ∀ (j : Nat) (hj : j < S_exit.length), ∃ Γ_j, EnvWellTyped (S_exit[j]'hj).2 Γ_j)
    (he_body : ∀ Γ_b, EnvWellTyped Ω_inv Γ_b →
      HasType prog_hllc Γ_b e_body
        (.sum (mkTupleTy (stateAccTys Ω_inv))
              (exitSumTy (S_exit.map (fun p => mkTupleTy (stateAccTys p.2))))))
    (hK_exit : ∀ (j : Nat) (hj : j < S_exit.length), ∀ Γ_j,
      EnvWellTyped (S_exit[j]'hj).2 Γ_j → HasType prog_hllc Γ_j (K_exit[j]'(by omega)) τ_out)
    {Γ_inv : TyEnv} (hw_inv : EnvWellTyped Ω_inv Γ_inv) :
    HasType prog_hllc Γ_inv
      (buildLoopExpr Ω_inv.loopAccVars (S_exit.map (fun p => p.2.loopAccVars)) e_body K_exit) τ_out := by
  have hloop : HasType prog_hllc Γ_inv
      (.loop (accTupleExpr Ω_inv.loopAccVars) (tmpVar 0)
        (letTuple Ω_inv.loopAccVars (.var (tmpVar 0)) e_body 1))
      (exitSumTy (S_exit.map (fun p => mkTupleTy (stateAccTys p.2)))) :=
    .loop (accTupleExpr_hasType hw_inv)
      (hasType_letTuple 1 (by simp [stateAccTys])
        (fun x hx d => loopAccVars_ne_tmpVar Ω_inv x hx (1 + d))
        (.var (TyEnv.lookup?_cons_self _ _ _))
        (he_body _ (envWellTyped_letTupleEnv_loopAccVars ⟨Γ_inv, hw_inv⟩ _)))
  refine .letIn hloop (matchExit_bindExitVars_hasType (by simp [hlen_exit]) (by simp [hlen_exit])
    (fun j hj Γ_o e_sc he_scrut => ?_) 0 (TyEnv.lookup?_cons_self _ _ _))
  have hj_s : j < S_exit.length := by omega
  simpa only [List.getElem_map] using
    hasType_letTuple 1 (by simp [stateAccTys])
      (fun x hx d => loopAccVars_ne_tmpVar (S_exit[j]'hj_s).2 x hx (1 + d))
      (by simpa only [List.getElem_map] using he_scrut)
      (hK_exit j hj_s _ (envWellTyped_letTupleEnv_loopAccVars (hw_exit j hj_s) Γ_o))

/-- Pointwise continuation typing predicate pairing post-states `S` with HLLC continuations `K`. -/
def ContsWellTyped (prog_hllc : HLLC.Prog) (S : List (Outcome × State))
    (K : List HLLC.Expr) (τ_out : HLLC.Ty) : Prop :=
  ∀ (i : Nat) (hi : i < S.length) (hiK : i < K.length), ∀ Γ_i,
    EnvWellTyped (S[i]'hi).2 Γ_i → HasType prog_hllc Γ_i (K[i]'hiK) τ_out

private theorem ContsWellTyped.head {prog_hllc : HLLC.Prog} {r : Outcome} {Ω : State}
    {S : List (Outcome × State)} {k : HLLC.Expr} {K : List HLLC.Expr} {τ_out : HLLC.Ty}
    (h : ContsWellTyped prog_hllc ((r, Ω) :: S) (k :: K) τ_out) :
    ∀ Γ, EnvWellTyped Ω Γ → HasType prog_hllc Γ k τ_out :=
  h 0 (by simp) (by simp)

private theorem ContsWellTyped.tail {prog_hllc : HLLC.Prog} {r : Outcome} {Ω : State}
    {S : List (Outcome × State)} {k : HLLC.Expr} {K : List HLLC.Expr} {τ_out : HLLC.Ty}
    (h : ContsWellTyped prog_hllc ((r, Ω) :: S) (k :: K) τ_out) :
    ContsWellTyped prog_hllc S K τ_out :=
  fun i hi hiK => h (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hiK)

private theorem ContsWellTyped.cons {prog_hllc : HLLC.Prog} {r : Outcome} {Ω : State}
    {S : List (Outcome × State)} {k : HLLC.Expr} {K : List HLLC.Expr} {τ_out : HLLC.Ty}
    (hhd : ∀ Γ, EnvWellTyped Ω Γ → HasType prog_hllc Γ k τ_out)
    (htl : ContsWellTyped prog_hllc S K τ_out) :
    ContsWellTyped prog_hllc ((r, Ω) :: S) (k :: K) τ_out := by
  intro i hi hiK
  cases i with
  | zero => exact hhd
  | succ i' => exact htl i' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hiK)

private theorem ContsWellTyped.append_left {prog_hllc : HLLC.Prog}
    {S₀ S₁ : List (Outcome × State)} {K₀ K₁ : List HLLC.Expr} {τ_out : HLLC.Ty}
    (h : ContsWellTyped prog_hllc (S₀ ++ S₁) (K₀ ++ K₁) τ_out) :
    ContsWellTyped prog_hllc S₀ K₀ τ_out := by
  intro i hi hiK Γ_i hw_i
  have h0 := h i (by simp; omega) (by simp; omega) Γ_i
    (by simpa [List.getElem_append_left hi] using hw_i)
  simpa [List.getElem_append_left hiK] using h0

private theorem ContsWellTyped.append_right {prog_hllc : HLLC.Prog}
    {S₀ S₁ : List (Outcome × State)} {K₀ K₁ : List HLLC.Expr} {τ_out : HLLC.Ty}
    (h : ContsWellTyped prog_hllc (S₀ ++ S₁) (K₀ ++ K₁) τ_out)
    (hlen₀ : S₀.length = K₀.length) :
    ContsWellTyped prog_hllc S₁ K₁ τ_out := by
  intro i hi hiK Γ_i hw_i
  have hS : (S₀ ++ S₁)[S₀.length + i]'(by simp; omega) = S₁[i]'hi := by
    rw [List.getElem_append_right (by omega)]; simp
  have hK : (K₀ ++ K₁)[S₀.length + i]'(by simp [hlen₀]; omega) = K₁[i]'hiK := by
    rw [List.getElem_append_right (by omega)]; simp [hlen₀]
  have h0 := h (S₀.length + i) (by simp; omega) (by simp [hlen₀]; omega) Γ_i (by rwa [hS])
  rwa [hK] at h0

mutual

theorem symEvalStmtHLLC_hasType {prog : Prog} {prog_hllc : HLLC.Prog}
    (hsig : ProgSigsMatch prog prog_hllc)
    {Ω : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr}
    {e : HLLC.Expr} {τ_out : HLLC.Ty}
    (heval : SymEvalStmtHLLC prog prog_hllc Ω s S K e)
    (hK : ContsWellTyped prog_hllc S K τ_out)
    {Γ : TyEnv} (hw : EnvWellTyped Ω Γ) :
    HasType prog_hllc Γ e τ_out :=
  match heval with
  | .reorg hreorg heval₁ =>
    reorgHLLC_hasType hreorg (fun _ hw₁ => symEvalStmtHLLC_hasType hsig heval₁ hK hw₁) hw
  | .skip _ _ | .output _ _ | .ret _ _ | .brk _ _ _ | .cont _ _ _ => hK.head Γ hw
  | .panic _ _ => .panic
  | .seq heval₀ hcont =>
    symEvalStmtHLLC_hasType hsig heval₀ (symEvalContHLLC_hasType hsig hcont hK) hw
  | .ifTrue hcond heval₁ htys | .ifFalse hcond heval₁ htys => by
    obtain ⟨L, rank, hw₀⟩ := hw
    obtain ⟨hw', _, _, _⟩ :=
      evalOp_preserves_and_hasType (prog_hllc := prog_hllc) hw₀ hw₀ (.refl _) (.refl _) htys hcond
    exact symEvalStmtHLLC_hasType hsig heval₁ hK ⟨L, rank, hw'⟩
  | .ifSymbolic hcond hsym heval₀ heval₁ htys => by
    obtain ⟨L, rank, hw₀⟩ := hw
    obtain ⟨hw_t, hw_f, hty_c⟩ := ifSymbolic_wt_and_cond hw₀ hcond hsym htys
    exact .ite hty_c
      (symEvalStmtHLLC_hasType hsig heval₀ hK.append_left ⟨L, rank, hw_t⟩)
      (symEvalStmtHLLC_hasType hsig heval₁ (hK.append_right (SymEvalStmtHLLC.length_eq heval₀)) ⟨L, rank, hw_f⟩)
  | .matchSum _ _ heval₁ => symEvalStmtHLLC_hasType hsig heval₁ hK hw
  | .matchSymbolic hread hsym hf₀ hf₁ heval₀ heval₁ => by
    obtain ⟨L, rank, hw₀⟩ := hw
    obtain ⟨hw_l, hw_r, hpl⟩ := matchSymbolic_wt_and_scrut hw₀ hread hsym hf₀ hf₁
    exact .matchSum hpl
      (symEvalStmtHLLC_hasType hsig heval₀ hK.append_left ⟨L, rank, hw_l⟩)
      (symEvalStmtHLLC_hasType hsig heval₁ (hK.append_right (SymEvalStmtHLLC.length_eq heval₀)) ⟨L, rank, hw_r⟩)
  | .assign hrv hres hlook _ hupd hfresh _ _ htys_rv hty_v hty_p _ =>
    (applyAssignHLLC_hasType hrv hres hlook hupd hfresh htys_rv hty_v hty_p hw).2 hK.head
  | .loop hbody hcont =>
    symEvalStmtHLLC_hasType hsig hbody (symEvalLoopContHLLC_hasType hsig hcont hK) hw
  | .callSymbolic hfd hargs hinst habs hres hlook _ hupd hfresh _ _ htys_args hret_regs hret_noMut hty_out hty_p _ =>
    (applyCallSymbolicHLLC_hasType hfd hargs hinst habs hres hlook hupd hfresh
      htys_args hret_regs hret_noMut hty_out hty_p hw).2 hsig hK.head
  | .join heval₀ _ hlen hjoin _ =>
    symEvalStmtHLLC_hasType hsig heval₀ (fun i hi _ Γ_i hw_i => by
      obtain ⟨j, hj, _, hrel⟩ := hjoin i hi
      exact stateRelHLLC_hasType hrel (hK j hj (by omega)) hw_i) hw
  | .loopFixpoint (S_exit := S_exit) hinit hbody _ hinv hexit hcont => by
    have hw_inv_ex := stateRelHLLC_preserves_envWellTyped hinit ⟨Γ, hw⟩
    have hw_body := symEvalStmtHLLC_preserves_envWellTyped hbody hw_inv_ex
    have hw_exit : ∀ (j : Nat) (hj : j < S_exit.length), ∃ Γ_j, EnvWellTyped (S_exit[j]'hj).2 Γ_j := fun j hj =>
      hw_body (S_exit[j]'hj).1 (S_exit[j]'hj).2 (hexit _ _ (by rw [Prod.eta]; exact List.getElem_mem hj))
    have hK_exit := symEvalLoopContHLLC_hasType hsig hcont hK
    have hlen_exit := (SymEvalLoopContHLLC.length_eq hcont).1
    refine stateRelHLLC_hasType hinit (fun Γ_inv hw_inv =>
      buildLoopExpr_hasType hlen_exit hw_exit (fun Γ_b hw_b => ?_)
        (fun j hj => hK_exit j hj (by omega)) hw_inv) hw
    refine symEvalStmtHLLC_hasType hsig hbody (fun i hi _ Γ_i hw_i => ?_) hw_b
    rcases hinv i hi with ⟨_, hrel_cont⟩ | ⟨j, hj, hS_eq, hK_eq⟩
    · exact stateRelHLLC_hasType hrel_cont (fun _ hw_inv' => .inl (accTupleExpr_hasType hw_inv')) hw_i
    · rw [hK_eq]; apply HasType.inr
      have hw_j : EnvWellTyped (S_exit[j]'hj).2 Γ_i := by rwa [← hS_eq]
      exact by
        simpa using sumInj_hasType (τs := S_exit.map (fun p => mkTupleTy (stateAccTys p.2))) (by simp [hj])
          (by simpa only [List.getElem_map] using accTupleExpr_hasType hw_j)
  | .postReorg heval₀ _ hlen hreorg _ =>
    symEvalStmtHLLC_hasType hsig heval₀ (fun i hi _ Γ_i hw_i => by
      obtain ⟨j, hj, _, hrg⟩ := hreorg i hi
      exact reorgHLLC_hasType hrg (hK j hj (by omega)) hw_i) hw

theorem symEvalContHLLC_hasType {prog : Prog} {prog_hllc : HLLC.Prog}
    (hsig : ProgSigsMatch prog prog_hllc)
    {S₀ S : List (Outcome × State)} {s₁ : Stmt} {K K₀ : List HLLC.Expr} {τ_out : HLLC.Ty}
    (hcont : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀)
    (hK : ContsWellTyped prog_hllc S K τ_out) :
    ContsWellTyped prog_hllc S₀ K₀ τ_out :=
  match hcont with
  | .nil _ => fun _ hi => nomatch hi
  | .consUnit heval₁ hrest =>
    ContsWellTyped.cons
      (fun _ hw_u => symEvalStmtHLLC_hasType hsig heval₁ hK.append_left hw_u)
      (symEvalContHLLC_hasType hsig hrest (hK.append_right (SymEvalStmtHLLC.length_eq heval₁)))
  | .consNonUnit _ hrest =>
    ContsWellTyped.cons hK.head (symEvalContHLLC_hasType hsig hrest hK.tail)

theorem symEvalLoopContHLLC_hasType {prog : Prog} {prog_hllc : HLLC.Prog}
    (hsig : ProgSigsMatch prog prog_hllc)
    {S_exit S : List (Outcome × State)} {s : Stmt} {K K_exit : List HLLC.Expr} {τ_out : HLLC.Ty}
    (hcont : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit)
    (hK : ContsWellTyped prog_hllc S K τ_out) :
    ContsWellTyped prog_hllc S_exit K_exit τ_out :=
  match hcont with
  | .nil _ => fun _ hi => nomatch hi
  | .consBreakInner hrest | .consBreakOuter hrest | .consContinueOuter hrest
  | .consPanic hrest | .consReturn hrest =>
    ContsWellTyped.cons hK.head (symEvalLoopContHLLC_hasType hsig hrest hK.tail)
  | .consContinueInner hloop hrest =>
    ContsWellTyped.cons
      (fun _ hw_l => symEvalStmtHLLC_hasType hsig hloop hK.append_left hw_l)
      (symEvalLoopContHLLC_hasType hsig hrest (hK.append_right (SymEvalStmtHLLC.length_eq hloop)))

end

private theorem State.bindBotVars_eq_bot_or {Ω : State} {vars : List (Var × Ty)} {id : Ident} {v : Val}
    (hget : (Ω.bindBotVars vars) id = some v) :
    (∃ τ, v = .bot τ) ∨ Ω id = some v := by
  induction vars generalizing Ω with
  | nil => exact Or.inr hget
  | cons hd rest ih =>
    rcases hd with ⟨x, τ₀⟩
    rcases ih hget with hbot | hset
    · exact Or.inl hbot
    · by_cases hid : id = .var x
      · subst hid; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hset
        exact Or.inl ⟨τ₀, hset.symm⟩
      · simp only [State.set_apply, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hset
        exact Or.inr hset

private theorem State.bindVars_mem_of_nodup {Ω : State} {xs : List Var} {vs : List Val}
    (hlen : xs.length = vs.length) (hnodup : xs.Nodup) {id : Ident} {v : Val}
    (hget : (Ω.bindVars (xs.zip vs)) id = some v) :
    (∃ x, id = .var x ∧ (x, v) ∈ xs.zip vs) ∨ Ω id = some v := by
  induction xs generalizing Ω vs with
  | nil => exact Or.inr hget
  | cons x rest ih =>
    cases vs with
    | nil => simp at hlen
    | cons v₀ vs_rest =>
      rw [List.nodup_cons] at hnodup
      rcases ih (Nat.succ.inj hlen) hnodup.2 hget with ⟨y, rfl, hmem⟩ | hset
      · exact Or.inl ⟨y, rfl, List.mem_cons_of_mem _ hmem⟩
      · by_cases hid : id = .var x
        · subst hid; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hset
          subst hset; exact Or.inl ⟨x, rfl, List.mem_cons_self ..⟩
        · simp only [State.set_apply, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hset
          exact Or.inr hset

private def ProjListSymMem (vs : List Val) (A : RegionVar → List Val) (σ : SymId) (τ : Ty) : Prop :=
  (∃ v ∈ vs, v.containsSymWithTy σ τ = Bool.true) ∨
  (∃ ρ, ∃ u ∈ A ρ, u.containsSymWithTy σ τ = Bool.true)

private theorem ProjOutputList.structural {Ω : State} {τs : List Ty} {vs : List Val}
    {A : RegionVar → List Val} (hproj : ProjOutputList Ω τs vs A) :
    vs.length = τs.length ∧
    (∀ v ∈ vs, v.isBot = Bool.false ∧ ∀ ℓ w, v.containsLoanShrWithVal ℓ w = Bool.false) ∧
    (∀ ρ, ((A ρ).flatMap Val.activeBorrowsMutTyped) = [] ∧
      (((A ρ).flatMap Val.activeLoansMutTyped).map Prod.snd) = τs.flatMap (fun τ => τ.mutBorrowTysAt ρ)) ∧
    (∀ σ τ₁ τ₂, ProjListSymMem vs A σ τ₁ → ProjListSymMem vs A σ τ₂ → τ₁ = τ₂) ∧
    (∀ ℓ w, ProjShrMem A ℓ w → ∃ σ₀ τ₀, w = .sym σ₀ τ₀ ∧ τ₀.hasBorrows = Bool.false) ∧
    (∀ ℓ w₁ w₂, ProjShrMem A ℓ w₁ → ProjShrMem A ℓ w₂ → w₁ = w₂) := by
  induction hproj with
  | nil =>
    refine ⟨rfl, (fun _ h => nomatch h), fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ _ _ (⟨_, ⟨⟩, _⟩ | ⟨_, _, ⟨⟩, _⟩)
    · rintro _ _ ⟨_, _, ⟨⟩, _⟩
    · rintro _ _ _ ⟨_, _, ⟨⟩, _⟩
  | @cons τ τs_tl v vs_tl A_hd A_tl hhd htl hdisj ih =>
    obtain ⟨hnb, hls, hm_hd, _, hcs_hd, hsh_hd, _, huq_hd⟩ := hhd.structural
    obtain ⟨hlen, hvs_tl, hm_tl, hcs_tl, hsh_tl, huq_tl⟩ := ih
    have hsplit_sym : ∀ {σ τ'}, ProjListSymMem (v :: vs_tl) (fun ρ => A_hd ρ ++ A_tl ρ) σ τ' →
        ProjSymMem v A_hd σ τ' ∨ ProjListSymMem vs_tl A_tl σ τ' := by
      rintro σ τ' (⟨u, hu, hs⟩ | ⟨ρ, u, hu, hs⟩)
      · rcases List.mem_cons.mp hu with rfl | h
        · exact Or.inl (Or.inl hs)
        · exact Or.inr (Or.inl ⟨u, h, hs⟩)
      · exact (List.mem_append.mp hu).imp (fun h => Or.inr ⟨ρ, u, h, hs⟩) (fun h => Or.inr ⟨ρ, u, h, hs⟩)
    have hsplit_shr : ∀ {ℓ w}, ProjShrMem (fun ρ => A_hd ρ ++ A_tl ρ) ℓ w →
        ProjShrMem A_hd ℓ w ∨ ProjShrMem A_tl ℓ w := by
      rintro ℓ w ⟨ρ, u, hu, hls⟩
      exact (List.mem_append.mp hu).imp (fun h => ⟨ρ, u, h, hls⟩) (fun h => ⟨ρ, u, h, hls⟩)
    have hnot_both_sym : ∀ {σ τ₁ τ₂}, ProjSymMem v A_hd σ τ₁ → ProjListSymMem vs_tl A_tl σ τ₂ → False := by
      intro σ τ₁ τ₂ h₁ h₂
      obtain ⟨hnv, hna⟩ := hdisj.1 σ h₁.to_or_containsSym
      rcases h₂ with ⟨u, hu, hs⟩ | ⟨ρ, u, hu, hs⟩
      · exact List.any_eq_false.mp hnv u hu (Val.containsSym_of_containsSymWithTy hs)
      · exact hna ⟨ρ, u, hu, Val.containsSym_of_containsSymWithTy hs⟩
    refine ⟨by simp [hlen], ?_, fun ρ => ⟨by simp [(hm_hd ρ).1, (hm_tl ρ).1], by simp [(hm_hd ρ).2, (hm_tl ρ).2]⟩,
      ?_, fun ℓ w hs => (hsplit_shr hs).elim (fun h => (hsh_hd ℓ w h).2) (hsh_tl ℓ w), ?_⟩
    · intro u hu; exact (List.mem_cons.mp hu).elim (fun h => h ▸ ⟨hnb, hls⟩) (hvs_tl u)
    · intro σ τ₁ τ₂ h₁ h₂
      rcases hsplit_sym h₁ with h₁₀ | h₁₁ <;> rcases hsplit_sym h₂ with h₂₀ | h₂₁
      · exact hcs_hd σ τ₁ τ₂ h₁₀ h₂₀
      · exact False.elim (hnot_both_sym h₁₀ h₂₁)
      · exact False.elim (hnot_both_sym h₂₀ h₁₁)
      · exact hcs_tl σ τ₁ τ₂ h₁₁ h₂₁
    · intro ℓ w₁ w₂ h₁ h₂
      rcases hsplit_shr h₁ with h₁₀ | h₁₁ <;> rcases hsplit_shr h₂ with h₂₀ | h₂₁
      · exact huq_hd ℓ w₁ w₂ h₁₀ h₂₀
      · exact False.elim ((hdisj.2 ℓ (Or.inr h₁₀.to_containsLoan)).2 h₂₁.to_containsLoan)
      · exact False.elim ((hdisj.2 ℓ (Or.inr h₂₀.to_containsLoan)).2 h₁₁.to_containsLoan)
      · exact huq_tl ℓ w₁ w₂ h₁₁ h₂₁

private theorem ProjOutputList.not_containsBorrow {Ω : State} {τs : List Ty} {vs : List Val}
    {A : RegionVar → List Val} (hproj : ProjOutputList Ω τs vs A)
    (ρ : RegionVar) {u : Val} (hu : u ∈ A ρ) (ℓ' : Loan) (τ' : Ty) :
    u.containsBorrowShrResWithTy ℓ' τ' = Bool.false := by
  induction hproj with
  | nil => nomatch hu
  | cons hhd _ _ ih => exact (List.mem_append.mp hu).elim (fun h => hhd.not_containsBorrow ρ h ℓ' τ') ih

private def ExtBorMem (A : RegionVar → List Val) (ℓ : Loan) (τ : Ty) : Prop :=
  ∃ ρ, ∃ u ∈ A ρ, u.containsBorrowShrResWithTy ℓ τ = Bool.true

private theorem ExtBorMem.to_containsLoan {A : RegionVar → List Val} {ℓ : Loan} {τ : Ty}
    (h : ExtBorMem A ℓ τ) : AbsMap.containsLoan A ℓ := by
  obtain ⟨ρ, u, hu, hb⟩ := h
  exact ⟨ρ, u, hu, Val.containsLoan_of_containsBorrowShrRes (Val.containsBorrowShrRes_of_containsBorrowShrResWithTy hb)⟩

private theorem InitExtern.bor_unique {Ω : State} {τ : Ty} {A : RegionVar → List Val}
    (hext : InitExtern Ω τ A) {ℓ : Loan} {τ₁ τ₂ : Ty}
    (h₁ : ExtBorMem A ℓ τ₁) (h₂ : ExtBorMem A ℓ τ₂) : τ₁ = τ₂ := by
  induction hext with
  | symbolic _ => obtain ⟨_, _, ⟨⟩, _⟩ := h₁
  | pair _ _ hdisj ih₀ ih₁ =>
    have hsplit : ∀ {t} {A₀ A₁ : RegionVar → List Val},
        ExtBorMem (fun ρ => A₀ ρ ++ A₁ ρ) ℓ t → ExtBorMem A₀ ℓ t ∨ ExtBorMem A₁ ℓ t := by
      rintro t A₀ A₁ ⟨ρ, u, hu, hb⟩
      exact (List.mem_append.mp hu).imp (fun h => ⟨ρ, u, h, hb⟩) (fun h => ⟨ρ, u, h, hb⟩)
    rcases hsplit h₁ with h₁₀ | h₁₁ <;> rcases hsplit h₂ with h₂₀ | h₂₁
    · exact ih₀ h₁₀ h₂₀
    · exact False.elim (hdisj ℓ h₁₀.to_containsLoan h₂₁.to_containsLoan)
    · exact False.elim (hdisj ℓ h₂₀.to_containsLoan h₁₁.to_containsLoan)
    · exact ih₁ h₁₁ h₂₁
  | @shared ρ₀ _ _ _ _ =>
    obtain ⟨ρ₁, _, _, _⟩ := h₁; obtain ⟨ρ₂, _, _, _⟩ := h₂
    by_cases hρ₁ : ρ₁ == ρ₀ <;> by_cases hρ₂ : ρ₂ == ρ₀ <;> simp_all [Val.containsBorrowShrResWithTy]
  | @«mut» ρ₀ _ _ _ _ =>
    obtain ⟨ρ₁, _, _, _⟩ := h₁
    by_cases hρ₁ : ρ₁ == ρ₀ <;> simp_all [Val.containsBorrowShrResWithTy]

private theorem InitExternList.bor_unique {Ω : State} {τs : List Ty} {A : RegionVar → List Val}
    (hext : InitExternList Ω τs A) {ℓ : Loan} {τ₁ τ₂ : Ty}
    (h₁ : ExtBorMem A ℓ τ₁) (h₂ : ExtBorMem A ℓ τ₂) : τ₁ = τ₂ := by
  induction hext with
  | nil => obtain ⟨_, _, ⟨⟩, _⟩ := h₁
  | cons hhd _ hdisj ih =>
    have hsplit : ∀ {t} {A₀ A₁ : RegionVar → List Val},
        ExtBorMem (fun ρ => A₀ ρ ++ A₁ ρ) ℓ t → ExtBorMem A₀ ℓ t ∨ ExtBorMem A₁ ℓ t := by
      rintro t A₀ A₁ ⟨ρ, u, hu, hb⟩
      exact (List.mem_append.mp hu).imp (fun h => ⟨ρ, u, h, hb⟩) (fun h => ⟨ρ, u, h, hb⟩)
    rcases hsplit h₁ with h₁₀ | h₁₁ <;> rcases hsplit h₂ with h₂₀ | h₂₁
    · exact hhd.bor_unique h₁₀ h₂₀
    · exact False.elim (hdisj ℓ h₁₀.to_containsLoan h₂₁.to_containsLoan)
    · exact False.elim (hdisj ℓ h₂₀.to_containsLoan h₁₁.to_containsLoan)
    · exact ih h₁₁ h₂₁

private theorem ProjOutputList.expand_props {Ω : State} {ps : List (Var × Ty)} {vs : List Val}
    {A : RegionVar → List Val} (hparams : ProjOutputList Ω (ps.map Prod.snd) vs A)
    (As : List RegionAbs) (L' : Loan → HLLC.Ty)
    (hfind : ∀ p ∈ ps, ∀ ρ ∈ p.2.allRegions, ∀ ℓ σ₀ τ₀, Val.loanShr ℓ (.sym σ₀ τ₀) ∈ A ρ →
      As.findSome? (fun B => B.vals.findSome? (Val.findSharedLoan? ℓ)) = some (.sym σ₀ τ₀))
    (hL' : ∀ p ∈ ps, ∀ ρ ∈ p.2.allRegions, ∀ ℓ σ₀ τ₀, Val.loanShr ℓ (.sym σ₀ τ₀) ∈ A ρ →
      L' ℓ = eraseTySharp τ₀) :
    (∀ p v, (p, v) ∈ ps.zip vs →
      valHLLCTy L' v = eraseTySharp p.2 ∧ valHLLCTy L' (v.expandShrLoans As) = eraseTySharp p.2 ∧
      ∀ ℓ' τ', v.containsBorrowShrResWithTy ℓ' τ' = Bool.true → L' ℓ' = eraseTySharp τ') ∧
    (∀ σ' τ', (∃ q ∈ (ps.map Prod.fst).zip vs, (q.2.expandShrLoans As).containsSymWithTy σ' τ' = Bool.true) ↔
      ProjListSymMem vs A σ' τ') := by
  induction ps generalizing vs A with
  | nil =>
    cases hparams
    refine ⟨(fun _ _ h => nomatch h), fun _ _ => ⟨?_, ?_⟩⟩
    · rintro ⟨_, ⟨⟩, _⟩
    · rintro (⟨_, ⟨⟩, _⟩ | ⟨_, _, ⟨⟩, _⟩)
  | cons p₀ ps_tl ih =>
    rcases p₀ with ⟨x₀, τ₀⟩
    cases hparams with
    | @cons _ _ v₀ vs_tl A_hd A_tl hhd htl _ =>
      obtain ⟨hv₀, he₀, hs₀, hb₀⟩ := hhd.expand_props As L'
        (fun ρ hρ ℓ σ₀ t₀ hm => hfind (x₀, τ₀) (.head _) ρ hρ ℓ σ₀ t₀ (List.mem_append_left _ hm))
        (fun ρ hρ ℓ σ₀ t₀ hm => hL' (x₀, τ₀) (.head _) ρ hρ ℓ σ₀ t₀ (List.mem_append_left _ hm))
      obtain ⟨hpair_tl, hsym_tl⟩ := ih htl
        (fun p hp ρ hρ ℓ σ₀ t₀ hm => hfind p (.tail _ hp) ρ hρ ℓ σ₀ t₀ (List.mem_append_right _ hm))
        (fun p hp ρ hρ ℓ σ₀ t₀ hm => hL' p (.tail _ hp) ρ hρ ℓ σ₀ t₀ (List.mem_append_right _ hm))
      refine ⟨fun p v hm => ?_, fun σ' τ' => ?_⟩
      · rcases List.mem_cons.mp hm with hEq | htl_m
        · injection hEq with hp hv; subst hp hv; exact ⟨hv₀, he₀, hb₀⟩
        · exact hpair_tl p v htl_m
      · simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, exists_eq_or_imp, hs₀, hsym_tl]
        constructor
        · rintro ((hs | ⟨ρ, u, hu, hs⟩) | (⟨u, hu, hs⟩ | ⟨ρ, u, hu, hs⟩))
          · exact Or.inl ⟨v₀, .head _, hs⟩
          · exact Or.inr ⟨ρ, u, List.mem_append_left _ hu, hs⟩
          · exact Or.inl ⟨u, .tail _ hu, hs⟩
          · exact Or.inr ⟨ρ, u, List.mem_append_right _ hu, hs⟩
        · rintro (⟨u, hu, hs⟩ | ⟨ρ, u, hu, hs⟩)
          · rcases List.mem_cons.mp hu with rfl | h_tl
            · exact Or.inl (Or.inl hs)
            · exact Or.inr (Or.inl ⟨u, h_tl, hs⟩)
          · rcases List.mem_append.mp hu with h | h
            · exact Or.inl (Or.inr ⟨ρ, u, h, hs⟩)
            · exact Or.inr (Or.inr ⟨ρ, u, h, hs⟩)

private def foldParamSymsEnv (As : List RegionAbs) : List (Var × Val) → TyEnv → TyEnv
  | [], Γ => Γ
  | (_, v) :: rest, Γ => foldParamSymsEnv As rest ((v.expandShrLoans As).symEnv ++ Γ)

private theorem lookup?_foldParamSymsEnv_of_not_mem (As : List RegionAbs) (pairs : List (Var × Val))
    (Γ : TyEnv) {y : Var} (hnot : ∀ q ∈ pairs, ∀ τ_s, (y, τ_s) ∉ (q.2.expandShrLoans As).symEnv) :
    TyEnv.lookup? (foldParamSymsEnv As pairs Γ) y = TyEnv.lookup? Γ y := by
  induction pairs generalizing Γ with
  | nil => rfl
  | cons q rest ih =>
    rw [foldParamSymsEnv, ih _ (fun r hr => hnot r (.tail _ hr)),
        lookup?_symEnv_append_of_not_mem _ Γ (hnot q (.head _))]

private theorem lookup?_foldParamSymsEnv_sym (As : List RegionAbs) {pairs : List (Var × Val)} (Γ : TyEnv)
    (hcons : ∀ q₁ ∈ pairs, ∀ q₂ ∈ pairs, ∀ σ τ₁ τ₂,
      (q₁.2.expandShrLoans As).containsSymWithTy σ τ₁ = Bool.true →
      (q₂.2.expandShrLoans As).containsSymWithTy σ τ₂ = Bool.true → τ₁ = τ₂)
    {σ : SymId} {τ : Ty}
    (hmem : ∃ q ∈ pairs, (q.2.expandShrLoans As).containsSymWithTy σ τ = Bool.true) :
    TyEnv.lookup? (foldParamSymsEnv As pairs Γ) (symVar σ) = some (eraseTySharp τ) := by
  induction pairs generalizing Γ with
  | nil => obtain ⟨_, hq, _⟩ := hmem; cases hq
  | cons q₀ rest ih =>
    rw [foldParamSymsEnv]
    by_cases h_in_rest : ∃ τ_r, ∃ q ∈ rest, (q.2.expandShrLoans As).containsSymWithTy σ τ_r = Bool.true
    · obtain ⟨τ_r, qr, hqr, hsr⟩ := h_in_rest
      obtain ⟨qm, hqm, hsm⟩ := hmem
      have hτ : τ_r = τ := hcons qr (.tail _ hqr) qm hqm σ τ_r τ hsr hsm
      subst hτ
      exact ih _ (fun a ha b hb => hcons a (.tail _ ha) b (.tail _ hb)) ⟨qr, hqr, hsr⟩
    · rw [lookup?_foldParamSymsEnv_of_not_mem As rest _ (fun qr hqr τ_s hm => by
        obtain ⟨σ', τ', heq, rfl, hs'⟩ := mem_symEnv_iff.mp hm
        exact h_in_rest ⟨τ', qr, hqr, (symVar_inj.mp heq) ▸ hs'⟩)]
      obtain ⟨qm, hqm, hsm⟩ := hmem
      rcases List.mem_cons.mp hqm with rfl | h_tl
      · refine lookup?_append_of_mem_consistent (mem_symEnv_iff.mpr ⟨σ, τ, rfl, rfl, hsm⟩) (fun τ' hm' => ?_)
        obtain ⟨σ', τ₂, heq, rfl, hs₂⟩ := mem_symEnv_iff.mp hm'
        rw [hcons qm (.head _) qm (.head _) σ τ₂ τ ((symVar_inj.mp heq) ▸ hs₂) hsm]
      · exact False.elim (h_in_rest ⟨τ, qm, h_tl, hsm⟩)

private theorem hasType_foldIdAbs {prog_hllc : HLLC.Prog} {As : List RegionAbs}
    (heq_tys : ∀ A ∈ As, A.loanMutTys = A.borrowMutTys) {Γ : TyEnv} {k : HLLC.Expr} {τ_out : HLLC.Ty}
    (hk : HasType prog_hllc (foldTrivialBacksEnv As Γ) k τ_out) :
    HasType prog_hllc Γ
      (As.foldr (fun A acc =>
        HLLC.Expr.letIn (backVar A.absId) (.val (.lam (tmpVar 0) (.var (tmpVar 0)))) acc) k) τ_out := by
  induction As generalizing Γ with
  | nil => exact hk
  | cons A As ih =>
    have hfn : A.backFnTy = .fn (mkTupleTy A.loanMutTys) (mkTupleTy A.loanMutTys) := by
      simp [RegionAbs.backFnTy, heq_tys A (.head _)]
    have hlam : HasType prog_hllc Γ (.val (.lam (tmpVar 0) (.var (tmpVar 0)))) A.backFnTy := by
      rw [hfn]; exact .val (.lam (.var (TyEnv.lookup?_cons_self _ _ _)))
    exact .letIn hlam (ih (fun B hB => heq_tys B (.tail _ hB)) hk)

private theorem hasType_foldParamSyms {prog_hllc : HLLC.Prog} {L : Loan → HLLC.Ty}
    (As : List RegionAbs) (pairs : List (Var × Val)) {Γ : TyEnv} {k : HLLC.Expr} {τ_out : HLLC.Ty}
    (hvars : ∀ q ∈ pairs, TyEnv.lookup? Γ (progVar q.1) = some (valHLLCTy L (q.2.expandShrLoans As)))
    (hk : HasType prog_hllc (foldParamSymsEnv As pairs Γ) k τ_out) :
    HasType prog_hllc Γ
      (pairs.foldr (fun (x, v_param) acc =>
        bindValSyms (v_param.expandShrLoans As) (.var (progVar x)) acc) k) τ_out := by
  induction pairs generalizing Γ with
  | nil => exact hk
  | cons q rest ih =>
    rcases q with ⟨x, v⟩
    refine hasType_bindValSyms_valHLLCTy (L := L)
      (fun Γ' hΓ' => .var ((hΓ' (progVar x) (fun _ hm => by
        obtain ⟨σ, hσ⟩ := mem_symEnv_is_symVar hm
        exact progVar_ne_symVar x σ hσ)).trans (hvars (x, v) (.head _))))
      (ih (fun r hr => ?_) hk)
    rw [lookup?_symEnv_append_of_ne_symVar _ Γ (fun σ => progVar_ne_symVar r.1 σ)]
    exact hvars r (.tail _ hr)

private theorem lookup?_map_progVar_of_nodup {ps : List (Var × Ty)}
    (hnodup : (ps.map Prod.fst).Nodup) {x : Var} {τ : Ty} (hmem : (x, τ) ∈ ps) :
    TyEnv.lookup? (ps.map (fun (y, t) => (progVar y, eraseTySharp t))) (progVar x) =
      some (eraseTySharp τ) := by
  induction ps with
  | nil => nomatch hmem
  | cons p rest ih =>
    rcases p with ⟨y, t⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with hEq | htl
    · injection hEq with hx ht; subst hx ht
      exact TyEnv.lookup?_cons_self _ _ _
    · have hne : progVar y ≠ progVar x := fun h =>
        hnodup.1 (by rw [progVar_inj.mp h]; exact List.mem_map_of_mem (f := Prod.fst) htl)
      rw [List.map_cons, HLLC.TyEnv.lookup?_cons_ne hne]
      exact ih hnodup.2 htl

private theorem mem_zip_map_fst {ps : List (Var × Ty)} {vs : List Val} {x : Var} {v : Val}
    (hm : (x, v) ∈ (ps.map Prod.fst).zip vs) : ∃ τ, ((x, τ), v) ∈ ps.zip vs := by
  induction ps generalizing vs with
  | nil => simp at hm
  | cons p rest ih =>
    cases vs with
    | nil => simp at hm
    | cons v₀ vs_tl =>
      rcases List.mem_cons.mp hm with hEq | htl
      · injection hEq with hx hv; subst hx hv
        exact ⟨p.2, by rw [Prod.eta]; exact .head _⟩
      · obtain ⟨τ, hτ⟩ := ih htl
        exact ⟨τ, .tail _ hτ⟩

private theorem initSymState_get_or_bot {fd : FunDecl} {paramVals : List Val} {A_in : List RegionAbs}
    (hlen : (fd.params.map Prod.fst).length = paramVals.length)
    (hnodup : (fd.params.map Prod.fst).Nodup) {id : Ident} {v : Val}
    (hget : (fd.initSymState paramVals A_in) id = some v) :
    (∃ τ_b, v = .bot τ_b) ∨ ∃ x, id = .var x ∧ (x, v) ∈ (fd.params.map Prod.fst).zip paramVals := by
  have hget₁ : (((State.empty.bindVars ((fd.params.map Prod.fst).zip paramVals)).bindBotVars
      fd.locals).set (.var fd.retVar) (.bot fd.retTy)) id = some v := hget
  by_cases hret : id = .var fd.retVar
  · subst hret; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget₁
    exact Or.inl ⟨fd.retTy, hget₁.symm⟩
  · simp only [State.set_apply, beq_false_of_ne hret, Bool.false_eq_true, ↓reduceIte] at hget₁
    rcases State.bindBotVars_eq_bot_or hget₁ with hbot | hbv
    · exact Or.inl hbot
    · rcases State.bindVars_mem_of_nodup hlen hnodup hbv with hmem | hemp
      · exact Or.inr hmem
      · rw [State.empty_apply] at hemp; cases hemp

open scoped Classical in
private theorem initSymWrapHLLC_hasType {prog_hllc : HLLC.Prog} {fd : FunDecl} {fd_hllc : HLLC.FunDecl}
    {absIds : List AbsId} {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    {e_body : HLLC.Expr} {τ_out : HLLC.Ty}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (hparams_regs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ fd.regions)
    (hfd_params : fd_hllc.params = fd.params.map (fun (x, τ) => (progVar x, eraseTySharp τ)))
    (he_body : ∀ Γ₀, EnvWellTyped Ω₀ Γ₀ → HasType prog_hllc Γ₀ e_body τ_out) :
    HasType prog_hllc fd_hllc.params (initSymWrapHLLC fd absIds paramVals Ω₀.abs e_body) τ_out := by
  match hinit with
  | .mk (A_out_params := A_out_params) hlenAbs hnodupAbs hext hparams hdisjExt hA_in hnodupVars _ =>
    subst hA_in
    let A_in_l : List RegionAbs := (absIds.zip fd.regions).map (fun (id, ρ) =>
      { absId := id, regions := [ρ], vals := A_ext ρ ++ A_out_params ρ })
    have habsIds : A_in_l.map RegionAbs.absId = absIds := by
      rw [List.map_map]
      exact (List.map_congr_left (g := Prod.fst) fun ⟨_, _⟩ _ => rfl).trans (by simpa using map_zip_fst_eq id hlenAbs)
    obtain ⟨hlen_pv, hvs_nb, hm_out, hcs_out, hsh_out, huq_out⟩ := hparams.structural
    have hlen_pf : (fd.params.map Prod.fst).length = paramVals.length := by simp [hlen_pv]
    have hnodup_p : (fd.params.map Prod.fst).Nodup := (List.nodup_append.mp (List.nodup_cons.mp hnodupVars).2).1
    have hAs_shr : ∀ B ∈ A_in_l, ∀ u ∈ B.vals, ∀ ℓ w,
        u.containsLoanShrWithVal ℓ w = Bool.true → ProjShrMem A_out_params ℓ w := by
      intro B hB u hu ℓ w hls
      obtain ⟨⟨id, ρ⟩, _, rfl⟩ := List.mem_map.mp hB
      rcases List.mem_append.mp hu with hu_e | hu_o
      · rw [((hext.props ρ).2.2 u hu_e).2.1 ℓ w] at hls; cases hls
      · exact ⟨ρ, u, hu_o, hls⟩
    let optW (ℓ : Loan) : Option Val := A_in_l.findSome? (fun B => B.vals.findSome? (Val.findSharedLoan? ℓ))
    let L₀ (ℓ : Loan) : HLLC.Ty :=
      match optW ℓ with
      | some (.sym _ τ₀) => eraseTySharp τ₀
      | _ => if h : ∃ τ_e, ExtBorMem A_ext ℓ τ_e then eraseTySharp (Classical.choose h) else .unit
    let rank₀ (ℓ : Loan) : Nat := 0
    have hoptW_some : ∀ {ℓ w}, optW ℓ = some w → ProjShrMem A_out_params ℓ w := fun hf => by
      obtain ⟨B, hB, hfB⟩ := List.exists_of_findSome?_eq_some hf
      obtain ⟨u, hu, hfu⟩ := List.exists_of_findSome?_eq_some hfB
      exact hAs_shr B hB u hu _ _ (Val.findSharedLoan?_some_implies hfu)
    have hfind_in : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.allRegions, ∀ ℓ σ₀ τ₀,
        Val.loanShr ℓ (.sym σ₀ τ₀) ∈ A_out_params ρ → optW ℓ = some (.sym σ₀ τ₀) := by
      intro p hp ρ hρ ℓ σ₀ τ₀ hm
      obtain ⟨id, hid⟩ := mem_zip_right_of_length_eq hlenAbs (hparams_regs p hp ρ hρ)
      refine findSharedLoan?_As_eq_of_unique ⟨_, List.mem_map_of_mem hid, List.mem_append_right _ hm⟩ ?_
      intro B' hB' u' hu' w' hls'
      exact huq_out ℓ w' (.sym σ₀ τ₀) (hAs_shr B' hB' u' hu' ℓ w' hls')
        ⟨ρ, _, hm, by simp [Val.containsLoanShrWithVal]⟩
    obtain ⟨hpair_ty, hsym_iff⟩ := hparams.expand_props A_in_l L₀ hfind_in
      (fun p hp ρ hρ ℓ σ₀ τ₀ hm => by dsimp only [L₀]; rw [hfind_in p hp ρ hρ ℓ σ₀ τ₀ hm])
    let pairs := (fd.params.map Prod.fst).zip paramVals
    let Γ_syms := foldParamSymsEnv A_in_l pairs fd_hllc.params
    let Γ_body := foldTrivialBacksEnv A_in_l Γ_syms
    have hp_lk : ∀ {x v}, (x, v) ∈ pairs →
        TyEnv.lookup? fd_hllc.params (progVar x) = some (valHLLCTy L₀ v) ∧
        TyEnv.lookup? fd_hllc.params (progVar x) = some (valHLLCTy L₀ (v.expandShrLoans A_in_l)) := by
      intro x v hxv
      obtain ⟨τ, hτ⟩ := mem_zip_map_fst hxv
      obtain ⟨hv_ty, hexp_ty, _⟩ := hpair_ty (x, τ) v hτ
      have hlk : TyEnv.lookup? fd_hllc.params (progVar x) = some (eraseTySharp τ) := by
        rw [hfd_params]; exact lookup?_map_progVar_of_nodup hnodup_p (List.of_mem_zip hτ).1
      exact ⟨hlk.trans (congrArg some hv_ty.symm), hlk.trans (congrArg some hexp_ty.symm)⟩
    unfold initSymWrapHLLC; rw [FunDecl.initSymState_abs]
    refine hasType_foldParamSyms (L := L₀) A_in_l pairs (fun q hq => (hp_lk hq).2) ?_
    rw [← habsIds, List.foldr_map]
    refine hasType_foldIdAbs (fun A hA => ?_) (he_body Γ_body ⟨L₀, rank₀, ?_⟩)
    · obtain ⟨⟨id, ρ⟩, _, rfl⟩ := List.mem_map.mp hA
      simp [RegionAbs.loanMutTys, RegionAbs.loansMutTyped, RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped,
        (hext.props ρ).1, (hext.props ρ).2.1, (hm_out ρ).1, (hm_out ρ).2]
    · refine ⟨fun id v hg hb => ?_, fun σ τ hs => ?_, fun B hB => ?_, fun ℓ w hc => ?_, fun ℓ τ hbor => ?_⟩
      · rcases initSymState_get_or_bot hlen_pf hnodup_p hg with ⟨_, rfl⟩ | ⟨x, rfl, hxv⟩
        · simp [Val.isBot] at hb
        · dsimp only [identToHLLC, Γ_body, Γ_syms]
          rw [lookup?_foldTrivialBacksEnv_of_ne A_in_l _ (fun A _ => (progVar_ne_backVar x A.absId).symm),
              lookup?_foldParamSymsEnv_of_not_mem A_in_l pairs _ (fun _ _ _ hm => by
                obtain ⟨σ', hσ'⟩ := mem_symEnv_is_symVar hm; exact progVar_ne_symVar x σ' hσ')]
          exact (hp_lk hxv).1
      · rw [lookup?_foldTrivialBacksEnv_of_ne A_in_l _ (fun A _ => (symVar_ne_backVar σ A.absId).symm)]
        refine lookup?_foldParamSymsEnv_sym A_in_l fd_hllc.params
          (fun q₁ h₁ q₂ h₂ s t₁ t₂ hs₁ hs₂ => hcs_out s t₁ t₂
            ((hsym_iff s t₁).mp ⟨q₁, h₁, hs₁⟩) ((hsym_iff s t₂).mp ⟨q₂, h₂, hs₂⟩))
          ((hsym_iff σ τ).mpr ?_)
        rcases hs with ⟨id, v, hg, hsv⟩ | ⟨B, hB, u, hu, hsu⟩
        · rcases initSymState_get_or_bot hlen_pf hnodup_p hg with ⟨_, rfl⟩ | ⟨x, _, hxv⟩
          · simp [Val.containsSymWithTy] at hsv
          · exact Or.inl ⟨v, (List.of_mem_zip hxv).2, hsv⟩
        · rw [FunDecl.initSymState_abs] at hB
          obtain ⟨⟨id, ρ⟩, _, rfl⟩ := List.mem_map.mp hB
          rcases List.mem_append.mp hu with hu_e | hu_o
          · rw [((hext.props ρ).2.2 u hu_e).1 σ τ] at hsu; cases hsu
          · exact Or.inr ⟨ρ, u, hu_o, hsu⟩
      · rw [FunDecl.initSymState_abs] at hB
        exact lookup?_foldTrivialBacksEnv_mem Γ_syms (by rw [habsIds]; exact hnodupAbs) hB
      · rcases hc with ⟨id, v, hg, hls⟩ | ⟨B, hB, u, hu, hls⟩
        · rcases initSymState_get_or_bot hlen_pf hnodup_p hg with ⟨_, rfl⟩ | ⟨x, _, hxv⟩
          · simp [Val.containsLoanShrWithVal] at hls
          · rw [(hvs_nb v (List.of_mem_zip hxv).2).2 ℓ w] at hls; cases hls
        · rw [FunDecl.initSymState_abs] at hB
          have hm_shr := hAs_shr B hB u hu ℓ w hls
          have hopt_eq : optW ℓ = some w := by
            cases hf : optW ℓ with
            | none =>
              have hu_n := List.findSome?_eq_none_iff.mp (List.findSome?_eq_none_iff.mp hf B hB) u hu
              have hc' := Val.containsLoanShr_of_containsLoanShrWithVal hls
              rw [Val.findSharedLoan?_eq_none_iff.mp hu_n] at hc'; cases hc'
            | some w' => exact congrArg some (huq_out ℓ w' w (hoptW_some hf) hm_shr)
          obtain ⟨σ₀, τ₀, rfl, _⟩ := hsh_out ℓ w hm_shr
          dsimp only [L₀]; rw [hopt_eq]; rfl
      · rcases hbor with ⟨id, v, hg, hbv⟩ | ⟨B, hB, u, hu, hbu⟩
        · rcases initSymState_get_or_bot hlen_pf hnodup_p hg with ⟨_, rfl⟩ | ⟨x, _, hxv⟩
          · simp [Val.containsBorrowShrResWithTy] at hbv
          · obtain ⟨τ_p, hτ_p⟩ := mem_zip_map_fst hxv
            exact (hpair_ty (x, τ_p) v hτ_p).2.2 ℓ τ hbv
        · rw [FunDecl.initSymState_abs] at hB
          obtain ⟨⟨id, ρ⟩, _, rfl⟩ := List.mem_map.mp hB
          rcases List.mem_append.mp hu with hu_e | hu_o
          · have hex : ExtBorMem A_ext ℓ τ := ⟨ρ, u, hu_e, hbu⟩
            have hex' : ∃ τ_e, ExtBorMem A_ext ℓ τ_e := ⟨τ, hex⟩
            have hopt_none : optW ℓ = none := by
              cases hf : optW ℓ with
              | none => rfl
              | some w => exact False.elim ((hdisjExt ℓ hex.to_containsLoan).2 (hoptW_some hf).to_containsLoan)
            dsimp only [L₀]; rw [hopt_none]; simp only [hex', ↓reduceDIte]
            rw [hext.bor_unique (Classical.choose_spec hex') hex]
          · rw [hparams.not_containsBorrow ρ hu_o ℓ τ] at hbu; cases hbu

private theorem finalContHLLC_hasType {prog_hllc : HLLC.Prog} {fd : FunDecl}
    {absIds : List AbsId} {A_ext : RegionVar → List Val} {Ω₀ Ω' Ω₁ : State}
    (hlenAbs : absIds.length = fd.regions.length)
    (hext : InitExternList State.empty (fd.params.map Prod.snd) A_ext)
    (hret_regs : ∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions)
    (hfinal : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁)
    {Γ₁ : TyEnv} (hw₁_ex : EnvWellTyped Ω₁ Γ₁) :
    HasType prog_hllc Γ₁ (finalContHLLC fd absIds) (eraseReturnTy fd) := by
  match hfinal with
  | .mk (v_out := v_out) (A_out_ret := A_out_ret) hret₀ _ hA_sig =>
    subst hA_sig
    obtain ⟨L₁, _, hw₁⟩ := hw₁_ex
    obtain ⟨hvo_nb, _, hm_ret, _, _, _, _, huq_ret⟩ := hret₀.structural
    let A_sig : List RegionAbs := (absIds.zip fd.regions).map (fun (id, ρ) =>
      { absId := id, regions := [ρ], vals := A_out_ret ρ ++ A_ext ρ })
    have habs_sig : (fd.finalSymState v_out A_sig).abs = A_sig := by
      simp [FunDecl.finalSymState, State.pushAbsList, State.set, State.empty]
    have hvo_ty : valHLLCTy L₁ v_out = eraseTySharp fd.retTy := by
      refine (hret₀.expand_props A_sig L₁ (fun ρ hρ ℓ σ₀ τ₀ hm => ?_) (fun ρ hρ ℓ σ₀ τ₀ hm => ?_)).1
      · obtain ⟨id, hid⟩ := mem_zip_right_of_length_eq hlenAbs (hret_regs ρ hρ)
        refine findSharedLoan?_As_eq_of_unique ⟨_, List.mem_map_of_mem hid, List.mem_append_left _ hm⟩ ?_
        intro B' hB' u' hu' w' hls'
        obtain ⟨⟨_, ρ'⟩, _, rfl⟩ := List.mem_map.mp hB'
        rcases List.mem_append.mp hu' with hu_o | hu_e
        · exact huq_ret ℓ w' (.sym σ₀ τ₀) ⟨ρ', u', hu_o, hls'⟩
            ⟨ρ, _, hm, by simp [Val.containsLoanShrWithVal]⟩
        · rw [((hext.props ρ').2.2 u' hu_e).2.1 ℓ w'] at hls'; cases hls'
      · obtain ⟨id, hid⟩ := mem_zip_right_of_length_eq hlenAbs (hret_regs ρ hρ)
        have hB : ({ absId := id, regions := [ρ], vals := A_out_ret ρ ++ A_ext ρ } : RegionAbs) ∈
            (fd.finalSymState v_out A_sig).abs := by
          rw [habs_sig]; exact List.mem_map_of_mem hid
        exact hw₁.shr_wt ℓ (.sym σ₀ τ₀) (Or.inr ⟨_, hB,
          _, List.mem_append_left _ hm, by simp [Val.containsLoanShrWithVal]⟩)
    have he_ret : HasType prog_hllc Γ₁
        (if fd.retTy == .unit then HLLC.Expr.val (.lit .unit) else HLLC.Expr.var (progVar fd.retVar))
        (eraseTySharp fd.retTy) := by
      by_cases hu : fd.retTy == .unit
      · simp only [hu, ↓reduceIte]; rw [beq_iff_eq.mp hu]; exact .val .litUnit
      · simp only [hu, Bool.false_eq_true, ↓reduceIte]
        have hget_ret : (fd.finalSymState v_out A_sig) (.var fd.retVar) = some v_out := by
          simp [FunDecl.finalSymState]
        have hlk := hw₁.env_wt (.var fd.retVar) v_out hget_ret hvo_nb
        dsimp only [identToHLLC] at hlk
        exact .var (hlk.trans (congrArg some hvo_ty))
    unfold finalContHLLC eraseReturnTy
    cases hmut : fd.params.any (fun (_, τ) => τ.hasMutBorrows)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact he_ret
    · simp only [↓reduceIte]
      have habsIds : A_sig.map RegionAbs.absId = absIds := by
        rw [List.map_map]
        exact (List.map_congr_left (g := Prod.fst) fun ⟨_, _⟩ _ => rfl).trans
          (by simpa using map_zip_fst_eq id hlenAbs)
      have hbackTys : A_sig.map RegionAbs.backFnTy = fd.regions.map (fun ρ =>
          HLLC.Ty.fn (mkTupleTy (fd.retTy.mutBorrowTysAt ρ))
            (mkTupleTy ((fd.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowTysAt ρ)))) := by
        rw [List.map_map, ← map_zip_snd_eq (xs := absIds) _ hlenAbs]
        refine List.map_congr_left fun ⟨_, ρ⟩ _ => ?_
        simp [RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
          RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped,
          (hm_ret ρ).1, (hm_ret ρ).2, (hext.props ρ).1, (hext.props ρ).2.1]
      have htup : HasType prog_hllc Γ₁
          (mkTupleExpr (absIds.map (fun id => HLLC.Expr.var (backVar id))))
          (mkTupleTy (fd.regions.map (fun ρ =>
            HLLC.Ty.fn (mkTupleTy (fd.retTy.mutBorrowTysAt ρ))
              (mkTupleTy ((fd.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowTysAt ρ)))))) := by
        rw [← habsIds, List.map_map, ← hbackTys]
        exact hasType_mkTupleExpr (argsHaveType_of_forall A_sig
          (fun A => HLLC.Expr.var (backVar A.absId)) RegionAbs.backFnTy
          (fun A hA => .var (hw₁.abs_wt A (by rwa [habs_sig]))))
      cases absIds with
      | nil =>
        cases hregs : fd.regions with
        | nil => exact he_ret
        | cons _ _ => rw [hregs] at hlenAbs; simp at hlenAbs
      | cons id₀ ids =>
        cases hregs : fd.regions with
        | nil => rw [hregs] at hlenAbs; simp at hlenAbs
        | cons ρ₀ ρs =>
          rw [hregs] at htup
          exact .pair he_ret htup

/-- Any HLLC function produced by `BorrowChecksHLLC` under `ProgSigsMatch` is unconditionally well-typed. -/
theorem borrowChecksHLLC_funWellTyped {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl}
    (hsig : ProgSigsMatch prog prog_hllc)
    (hbc : BorrowChecksHLLC prog prog_hllc fd fd_hllc) :
    HLLC.FunWellTyped prog_hllc fd_hllc := by
  obtain ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen,
    hparams_regs, hret_regs, hbody_eq, _, hparams_eq, hret_eq, hpost⟩ := hbc
  unfold HLLC.FunWellTyped
  rw [hbody_eq, hret_eq]
  have ⟨hlenAbs, hext⟩ : absIds.length = fd.regions.length ∧
      InitExternList State.empty (fd.params.map Prod.snd) A_ext := by
    match hinit with | .mk hl _ he _ _ _ _ _ => exact ⟨hl, he⟩
  refine initSymWrapHLLC_hasType hinit hparams_regs hparams_eq (fun Γ₀ hw₀ =>
    symEvalStmtHLLC_hasType hsig heval (fun i hi _ Γ_i hw_i => ?_) hw₀)
  rcases hpost i hi with ⟨_, _, hk_p⟩ | ⟨_, Ω₁, hS_eq, hfinal, hrel⟩
  · rw [hk_p]; exact .panic
  · exact stateRelHLLC_hasType hrel
      (fun _ hw₁ => finalContHLLC_hasType hlenAbs hext hret_regs hfinal hw₁)
      (by simpa [hS_eq] using hw_i)

/-- Pointwise `BorrowChecksHLLC` across matching function lists implies `ProgSigsMatch`. -/
theorem progSigsMatch_of_forall₂_borrowChecksHLLC {prog₀ : Prog} {prog_hllc₀ : HLLC.Prog}
    {fds : Prog} {fds_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog₀ prog_hllc₀) fds fds_hllc) :
    ∀ fn fd, fds.findFun? fn = some fd →
      ∃ fd_hllc, fds_hllc.findFun? fn = some fd_hllc ∧
        fd_hllc.params.map Prod.snd = fd.params.map (fun (_, τ) => eraseTySharp τ) ∧
        fd_hllc.retTy = eraseReturnTy fd := by
  induction hbc with
  | nil => intro _ _ hf; simp [Prog.findFun?] at hf
  | @cons d d_hllc ds ds_hllc hhd _ ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hname, hparams, hret, _⟩ := hhd
    intro fn fd hf
    simp only [Prog.findFun?, List.find?_cons] at hf
    simp only [HLLC.Prog.findFun?, List.find?_cons, hname]
    cases hfn : d.name == fn
    · rw [hfn] at hf; exact ih fn fd hf
    · rw [hfn] at hf; injection hf with hEq; subst hEq
      refine ⟨d_hllc, rfl, ?_, hret⟩
      rw [hparams, List.map_map]; exact List.map_congr_left fun ⟨_, _⟩ _ => rfl

/-- Top-level unconditional HLLC program well-typedness from `BorrowChecksHLLC`. -/
theorem progWellTyped_of_borrowChecksHLLC {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) :
    HLLC.ProgWellTyped prog_hllc := by
  have hsig : ProgSigsMatch prog prog_hllc := progSigsMatch_of_forall₂_borrowChecksHLLC hbc
  have hall : ∀ {fds : Prog} {fds_hllc : HLLC.Prog},
      List.Forall₂ (BorrowChecksHLLC prog prog_hllc) fds fds_hllc →
      ∀ fd_hllc ∈ fds_hllc, HLLC.FunWellTyped prog_hllc fd_hllc := by
    intro fds fds_hllc hrel
    induction hrel with
    | nil => intro _ h; nomatch h
    | cons hhd _ ih =>
      intro fd_hllc hmem
      exact (List.mem_cons.mp hmem).elim
        (fun hEq => hEq ▸ borrowChecksHLLC_funWellTyped hsig hhd) (ih fd_hllc)
  exact hall hbc

end LeanDev.LLBCSharp
