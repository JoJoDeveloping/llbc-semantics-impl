import LeanDev.HLLC.Syntax
import LeanDev.LLBC.Syntax

namespace LeanDev.HLLC
open LeanDev.LLBC (Var FunName Lit UnOp BinOp)

/-! ## Typing Contexts -/

abbrev TyEnv := List (Var × Ty)

def TyEnv.lookup? : TyEnv → Var → Option Ty
  | [], _ => none
  | (y, τ) :: rest, x => if y == x then some τ else TyEnv.lookup? rest x

@[simp] theorem TyEnv.lookup?_nil (x : Var) : TyEnv.lookup? [] x = none := rfl

@[simp] theorem TyEnv.lookup?_cons_self (x : Var) (τ : Ty) (Γ : TyEnv) :
    TyEnv.lookup? ((x, τ) :: Γ) x = some τ := by
  simp [lookup?]

theorem TyEnv.lookup?_cons_ne {x y : Var} {τ : Ty} {Γ : TyEnv} (hne : y ≠ x) :
    TyEnv.lookup? ((y, τ) :: Γ) x = TyEnv.lookup? Γ x := by
  simp [lookup?, beq_false_of_ne hne]

/-! ## Operator Typing -/

inductive UnOpHasType : UnOp → Ty → Ty → Prop where
  | neg : UnOpHasType .neg .int .int
  | not : UnOpHasType .not .bool .bool

inductive BinOpHasType : BinOp → Ty → Ty → Ty → Prop where
  | add : BinOpHasType .add .int .int .int
  | sub : BinOpHasType .sub .int .int .int
  | mul : BinOpHasType .mul .int .int .int
  | le  : BinOpHasType .le  .int .int .bool
  | eq  : BinOpHasType .eq  .int .int .bool

/-! ## Expression, Value, and Argument Typing -/

mutual
  inductive HasType (prog : Prog) : TyEnv → Expr → Ty → Prop where
    | val {Γ : TyEnv} {v : Val} {τ : Ty}
        (hv : ValHasType prog v τ) :
        HasType prog Γ (.val v) τ

    | var {Γ : TyEnv} {x : Var} {τ : Ty}
        (hlook : TyEnv.lookup? Γ x = some τ) :
        HasType prog Γ (.var x) τ

    | unop {Γ : TyEnv} {op : UnOp} {e : Expr} {τ_in τ_out : Ty}
        (he : HasType prog Γ e τ_in)
        (hop : UnOpHasType op τ_in τ_out) :
        HasType prog Γ (.unop op e) τ_out

    | binop {Γ : TyEnv} {op : BinOp} {e₀ e₁ : Expr} {τ₀ τ₁ τ_out : Ty}
        (he₀ : HasType prog Γ e₀ τ₀)
        (he₁ : HasType prog Γ e₁ τ₁)
        (hop : BinOpHasType op τ₀ τ₁ τ_out) :
        HasType prog Γ (.binop op e₀ e₁) τ_out

    | pair {Γ : TyEnv} {e₀ e₁ : Expr} {τ₀ τ₁ : Ty}
        (he₀ : HasType prog Γ e₀ τ₀)
        (he₁ : HasType prog Γ e₁ τ₁) :
        HasType prog Γ (.pair e₀ e₁) (.pair τ₀ τ₁)

    | fst {Γ : TyEnv} {e : Expr} {τ₀ τ₁ : Ty}
        (he : HasType prog Γ e (.pair τ₀ τ₁)) :
        HasType prog Γ (.fst e) τ₀

    | snd {Γ : TyEnv} {e : Expr} {τ₀ τ₁ : Ty}
        (he : HasType prog Γ e (.pair τ₀ τ₁)) :
        HasType prog Γ (.snd e) τ₁

    | inl {Γ : TyEnv} {e : Expr} {τ₀ τ₁ : Ty}
        (he : HasType prog Γ e τ₀) :
        HasType prog Γ (.inl e) (.sum τ₀ τ₁)

    | inr {Γ : TyEnv} {e : Expr} {τ₀ τ₁ : Ty}
        (he : HasType prog Γ e τ₁) :
        HasType prog Γ (.inr e) (.sum τ₀ τ₁)

    | matchSum {Γ : TyEnv} {e e₀ e₁ : Expr} {x₀ x₁ : Var} {τ₀ τ₁ τ : Ty}
        (he : HasType prog Γ e (.sum τ₀ τ₁))
        (he₀ : HasType prog ((x₀, τ₀) :: Γ) e₀ τ)
        (he₁ : HasType prog ((x₁, τ₁) :: Γ) e₁ τ) :
        HasType prog Γ (.matchSum e x₀ e₀ x₁ e₁) τ

    | ite {Γ : TyEnv} {ec et ee : Expr} {τ : Ty}
        (hc : HasType prog Γ ec .bool)
        (ht : HasType prog Γ et τ)
        (he : HasType prog Γ ee τ) :
        HasType prog Γ (.ite ec et ee) τ

    | letIn {Γ : TyEnv} {x : Var} {e₁ e₂ : Expr} {τ₁ τ₂ : Ty}
        (he₁ : HasType prog Γ e₁ τ₁)
        (he₂ : HasType prog ((x, τ₁) :: Γ) e₂ τ₂) :
        HasType prog Γ (.letIn x e₁ e₂) τ₂

    | lam {Γ : TyEnv} {x : Var} {body : Expr} {τ_arg τ_ret : Ty}
        (hbody : HasType prog ((x, τ_arg) :: Γ) body τ_ret) :
        HasType prog Γ (.lam x body) (.fn τ_arg τ_ret)

    | app {Γ : TyEnv} {ef ea : Expr} {τ_arg τ_ret : Ty}
        (hef : HasType prog Γ ef (.fn τ_arg τ_ret))
        (hea : HasType prog Γ ea τ_arg) :
        HasType prog Γ (.app ef ea) τ_ret

    | call {Γ : TyEnv} {fn : FunName} {args : List Expr} {fd : FunDecl}
        (hfind : prog.findFun? fn = some fd)
        (hargs : ArgsHaveType prog Γ args (fd.params.map Prod.snd)) :
        HasType prog Γ (.call fn args) fd.retTy

    | magic {Γ : TyEnv} {op : MagicName} {τs : List Ty} {τ_ret : Ty} {args : List Expr}
        (hargs : ArgsHaveType prog Γ args τs) :
        HasType prog Γ (.magic op τ_ret args) τ_ret

    | loop {Γ : TyEnv} {e_init e_body : Expr} {x_acc : Var} {τ_acc τ_out : Ty}
        (hinit : HasType prog Γ e_init τ_acc)
        (hbody : HasType prog ((x_acc, τ_acc) :: Γ) e_body (.sum τ_acc τ_out)) :
        HasType prog Γ (.loop e_init x_acc e_body) τ_out

    | panic {Γ : TyEnv} {τ : Ty} :
        HasType prog Γ .panic τ

    | ub {Γ : TyEnv} {τ : Ty} :
        HasType prog Γ .ub τ

  inductive ValHasType (prog : Prog) : Val → Ty → Prop where
    | litBool (b : Bool) :
        ValHasType prog (.lit (.bool b)) .bool

    | litInt (n : Int) :
        ValHasType prog (.lit (.int n)) .int

    | litUnit :
        ValHasType prog (.lit .unit) .unit

    | pair {v₀ v₁ : Val} {τ₀ τ₁ : Ty}
        (hv₀ : ValHasType prog v₀ τ₀)
        (hv₁ : ValHasType prog v₁ τ₁) :
        ValHasType prog (.pair v₀ v₁) (.pair τ₀ τ₁)

    | inl {v : Val} {τ₀ τ₁ : Ty}
        (hv : ValHasType prog v τ₀) :
        ValHasType prog (.inl v) (.sum τ₀ τ₁)

    | inr {v : Val} {τ₀ τ₁ : Ty}
        (hv : ValHasType prog v τ₁) :
        ValHasType prog (.inr v) (.sum τ₀ τ₁)

    | lam {x : Var} {body : Expr} {τ_arg τ_ret : Ty}
        (hbody : HasType prog [(x, τ_arg)] body τ_ret) :
        ValHasType prog (.lam x body) (.fn τ_arg τ_ret)

    | rawPtr (bi off : Nat) :
        ValHasType prog (.rawPtr bi off) .ptr

  inductive ArgsHaveType (prog : Prog) : TyEnv → List Expr → List Ty → Prop where
    | nil {Γ : TyEnv} :
        ArgsHaveType prog Γ [] []

    | cons {Γ : TyEnv} {e : Expr} {es : List Expr} {τ : Ty} {τs : List Ty}
        (he : HasType prog Γ e τ)
        (hes : ArgsHaveType prog Γ es τs) :
        ArgsHaveType prog Γ (e :: es) (τ :: τs)
end

/-! ## Function and Program Well-Typedness -/

def FunWellTyped (prog : Prog) (fd : FunDecl) : Prop :=
  HasType prog fd.params fd.body fd.retTy

def ProgWellTyped (prog : Prog) : Prop :=
  ∀ fd ∈ prog, FunWellTyped prog fd

/-! ## Erasure from LLBC Types to HLLC Types -/

/-- Erase LLBC types to pure HLLC functional types:
    - References (`&'ρ τ` and `&'ρ mut τ`) are erased to their target value types.
    - Raw pointers (`*mut τ`) are erased to untyped `ptr` (matching untyped pointers in `PL`).
    - Base, pair, and sum types are erased recursively. -/
def eraseTy : LeanDev.LLBC.Ty → Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair (eraseTy τ₀) (eraseTy τ₁)
  | .sum τ₀ τ₁ => .sum (eraseTy τ₀) (eraseTy τ₁)
  | .ref _ τ => eraseTy τ
  | .refMut _ τ => eraseTy τ
  | .rawPtr _ => .ptr

@[simp] theorem eraseTy_bool : eraseTy .bool = .bool := rfl
@[simp] theorem eraseTy_int : eraseTy .int = .int := rfl
@[simp] theorem eraseTy_unit : eraseTy .unit = .unit := rfl
@[simp] theorem eraseTy_pair (τ₀ τ₁ : LeanDev.LLBC.Ty) :
    eraseTy (.pair τ₀ τ₁) = .pair (eraseTy τ₀) (eraseTy τ₁) := rfl
@[simp] theorem eraseTy_sum (τ₀ τ₁ : LeanDev.LLBC.Ty) :
    eraseTy (.sum τ₀ τ₁) = .sum (eraseTy τ₀) (eraseTy τ₁) := rfl
@[simp] theorem eraseTy_ref (ρ : LeanDev.LLBC.RegionVar) (τ : LeanDev.LLBC.Ty) :
    eraseTy (.ref ρ τ) = eraseTy τ := rfl
@[simp] theorem eraseTy_refMut (ρ : LeanDev.LLBC.RegionVar) (τ : LeanDev.LLBC.Ty) :
    eraseTy (.refMut ρ τ) = eraseTy τ := rfl
@[simp] theorem eraseTy_rawPtr (τ : LeanDev.LLBC.Ty) :
    eraseTy (.rawPtr τ) = .ptr := rfl

/-! ## Context Congruence and Lookup Helpers -/

theorem TyEnv.lookup?_cons_congr {Γ₁ Γ₂ : TyEnv} (h : ∀ x, TyEnv.lookup? Γ₁ x = TyEnv.lookup? Γ₂ x)
    (y : Var) (τ : Ty) (x : Var) :
    TyEnv.lookup? ((y, τ) :: Γ₁) x = TyEnv.lookup? ((y, τ) :: Γ₂) x := by
  simp only [TyEnv.lookup?]
  split
  · rfl
  · exact h x

theorem TyEnv.lookup?_append_none {Γ₁ Γ₂ : TyEnv} {y : Var} (h : TyEnv.lookup? Γ₁ y = none) :
    TyEnv.lookup? (Γ₁ ++ Γ₂) y = TyEnv.lookup? Γ₂ y := by
  induction Γ₁ with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨z, τ⟩ := head
    simp only [List.cons_append, lookup?] at h ⊢
    split at h
    · contradiction
    · rename_i hne
      simp only [hne]
      exact ih h

theorem TyEnv.lookup?_middle_eq {Γ₁ Γ₂ : TyEnv} {x : Var} {τ_x : Ty}
    (hnone : TyEnv.lookup? Γ₁ x = none) :
    TyEnv.lookup? (Γ₁ ++ (x, τ_x) :: Γ₂) x = some τ_x := by
  rw [TyEnv.lookup?_append_none hnone]
  simp [lookup?]

theorem TyEnv.lookup?_middle_ne {Γ₁ Γ₂ : TyEnv} {x y : Var} {τ_x : Ty}
    (hne : y ≠ x) :
    TyEnv.lookup? (Γ₁ ++ (x, τ_x) :: Γ₂) y = TyEnv.lookup? (Γ₁ ++ Γ₂) y := by
  induction Γ₁ with
  | nil =>
    simp only [List.nil_append, lookup?]
    have : (x == y) = false := beq_false_of_ne (Ne.symm hne)
    simp [this]
  | cons head tail ih =>
    obtain ⟨z, τ⟩ := head
    simp only [List.cons_append, lookup?]
    split
    · rfl
    · exact ih

theorem TyEnv.lookup?_shadow {Γ₁ Γ₂ : TyEnv} (x : Var) (τ' τ_x : Ty) (z : Var) :
    TyEnv.lookup? ((x, τ') :: Γ₁ ++ (x, τ_x) :: Γ₂) z =
    TyEnv.lookup? ((x, τ') :: Γ₁ ++ Γ₂) z := by
  simp only [List.cons_append, lookup?]
  split
  · rfl
  · rename_i hne
    have hne' : z ≠ x := by
      intro h
      subst h
      simp at hne
    exact TyEnv.lookup?_middle_ne hne'

theorem TyEnv.lookup?_cons_ne_none {Γ : TyEnv} {x y : Var} {τ : Ty}
    (hne : y ≠ x) (hnone : TyEnv.lookup? Γ x = none) :
    TyEnv.lookup? ((y, τ) :: Γ) x = none := by
  simp only [lookup?]
  have : (y == x) = false := beq_false_of_ne hne
  simp [this, hnone]

mutual
theorem HasType.congr_ctx {prog : Prog} {Γ₁ Γ₂ : TyEnv} {e : Expr} {τ : Ty}
    (he : HasType prog Γ₁ e τ)
    (h : ∀ x, TyEnv.lookup? Γ₁ x = TyEnv.lookup? Γ₂ x) :
    HasType prog Γ₂ e τ := by
  match he with
  | .val hv => exact .val hv
  | .var hlook =>
    apply HasType.var
    rw [← h]
    exact hlook
  | .unop he hop =>
    exact .unop (HasType.congr_ctx he h) hop
  | .binop he₀ he₁ hop =>
    exact .binop (HasType.congr_ctx he₀ h) (HasType.congr_ctx he₁ h) hop
  | .pair he₀ he₁ =>
    exact .pair (HasType.congr_ctx he₀ h) (HasType.congr_ctx he₁ h)
  | .fst he =>
    exact .fst (HasType.congr_ctx he h)
  | .snd he =>
    exact .snd (HasType.congr_ctx he h)
  | .inl he =>
    exact .inl (HasType.congr_ctx he h)
  | .inr he =>
    exact .inr (HasType.congr_ctx he h)
  | .matchSum he he₀ he₁ =>
    exact .matchSum (HasType.congr_ctx he h)
      (HasType.congr_ctx he₀ (TyEnv.lookup?_cons_congr h _ _))
      (HasType.congr_ctx he₁ (TyEnv.lookup?_cons_congr h _ _))
  | .ite hc ht he =>
    exact .ite (HasType.congr_ctx hc h) (HasType.congr_ctx ht h) (HasType.congr_ctx he h)
  | .letIn he₁ he₂ =>
    exact .letIn (HasType.congr_ctx he₁ h)
      (HasType.congr_ctx he₂ (TyEnv.lookup?_cons_congr h _ _))
  | .lam hbody =>
    exact .lam (HasType.congr_ctx hbody (TyEnv.lookup?_cons_congr h _ _))
  | .app hef hea =>
    exact .app (HasType.congr_ctx hef h) (HasType.congr_ctx hea h)
  | .call hfind hargs =>
    exact .call hfind (ArgsHaveType.congr_ctx hargs h)
  | .magic hargs =>
    exact .magic (ArgsHaveType.congr_ctx hargs h)
  | .loop hinit hbody =>
    exact .loop (HasType.congr_ctx hinit h)
      (HasType.congr_ctx hbody (TyEnv.lookup?_cons_congr h _ _))
  | .panic =>
    exact .panic
  | .ub =>
    exact .ub

theorem ArgsHaveType.congr_ctx {prog : Prog} {Γ₁ Γ₂ : TyEnv} {es : List Expr} {τs : List Ty}
    (hes : ArgsHaveType prog Γ₁ es τs)
    (h : ∀ x, TyEnv.lookup? Γ₁ x = TyEnv.lookup? Γ₂ x) :
    ArgsHaveType prog Γ₂ es τs := by
  match hes with
  | .nil => exact .nil
  | .cons he hes =>
    exact .cons (HasType.congr_ctx he h) (ArgsHaveType.congr_ctx hes h)
end

/-! ## Substitution Lemmas -/

inductive List.Forall₂ {α β : Type _} (R : α → β → Prop) : List α → List β → Prop where
  | nil : List.Forall₂ R [] []
  | cons {x y xs ys} : R x y → List.Forall₂ R xs ys → List.Forall₂ R (x :: xs) (y :: ys)

theorem TyEnv.lookup?_cons_ne_none' {Γ : TyEnv} {x y : Var} {τ : Ty}
    (hne : ¬(y == x) = true) (hnone : TyEnv.lookup? Γ x = none) :
    TyEnv.lookup? ((y, τ) :: Γ) x = none :=
  TyEnv.lookup?_cons_ne_none (by rintro rfl; simp at hne) hnone

theorem HasType.subst_shadow {prog : Prog} {Γ₁ Γ₂ : TyEnv} {x : Var} {τ' τ_x : Ty}
    {e : Expr} {τ : Ty}
    (he : HasType prog ((x, τ') :: (Γ₁ ++ (x, τ_x) :: Γ₂)) e τ) :
    HasType prog ((x, τ') :: (Γ₁ ++ Γ₂)) e τ :=
  HasType.congr_ctx he (TyEnv.lookup?_shadow _ _ _)

mutual
theorem HasType.subst_aux {prog : Prog} {Γ₁ Γ₂ : TyEnv} {x : Var} {τ_x : Ty} {v : Val}
    {e : Expr} {τ : Ty}
    (he : HasType prog (Γ₁ ++ (x, τ_x) :: Γ₂) e τ)
    (hnone : TyEnv.lookup? Γ₁ x = none) (hv : ValHasType prog v τ_x) :
    HasType prog (Γ₁ ++ Γ₂) (e.subst x v) τ := by
  match he with
  | .val hv' => exact .val hv'
  | .var (x := y) hlook =>
    dsimp [Expr.subst]; split
    · rename_i heq; have heq' := eq_of_beq heq; subst heq'
      rw [TyEnv.lookup?_middle_eq hnone] at hlook; cases hlook; exact .val hv
    · rename_i hne; have hne' : y ≠ x := by rintro rfl; simp at hne
      apply HasType.var; rw [← TyEnv.lookup?_middle_ne hne']; exact hlook
  | .unop he hop => exact .unop (HasType.subst_aux he hnone hv) hop
  | .binop he₀ he₁ hop => exact .binop (HasType.subst_aux he₀ hnone hv) (HasType.subst_aux he₁ hnone hv) hop
  | .pair he₀ he₁ => exact .pair (HasType.subst_aux he₀ hnone hv) (HasType.subst_aux he₁ hnone hv)
  | .fst he => exact .fst (HasType.subst_aux he hnone hv)
  | .snd he => exact .snd (HasType.subst_aux he hnone hv)
  | .inl he => exact .inl (HasType.subst_aux he hnone hv)
  | .inr he => exact .inr (HasType.subst_aux he hnone hv)
  | .matchSum (x₀ := x₀) (x₁ := x₁) (τ₀ := τ₀) (τ₁ := τ₁) he he₀ he₁ =>
    dsimp [Expr.subst]; apply HasType.matchSum (HasType.subst_aux he hnone hv)
    · split
      · rename_i hx₀; have heq := eq_of_beq hx₀; subst heq; exact HasType.subst_shadow he₀
      · rename_i hx₀; exact HasType.subst_aux he₀ (TyEnv.lookup?_cons_ne_none' hx₀ hnone) hv
    · split
      · rename_i hx₁; have heq := eq_of_beq hx₁; subst heq; exact HasType.subst_shadow he₁
      · rename_i hx₁; exact HasType.subst_aux he₁ (TyEnv.lookup?_cons_ne_none' hx₁ hnone) hv
  | .ite hc ht he => exact .ite (HasType.subst_aux hc hnone hv) (HasType.subst_aux ht hnone hv) (HasType.subst_aux he hnone hv)
  | .letIn (x := y) (τ₁ := τ₁) he₁ he₂ =>
    dsimp [Expr.subst]; apply HasType.letIn (HasType.subst_aux he₁ hnone hv); split
    · rename_i hy; have heq := eq_of_beq hy; subst heq; exact HasType.subst_shadow he₂
    · rename_i hy; exact HasType.subst_aux he₂ (TyEnv.lookup?_cons_ne_none' hy hnone) hv
  | .lam (x := y) (τ_arg := τ_arg) hbody =>
    dsimp [Expr.subst]; apply HasType.lam; split
    · rename_i hy; have heq := eq_of_beq hy; subst heq; exact HasType.subst_shadow hbody
    · rename_i hy; exact HasType.subst_aux hbody (TyEnv.lookup?_cons_ne_none' hy hnone) hv
  | .app hef hea => exact .app (HasType.subst_aux hef hnone hv) (HasType.subst_aux hea hnone hv)
  | .call hfind hargs => exact .call hfind (ArgsHaveType.subst_aux hargs hnone hv)
  | .magic hargs => exact .magic (ArgsHaveType.subst_aux hargs hnone hv)
  | .loop (x_acc := y) (τ_acc := τ_acc) hinit hbody =>
    dsimp [Expr.subst]; apply HasType.loop (HasType.subst_aux hinit hnone hv); split
    · rename_i hy; have heq := eq_of_beq hy; subst heq; exact HasType.subst_shadow hbody
    · rename_i hy; exact HasType.subst_aux hbody (TyEnv.lookup?_cons_ne_none' hy hnone) hv
  | .panic => exact .panic
  | .ub => exact .ub

theorem ArgsHaveType.subst_aux {prog : Prog} {Γ₁ Γ₂ : TyEnv} {x : Var} {τ_x : Ty} {v : Val}
    {es : List Expr} {τs : List Ty}
    (hes : ArgsHaveType prog (Γ₁ ++ (x, τ_x) :: Γ₂) es τs)
    (hnone : TyEnv.lookup? Γ₁ x = none) (hv : ValHasType prog v τ_x) :
    ArgsHaveType prog (Γ₁ ++ Γ₂) (Expr.substList x v es) τs := by
  match hes with
  | .nil => exact .nil
  | .cons he hes =>
    dsimp [Expr.substList]
    exact .cons (HasType.subst_aux he hnone hv) (ArgsHaveType.subst_aux hes hnone hv)
end

theorem HasType.subst {prog : Prog} {Γ : TyEnv} {x : Var} {τ_x : Ty} {v : Val}
    {e : Expr} {τ : Ty}
    (he : HasType prog ((x, τ_x) :: Γ) e τ)
    (hv : ValHasType prog v τ_x) :
    HasType prog Γ (e.subst x v) τ :=
  HasType.subst_aux (Γ₁ := []) he rfl hv

theorem HasType.substMany {prog : Prog} {params : List (Var × Ty)} {vs : List Val}
    {Γ : TyEnv} {e : Expr} {τ : Ty}
    (he : HasType prog (params ++ Γ) e τ)
    (hvs : List.Forall₂ (ValHasType prog) vs (params.map Prod.snd)) :
    HasType prog Γ (e.substMany ((params.map Prod.fst).zip vs)) τ := by
  induction params generalizing e vs with
  | nil =>
    cases hvs
    exact he
  | cons p params ih =>
    obtain ⟨x, τ_x⟩ := p
    cases hvs with
    | cons hv hvs' =>
      dsimp [Expr.substMany, List.foldl]
      apply ih (HasType.subst he hv) hvs'

/-! ## Canonical Forms and Operator Soundness -/

theorem ValHasType.canonical_bool {prog : Prog} {v : Val} (hv : ValHasType prog v .bool) :
    ∃ b : Bool, v = .lit (.bool b) := by
  cases hv
  exact ⟨_, rfl⟩

theorem ValHasType.canonical_int {prog : Prog} {v : Val} (hv : ValHasType prog v .int) :
    ∃ n : Int, v = .lit (.int n) := by
  cases hv
  exact ⟨_, rfl⟩

theorem ValHasType.canonical_pair {prog : Prog} {v : Val} {τ₀ τ₁ : Ty}
    (hv : ValHasType prog v (.pair τ₀ τ₁)) :
    ∃ v₀ v₁, v = .pair v₀ v₁ ∧ ValHasType prog v₀ τ₀ ∧ ValHasType prog v₁ τ₁ := by
  cases hv with
  | pair hv₀ hv₁ => exact ⟨_, _, rfl, hv₀, hv₁⟩

theorem ValHasType.canonical_sum {prog : Prog} {v : Val} {τ₀ τ₁ : Ty}
    (hv : ValHasType prog v (.sum τ₀ τ₁)) :
    (∃ v₀, v = .inl v₀ ∧ ValHasType prog v₀ τ₀) ∨
    (∃ v₁, v = .inr v₁ ∧ ValHasType prog v₁ τ₁) := by
  cases hv with
  | inl hv => exact Or.inl ⟨_, rfl, hv⟩
  | inr hv => exact Or.inr ⟨_, rfl, hv⟩

theorem ValHasType.canonical_fn {prog : Prog} {v : Val} {τ_arg τ_ret : Ty}
    (hv : ValHasType prog v (.fn τ_arg τ_ret)) :
    ∃ x body, v = .lam x body ∧ HasType prog [(x, τ_arg)] body τ_ret := by
  cases hv with
  | lam hbody => exact ⟨_, _, rfl, hbody⟩

theorem ValHasType.canonical_ptr {prog : Prog} {v : Val}
    (hv : ValHasType prog v .ptr) :
    ∃ bi off : Nat, v = .rawPtr bi off := by
  cases hv with
  | rawPtr bi off => exact ⟨bi, off, rfl⟩

theorem UnOpHasType.eval_sound {prog : Prog} {op : UnOp} {τ_in τ_out : Ty} {v : Val}
    (hop : UnOpHasType op τ_in τ_out) (hv : ValHasType prog v τ_in) :
    ∃ v', evalUnOp op v = some v' ∧ ValHasType prog v' τ_out := by
  cases hop with
  | neg =>
    obtain ⟨n, rfl⟩ := ValHasType.canonical_int hv
    exact ⟨.lit (.int (-n)), rfl, .litInt (-n)⟩
  | not =>
    obtain ⟨b, rfl⟩ := ValHasType.canonical_bool hv
    exact ⟨.lit (.bool (!b)), rfl, .litBool (!b)⟩

theorem BinOpHasType.eval_sound {prog : Prog} {op : BinOp} {τ₀ τ₁ τ_out : Ty} {v₀ v₁ : Val}
    (hop : BinOpHasType op τ₀ τ₁ τ_out)
    (hv₀ : ValHasType prog v₀ τ₀) (hv₁ : ValHasType prog v₁ τ₁) :
    ∃ v', evalBinOp op v₀ v₁ = some v' ∧ ValHasType prog v' τ_out := by
  cases hop with
  | add =>
    obtain ⟨n₀, rfl⟩ := ValHasType.canonical_int hv₀
    obtain ⟨n₁, rfl⟩ := ValHasType.canonical_int hv₁
    exact ⟨.lit (.int (n₀ + n₁)), rfl, .litInt (n₀ + n₁)⟩
  | sub =>
    obtain ⟨n₀, rfl⟩ := ValHasType.canonical_int hv₀
    obtain ⟨n₁, rfl⟩ := ValHasType.canonical_int hv₁
    exact ⟨.lit (.int (n₀ - n₁)), rfl, .litInt (n₀ - n₁)⟩
  | mul =>
    obtain ⟨n₀, rfl⟩ := ValHasType.canonical_int hv₀
    obtain ⟨n₁, rfl⟩ := ValHasType.canonical_int hv₁
    exact ⟨.lit (.int (n₀ * n₁)), rfl, .litInt (n₀ * n₁)⟩
  | le =>
    obtain ⟨n₀, rfl⟩ := ValHasType.canonical_int hv₀
    obtain ⟨n₁, rfl⟩ := ValHasType.canonical_int hv₁
    exact ⟨.lit (.bool (decide (n₀ ≤ n₁))), rfl, .litBool (decide (n₀ ≤ n₁))⟩
  | eq =>
    obtain ⟨n₀, rfl⟩ := ValHasType.canonical_int hv₀
    obtain ⟨n₁, rfl⟩ := ValHasType.canonical_int hv₁
    exact ⟨.lit (.bool (decide (n₀ = n₁))), rfl, .litBool (decide (n₀ = n₁))⟩

/-! ## Expression Size and Structural Measures -/

mutual
def Expr.numNodes : Expr → Nat
  | .val _ => 1
  | .var _ => 1
  | .unop _ e => 1 + e.numNodes
  | .binop _ e₀ e₁ => 1 + e₀.numNodes + e₁.numNodes
  | .pair e₀ e₁ => 1 + e₀.numNodes + e₁.numNodes
  | .fst e => 1 + e.numNodes
  | .snd e => 1 + e.numNodes
  | .inl e => 1 + e.numNodes
  | .inr e => 1 + e.numNodes
  | .matchSum e _ e₀ _ e₁ => 1 + e.numNodes + e₀.numNodes + e₁.numNodes
  | .ite ec et ee => 1 + ec.numNodes + et.numNodes + ee.numNodes
  | .letIn _ e₁ e₂ => 1 + e₁.numNodes + e₂.numNodes
  | .lam _ body => 1 + body.numNodes
  | .app ef ea => 1 + ef.numNodes + ea.numNodes
  | .call _ args => 1 + Expr.numNodesList args
  | .magic _ _ args => 1 + Expr.numNodesList args
  | .loop e_init _ e_body => 1 + e_init.numNodes + e_body.numNodes
  | .panic => 1
  | .ub => 1

def Expr.numNodesList : List Expr → Nat
  | [] => 0
  | e :: es => e.numNodes + Expr.numNodesList es
end

mutual
theorem Expr.numNodes_subst (x : Var) (v : Val) (e : Expr) :
    (e.subst x v).numNodes = e.numNodes := by
  match e with
  | .val _ => rfl
  | .var y =>
    dsimp [subst, numNodes]
    split <;> rfl
  | .unop op e =>
    dsimp [subst, numNodes]
    rw [numNodes_subst x v e]
  | .binop op e₀ e₁ =>
    dsimp [subst, numNodes]
    rw [numNodes_subst x v e₀, numNodes_subst x v e₁]
  | .pair e₀ e₁ =>
    dsimp [subst, numNodes]
    rw [numNodes_subst x v e₀, numNodes_subst x v e₁]
  | .fst e =>
    dsimp [subst, numNodes]
    rw [numNodes_subst x v e]
  | .snd e =>
    dsimp [subst, numNodes]
    rw [numNodes_subst x v e]
  | .inl e =>
    dsimp [subst, numNodes]
    rw [numNodes_subst x v e]
  | .inr e =>
    dsimp [subst, numNodes]
    rw [numNodes_subst x v e]
  | .matchSum e x₀ e₀ x₁ e₁ =>
    dsimp [subst, numNodes]
    rw [numNodes_subst x v e]
    split
    · split
      · rfl
      · rw [numNodes_subst x v e₁]
    · split
      · rw [numNodes_subst x v e₀]
      · rw [numNodes_subst x v e₀, numNodes_subst x v e₁]
  | .ite ec et ee =>
    dsimp [subst, numNodes]
    rw [numNodes_subst x v ec, numNodes_subst x v et, numNodes_subst x v ee]
  | .letIn y e₁ e₂ =>
    dsimp [subst, numNodes]
    rw [numNodes_subst x v e₁]
    split
    · rfl
    · rw [numNodes_subst x v e₂]
  | .lam y body =>
    dsimp [subst, numNodes]
    split
    · rfl
    · rw [numNodes_subst x v body]
  | .app ef ea =>
    dsimp [subst, numNodes]
    rw [numNodes_subst x v ef, numNodes_subst x v ea]
  | .call fn args =>
    dsimp [subst, numNodes]
    rw [numNodesList_subst x v args]
  | .magic op τ args =>
    dsimp [subst, numNodes]
    rw [numNodesList_subst x v args]
  | .loop e_init x_acc e_body =>
    dsimp [subst, numNodes]
    rw [numNodes_subst x v e_init]
    split
    · rfl
    · rw [numNodes_subst x v e_body]
  | .panic => rfl
  | .ub => rfl

theorem Expr.numNodesList_subst (x : Var) (v : Val) (es : List Expr) :
    Expr.numNodesList (Expr.substList x v es) = Expr.numNodesList es := by
  match es with
  | [] => rfl
  | e :: es =>
    dsimp [substList, numNodesList]
    rw [numNodes_subst x v e, numNodesList_subst x v es]
end

theorem Expr.numNodesList_mem {e : Expr} {es : List Expr} (h : e ∈ es) :
    e.numNodes ≤ Expr.numNodesList es := by
  induction es with
  | nil => contradiction
  | cons head tail ih =>
    cases h with
    | head =>
      dsimp [Expr.numNodesList]
      omega
    | tail _ hmem =>
      dsimp [Expr.numNodesList]
      have := ih hmem
      omega

theorem List.Forall₂.length_eq {α β : Type _} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Prog.findFun?_mem {prog : Prog} {fn : FunName} {fd : FunDecl}
    (h : prog.findFun? fn = some fd) : fd ∈ prog := by
  dsimp [findFun?] at h
  exact List.mem_of_find?_eq_some h

end LeanDev.HLLC
