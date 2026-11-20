import LeanDev.LLBC.Syntax

namespace LeanDev.HLLC
open LeanDev.LLBC (Var FunName Lit UnOp BinOp)

abbrev MagicName := String

/-! ## Types -/

inductive Ty where
  | bool
  | int
  | unit
  | pair (τ₀ τ₁ : Ty)
  | sum  (τ₀ τ₁ : Ty)
  | fn   (τ_arg τ_ret : Ty)
  | ptr
  deriving DecidableEq, Repr, Inhabited

/-! ## Expressions and Values (Iris Style) -/

mutual
  inductive Expr where
    | val      (v : Val)
    | var      (x : Var)
    | unop     (op : UnOp) (e : Expr)
    | binop    (op : BinOp) (e₀ e₁ : Expr)
    | pair     (e₀ e₁ : Expr)
    | fst      (e : Expr)
    | snd      (e : Expr)
    | inl      (e : Expr)
    | inr      (e : Expr)
    | matchSum (e : Expr) (x₀ : Var) (e₀ : Expr) (x₁ : Var) (e₁ : Expr)
    | ite      (e_cond e_then e_else : Expr)
    | letIn    (x : Var) (e₁ e₂ : Expr)
    | lam      (x : Var) (body : Expr)
    | app      (e_fn e_arg : Expr)
    | call     (fn : FunName) (args : List Expr)
    | magic    (op : MagicName) (retTy : Ty) (args : List Expr)
    | loop     (e_init : Expr) (x_acc : Var) (e_body : Expr)
    | panic
    | ub
    deriving Repr

  inductive Val where
    | lit  (l : Lit)
    | pair (v₀ v₁ : Val)
    | inl  (v : Val)
    | inr  (v : Val)
    | lam  (x : Var) (body : Expr)
    | rawPtr (bi : Nat) (off : Nat)
    deriving Repr
end

instance : Inhabited Expr where
  default := .panic

instance : Inhabited Val where
  default := .lit .unit

mutual
  def Expr.beq : Expr → Expr → Bool
    | .val v₁, .val v₂ => v₁.beq v₂
    | .var x₁, .var x₂ => x₁ == x₂
    | .unop op₁ e₁, .unop op₂ e₂ => op₁ == op₂ && e₁.beq e₂
    | .binop op₁ e₁₀ e₁₁, .binop op₂ e₂₀ e₂₁ => op₁ == op₂ && e₁₀.beq e₂₀ && e₁₁.beq e₂₁
    | .pair e₁₀ e₁₁, .pair e₂₀ e₂₁ => e₁₀.beq e₂₀ && e₁₁.beq e₂₁
    | .fst e₁, .fst e₂ => e₁.beq e₂
    | .snd e₁, .snd e₂ => e₁.beq e₂
    | .inl e₁, .inl e₂ => e₁.beq e₂
    | .inr e₁, .inr e₂ => e₁.beq e₂
    | .matchSum e₁ x₁₀ e₁₀ x₁₁ e₁₁, .matchSum e₂ x₂₀ e₂₀ x₂₁ e₂₁ =>
        e₁.beq e₂ && x₁₀ == x₂₀ && e₁₀.beq e₂₀ && x₁₁ == x₂₁ && e₁₁.beq e₂₁
    | .ite c₁ t₁ e₁, .ite c₂ t₂ e₂ => c₁.beq c₂ && t₁.beq t₂ && e₁.beq e₂
    | .letIn x₁ e₁₁ e₁₂, .letIn x₂ e₂₁ e₂₂ => x₁ == x₂ && e₁₁.beq e₂₁ && e₁₂.beq e₂₂
    | .lam x₁ b₁, .lam x₂ b₂ => x₁ == x₂ && b₁.beq b₂
    | .app f₁ a₁, .app f₂ a₂ => f₁.beq f₂ && a₁.beq a₂
    | .call f₁ as₁, .call f₂ as₂ => f₁ == f₂ && Expr.beqList as₁ as₂
    | .magic op₁ τ₁ as₁, .magic op₂ τ₂ as₂ => op₁ == op₂ && τ₁ == τ₂ && Expr.beqList as₁ as₂
    | .loop i₁ x₁ b₁, .loop i₂ x₂ b₂ => i₁.beq i₂ && x₁ == x₂ && b₁.beq b₂
    | .panic, .panic => true
    | .ub, .ub => true
    | _, _ => false

  def Expr.beqList : List Expr → List Expr → Bool
    | [], [] => true
    | e₁ :: es₁, e₂ :: es₂ => e₁.beq e₂ && Expr.beqList es₁ es₂
    | _, _ => false

  def Val.beq : Val → Val → Bool
    | .lit l₁, .lit l₂ => l₁ == l₂
    | .pair v₁₀ v₁₁, .pair v₂₀ v₂₁ => v₁₀.beq v₂₀ && v₁₁.beq v₂₁
    | .inl v₁, .inl v₂ => v₁.beq v₂
    | .inr v₁, .inr v₂ => v₁.beq v₂
    | .lam x₁ b₁, .lam x₂ b₂ => x₁ == x₂ && b₁.beq b₂
    | .rawPtr b₁ o₁, .rawPtr b₂ o₂ => b₁ == b₂ && o₁ == o₂
    | _, _ => false
end

instance : BEq Expr where
  beq := Expr.beq

instance : BEq Val where
  beq := Val.beq

/-! ## Convenient Value and Expression Helpers -/

@[match_pattern] abbrev Val.bool (b : Bool) : Val := .lit (.bool b)
@[match_pattern] abbrev Val.int (n : Int) : Val := .lit (.int n)
@[match_pattern] abbrev Val.unit : Val := .lit .unit
@[match_pattern] abbrev Val.ptr (bi off : Nat) : Val := .rawPtr bi off

@[match_pattern] abbrev Expr.lit (l : Lit) : Expr := .val (.lit l)
@[match_pattern] abbrev Expr.bool (b : Bool) : Expr := .lit (.bool b)
@[match_pattern] abbrev Expr.int (n : Int) : Expr := .lit (.int n)
@[match_pattern] abbrev Expr.unit : Expr := .lit .unit

/-- Sequential composition: `e₁; e₂ := let _ = e₁ in e₂`. -/
def Expr.seq (e₁ e₂ : Expr) : Expr :=
  .letIn "_" e₁ e₂

/-- Let-pair desugaring: `let (x, y) = e₁ in e₂`. -/
def Expr.letPair (x y : Var) (e₁ e₂ : Expr) (tmp : Var := "_pair_tmp") : Expr :=
  .letIn tmp e₁ (.letIn x (.fst (.var tmp)) (.letIn y (.snd (.var tmp)) e₂))

/-- Assertion: `assert! cond := if cond then () else panic`. -/
def Expr.assert_ (cond : Expr) : Expr :=
  .ite cond .unit .panic

/-! ## Closed-Value Substitution -/

mutual
  def Expr.subst (x : Var) (v : Val) : Expr → Expr
    | .val w => .val w
    | .var y => if y == x then .val v else .var y
    | .unop op e => .unop op (e.subst x v)
    | .binop op e₀ e₁ => .binop op (e₀.subst x v) (e₁.subst x v)
    | .pair e₀ e₁ => .pair (e₀.subst x v) (e₁.subst x v)
    | .fst e => .fst (e.subst x v)
    | .snd e => .snd (e.subst x v)
    | .inl e => .inl (e.subst x v)
    | .inr e => .inr (e.subst x v)
    | .matchSum e x₀ e₀ x₁ e₁ =>
        .matchSum (e.subst x v)
          x₀ (if x₀ == x then e₀ else e₀.subst x v)
          x₁ (if x₁ == x then e₁ else e₁.subst x v)
    | .ite ec et ee => .ite (ec.subst x v) (et.subst x v) (ee.subst x v)
    | .letIn y e₁ e₂ =>
        .letIn y (e₁.subst x v) (if y == x then e₂ else e₂.subst x v)
    | .lam y body =>
        .lam y (if y == x then body else body.subst x v)
    | .app ef ea => .app (ef.subst x v) (ea.subst x v)
    | .call fn args => .call fn (Expr.substList x v args)
    | .magic op τ args => .magic op τ (Expr.substList x v args)
    | .loop e_init x_acc e_body =>
        .loop (e_init.subst x v) x_acc (if x_acc == x then e_body else e_body.subst x v)
    | .panic => .panic
    | .ub => .ub

  def Expr.substList (x : Var) (v : Val) : List Expr → List Expr
    | [] => []
    | e :: es => e.subst x v :: Expr.substList x v es
end

/-- Substitute multiple variable bindings sequentially from left to right. -/
def Expr.substMany (e : Expr) (bs : List (Var × Val)) : Expr :=
  bs.foldl (fun acc (x, v) => acc.subst x v) e

@[simp] theorem Expr.subst_ub (x : Var) (v : Val) : Expr.ub.subst x v = .ub := rfl

@[simp] theorem Expr.substMany_ub (bs : List (Var × Val)) : Expr.ub.substMany bs = .ub := by
  induction bs with
  | nil => rfl
  | cons p bs ih =>
    rcases p with ⟨x, v⟩
    simpa [Expr.substMany] using ih

mutual
  /-- Syntactic free-variable containment check in an HLLC expression. -/
  def Expr.hasVar (x : Var) : Expr → Bool
    | .val _ => false
    | .var y => y == x
    | .unop _ e => e.hasVar x
    | .binop _ e₀ e₁ => e₀.hasVar x || e₁.hasVar x
    | .pair e₀ e₁ => e₀.hasVar x || e₁.hasVar x
    | .fst e => e.hasVar x
    | .snd e => e.hasVar x
    | .inl e => e.hasVar x
    | .inr e => e.hasVar x
    | .matchSum e x₀ e₀ x₁ e₁ => e.hasVar x || (x₀ != x && e₀.hasVar x) || (x₁ != x && e₁.hasVar x)
    | .ite ec et ee => ec.hasVar x || et.hasVar x || ee.hasVar x
    | .letIn y e₁ e₂ => e₁.hasVar x || (y != x && e₂.hasVar x)
    | .lam y body => y != x && body.hasVar x
    | .app ef ea => ef.hasVar x || ea.hasVar x
    | .call _ args => Expr.hasVarList x args
    | .magic _ _ args => Expr.hasVarList x args
    | .loop e_init x_acc e_body => e_init.hasVar x || (x_acc != x && e_body.hasVar x)
    | .panic => false
    | .ub => false

  def Expr.hasVarList (x : Var) : List Expr → Bool
    | [] => false
    | e :: es => e.hasVar x || Expr.hasVarList x es
end

/-! ## Function Declarations and Programs -/

structure FunDecl where
  name   : FunName
  params : List (Var × Ty)
  retTy  : Ty
  body   : Expr
  deriving Repr, Inhabited

abbrev Prog := List FunDecl

def Prog.findFun? (prog : Prog) (f : FunName) : Option FunDecl :=
  prog.find? (fun d => d.name == f)

/-! ## Magic- & UB-Free Safe Fragment Predicates -/

mutual
  /-- Recognizes the safe total/panic-only HLLC syntactic fragment free of both `.magic` and `.ub`. -/
  def Expr.hasNoMagic : Expr → Bool
    | .val v => v.hasNoMagic
    | .var _ => true
    | .unop _ e => e.hasNoMagic
    | .binop _ e₀ e₁ => e₀.hasNoMagic && e₁.hasNoMagic
    | .pair e₀ e₁ => e₀.hasNoMagic && e₁.hasNoMagic
    | .fst e => e.hasNoMagic
    | .snd e => e.hasNoMagic
    | .inl e => e.hasNoMagic
    | .inr e => e.hasNoMagic
    | .matchSum e _ e₀ _ e₁ => e.hasNoMagic && e₀.hasNoMagic && e₁.hasNoMagic
    | .ite ec et ee => ec.hasNoMagic && et.hasNoMagic && ee.hasNoMagic
    | .letIn _ e₁ e₂ => e₁.hasNoMagic && e₂.hasNoMagic
    | .lam _ body => body.hasNoMagic
    | .app ef ea => ef.hasNoMagic && ea.hasNoMagic
    | .call _ args => Expr.hasNoMagicList args
    | .magic _ _ _ => false
    | .loop e_init _ e_body => e_init.hasNoMagic && e_body.hasNoMagic
    | .panic => true
    | .ub => false

  def Expr.hasNoMagicList : List Expr → Bool
    | [] => true
    | e :: es => e.hasNoMagic && Expr.hasNoMagicList es

  def Val.hasNoMagic : Val → Bool
    | .lit _ | .rawPtr _ _ => true
    | .pair v₀ v₁ => v₀.hasNoMagic && v₁.hasNoMagic
    | .inl v => v.hasNoMagic
    | .inr v => v.hasNoMagic
    | .lam _ body => body.hasNoMagic
end

def FunDecl.hasNoMagic (fd : FunDecl) : Bool :=
  fd.body.hasNoMagic

def Prog.hasNoMagic (prog : Prog) : Bool :=
  prog.all FunDecl.hasNoMagic

@[simp] theorem Expr.hasNoMagic_val (v : Val) : (Expr.val v).hasNoMagic = v.hasNoMagic := rfl
@[simp] theorem Expr.hasNoMagic_var (x : Var) : (Expr.var x).hasNoMagic = true := rfl
@[simp] theorem Expr.hasNoMagic_unop (op : UnOp) (e : Expr) :
    (Expr.unop op e).hasNoMagic = e.hasNoMagic := rfl
@[simp] theorem Expr.hasNoMagic_binop (op : BinOp) (e₀ e₁ : Expr) :
    (Expr.binop op e₀ e₁).hasNoMagic = (e₀.hasNoMagic && e₁.hasNoMagic) := rfl
@[simp] theorem Expr.hasNoMagic_pair (e₀ e₁ : Expr) :
    (Expr.pair e₀ e₁).hasNoMagic = (e₀.hasNoMagic && e₁.hasNoMagic) := rfl
@[simp] theorem Expr.hasNoMagic_fst (e : Expr) : (Expr.fst e).hasNoMagic = e.hasNoMagic := rfl
@[simp] theorem Expr.hasNoMagic_snd (e : Expr) : (Expr.snd e).hasNoMagic = e.hasNoMagic := rfl
@[simp] theorem Expr.hasNoMagic_inl (e : Expr) : (Expr.inl e).hasNoMagic = e.hasNoMagic := rfl
@[simp] theorem Expr.hasNoMagic_inr (e : Expr) : (Expr.inr e).hasNoMagic = e.hasNoMagic := rfl
@[simp] theorem Expr.hasNoMagic_matchSum (e : Expr) (x₀ : Var) (e₀ : Expr) (x₁ : Var) (e₁ : Expr) :
    (Expr.matchSum e x₀ e₀ x₁ e₁).hasNoMagic =
      (e.hasNoMagic && e₀.hasNoMagic && e₁.hasNoMagic) := rfl
@[simp] theorem Expr.hasNoMagic_ite (ec et ee : Expr) :
    (Expr.ite ec et ee).hasNoMagic = (ec.hasNoMagic && et.hasNoMagic && ee.hasNoMagic) := rfl
@[simp] theorem Expr.hasNoMagic_letIn (x : Var) (e₁ e₂ : Expr) :
    (Expr.letIn x e₁ e₂).hasNoMagic = (e₁.hasNoMagic && e₂.hasNoMagic) := rfl
@[simp] theorem Expr.hasNoMagic_lam (x : Var) (body : Expr) :
    (Expr.lam x body).hasNoMagic = body.hasNoMagic := rfl
@[simp] theorem Expr.hasNoMagic_app (ef ea : Expr) :
    (Expr.app ef ea).hasNoMagic = (ef.hasNoMagic && ea.hasNoMagic) := rfl
@[simp] theorem Expr.hasNoMagic_call (fn : FunName) (args : List Expr) :
    (Expr.call fn args).hasNoMagic = Expr.hasNoMagicList args := rfl
@[simp] theorem Expr.hasNoMagic_magic (op : MagicName) (τ : Ty) (args : List Expr) :
    (Expr.magic op τ args).hasNoMagic = false := rfl
@[simp] theorem Expr.hasNoMagic_loop (e_init : Expr) (x_acc : Var) (e_body : Expr) :
    (Expr.loop e_init x_acc e_body).hasNoMagic = (e_init.hasNoMagic && e_body.hasNoMagic) := rfl
@[simp] theorem Expr.hasNoMagic_panic : Expr.panic.hasNoMagic = true := rfl
@[simp] theorem Expr.hasNoMagic_ub : Expr.ub.hasNoMagic = false := rfl

@[simp] theorem Expr.hasNoMagicList_nil : Expr.hasNoMagicList [] = true := rfl
@[simp] theorem Expr.hasNoMagicList_cons (e : Expr) (es : List Expr) :
    Expr.hasNoMagicList (e :: es) = (e.hasNoMagic && Expr.hasNoMagicList es) := rfl

@[simp] theorem Val.hasNoMagic_lit (l : Lit) : (Val.lit l).hasNoMagic = true := rfl
@[simp] theorem Val.hasNoMagic_pair (v₀ v₁ : Val) :
    (Val.pair v₀ v₁).hasNoMagic = (v₀.hasNoMagic && v₁.hasNoMagic) := rfl
@[simp] theorem Val.hasNoMagic_inl (v : Val) : (Val.inl v).hasNoMagic = v.hasNoMagic := rfl
@[simp] theorem Val.hasNoMagic_inr (v : Val) : (Val.inr v).hasNoMagic = v.hasNoMagic := rfl
@[simp] theorem Val.hasNoMagic_lam (x : Var) (body : Expr) :
    (Val.lam x body).hasNoMagic = body.hasNoMagic := rfl
@[simp] theorem Val.hasNoMagic_rawPtr (bi off : Nat) :
    (Val.rawPtr bi off).hasNoMagic = true := rfl

theorem Expr.hasNoMagicList_mem {e : Expr} {es : List Expr}
    (hes : Expr.hasNoMagicList es = true) (he : e ∈ es) : e.hasNoMagic = true := by
  induction es with
  | nil => contradiction
  | cons a rest ih =>
    simp only [hasNoMagicList_cons, Bool.and_eq_true] at hes
    rcases List.mem_cons.mp he with rfl | hmem
    · exact hes.1
    · exact ih hes.2 hmem

mutual
  @[simp] theorem Expr.hasNoMagic_subst {x : Var} {v : Val} (hv : v.hasNoMagic = true) :
      ∀ (e : Expr), (e.subst x v).hasNoMagic = e.hasNoMagic
    | .val _ => rfl
    | .var y => by
        dsimp only [Expr.subst, Expr.hasNoMagic]
        split <;> simp [hv]
    | .unop _ e => by simp [Expr.subst, Expr.hasNoMagic_subst hv e]
    | .binop _ e₀ e₁ => by
        simp [Expr.subst, Expr.hasNoMagic_subst hv e₀, Expr.hasNoMagic_subst hv e₁]
    | .pair e₀ e₁ => by
        simp [Expr.subst, Expr.hasNoMagic_subst hv e₀, Expr.hasNoMagic_subst hv e₁]
    | .fst e => by simp [Expr.subst, Expr.hasNoMagic_subst hv e]
    | .snd e => by simp [Expr.subst, Expr.hasNoMagic_subst hv e]
    | .inl e => by simp [Expr.subst, Expr.hasNoMagic_subst hv e]
    | .inr e => by simp [Expr.subst, Expr.hasNoMagic_subst hv e]
    | .matchSum e x₀ e₀ x₁ e₁ => by
        dsimp only [Expr.subst]
        simp only [Expr.hasNoMagic_matchSum, Expr.hasNoMagic_subst hv e]
        have h₀ : (if x₀ == x then e₀ else e₀.subst x v).hasNoMagic = e₀.hasNoMagic := by
          split
          · rfl
          · exact Expr.hasNoMagic_subst hv e₀
        have h₁ : (if x₁ == x then e₁ else e₁.subst x v).hasNoMagic = e₁.hasNoMagic := by
          split
          · rfl
          · exact Expr.hasNoMagic_subst hv e₁
        rw [h₀, h₁]
    | .ite ec et ee => by
        simp [Expr.subst, Expr.hasNoMagic_subst hv ec, Expr.hasNoMagic_subst hv et,
          Expr.hasNoMagic_subst hv ee]
    | .letIn y e₁ e₂ => by
        dsimp only [Expr.subst]
        simp only [Expr.hasNoMagic_letIn, Expr.hasNoMagic_subst hv e₁]
        have h₂ : (if y == x then e₂ else e₂.subst x v).hasNoMagic = e₂.hasNoMagic := by
          split
          · rfl
          · exact Expr.hasNoMagic_subst hv e₂
        rw [h₂]
    | .lam y body => by
        dsimp only [Expr.subst]
        simp only [Expr.hasNoMagic_lam]
        split
        · rfl
        · exact Expr.hasNoMagic_subst hv body
    | .app ef ea => by
        simp [Expr.subst, Expr.hasNoMagic_subst hv ef, Expr.hasNoMagic_subst hv ea]
    | .call _ args => by
        simp [Expr.subst, Expr.hasNoMagicList_substList hv args]
    | .magic _ _ _ => rfl
    | .loop e_init x_acc e_body => by
        dsimp only [Expr.subst]
        simp only [Expr.hasNoMagic_loop, Expr.hasNoMagic_subst hv e_init]
        have hb : (if x_acc == x then e_body else e_body.subst x v).hasNoMagic = e_body.hasNoMagic := by
          split
          · rfl
          · exact Expr.hasNoMagic_subst hv e_body
        rw [hb]
    | .panic => rfl
    | .ub => rfl

  @[simp] theorem Expr.hasNoMagicList_substList {x : Var} {v : Val} (hv : v.hasNoMagic = true) :
      ∀ (es : List Expr), Expr.hasNoMagicList (Expr.substList x v es) = Expr.hasNoMagicList es
    | [] => rfl
    | e :: es => by
        simp [Expr.substList, Expr.hasNoMagic_subst hv e, Expr.hasNoMagicList_substList hv es]
end

@[simp] theorem Expr.hasNoMagic_substMany (e : Expr) (bs : List (Var × Val))
    (hbs : ∀ p ∈ bs, p.2.hasNoMagic = true) :
    (e.substMany bs).hasNoMagic = e.hasNoMagic := by
  induction bs generalizing e with
  | nil => rfl
  | cons b bs ih =>
    rcases b with ⟨x, v⟩
    have hv : v.hasNoMagic = true := hbs (x, v) List.mem_cons_self
    have hrest : ∀ p ∈ bs, p.2.hasNoMagic = true := fun p hp => hbs p (List.mem_cons_of_mem _ hp)
    simpa [Expr.substMany, Expr.hasNoMagic_subst hv] using ih (e.subst x v) hrest

theorem Expr.hasNoMagic_substMany_zip (e : Expr) (xs : List Var) (vs : List Val)
    (hvs : ∀ v ∈ vs, v.hasNoMagic = true) :
    (e.substMany (xs.zip vs)).hasNoMagic = e.hasNoMagic := by
  apply Expr.hasNoMagic_substMany
  intro p hp
  exact hvs p.2 (List.of_mem_zip hp).2

theorem Prog.hasNoMagic_findFun? {prog : Prog} {fn : FunName} {fd : FunDecl}
    (hprog : prog.hasNoMagic = true) (hfind : prog.findFun? fn = some fd) :
    fd.body.hasNoMagic = true := by
  have hmem : fd ∈ prog := List.mem_of_find?_eq_some hfind
  simp only [Prog.hasNoMagic, List.all_eq_true] at hprog
  exact hprog fd hmem

/-! ## Pure Literal Operator Evaluation -/

def evalUnOp : UnOp → Val → Option Val
  | .neg, .lit (.int n) => some (.lit (.int (-n)))
  | .not, .lit (.bool b) => some (.lit (.bool (!b)))
  | _, _ => none

def evalBinOp : BinOp → Val → Val → Option Val
  | .add, .lit (.int n₀), .lit (.int n₁) => some (.lit (.int (n₀ + n₁)))
  | .sub, .lit (.int n₀), .lit (.int n₁) => some (.lit (.int (n₀ - n₁)))
  | .mul, .lit (.int n₀), .lit (.int n₁) => some (.lit (.int (n₀ * n₁)))
  | .le,  .lit (.int n₀), .lit (.int n₁) => some (.lit (.bool (decide (n₀ ≤ n₁))))
  | .eq,  .lit (.int n₀), .lit (.int n₁) => some (.lit (.bool (decide (n₀ = n₁))))
  | _, _, _ => none

end LeanDev.HLLC
