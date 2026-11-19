/-
  Runtime Outcomes (`RtVal`), Canonical Invariant Ghost Bundle (`InvGF`),
  Syntactic Size (`Expr.synSize`), and Evaluation Contexts (`EctxItem`, `Ectx`)
  for the Syntactic Iris WP of `HLLC`.
-/
import LeanDev.HLLC.Syntax
import Iris.BI
import Iris.Std.CoPset
import Iris.Instances.IProp
import Iris.Instances.Lib.FUpd

namespace LeanDev.HLLC.Iris

open LeanDev.LLBC (Var FunName Lit UnOp BinOp)
open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE

/-! ## 1. Runtime Outcomes (`RtVal`) & Panic-Bubbling Bind -/

/-- Runtime outcome values in `HLLC.Iris`: either a normal value `v : Val`
    or a bubbling `panic` outcome. -/
inductive RtVal where
  | val (v : Val)
  | panic
  deriving Repr, Inhabited

namespace RtVal

@[match_pattern] abbrev lit (l : Lit) : RtVal := .val (.lit l)
@[match_pattern] abbrev bool (b : Bool) : RtVal := .val (.bool b)
@[match_pattern] abbrev int (n : Int) : RtVal := .val (.int n)
@[match_pattern] abbrev unit : RtVal := .val .unit

end RtVal

/-- Postcondition type over `RtVal` in `IProp GF`. -/
abbrev Post (GF : BundledGFunctors) := RtVal → IProp GF

/-- Continuation / WP-transformer type in `IProp GF`. -/
abbrev Cont (GF : BundledGFunctors) := Expr → Post GF → IProp GF

/-- Panic-bubbling monadic bind on postconditions:
    forwards `.panic` directly to `Φ .panic` and passes normal values `v : Val` to `f v`. -/
def bindVal {PROP : Type u} (Φ : RtVal → PROP) (f : Val → PROP) : RtVal → PROP
  | .panic => Φ .panic
  | .val v => f v

@[simp] theorem bindVal_panic {PROP : Type u} (Φ : RtVal → PROP) (f : Val → PROP) :
    bindVal Φ f .panic = Φ .panic := rfl

@[simp] theorem bindVal_val {PROP : Type u} (Φ : RtVal → PROP) (f : Val → PROP) (v : Val) :
    bindVal Φ f (.val v) = f v := rfl

@[simp] theorem bindVal_eta {PROP : Type u} (Φ : RtVal → PROP) :
    bindVal Φ (fun v => Φ (.val v)) = Φ := by
  funext r
  cases r <;> rfl

/-- Minimal canonical `BundledGFunctors` bundle supporting Iris invariants and fancy updates
    (`InvGpreS InvGF`). -/
def InvGF : BundledGFunctors
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨constOF CoPsetDisjL⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 3 => ⟨Auth.AuthURF (constOF Credit)⟩
  | _ => ⟨constOF Unit⟩

instance instInvGpreS_InvGF : InvGpreS InvGF where
  toWsatGpreS := by
    constructor
    · exists 0
    · exists 1
    · exists 2
  toLcGpreS := by
    constructor
    · exists 3

/-! ## 2. Substitution-Invariant Syntactic Size (`synSize`) -/

mutual
  /-- Count of non-leaf expression formers in `Expr`.
      Leaf expressions (`.val`, `.var`, `.lam`, `.panic`, `.ub`) have size `0`, so closed-value
      substitution `e.subst x v` preserves `synSize` identically. -/
  def synSize : Expr → Nat
    | .val _ => 0
    | .var _ => 0
    | .lam _ _ => 0
    | .panic => 0
    | .ub => 0
    | .unop _ e => synSize e + 1
    | .binop _ e₀ e₁ => synSize e₀ + synSize e₁ + 1
    | .pair e₀ e₁ => synSize e₀ + synSize e₁ + 1
    | .fst e => synSize e + 1
    | .snd e => synSize e + 1
    | .inl e => synSize e + 1
    | .inr e => synSize e + 1
    | .matchSum e _ e₀ _ e₁ => synSize e + synSize e₀ + synSize e₁ + 1
    | .ite ec et ee => synSize ec + synSize et + synSize ee + 1
    | .letIn _ e₁ e₂ => synSize e₁ + synSize e₂ + 1
    | .app ef ea => synSize ef + synSize ea + 1
    | .call _ args => synSizeList args + 1
    | .magic _ _ args => synSizeList args + 1
    | .loop e_init _ e_body => synSize e_init + synSize e_body + 1

  /-- Syntactic size of an argument expression list. -/
  def synSizeList : List Expr → Nat
    | [] => 0
    | e :: es => synSize e + synSizeList es + 1
end

mutual
  @[simp]
  theorem synSize_subst (x : Var) (v : Val) : ∀ e : Expr, synSize (e.subst x v) = synSize e
    | .val _ => rfl
    | .var _ => by simp only [Expr.subst]; split <;> rfl
    | .lam _ _ => rfl
    | .panic => rfl
    | .ub => rfl
    | .unop _ e => by simp [Expr.subst, synSize, synSize_subst x v e]
    | .binop _ e₀ e₁ => by
        simp [Expr.subst, synSize, synSize_subst x v e₀, synSize_subst x v e₁]
    | .pair e₀ e₁ => by
        simp [Expr.subst, synSize, synSize_subst x v e₀, synSize_subst x v e₁]
    | .fst e => by simp [Expr.subst, synSize, synSize_subst x v e]
    | .snd e => by simp [Expr.subst, synSize, synSize_subst x v e]
    | .inl e => by simp [Expr.subst, synSize, synSize_subst x v e]
    | .inr e => by simp [Expr.subst, synSize, synSize_subst x v e]
    | .matchSum e x₀ e₀ x₁ e₁ => by
        have h := synSize_subst x v e
        have h₀ : synSize (if x₀ == x then e₀ else e₀.subst x v) = synSize e₀ := by
          split
          · rfl
          · exact synSize_subst x v e₀
        have h₁ : synSize (if x₁ == x then e₁ else e₁.subst x v) = synSize e₁ := by
          split
          · rfl
          · exact synSize_subst x v e₁
        simp only [Expr.subst, synSize, h, h₀, h₁]
    | .ite ec et ee => by
        simp [Expr.subst, synSize,
          synSize_subst x v ec, synSize_subst x v et, synSize_subst x v ee]
    | .letIn y e₁ e₂ => by
        have h₁ := synSize_subst x v e₁
        have h₂ : synSize (if y == x then e₂ else e₂.subst x v) = synSize e₂ := by
          split
          · rfl
          · exact synSize_subst x v e₂
        simp only [Expr.subst, synSize, h₁, h₂]
    | .app ef ea => by
        simp [Expr.subst, synSize, synSize_subst x v ef, synSize_subst x v ea]
    | .call _ args => by
        simp [Expr.subst, synSize, synSizeList_substList x v args]
    | .magic _ _ args => by
        simp [Expr.subst, synSize, synSizeList_substList x v args]
    | .loop e_init x_acc e_body => by
        have hi := synSize_subst x v e_init
        have hb : synSize (if x_acc == x then e_body else e_body.subst x v) = synSize e_body := by
          split
          · rfl
          · exact synSize_subst x v e_body
        simp only [Expr.subst, synSize, hi, hb]

  @[simp]
  theorem synSizeList_substList (x : Var) (v : Val) :
      ∀ es : List Expr, synSizeList (Expr.substList x v es) = synSizeList es
    | [] => rfl
    | e :: es => by
        simp [Expr.substList, synSizeList,
          synSize_subst x v e, synSizeList_substList x v es]
end

@[simp]
theorem synSize_substMany (e : Expr) (bs : List (Var × Val)) :
    synSize (e.substMany bs) = synSize e := by
  induction bs generalizing e with
  | nil => rfl
  | cons b bs ih =>
    rcases b with ⟨x, v⟩
    simpa [Expr.substMany] using ih (e.subst x v)

mutual
  /-- Substituting a variable `x` that does not occur free in `e` leaves `e` unchanged. -/
  theorem subst_of_hasVar_false (x : Var) (v : Val) :
      ∀ (e : Expr), e.hasVar x = Bool.false → e.subst x v = e
    | .val _, _ => rfl
    | .var y, h => by
        dsimp only [Expr.hasVar, Expr.subst] at h ⊢
        rw [h]; rfl
    | .panic, _ => rfl
    | .ub, _ => rfl
    | .unop op e, h => by
        dsimp only [Expr.hasVar, Expr.subst] at h ⊢
        rw [subst_of_hasVar_false x v e h]
    | .binop op e₀ e₁, h => by
        simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
        simp only [Expr.subst,
          subst_of_hasVar_false x v e₀ h.1, subst_of_hasVar_false x v e₁ h.2]
    | .pair e₀ e₁, h => by
        simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
        simp only [Expr.subst,
          subst_of_hasVar_false x v e₀ h.1, subst_of_hasVar_false x v e₁ h.2]
    | .fst e, h => by
        dsimp only [Expr.hasVar, Expr.subst] at h ⊢
        rw [subst_of_hasVar_false x v e h]
    | .snd e, h => by
        dsimp only [Expr.hasVar, Expr.subst] at h ⊢
        rw [subst_of_hasVar_false x v e h]
    | .inl e, h => by
        dsimp only [Expr.hasVar, Expr.subst] at h ⊢
        rw [subst_of_hasVar_false x v e h]
    | .inr e, h => by
        dsimp only [Expr.hasVar, Expr.subst] at h ⊢
        rw [subst_of_hasVar_false x v e h]
    | .matchSum e x₀ e₀ x₁ e₁, h => by
        simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
        rcases h with ⟨⟨he, h₀⟩, h₁⟩
        dsimp only [Expr.subst]
        rw [subst_of_hasVar_false x v e he]
        have he₀ : (if x₀ == x then e₀ else e₀.subst x v) = e₀ := by
          cases hx₀ : (x₀ == x)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            simp only [bne, hx₀, Bool.not_false, Bool.true_and] at h₀
            exact subst_of_hasVar_false x v e₀ h₀
          · rfl
        have he₁ : (if x₁ == x then e₁ else e₁.subst x v) = e₁ := by
          cases hx₁ : (x₁ == x)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            simp only [bne, hx₁, Bool.not_false, Bool.true_and] at h₁
            exact subst_of_hasVar_false x v e₁ h₁
          · rfl
        rw [he₀, he₁]
    | .ite ec et ee, h => by
        simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
        rcases h with ⟨⟨hc, ht⟩, he⟩
        simp only [Expr.subst,
          subst_of_hasVar_false x v ec hc,
          subst_of_hasVar_false x v et ht,
          subst_of_hasVar_false x v ee he]
    | .letIn y e₁ e₂, h => by
        simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
        rcases h with ⟨h₁, h₂⟩
        dsimp only [Expr.subst]
        rw [subst_of_hasVar_false x v e₁ h₁]
        cases hy : (y == x)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [bne, hy, Bool.not_false, Bool.true_and] at h₂
          rw [subst_of_hasVar_false x v e₂ h₂]
        · rfl
    | .lam y body, h => by
        dsimp only [Expr.hasVar, Expr.subst] at h ⊢
        cases hy : (y == x)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [bne, hy, Bool.not_false, Bool.true_and] at h
          rw [subst_of_hasVar_false x v body h]
        · rfl
    | .app ef ea, h => by
        simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
        simp only [Expr.subst,
          subst_of_hasVar_false x v ef h.1, subst_of_hasVar_false x v ea h.2]
    | .call fn args, h => by
        dsimp only [Expr.hasVar, Expr.subst] at h ⊢
        rw [substList_of_hasVarList_false x v args h]
    | .magic op τ args, h => by
        dsimp only [Expr.hasVar, Expr.subst] at h ⊢
        rw [substList_of_hasVarList_false x v args h]
    | .loop e_init x_acc e_body, h => by
        simp only [Expr.hasVar, Bool.or_eq_false_iff] at h
        rcases h with ⟨hi, hb⟩
        dsimp only [Expr.subst]
        rw [subst_of_hasVar_false x v e_init hi]
        cases hx : (x_acc == x)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [bne, hx, Bool.not_false, Bool.true_and] at hb
          rw [subst_of_hasVar_false x v e_body hb]
        · rfl

  theorem substList_of_hasVarList_false (x : Var) (v : Val) :
      ∀ (es : List Expr), Expr.hasVarList x es = Bool.false → Expr.substList x v es = es
    | [], _ => rfl
    | e :: es, h => by
        simp only [Expr.hasVarList, Bool.or_eq_false_iff] at h
        simp only [Expr.substList,
          subst_of_hasVar_false x v e h.1,
          substList_of_hasVarList_false x v es h.2]
end

/-! ## 3. Evaluation Contexts (`EctxItem` and `Ectx`) for `WP-bind` -/

/-- Single-hole call-by-value evaluation context items for `HLLC.Expr`. -/
inductive EctxItem where
  | unop     (op : UnOp)
  | binopL   (op : BinOp) (e₁ : Expr)
  | binopR   (op : BinOp) (v₀ : Val)
  | pairL    (e₁ : Expr)
  | pairR    (v₀ : Val)
  | fst
  | snd
  | inl
  | inr
  | matchSum (x₀ : Var) (e₀ : Expr) (x₁ : Var) (e₁ : Expr)
  | ite      (e_then e_else : Expr)
  | letIn    (x : Var) (e₂ : Expr)
  | appL     (e_arg : Expr)
  | appR     (v_fn : Val)
  | callArg  (fn : FunName) (before : List Val) (after : List Expr)
  | magicArg (op : MagicName) (retTy : Ty) (before : List Val) (after : List Expr)
  | loopInit (x_acc : Var) (e_body : Expr)
  deriving Repr

namespace EctxItem

/-- Map a list of `HLLC.Val`s to value expressions `Expr.val`. -/
def valExprs (vs : List Val) : List Expr :=
  vs.map Expr.val

@[simp] theorem valExprs_nil : valExprs [] = [] := rfl
@[simp] theorem valExprs_cons (v : Val) (vs : List Val) :
    valExprs (v :: vs) = .val v :: valExprs vs := rfl
@[simp] theorem valExprs_append (vs₁ vs₂ : List Val) :
    valExprs (vs₁ ++ vs₂) = valExprs vs₁ ++ valExprs vs₂ := List.map_append

/-- Plug an expression `e` into a single evaluation context item `Ki`. -/
def fillItem (Ki : EctxItem) (e : Expr) : Expr :=
  match Ki with
  | .unop op => .unop op e
  | .binopL op e₁ => .binop op e e₁
  | .binopR op v₀ => .binop op (.val v₀) e
  | .pairL e₁ => .pair e e₁
  | .pairR v₀ => .pair (.val v₀) e
  | .fst => .fst e
  | .snd => .snd e
  | .inl => .inl e
  | .inr => .inr e
  | .matchSum x₀ e₀ x₁ e₁ => .matchSum e x₀ e₀ x₁ e₁
  | .ite et ee => .ite e et ee
  | .letIn x e₂ => .letIn x e e₂
  | .appL ea => .app e ea
  | .appR vf => .app (.val vf) e
  | .callArg fn before after => .call fn (valExprs before ++ e :: after)
  | .magicArg op retTy before after => .magic op retTy (valExprs before ++ e :: after)
  | .loopInit x_acc e_body => .loop e x_acc e_body

end EctxItem

/-- Multi-hole inside-out evaluation contexts `K : List EctxItem`
    (matching Iris's `EctxItemLanguage.fill` convention: head is innermost). -/
abbrev Ectx := List EctxItem

namespace Ectx

/-- Plug `e` into an evaluation context `K : Ectx` (from innermost item to outermost). -/
def fill (K : Ectx) (e : Expr) : Expr :=
  K.foldl (fun acc Ki => Ki.fillItem acc) e

@[simp] theorem fill_nil (e : Expr) : fill [] e = e := rfl

@[simp] theorem fill_cons (Ki : EctxItem) (K : Ectx) (e : Expr) :
    fill (Ki :: K) e = fill K (Ki.fillItem e) := rfl

theorem fill_append (K₁ K₂ : Ectx) (e : Expr) :
    fill (K₁ ++ K₂) e = fill K₂ (fill K₁ e) :=
  List.foldl_append

@[simp] theorem fill_singleton (Ki : EctxItem) (e : Expr) :
    fill [Ki] e = Ki.fillItem e := rfl

end Ectx

/-! ## 4. Function-Level Evaluation Contexts (`IsEctx`) -/

/-- A function `K : Expr → Expr` is a (call-by-value) evaluation context if it is the plugging
    function `Ectx.fill ectx` of some `ectx : Ectx`. Instances cover the identity, composition, and
    every single-hole CBV evaluation-context constructor of `HLLC.Expr`, so that evaluation contexts
    written as ordinary Lean lambdas (e.g. `fun e => .letIn x e e₂`) are recognised automatically. -/
class IsEctx (K : Expr → Expr) where
  /-- The underlying inside-out evaluation context. -/
  ectx : Ectx
  /-- `K` plugs exactly like `ectx`. -/
  fill_eq : ∀ e, K e = ectx.fill e

namespace IsEctx

/-- Build an `IsEctx` instance from an explicit `Ectx`. -/
@[instance_reducible] def ofEctx (K : Ectx) : IsEctx (fun e => K.fill e) := ⟨K, fun _ => rfl⟩

/-- Extend an evaluation context `K` by one outer frame `Ki`. -/
@[instance_reducible] def snoc {K : Expr → Expr} (h : IsEctx K) (Ki : EctxItem) :
    IsEctx (fun e => Ki.fillItem (K e)) :=
  ⟨h.ectx ++ [Ki], fun e => by rw [Ectx.fill_append, ← h.fill_eq, Ectx.fill_singleton]⟩

instance instId : IsEctx (fun e => e) := ⟨[], fun _ => rfl⟩

instance (priority := low) instComp (K₁ K₂ : Expr → Expr) [h₁ : IsEctx K₁] [h₂ : IsEctx K₂] :
    IsEctx (fun e => K₁ (K₂ e)) :=
  ⟨h₂.ectx ++ h₁.ectx, fun e => by rw [Ectx.fill_append, ← h₂.fill_eq, ← h₁.fill_eq]⟩

instance instFill (K : Ectx) : IsEctx (fun e => K.fill e) := ⟨K, fun _ => rfl⟩

instance instUnop (op : UnOp) (K : Expr → Expr) [h : IsEctx K] :
    IsEctx (fun e => .unop op (K e)) :=
  snoc h (.unop op)

instance instBinopL (op : BinOp) (K : Expr → Expr) [h : IsEctx K] (e₁ : Expr) :
    IsEctx (fun e => .binop op (K e) e₁) :=
  snoc h (.binopL op e₁)

instance instBinopR (op : BinOp) (v₀ : Val) (K : Expr → Expr) [h : IsEctx K] :
    IsEctx (fun e => .binop op (.val v₀) (K e)) :=
  snoc h (.binopR op v₀)

instance instPairL (K : Expr → Expr) [h : IsEctx K] (e₁ : Expr) :
    IsEctx (fun e => .pair (K e) e₁) :=
  snoc h (.pairL e₁)

instance instPairR (v₀ : Val) (K : Expr → Expr) [h : IsEctx K] :
    IsEctx (fun e => .pair (.val v₀) (K e)) :=
  snoc h (.pairR v₀)

instance instFst (K : Expr → Expr) [h : IsEctx K] : IsEctx (fun e => .fst (K e)) :=
  snoc h .fst

instance instSnd (K : Expr → Expr) [h : IsEctx K] : IsEctx (fun e => .snd (K e)) :=
  snoc h .snd

instance instInl (K : Expr → Expr) [h : IsEctx K] : IsEctx (fun e => .inl (K e)) :=
  snoc h .inl

instance instInr (K : Expr → Expr) [h : IsEctx K] : IsEctx (fun e => .inr (K e)) :=
  snoc h .inr

instance instMatchSum (K : Expr → Expr) [h : IsEctx K] (x₀ : Var) (e₀ : Expr) (x₁ : Var) (e₁ : Expr) :
    IsEctx (fun e => .matchSum (K e) x₀ e₀ x₁ e₁) :=
  snoc h (.matchSum x₀ e₀ x₁ e₁)

instance instIte (K : Expr → Expr) [h : IsEctx K] (et ee : Expr) :
    IsEctx (fun e => .ite (K e) et ee) :=
  snoc h (.ite et ee)

instance instLetIn (x : Var) (K : Expr → Expr) [h : IsEctx K] (e₂ : Expr) :
    IsEctx (fun e => .letIn x (K e) e₂) :=
  snoc h (.letIn x e₂)

instance instAppL (K : Expr → Expr) [h : IsEctx K] (ea : Expr) :
    IsEctx (fun e => .app (K e) ea) :=
  snoc h (.appL ea)

instance instAppR (vf : Val) (K : Expr → Expr) [h : IsEctx K] :
    IsEctx (fun e => .app (.val vf) (K e)) :=
  snoc h (.appR vf)

instance instLoopInit (K : Expr → Expr) [h : IsEctx K] (x_acc : Var) (e_body : Expr) :
    IsEctx (fun e => .loop (K e) x_acc e_body) :=
  snoc h (.loopInit x_acc e_body)

/-! Eta-reduced single-frame contexts (`fun e => .fst e` is indexed as `Expr.fst` by instance
    resolution, so these are needed in addition to the `K`-nested versions above). -/

instance instUnop' (op : UnOp) : IsEctx (Expr.unop op) := snoc instId (.unop op)
instance instBinopR' (op : BinOp) (v₀ : Val) : IsEctx (Expr.binop op (.val v₀)) :=
  snoc instId (.binopR op v₀)
instance instPairR' (v₀ : Val) : IsEctx (Expr.pair (.val v₀)) := snoc instId (.pairR v₀)
instance instFst' : IsEctx Expr.fst := snoc instId .fst
instance instSnd' : IsEctx Expr.snd := snoc instId .snd
instance instInl' : IsEctx Expr.inl := snoc instId .inl
instance instInr' : IsEctx Expr.inr := snoc instId .inr
instance instAppR' (vf : Val) : IsEctx (Expr.app (.val vf)) := snoc instId (.appR vf)

/-- General call-argument position: values `before` already evaluated, `after` still pending. -/
instance instCallArg (fn : FunName) (before : List Val) (K : Expr → Expr) [h : IsEctx K]
    (after : List Expr) :
    IsEctx (fun e => .call fn (EctxItem.valExprs before ++ K e :: after)) :=
  snoc h (.callArg fn before after)

/-! Common concrete call-argument positions (arity 1–3). -/

instance instCall1 (fn : FunName) (K : Expr → Expr) [h : IsEctx K] :
    IsEctx (fun e => .call fn [K e]) :=
  snoc h (.callArg fn [] [])

instance instCall2L (fn : FunName) (K : Expr → Expr) [h : IsEctx K] (e₁ : Expr) :
    IsEctx (fun e => .call fn [K e, e₁]) :=
  snoc h (.callArg fn [] [e₁])

instance instCall2R (fn : FunName) (v₀ : Val) (K : Expr → Expr) [h : IsEctx K] :
    IsEctx (fun e => .call fn [.val v₀, K e]) :=
  snoc h (.callArg fn [v₀] [])

instance instCall3L (fn : FunName) (K : Expr → Expr) [h : IsEctx K] (e₁ e₂ : Expr) :
    IsEctx (fun e => .call fn [K e, e₁, e₂]) :=
  snoc h (.callArg fn [] [e₁, e₂])

instance instCall3M (fn : FunName) (v₀ : Val) (K : Expr → Expr) [h : IsEctx K] (e₂ : Expr) :
    IsEctx (fun e => .call fn [.val v₀, K e, e₂]) :=
  snoc h (.callArg fn [v₀] [e₂])

instance instCall3R (fn : FunName) (v₀ v₁ : Val) (K : Expr → Expr) [h : IsEctx K] :
    IsEctx (fun e => .call fn [.val v₀, .val v₁, K e]) :=
  snoc h (.callArg fn [v₀, v₁] [])

/-- General magic-argument position: values `before` already evaluated, `after` still pending. -/
instance instMagicArg (op : MagicName) (retTy : Ty) (before : List Val) (K : Expr → Expr)
    [h : IsEctx K] (after : List Expr) :
    IsEctx (fun e => .magic op retTy (EctxItem.valExprs before ++ K e :: after)) :=
  snoc h (.magicArg op retTy before after)

instance instMagic1 (op : MagicName) (retTy : Ty) (K : Expr → Expr) [h : IsEctx K] :
    IsEctx (fun e => .magic op retTy [K e]) :=
  snoc h (.magicArg op retTy [] [])

instance instMagic2L (op : MagicName) (retTy : Ty) (K : Expr → Expr) [h : IsEctx K] (e₁ : Expr) :
    IsEctx (fun e => .magic op retTy [K e, e₁]) :=
  snoc h (.magicArg op retTy [] [e₁])

instance instMagic2R (op : MagicName) (retTy : Ty) (v₀ : Val) (K : Expr → Expr) [h : IsEctx K] :
    IsEctx (fun e => .magic op retTy [.val v₀, K e]) :=
  snoc h (.magicArg op retTy [v₀] [])

instance instMagic3L (op : MagicName) (retTy : Ty) (K : Expr → Expr) [h : IsEctx K]
    (e₁ e₂ : Expr) :
    IsEctx (fun e => .magic op retTy [K e, e₁, e₂]) :=
  snoc h (.magicArg op retTy [] [e₁, e₂])

instance instMagic3M (op : MagicName) (retTy : Ty) (v₀ : Val) (K : Expr → Expr) [h : IsEctx K]
    (e₂ : Expr) :
    IsEctx (fun e => .magic op retTy [.val v₀, K e, e₂]) :=
  snoc h (.magicArg op retTy [v₀] [e₂])

instance instMagic3R (op : MagicName) (retTy : Ty) (v₀ v₁ : Val) (K : Expr → Expr)
    [h : IsEctx K] :
    IsEctx (fun e => .magic op retTy [.val v₀, .val v₁, K e]) :=
  snoc h (.magicArg op retTy [v₀, v₁] [])

end IsEctx

end LeanDev.HLLC.Iris
