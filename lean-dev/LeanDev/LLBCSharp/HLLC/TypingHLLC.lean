import LeanDev.LLBCSharp.Basic.Syntax
import LeanDev.LLBCSharp.Basic.Val
import LeanDev.LLBCSharp.Basic.State
import LeanDev.LLBCSharp.Basic.Holes
import LeanDev.LLBCSharp.HLLC.Basic.Semantics
import LeanDev.LLBCSharp.HLLC.SimulationHLLCCont
import LeanDev.HLLC

namespace LeanDev.LLBCSharp
open LeanDev.HLLC (TyEnv HasType ValHasType ArgsHaveType FunWellTyped ProgWellTyped)

/-! ## 1. Root Types, Variable Disjointness, and Typing Environment Helpers -/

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

theorem TyEnv.Sub.cons_fresh {Γ : TyEnv} (x : Var) (τ : HLLC.Ty)
    (hnone : TyEnv.lookup? Γ x = none) :
    TyEnv.Sub Γ ((x, τ) :: Γ) := by
  intro y τ' hlook
  have hne : y ≠ x := by
    rintro rfl
    rw [hlook] at hnone
    contradiction
  rw [HLLC.TyEnv.lookup?_cons_ne (Ne.symm hne)]
  exact hlook

theorem TyEnv.Sub.cons_same {Γ : TyEnv} (x : Var) (τ : HLLC.Ty)
    (hlook : TyEnv.lookup? Γ x = some τ) :
    TyEnv.Sub Γ ((x, τ) :: Γ) := by
  intro y τ' hy
  by_cases h : y = x
  · subst h
    rw [hlook] at hy
    injection hy with hτ
    subst hτ
    dsimp [TyEnv.lookup?]
    simp
  · rw [HLLC.TyEnv.lookup?_cons_ne (Ne.symm h)]
    exact hy

theorem TyEnv.Sub.cons_of_none {Γ₀ Γ : TyEnv} (hsub : TyEnv.Sub Γ₀ Γ)
    {x : Var} (τ_x : HLLC.Ty) (hnone : TyEnv.lookup? Γ₀ x = none) :
    TyEnv.Sub Γ₀ ((x, τ_x) :: Γ) := by
  intro y τ hy
  have hne : x ≠ y := by
    rintro rfl
    rw [hy] at hnone
    contradiction
  rw [HLLC.TyEnv.lookup?_cons_ne hne]
  exact hsub y τ hy

theorem TyEnv.Sub.cons_of_some {Γ₀ Γ : TyEnv} (hsub : TyEnv.Sub Γ₀ Γ)
    {x : Var} {τ_x : HLLC.Ty} (hsome : TyEnv.lookup? Γ₀ x = some τ_x) :
    TyEnv.Sub Γ₀ ((x, τ_x) :: Γ) := by
  intro y τ hy
  by_cases h : x = y
  · subst h
    rw [hsome] at hy
    injection hy with hτ
    subst hτ
    exact HLLC.TyEnv.lookup?_cons_self x τ_x Γ
  · rw [HLLC.TyEnv.lookup?_cons_ne h]
    exact hsub y τ hy

/-- Expressions that contain no `symVar` references, so their typing is invariant
    under arbitrary `symVar` bindings. -/
inductive ExprNoSymVars : HLLC.Expr → Prop where
  | var {x : Var} (hne : ∀ σ, x ≠ symVar σ) : ExprNoSymVars (.var x)
  | fst {e : HLLC.Expr} (he : ExprNoSymVars e) : ExprNoSymVars (.fst e)
  | snd {e : HLLC.Expr} (he : ExprNoSymVars e) : ExprNoSymVars (.snd e)
  | matchSum {e e₀ e₁ : HLLC.Expr} {x₀ x₁ : Var}
      (he : ExprNoSymVars e) (he₀ : ExprNoSymVars e₀) (he₁ : ExprNoSymVars e₁) :
      ExprNoSymVars (.matchSum e x₀ e₀ x₁ e₁)
  | panic : ExprNoSymVars .panic

theorem HasType.congr_noSymVars {prog_hllc : HLLC.Prog} {Γ₁ Γ₂ : TyEnv} {e : HLLC.Expr} {τ : HLLC.Ty}
    (hno : ExprNoSymVars e) (he : HasType prog_hllc Γ₁ e τ)
    (hctx : ∀ x, (∀ σ, x ≠ symVar σ) → TyEnv.lookup? Γ₁ x = TyEnv.lookup? Γ₂ x) :
    HasType prog_hllc Γ₂ e τ := by
  induction hno generalizing Γ₁ Γ₂ τ with
  | var hne =>
    cases he with
    | var hlook =>
      rw [hctx _ hne] at hlook
      exact .var hlook
  | fst _ ih =>
    cases he with
    | fst he' => exact .fst (ih he' hctx)
  | snd _ ih =>
    cases he with
    | snd he' => exact .snd (ih he' hctx)
  | matchSum _ _ _ ih ih₀ ih₁ =>
    cases he with
    | matchSum he' he₀' he₁' =>
      refine .matchSum (ih he' hctx) (ih₀ he₀' ?_) (ih₁ he₁' ?_) <;>
        (intro x hx; simp only [TyEnv.lookup?]; split; rfl; exact hctx x hx)
  | panic => exact .panic

/-! ## 2. Place Typing and Place Updates -/

/-- A place `p` is well-typed in state `Ω` under typing environment `Γ` with HLLC type `τ`. -/
inductive PlaceHasType (Ω : State) (Γ : TyEnv) : Place → HLLC.Ty → Prop where
  | var (x : Var) (τ : Ty) (hlook : TyEnv.lookup? Γ (progVar x) = some (eraseTySharp τ)) :
      PlaceHasType Ω Γ (.var x τ) (eraseTySharp τ)
  | deref {p : Place} {τ : Ty} (hp : PlaceHasType Ω Γ p (eraseTySharp τ)) :
      PlaceHasType Ω Γ (.deref p) (eraseTySharp τ)
  | fst {p : Place} {τ₀ τ₁ : Ty} (hp : PlaceHasType Ω Γ p (.pair (eraseTySharp τ₀) (eraseTySharp τ₁))) :
      PlaceHasType Ω Γ (.proj p .fst) (eraseTySharp τ₀)
  | snd {p : Place} {τ₀ τ₁ : Ty} (hp : PlaceHasType Ω Γ p (.pair (eraseTySharp τ₀) (eraseTySharp τ₁))) :
      PlaceHasType Ω Γ (.proj p .snd) (eraseTySharp τ₁)
  | left {p : Place} {τ₀ τ₁ : Ty}
      (hp : PlaceHasType Ω Γ p (.sum (eraseTySharp τ₀) (eraseTySharp τ₁)))
      (hsym : ∀ v σ τ_s, readPlace? Ω .imm (.proj p .left) = some v →
        v.stripLoans = .sym σ τ_s → TyEnv.lookup? Γ (symVar σ) = some (eraseTySharp τ₀)) :
      PlaceHasType Ω Γ (.proj p .left) (eraseTySharp τ₀)
  | right {p : Place} {τ₀ τ₁ : Ty}
      (hp : PlaceHasType Ω Γ p (.sum (eraseTySharp τ₀) (eraseTySharp τ₁)))
      (hsym : ∀ v σ τ_s, readPlace? Ω .imm (.proj p .right) = some v →
        v.stripLoans = .sym σ τ_s → TyEnv.lookup? Γ (symVar σ) = some (eraseTySharp τ₁)) :
      PlaceHasType Ω Γ (.proj p .right) (eraseTySharp τ₁)

/-- Translating a well-typed place yields a well-typed HLLC expression. -/
theorem translatePlace_hasType {Ω : State} {prog_hllc : HLLC.Prog} {Γ : TyEnv} {p : Place} {τ : HLLC.Ty}
    (hp : PlaceHasType Ω Γ p τ) :
    HasType prog_hllc Γ (translatePlace Ω p) τ := by
  induction hp with
  | var x τ hlook =>
    exact .var hlook
  | deref _ ih =>
    exact ih
  | fst _ ih =>
    exact .fst ih
  | snd _ ih =>
    exact .snd ih
  | left _ hsym ih =>
    dsimp [translatePlace]
    cases hread : readPlace? Ω .imm (.proj _ .left) with
    | none =>
      exact .matchSum ih (.var (TyEnv.lookup?_cons_self _ _ _)) .panic
    | some v =>
      dsimp
      cases hstrip : v.stripLoans with
      | sym σ τ_s =>
        exact .var (hsym v σ τ_s hread hstrip)
      | _ =>
        exact .matchSum ih (.var (TyEnv.lookup?_cons_self _ _ _)) .panic
  | right _ hsym ih =>
    dsimp [translatePlace]
    cases hread : readPlace? Ω .imm (.proj _ .right) with
    | none =>
      exact .matchSum ih .panic (.var (TyEnv.lookup?_cons_self _ _ _))
    | some v =>
      dsimp
      cases hstrip : v.stripLoans with
      | sym σ τ_s =>
        exact .var (hsym v σ τ_s hread hstrip)
      | _ =>
        exact .matchSum ih .panic (.var (TyEnv.lookup?_cons_self _ _ _))

/-- Functional update of a place preserves the root variable's type. -/
theorem translatePlaceUpdate_hasType {Ω : State} {prog_hllc : HLLC.Prog} {Γ : TyEnv} {p : Place} {τ : HLLC.Ty}
    (hp : PlaceHasType Ω Γ p τ) {rhs : HLLC.Expr} (hrhs : HasType prog_hllc Γ rhs τ) :
    HasType prog_hllc Γ (translatePlaceUpdate Ω p rhs) (eraseTySharp p.rootTy) := by
  induction hp generalizing rhs with
  | var x τ hlook =>
    exact hrhs
  | deref _ ih =>
    exact ih hrhs
  | fst hp ih =>
    dsimp [translatePlaceUpdate]
    apply ih
    have h_p := translatePlace_hasType (prog_hllc := prog_hllc) hp
    exact .pair hrhs (.snd h_p)
  | snd hp ih =>
    dsimp [translatePlaceUpdate]
    apply ih
    have h_p := translatePlace_hasType (prog_hllc := prog_hllc) hp
    exact .pair (.fst h_p) hrhs
  | left _ _ ih =>
    dsimp [translatePlaceUpdate]
    exact ih (.inl hrhs)
  | right _ _ ih =>
    dsimp [translatePlaceUpdate]
    exact ih (.inr hrhs)

/-- A well-typed place lookup reveals the type of its root variable in `Γ`. -/
theorem PlaceHasType.root_lookup {Ω : State} {Γ : TyEnv} {p : Place} {τ : HLLC.Ty}
    (hp : PlaceHasType Ω Γ p τ) :
    TyEnv.lookup? Γ (progVar p.rootVar) = some (eraseTySharp p.rootTy) := by
  induction hp with
  | var x τ hlook => exact hlook
  | deref _ ih => exact ih
  | fst _ ih => exact ih
  | snd _ ih => exact ih
  | left _ _ ih => exact ih
  | right _ _ ih => exact ih

/-- Well-typed places allow context extension with their root variable. -/
theorem PlaceHasType.sub_cons_root {Ω : State} {Γ : TyEnv} {p : Place} {τ : HLLC.Ty}
    (hp : PlaceHasType Ω Γ p τ) :
    TyEnv.Sub Γ ((progVar p.rootVar, eraseTySharp p.rootTy) :: Γ) :=
  TyEnv.Sub.cons_same (progVar p.rootVar) (eraseTySharp p.rootTy) hp.root_lookup

/-! ## 3. Operand and Rvalue Typing -/

/-- An operand `op` is well-typed in state `Ω` under typing environment `Γ` with HLLC type `τ`. -/
inductive OperandHasType (Ω : State) (Γ : TyEnv) : Operand → HLLC.Ty → Prop where
  | move {p : Place} {τ : HLLC.Ty} (hp : PlaceHasType Ω Γ p τ) :
      OperandHasType Ω Γ (.move p) τ
  | copy {p : Place} {τ : HLLC.Ty} (hp : PlaceHasType Ω Γ p τ) :
      OperandHasType Ω Γ (.copy p) τ
  | litBool (b : Bool) :
      OperandHasType Ω Γ (.lit (.bool b)) .bool
  | litInt (n : Int) :
      OperandHasType Ω Γ (.lit (.int n)) .int
  | litUnit :
      OperandHasType Ω Γ (.lit .unit) .unit
  | pair {op₀ op₁ : Operand} {τ₀ τ₁ : HLLC.Ty}
      (h₀ : OperandHasType Ω Γ op₀ τ₀)
      (h₁ : OperandHasType Ω Γ op₁ τ₁) :
      OperandHasType Ω Γ (.pair op₀ op₁) (.pair τ₀ τ₁)
  | left {op : Operand} {τ₀ : HLLC.Ty} (τ₁ : Ty)
      (h : OperandHasType Ω Γ op τ₀) :
      OperandHasType Ω Γ (.left op τ₁) (.sum τ₀ (eraseTySharp τ₁))
  | right {op : Operand} (τ₀ : Ty) {τ₁ : HLLC.Ty}
      (h : OperandHasType Ω Γ op τ₁) :
      OperandHasType Ω Γ (.right op τ₀) (.sum (eraseTySharp τ₀) τ₁)

/-- Translating a well-typed operand yields a well-typed HLLC expression. -/
theorem translateOperand_hasType {Ω : State} {prog_hllc : HLLC.Prog} {Γ : TyEnv} {op : Operand} {τ : HLLC.Ty}
    (hop : OperandHasType Ω Γ op τ) :
    HasType prog_hllc Γ (translateOperand Ω op) τ := by
  induction hop with
  | move hp => exact translatePlace_hasType hp
  | copy hp => exact translatePlace_hasType hp
  | litBool b => exact .val (.litBool b)
  | litInt n => exact .val (.litInt n)
  | litUnit => exact .val .litUnit
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ _ ih => exact .inl ih
  | right _ _ ih => exact .inr ih

/-- An assignable rvalue `rv` is well-typed in state `Ω` under typing environment `Γ` with HLLC type `τ`. -/
inductive RvalHasType (Ω : State) (Γ : TyEnv) : Rval → HLLC.Ty → Prop where
  | op {op : Operand} {τ : HLLC.Ty} (h : OperandHasType Ω Γ op τ) :
      RvalHasType Ω Γ (.op op) τ
  | unop {uop : UnOp} {op : Operand} {τ_in τ_out : HLLC.Ty}
      (hop : OperandHasType Ω Γ op τ_in)
      (huop : HLLC.UnOpHasType (translateUnOp uop) τ_in τ_out) :
      RvalHasType Ω Γ (.unop uop op) τ_out
  | binop {bop : BinOp} {op₀ op₁ : Operand} {τ₀ τ₁ τ_out : HLLC.Ty}
      (h₀ : OperandHasType Ω Γ op₀ τ₀)
      (h₁ : OperandHasType Ω Γ op₁ τ₁)
      (hbop : HLLC.BinOpHasType (translateBinOp bop) τ₀ τ₁ τ_out) :
      RvalHasType Ω Γ (.binop bop op₀ op₁) τ_out
  | mutBorrow {p : Place} {τ : HLLC.Ty} (hp : PlaceHasType Ω Γ p τ) :
      RvalHasType Ω Γ (.mutBorrow p) τ
  | sharedBorrow {p : Place} {τ : HLLC.Ty} (hp : PlaceHasType Ω Γ p τ) :
      RvalHasType Ω Γ (.sharedBorrow p) τ
  | reservedBorrow {p : Place} {τ : HLLC.Ty} (hp : PlaceHasType Ω Γ p τ) :
      RvalHasType Ω Γ (.reservedBorrow p) τ
  | rawPtr {p : Place} {τ : HLLC.Ty} (hp : PlaceHasType Ω Γ p τ) :
      RvalHasType Ω Γ (.rawPtr p) τ

/-- Translating a well-typed rvalue yields a well-typed HLLC expression. -/
theorem translateRval_hasType {Ω : State} {prog_hllc : HLLC.Prog} {Γ : TyEnv} {rv : Rval} {τ : HLLC.Ty}
    (hrv : RvalHasType Ω Γ rv τ) :
    HasType prog_hllc Γ (translateRval Ω rv) τ := by
  induction hrv with
  | op h => exact translateOperand_hasType h
  | unop hop huop => exact .unop (translateOperand_hasType hop) huop
  | binop h₀ h₁ hbop => exact .binop (translateOperand_hasType h₀) (translateOperand_hasType h₁) hbop
  | mutBorrow hp => exact translatePlace_hasType hp
  | sharedBorrow hp => exact translatePlace_hasType hp
  | reservedBorrow hp => exact translatePlace_hasType hp
  | rawPtr hp => exact translatePlace_hasType hp

/-! ## 4. Weakening, Hole Typing, Value Translation, and State Typing Environment -/

theorem PlaceHasType.congr_prog_sym {Ω : State} {Γ₁ Γ₂ : TyEnv} {p : Place} {τ : HLLC.Ty}
    (hp : PlaceHasType Ω Γ₁ p τ)
    (hprog : ∀ x, TyEnv.lookup? Γ₁ (progVar x) = TyEnv.lookup? Γ₂ (progVar x))
    (hsym_eq : ∀ σ, TyEnv.lookup? Γ₁ (symVar σ) = TyEnv.lookup? Γ₂ (symVar σ)) :
    PlaceHasType Ω Γ₂ p τ := by
  induction hp with
  | var x τ hlook =>
    rw [hprog x] at hlook
    exact .var x τ hlook
  | deref _ ih => exact .deref ih
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | left _ hsym ih =>
    refine .left ih (fun v σ τ_s hr hs => ?_)
    rw [← hsym_eq σ]
    exact hsym v σ τ_s hr hs
  | right _ hsym ih =>
    refine .right ih (fun v σ τ_s hr hs => ?_)
    rw [← hsym_eq σ]
    exact hsym v σ τ_s hr hs

theorem OperandHasType.congr_prog_sym {Ω : State} {Γ₁ Γ₂ : TyEnv} {op : Operand} {τ : HLLC.Ty}
    (hop : OperandHasType Ω Γ₁ op τ)
    (hprog : ∀ x, TyEnv.lookup? Γ₁ (progVar x) = TyEnv.lookup? Γ₂ (progVar x))
    (hsym_eq : ∀ σ, TyEnv.lookup? Γ₁ (symVar σ) = TyEnv.lookup? Γ₂ (symVar σ)) :
    OperandHasType Ω Γ₂ op τ := by
  induction hop with
  | move hp => exact .move (hp.congr_prog_sym hprog hsym_eq)
  | copy hp => exact .copy (hp.congr_prog_sym hprog hsym_eq)
  | litBool b => exact .litBool b
  | litInt n => exact .litInt n
  | litUnit => exact .litUnit
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ₁ _ ih => exact .left τ₁ ih
  | right τ₀ _ ih => exact .right τ₀ ih

theorem RvalHasType.congr_prog_sym {Ω : State} {Γ₁ Γ₂ : TyEnv} {rv : Rval} {τ : HLLC.Ty}
    (hrv : RvalHasType Ω Γ₁ rv τ)
    (hprog : ∀ x, TyEnv.lookup? Γ₁ (progVar x) = TyEnv.lookup? Γ₂ (progVar x))
    (hsym_eq : ∀ σ, TyEnv.lookup? Γ₁ (symVar σ) = TyEnv.lookup? Γ₂ (symVar σ)) :
    RvalHasType Ω Γ₂ rv τ := by
  induction hrv with
  | op h => exact .op (h.congr_prog_sym hprog hsym_eq)
  | unop hop huop => exact .unop (hop.congr_prog_sym hprog hsym_eq) huop
  | binop h₀ h₁ hbop => exact .binop (h₀.congr_prog_sym hprog hsym_eq) (h₁.congr_prog_sym hprog hsym_eq) hbop
  | mutBorrow hp => exact .mutBorrow (hp.congr_prog_sym hprog hsym_eq)
  | sharedBorrow hp => exact .sharedBorrow (hp.congr_prog_sym hprog hsym_eq)
  | reservedBorrow hp => exact .reservedBorrow (hp.congr_prog_sym hprog hsym_eq)
  | rawPtr hp => exact .rawPtr (hp.congr_prog_sym hprog hsym_eq)

theorem PlaceHasType.weaken {Ω : State} {Γ₁ Γ₂ : TyEnv} {p : Place} {τ : HLLC.Ty}
    (hp : PlaceHasType Ω Γ₁ p τ) (hsub : TyEnv.Sub Γ₁ Γ₂) :
    PlaceHasType Ω Γ₂ p τ := by
  induction hp with
  | var x τ hlook => exact .var x τ (hsub _ _ hlook)
  | deref _ ih => exact .deref ih
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | left _ hsym ih =>
    exact .left ih (fun v σ τ_s hr hs => hsub _ _ (hsym v σ τ_s hr hs))
  | right _ hsym ih =>
    exact .right ih (fun v σ τ_s hr hs => hsub _ _ (hsym v σ τ_s hr hs))

theorem OperandHasType.weaken {Ω : State} {Γ₁ Γ₂ : TyEnv} {op : Operand} {τ : HLLC.Ty}
    (hop : OperandHasType Ω Γ₁ op τ) (hsub : TyEnv.Sub Γ₁ Γ₂) :
    OperandHasType Ω Γ₂ op τ := by
  induction hop with
  | move hp => exact .move (hp.weaken hsub)
  | copy hp => exact .copy (hp.weaken hsub)
  | litBool b => exact .litBool b
  | litInt n => exact .litInt n
  | litUnit => exact .litUnit
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ₁ _ ih => exact .left τ₁ ih
  | right τ₀ _ ih => exact .right τ₀ ih

theorem RvalHasType.weaken {Ω : State} {Γ₁ Γ₂ : TyEnv} {rv : Rval} {τ : HLLC.Ty}
    (hrv : RvalHasType Ω Γ₁ rv τ) (hsub : TyEnv.Sub Γ₁ Γ₂) :
    RvalHasType Ω Γ₂ rv τ := by
  induction hrv with
  | op h => exact .op (h.weaken hsub)
  | unop hop huop => exact .unop (hop.weaken hsub) huop
  | binop h₀ h₁ hbop => exact .binop (h₀.weaken hsub) (h₁.weaken hsub) hbop
  | mutBorrow hp => exact .mutBorrow (hp.weaken hsub)
  | sharedBorrow hp => exact .sharedBorrow (hp.weaken hsub)
  | reservedBorrow hp => exact .reservedBorrow (hp.weaken hsub)
  | rawPtr hp => exact .rawPtr (hp.weaken hsub)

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
  | borrowMut _ ih =>
    exact ih
  | loanShr _ ih =>
    exact ih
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
  | borrowMut _ ih =>
    exact ih hrhs
  | loanShr _ ih =>
    exact ih hrhs
  | left _ ih =>
    exact ih (.inl hrhs)
  | right _ ih =>
    exact ih (.inr hrhs)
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

/-- Typing relation connecting an LLBC# state `Ω` with an HLLC typing environment `Γ`:
    all places, operands, and rvalues accessible in `Ω` have well-typed functional translations in `Γ`. -/
def StateTyEnv (_prog_hllc : HLLC.Prog) (Ω : State) (Γ : TyEnv) : Prop :=
  (∀ {p : Place} {v : Val}, ReadPlace Ω .imm p v → PlaceHasType Ω Γ p (eraseTySharp p.ty)) ∧
  (∀ {p : Place} {h : Hole}, ResolvePlace Ω .mut p h → PlaceHasType Ω Γ p (eraseTySharp p.ty)) ∧
  (∀ {op : Operand} {v : Val} {Ω' : State}, EvalOp .llbcSharp Ω op v Ω' → OperandHasType Ω Γ op (eraseTySharp v.ty)) ∧
  (∀ {rv : Rval} {v : Val} {Ω' : State}, EvalRval .llbcSharp Ω rv v Ω' → RvalHasType Ω Γ rv (eraseTySharp v.ty))

theorem StateTyEnv.place_hasType {prog_hllc : HLLC.Prog} {Ω : State} {Γ : TyEnv}
    (hΩ : StateTyEnv prog_hllc Ω Γ) {p : Place} {v : Val} (hread : ReadPlace Ω .imm p v) :
    PlaceHasType Ω Γ p (eraseTySharp p.ty) :=
  hΩ.1 hread

theorem StateTyEnv.resolve_hasType {prog_hllc : HLLC.Prog} {Ω : State} {Γ : TyEnv}
    (hΩ : StateTyEnv prog_hllc Ω Γ) {p : Place} {h : Hole} (hres : ResolvePlace Ω .mut p h) :
    PlaceHasType Ω Γ p (eraseTySharp p.ty) :=
  hΩ.2.1 hres

theorem StateTyEnv.evalOp_hasType {prog_hllc : HLLC.Prog} {Ω : State} {Γ : TyEnv}
    (hΩ : StateTyEnv prog_hllc Ω Γ) {op : Operand} {v : Val} {Ω' : State}
    (heval : EvalOp .llbcSharp Ω op v Ω') :
    OperandHasType Ω Γ op (eraseTySharp v.ty) :=
  hΩ.2.2.1 heval

theorem StateTyEnv.evalRval_hasType {prog_hllc : HLLC.Prog} {Ω : State} {Γ : TyEnv}
    (hΩ : StateTyEnv prog_hllc Ω Γ) {rv : Rval} {v : Val} {Ω' : State}
    (heval : EvalRval .llbcSharp Ω rv v Ω') :
    RvalHasType Ω Γ rv (eraseTySharp v.ty) :=
  hΩ.2.2.2 heval

/-- Extending the typing environment preserves `StateTyEnv` under context weakening. -/
theorem StateTyEnv.weaken {prog_hllc : HLLC.Prog} {Ω : State} {Γ₁ Γ₂ : TyEnv}
    (hΩ : StateTyEnv prog_hllc Ω Γ₁) (hsub : TyEnv.Sub Γ₁ Γ₂) :
    StateTyEnv prog_hllc Ω Γ₂ := by
  rcases hΩ with ⟨hread, hres, hop, hrv⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p v hp; exact (hread hp).weaken hsub
  · intro p h hp; exact (hres hp).weaken hsub
  · intro op v Ω' he; exact (hop he).weaken hsub
  · intro rv v Ω' he; exact (hrv he).weaken hsub

/-! ## 5. Tuple, Value-Symbol, Assignment, and Call Typing Helpers -/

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

theorem hasType_bindValSyms {prog_hllc : HLLC.Prog} {Γ : TyEnv} {v : Val}
    {e k : HLLC.Expr} {τ : HLLC.Ty}
    (he : ∀ Γ', (∀ x, (∀ τ_s, (x, τ_s) ∉ v.symEnv) → TyEnv.lookup? Γ' x = TyEnv.lookup? Γ x) →
      HasType prog_hllc Γ' e (eraseTySharp v.ty))
    (hk : HasType prog_hllc (v.symEnv ++ Γ) k τ) :
    HasType prog_hllc Γ (bindValSyms v e k) τ := by
  induction v generalizing Γ e k with
  | sym σ τ_s =>
    exact .letIn (he Γ (fun _ _ => rfl)) hk
  | pair v₀ v₁ ih₀ ih₁ =>
    dsimp [bindValSyms, Val.ty, eraseTySharp] at he ⊢
    simp only [Val.symEnv, List.append_assoc] at hk
    have hk₁ : HasType prog_hllc (v₀.symEnv ++ Γ) (bindValSyms v₁ (.snd e) k) τ := by
      refine ih₁ (fun Γ' hΓ' => .snd (he Γ' (fun x hx => ?_))) hk
      rw [hΓ' x (fun τ_s h => hx τ_s (List.mem_append_left _ h))]
      exact lookup?_symEnv_append_of_not_mem v₀ Γ (fun τ_s h => hx τ_s (List.mem_append_right _ h))
    refine ih₀ (fun Γ' hΓ' => .fst (he Γ' (fun x hx => ?_))) hk₁
    exact hΓ' x (fun τ_s h => hx τ_s (List.mem_append_right _ h))
  | left v τ₁ ih =>
    dsimp [bindValSyms, Val.ty, eraseTySharp] at he ⊢
    refine ih (fun Γ' hΓ' => ?_) hk
    exact .matchSum (he Γ' hΓ') (.var (TyEnv.lookup?_cons_self _ _ _)) .panic
  | right v τ₀ ih =>
    dsimp [bindValSyms, Val.ty, eraseTySharp] at he ⊢
    refine ih (fun Γ' hΓ' => ?_) hk
    exact .matchSum (he Γ' hΓ') .panic (.var (TyEnv.lookup?_cons_self _ _ _))
  | borrowMut ℓ v ih =>
    exact ih he hk
  | loanShr ℓ v ih =>
    exact ih he hk
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    exact hk

theorem hasType_bindValSyms_of_noSym {prog_hllc : HLLC.Prog} {Γ : TyEnv} {v : Val}
    {e k : HLLC.Expr} {τ : HLLC.Ty}
    (hno : ExprNoSymVars e)
    (he : HasType prog_hllc Γ e (eraseTySharp v.ty))
    (hk : HasType prog_hllc (v.symEnv ++ Γ) k τ) :
    HasType prog_hllc Γ (bindValSyms v e k) τ := by
  refine hasType_bindValSyms (fun Γ' hΓ' => ?_) hk
  refine HasType.congr_noSymVars hno he (fun x hx => ?_)
  exact (hΓ' x (fun _ hmem => by
    obtain ⟨σ, rfl⟩ := mem_symEnv_is_symVar hmem
    exact hx σ rfl)).symm

/-- Return type of an HLLC function with direct return type `retValTy` and backward closure types `backTys`. -/
def callRetTy (retValTy : HLLC.Ty) (backTys : List HLLC.Ty) : HLLC.Ty :=
  match backTys with
  | [] => retValTy
  | _ => .pair retValTy (mkTupleTy backTys)

theorem callRetTy_eq_mkTupleTy (retValTy : HLLC.Ty) (backTys : List HLLC.Ty) :
    callRetTy retValTy backTys = mkTupleTy (retValTy :: backTys) := by
  cases backTys <;> rfl

/-- Typing environment produced by `buildCallExpr Ω dest fnName args backVars k` for `k`. -/
def buildCallExprEnv (dest : Var) (retValTy : HLLC.Ty) (backVars : List Var) (backTys : List HLLC.Ty) (Γ : TyEnv) : TyEnv :=
  letTupleEnv (dest :: backVars) (retValTy :: backTys) 1 Γ

theorem hasType_buildCallExpr {prog_hllc : HLLC.Prog} {Γ : TyEnv} {Ω : State}
    {dest : Var} {fnName : FunName} {args : List Operand} {backVars : List Var}
    {retValTy : HLLC.Ty} {backTys : List HLLC.Ty} {k : HLLC.Expr} {τ_k : HLLC.Ty}
    {fd_hllc : HLLC.FunDecl}
    (hfind : prog_hllc.findFun? fnName = some fd_hllc)
    (hargs : ArgsHaveType prog_hllc Γ (args.map (translateOperand Ω)) (fd_hllc.params.map Prod.snd))
    (hret : fd_hllc.retTy = callRetTy retValTy backTys)
    (hlen : backVars.length = backTys.length)
    (hdest_tmp : ∀ d, dest ≠ tmpVar (1 + d))
    (hbacks_tmp : ∀ b ∈ backVars, ∀ d, b ≠ tmpVar (1 + d))
    (hk : HasType prog_hllc (buildCallExprEnv dest retValTy backVars backTys Γ) k τ_k) :
    HasType prog_hllc Γ (buildCallExpr Ω dest fnName args backVars k) τ_k := by
  have hcall : HasType prog_hllc Γ (.call fnName (args.map (translateOperand Ω))) (mkTupleTy (retValTy :: backTys)) := by
    rw [← callRetTy_eq_mkTupleTy, ← hret]
    exact .call hfind hargs
  apply hasType_letTuple 1 (by simp [hlen]) _ hcall hk
  intro x hx d
  rcases List.mem_cons.mp hx with rfl | hmem
  · exact hdest_tmp d
  · exact hbacks_tmp x hmem d

/-- Base environment extension for `applyAssignHLLC` and `applyCallSymbolicHLLC` (binding `anonVar u`). -/
def assignBaseEnv (p : Place) (v_p : Val) (u : Unnamed) (Γ : TyEnv) : TyEnv :=
  if v_p.isBot then Γ else (anonVar u, eraseTySharp p.ty) :: Γ

/-- Symbolic environment extension for `applyAssignHLLC` (binding `v.symEnv` on `op`/`unop`/`binop`). -/
def assignSymEnv (rv : Rval) (v : Val) (Γ : TyEnv) : TyEnv :=
  match rv with
  | .op _ | .unop _ _ | .binop _ _ _ => v.symEnv ++ Γ
  | _ => Γ

/-- Post-state typing environment produced by `applyAssignHLLC Ω p rv v v_p u k` for `k`. -/
def assignEnv (p : Place) (rv : Rval) (v v_p : Val) (u : Unnamed) (Γ : TyEnv) : TyEnv :=
  (progVar p.rootVar, eraseTySharp p.rootTy) :: assignSymEnv rv v (assignBaseEnv p v_p u Γ)

theorem lookup?_assignBaseEnv_progVar (p : Place) (v_p : Val) (u : Unnamed) (Γ : TyEnv) (x : Var) :
    TyEnv.lookup? (assignBaseEnv p v_p u Γ) (progVar x) = TyEnv.lookup? Γ (progVar x) := by
  unfold assignBaseEnv
  split
  · rfl
  · exact HLLC.TyEnv.lookup?_cons_ne (progVar_ne_anonVar x u).symm

theorem lookup?_assignBaseEnv_symVar (p : Place) (v_p : Val) (u : Unnamed) (Γ : TyEnv) (σ : SymId) :
    TyEnv.lookup? (assignBaseEnv p v_p u Γ) (symVar σ) = TyEnv.lookup? Γ (symVar σ) := by
  unfold assignBaseEnv
  split
  · rfl
  · exact HLLC.TyEnv.lookup?_cons_ne (anonVar_ne_symVar u σ)

theorem lookup?_assignSymEnv_progVar (rv : Rval) (v : Val) (Γ : TyEnv) (x : Var) :
    TyEnv.lookup? (assignSymEnv rv v Γ) (progVar x) = TyEnv.lookup? Γ (progVar x) := by
  cases rv <;> first
    | exact lookup?_symEnv_append_of_ne_symVar v Γ (progVar_ne_symVar x)
    | rfl

theorem lookup?_symEnv_append_congr (env : TyEnv) {Γ₁ Γ₂ : TyEnv} {σ : SymId}
    (h : TyEnv.lookup? Γ₁ (symVar σ) = TyEnv.lookup? Γ₂ (symVar σ)) :
    TyEnv.lookup? (env ++ Γ₁) (symVar σ) = TyEnv.lookup? (env ++ Γ₂) (symVar σ) := by
  induction env with
  | nil => exact h
  | cons hd tl ih =>
    rcases hd with ⟨y, τ_y⟩
    simp only [List.cons_append, TyEnv.lookup?]
    split
    · rfl
    · exact ih

theorem hasType_applyAssignHLLC {prog_hllc : HLLC.Prog} {Ω Ω' : State} {Γ : TyEnv}
    {p : Place} {rv : Rval} {v v_p : Val} {u : Unnamed} {k : HLLC.Expr} {τ : HLLC.Ty}
    (_hrv_eval : EvalRval .llbcSharp Ω rv v Ω')
    (hp : PlaceHasType Ω Γ p (eraseTySharp p.ty))
    (hrv : ∀ Γ',
      (∀ x, TyEnv.lookup? Γ (progVar x) = TyEnv.lookup? Γ' (progVar x)) →
      (∀ σ, (∀ τ_s, (symVar σ, τ_s) ∉ v.symEnv) → TyEnv.lookup? Γ (symVar σ) = TyEnv.lookup? Γ' (symVar σ)) →
      RvalHasType Ω Γ' rv (eraseTySharp v.ty))
    (hty : eraseTySharp v.ty = eraseTySharp p.ty)
    (hp_sym : PlaceHasType Ω (assignSymEnv rv v Γ) p (eraseTySharp p.ty))
    (hrv_sym : RvalHasType Ω (assignSymEnv rv v Γ) rv (eraseTySharp v.ty))
    (hk : HasType prog_hllc (assignEnv p rv v v_p u Γ) k τ) :
    HasType prog_hllc Γ (applyAssignHLLC Ω p rv v v_p u k) τ := by
  unfold applyAssignHLLC
  let Γ₁ := assignBaseEnv p v_p u Γ
  let Γ₂ := assignSymEnv rv v Γ₁
  have hprog₁ : ∀ x, TyEnv.lookup? Γ (progVar x) = TyEnv.lookup? Γ₁ (progVar x) :=
    fun x => (lookup?_assignBaseEnv_progVar p v_p u Γ x).symm
  have hsym₁ : ∀ σ, TyEnv.lookup? Γ (symVar σ) = TyEnv.lookup? Γ₁ (symVar σ) :=
    fun σ => (lookup?_assignBaseEnv_symVar p v_p u Γ σ).symm
  have hprog₂ : ∀ x, TyEnv.lookup? (assignSymEnv rv v Γ) (progVar x) = TyEnv.lookup? Γ₂ (progVar x) := by
    intro x
    rw [lookup?_assignSymEnv_progVar, lookup?_assignSymEnv_progVar]
    exact hprog₁ x
  have hsym₂ : ∀ σ, TyEnv.lookup? (assignSymEnv rv v Γ) (symVar σ) = TyEnv.lookup? Γ₂ (symVar σ) := by
    intro σ
    cases rv <;> first
      | exact lookup?_symEnv_append_congr v.symEnv (hsym₁ σ)
      | exact hsym₁ σ
  have hp₂ : PlaceHasType Ω Γ₂ p (eraseTySharp p.ty) := hp_sym.congr_prog_sym hprog₂ hsym₂
  have hrv₂ : RvalHasType Ω Γ₂ rv (eraseTySharp p.ty) := hty ▸ (hrv_sym.congr_prog_sym hprog₂ hsym₂)
  have hk_upd : HasType prog_hllc Γ₂ (.letIn (progVar p.rootVar) (translatePlaceUpdate Ω p (translateRval Ω rv)) k) τ :=
    .letIn (translatePlaceUpdate_hasType hp₂ (translateRval_hasType hrv₂)) hk
  have hrv_Γ' : ∀ Γ', (∀ x, (∀ τ_s, (x, τ_s) ∉ v.symEnv) → TyEnv.lookup? Γ' x = TyEnv.lookup? Γ₁ x) →
      HasType prog_hllc Γ' (translateRval Ω rv) (eraseTySharp v.ty) := by
    intro Γ' hΓ'
    refine translateRval_hasType (hrv Γ' (fun x => ?_) (fun σ hnot => ?_))
    · have hnot : ∀ τ_s, (progVar x, τ_s) ∉ v.symEnv := by
        intro _ hmem
        obtain ⟨σ, h⟩ := mem_symEnv_is_symVar hmem
        exact progVar_ne_symVar x σ h
      exact (hprog₁ x).trans (hΓ' (progVar x) hnot).symm
    · exact (hsym₁ σ).trans (hΓ' (symVar σ) hnot).symm
  let k_mid : HLLC.Expr :=
    match rv with
    | .op _ | .unop _ _ | .binop _ _ _ => bindValSyms v (translateRval Ω rv) (.letIn (progVar p.rootVar) (translatePlaceUpdate Ω p (translateRval Ω rv)) k)
    | _ => .letIn (progVar p.rootVar) (translatePlaceUpdate Ω p (translateRval Ω rv)) k
  have hk_sym : HasType prog_hllc Γ₁ k_mid τ := by
    cases rv with
    | op _ | unop _ _ | binop _ _ _ =>
      exact hasType_bindValSyms hrv_Γ' hk_upd
    | _ => exact hk_upd
  dsimp only
  cases hbot : v_p.isBot
  · have hΓ₁ : Γ₁ = (anonVar u, eraseTySharp p.ty) :: Γ := by
      simp [Γ₁, assignBaseEnv, hbot]
    rw [hΓ₁] at hk_sym
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases rv <;> exact .letIn (translatePlace_hasType hp) hk_sym
  · have hΓ₁ : Γ₁ = Γ := by
      simp [Γ₁, assignBaseEnv, hbot]
    rw [hΓ₁] at hk_sym
    simp only [↓reduceIte]
    cases rv <;> exact hk_sym

/-- Backward closure variable list for `applyCallSymbolicHLLC`. -/
def callBackVars (fd : FunDecl) (As : List RegionAbs) : List Var :=
  if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then
    As.map (fun A => backVar A.absId)
  else []

/-- Post-state typing environment produced by `applyCallSymbolicHLLC Ω dest fnName args fd As v_out v_p u k` for `k`. -/
def callSymbolicEnv (dest : Place) (fd : FunDecl) (As : List RegionAbs)
    (v_out v_p : Val) (u : Unnamed) (backTys : List HLLC.Ty) (Γ : TyEnv) : TyEnv :=
  let Γ_base := assignBaseEnv dest v_p u Γ
  let Γ_call := buildCallExprEnv (tmpVar 0) (eraseTySharp dest.ty) (callBackVars fd As) backTys Γ_base
  (progVar dest.rootVar, eraseTySharp dest.rootTy) :: (v_out.symEnv ++ Γ_call)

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

theorem lookup?_letTupleEnv_mem {xs : List Var} {τs : List HLLC.Ty} (tmpBase : Nat) (Γ : TyEnv)
    (hlen : xs.length = τs.length)
    (hnodup : xs.Nodup)
    (hne_tmp : ∀ x ∈ xs, ∀ j, tmpVar j ≠ x)
    {x : Var} {τ : HLLC.Ty} (hmem : (x, τ) ∈ xs.zip τs) :
    TyEnv.lookup? (letTupleEnv xs τs tmpBase Γ) x = some τ := by
  induction xs generalizing τs tmpBase Γ with
  | nil => cases hmem
  | cons x₀ rest ih =>
    cases τs with
    | nil => contradiction
    | cons τ₀ τs_rest =>
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hx₀_not_mem, hnodup_rest⟩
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
          rw [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | hmem_rest
          · rw [lookup?_letTupleEnv_of_ne (x₂ :: rest') (τ₂ :: τs') (tmpBase + 1) _
                (fun x' hx' hEq => hx₀_not_mem (by subst hEq; exact hx'))
                (fun d => hne_tmp x (.head _) (tmpBase + 1 + d))]
            exact TyEnv.lookup?_cons_self _ _ _
          · exact ih (tmpBase + 1) _ (Nat.succ.inj hlen) hnodup_rest
              (fun x' hx' => hne_tmp x' (.tail x₀ hx')) hmem_rest

theorem lookup?_buildCallExprEnv_dest (backVars : List Var) (backTys : List HLLC.Ty)
    (retValTy : HLLC.Ty) (Γ : TyEnv)
    (hlen : backVars.length = backTys.length)
    (hne_back : ∀ b ∈ backVars, b ≠ tmpVar 0) :
    TyEnv.lookup? (buildCallExprEnv (tmpVar 0) retValTy backVars backTys Γ) (tmpVar 0) = some retValTy := by
  unfold buildCallExprEnv
  cases backVars with
  | nil =>
    cases backTys with
    | nil => exact TyEnv.lookup?_cons_self _ _ _
    | cons _ _ => contradiction
  | cons b bs =>
    cases backTys with
    | nil => contradiction
    | cons τ_b τ_bs =>
      dsimp [letTupleEnv]
      rw [lookup?_letTupleEnv_of_ne (b :: bs) (τ_b :: τ_bs) 2 _
          hne_back
          (fun d h => by rw [tmpVar_inj] at h; omega)]
      exact TyEnv.lookup?_cons_self _ _ _

theorem lookup?_buildCallExprEnv_of_ne (backVars : List Var) (backTys : List HLLC.Ty)
    (retValTy : HLLC.Ty) (Γ : TyEnv) {x : Var}
    (hne_back : ∀ b ∈ backVars, b ≠ x)
    (hne_tmp : ∀ j, tmpVar j ≠ x) :
    TyEnv.lookup? (buildCallExprEnv (tmpVar 0) retValTy backVars backTys Γ) x = TyEnv.lookup? Γ x := by
  unfold buildCallExprEnv
  exact lookup?_letTupleEnv_of_ne (tmpVar 0 :: backVars) (retValTy :: backTys) 1 Γ
    (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact hne_tmp 0
      · exact hne_back y hmem)
    (fun d => hne_tmp (1 + d))

theorem callBackVars_ne_tmpVar (fd : FunDecl) (As : List RegionAbs) (idx : Nat) :
    ∀ b ∈ callBackVars fd As, b ≠ tmpVar idx := by
  intro b hb
  unfold callBackVars at hb
  split at hb
  · simp only [List.mem_map] at hb
    obtain ⟨A, _, rfl⟩ := hb
    exact backVar_ne_tmpVar A.absId idx
  · cases hb

theorem callBackVars_ne_progVar (fd : FunDecl) (As : List RegionAbs) (x : Var) :
    ∀ b ∈ callBackVars fd As, b ≠ progVar x := by
  intro b hb
  unfold callBackVars at hb
  split at hb
  · simp only [List.mem_map] at hb
    obtain ⟨A, _, rfl⟩ := hb
    exact (progVar_ne_backVar x A.absId).symm
  · cases hb

theorem callBackVars_ne_symVar (fd : FunDecl) (As : List RegionAbs) (σ : SymId) :
    ∀ b ∈ callBackVars fd As, b ≠ symVar σ := by
  intro b hb
  unfold callBackVars at hb
  split at hb
  · simp only [List.mem_map] at hb
    obtain ⟨A, _, rfl⟩ := hb
    exact (symVar_ne_backVar σ A.absId).symm
  · cases hb

theorem hasType_congr_translateOperand {prog_hllc : HLLC.Prog} {Ω : State} {Γ₁ Γ₂ : TyEnv}
    {op : Operand} {τ : HLLC.Ty}
    (he : HasType prog_hllc Γ₁ (translateOperand Ω op) τ)
    (hprog : ∀ x, TyEnv.lookup? Γ₁ (progVar x) = TyEnv.lookup? Γ₂ (progVar x))
    (hsym_eq : ∀ σ, TyEnv.lookup? Γ₁ (symVar σ) = TyEnv.lookup? Γ₂ (symVar σ)) :
    HasType prog_hllc Γ₂ (translateOperand Ω op) τ := by
  have hplace : ∀ (p : Place) (τ_p : HLLC.Ty),
      HasType prog_hllc Γ₁ (translatePlace Ω p) τ_p →
      HasType prog_hllc Γ₂ (translatePlace Ω p) τ_p := by
    intro p
    induction p with
    | var x _ =>
      intro τ_p hp
      cases hp with
      | var hlook =>
        rw [hprog x] at hlook
        exact .var hlook
    | deref p ih =>
      intro τ_p hp
      exact ih τ_p hp
    | proj p f ih =>
      cases f with
      | fst =>
        intro τ_p hp
        cases hp with
        | fst hp' => exact .fst (ih _ hp')
      | snd =>
        intro τ_p hp
        cases hp with
        | snd hp' => exact .snd (ih _ hp')
      | left =>
        intro τ_p hp
        dsimp [translatePlace] at hp ⊢
        cases hread : readPlace? Ω .imm (.proj p .left) with
        | none =>
          rw [hread] at hp
          cases hp with
          | matchSum hp' he₀ _ =>
            cases he₀ with
            | var hlook =>
              simp only [TyEnv.lookup?_cons_self, Option.some.injEq] at hlook
              subst hlook
              exact .matchSum (ih _ hp') (.var (TyEnv.lookup?_cons_self _ _ _)) .panic
        | some v =>
          rw [hread] at hp
          dsimp at hp ⊢
          cases hstrip : v.stripLoans with
          | sym σ τ_s =>
            rw [hstrip] at hp
            cases hp with
            | var hlook =>
              rw [hsym_eq σ] at hlook
              exact .var hlook
          | _ =>
            rw [hstrip] at hp
            cases hp with
            | matchSum hp' he₀ _ =>
              cases he₀ with
              | var hlook =>
                simp only [TyEnv.lookup?_cons_self, Option.some.injEq] at hlook
                subst hlook
                exact .matchSum (ih _ hp') (.var (TyEnv.lookup?_cons_self _ _ _)) .panic
      | right =>
        intro τ_p hp
        dsimp [translatePlace] at hp ⊢
        cases hread : readPlace? Ω .imm (.proj p .right) with
        | none =>
          rw [hread] at hp
          cases hp with
          | matchSum hp' _ he₁ =>
            cases he₁ with
            | var hlook =>
              simp only [TyEnv.lookup?_cons_self, Option.some.injEq] at hlook
              subst hlook
              exact .matchSum (ih _ hp') .panic (.var (TyEnv.lookup?_cons_self _ _ _))
        | some v =>
          rw [hread] at hp
          dsimp at hp ⊢
          cases hstrip : v.stripLoans with
          | sym σ τ_s =>
            rw [hstrip] at hp
            cases hp with
            | var hlook =>
              rw [hsym_eq σ] at hlook
              exact .var hlook
          | _ =>
            rw [hstrip] at hp
            cases hp with
            | matchSum hp' _ he₁ =>
              cases he₁ with
              | var hlook =>
                simp only [TyEnv.lookup?_cons_self, Option.some.injEq] at hlook
                subst hlook
                exact .matchSum (ih _ hp') .panic (.var (TyEnv.lookup?_cons_self _ _ _))
  induction op generalizing τ with
  | move p => exact hplace p τ he
  | copy p => exact hplace p τ he
  | lit l =>
    cases l <;> (cases he with | val hv => exact .val hv)
  | pair op₀ op₁ ih₀ ih₁ =>
    cases he with
    | pair he₀ he₁ => exact .pair (ih₀ he₀) (ih₁ he₁)
  | left op _ ih =>
    cases he with
    | inl he' => exact .inl (ih he')
  | right op _ ih =>
    cases he with
    | inr he' => exact .inr (ih he')

theorem argsHaveType_congr_translateOperands {prog_hllc : HLLC.Prog} {Ω : State} {Γ₁ Γ₂ : TyEnv}
    {args : List Operand} {τs : List HLLC.Ty}
    (hargs : ArgsHaveType prog_hllc Γ₁ (args.map (translateOperand Ω)) τs)
    (hprog : ∀ x, TyEnv.lookup? Γ₁ (progVar x) = TyEnv.lookup? Γ₂ (progVar x))
    (hsym_eq : ∀ σ, TyEnv.lookup? Γ₁ (symVar σ) = TyEnv.lookup? Γ₂ (symVar σ)) :
    ArgsHaveType prog_hllc Γ₂ (args.map (translateOperand Ω)) τs := by
  induction args generalizing τs with
  | nil =>
    cases hargs
    exact .nil
  | cons op ops ih =>
    cases hargs with
    | cons hop hops =>
      exact .cons (hasType_congr_translateOperand hop hprog hsym_eq) (ih hops)

theorem hasType_applyCallSymbolicHLLC {prog_hllc : HLLC.Prog} {Ω₀ : State} {Γ : TyEnv}
    {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
    {As : List RegionAbs} {v_out v_p : Val} {u : Unnamed} {backTys : List HLLC.Ty}
    {k : HLLC.Expr} {τ : HLLC.Ty} {fd_hllc : HLLC.FunDecl}
    (hdest : PlaceHasType Ω₀ Γ dest (eraseTySharp dest.ty))
    (hdest_sym : PlaceHasType Ω₀ (v_out.symEnv ++ Γ) dest (eraseTySharp dest.ty))
    (hfind : prog_hllc.findFun? fnName = some fd_hllc)
    (hargs : ArgsHaveType prog_hllc Γ (args.map (translateOperand Ω₀)) (fd_hllc.params.map Prod.snd))
    (hret : fd_hllc.retTy = callRetTy (eraseTySharp dest.ty) backTys)
    (hlen_backs : (callBackVars fd As).length = backTys.length)
    (hty_out : eraseTySharp v_out.ty = eraseTySharp dest.ty)
    (hk : HasType prog_hllc (callSymbolicEnv dest fd As v_out v_p u backTys Γ) k τ) :
    HasType prog_hllc Γ (applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k) τ := by
  unfold applyCallSymbolicHLLC
  let Γ_base := assignBaseEnv dest v_p u Γ
  let backVars := callBackVars fd As
  let Γ_call := buildCallExprEnv (tmpVar 0) (eraseTySharp dest.ty) backVars backTys Γ_base
  let Γ_syms := v_out.symEnv ++ Γ_call
  have hprog_base : ∀ x, TyEnv.lookup? Γ (progVar x) = TyEnv.lookup? Γ_base (progVar x) :=
    fun x => (lookup?_assignBaseEnv_progVar dest v_p u Γ x).symm
  have hsym_base : ∀ σ, TyEnv.lookup? Γ (symVar σ) = TyEnv.lookup? Γ_base (symVar σ) :=
    fun σ => (lookup?_assignBaseEnv_symVar dest v_p u Γ σ).symm
  have hargs_base : ArgsHaveType prog_hllc Γ_base (args.map (translateOperand Ω₀)) (fd_hllc.params.map Prod.snd) :=
    argsHaveType_congr_translateOperands hargs hprog_base hsym_base
  have htmp0_call : TyEnv.lookup? Γ_call (tmpVar 0) = some (eraseTySharp dest.ty) :=
    lookup?_buildCallExprEnv_dest backVars backTys (eraseTySharp dest.ty) Γ_base hlen_backs
      (callBackVars_ne_tmpVar fd As 0)
  have htmp0_syms : TyEnv.lookup? Γ_syms (tmpVar 0) = some (eraseTySharp dest.ty) := by
    rw [lookup?_symEnv_append_of_ne_symVar v_out Γ_call (fun σ => (symVar_ne_tmpVar σ 0).symm)]
    exact htmp0_call
  have hprog_call : ∀ x, TyEnv.lookup? Γ_call (progVar x) = TyEnv.lookup? Γ (progVar x) := by
    intro x
    rw [lookup?_buildCallExprEnv_of_ne backVars backTys (eraseTySharp dest.ty) Γ_base
        (callBackVars_ne_progVar fd As x)
        (fun j => (progVar_ne_tmpVar x j).symm)]
    exact (hprog_base x).symm
  have hsym_call : ∀ σ, TyEnv.lookup? Γ_call (symVar σ) = TyEnv.lookup? Γ (symVar σ) := by
    intro σ
    rw [lookup?_buildCallExprEnv_of_ne backVars backTys (eraseTySharp dest.ty) Γ_base
        (callBackVars_ne_symVar fd As σ)
        (fun j => (symVar_ne_tmpVar σ j).symm)]
    exact (hsym_base σ).symm
  have hprog_syms : ∀ x, TyEnv.lookup? (v_out.symEnv ++ Γ) (progVar x) = TyEnv.lookup? Γ_syms (progVar x) := by
    intro x
    rw [lookup?_symEnv_append_of_ne_symVar v_out Γ (progVar_ne_symVar x)]
    rw [lookup?_symEnv_append_of_ne_symVar v_out Γ_call (progVar_ne_symVar x)]
    exact (hprog_call x).symm
  have hsym_syms : ∀ σ, TyEnv.lookup? (v_out.symEnv ++ Γ) (symVar σ) = TyEnv.lookup? Γ_syms (symVar σ) :=
    fun σ => lookup?_symEnv_append_congr v_out.symEnv (hsym_call σ).symm
  have hdest_syms : PlaceHasType Ω₀ Γ_syms dest (eraseTySharp dest.ty) :=
    hdest_sym.congr_prog_sym hprog_syms hsym_syms
  have hk_let : HasType prog_hllc Γ_syms
      (.letIn (progVar dest.rootVar) (translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))) k) τ :=
    .letIn (translatePlaceUpdate_hasType hdest_syms (.var htmp0_syms)) hk
  have htmp0_vout : HasType prog_hllc Γ_call (.var (tmpVar 0)) (eraseTySharp v_out.ty) := by
    rw [hty_out]
    exact .var htmp0_call
  have hk_upd : HasType prog_hllc Γ_call
      (bindValSyms v_out (.var (tmpVar 0))
        (.letIn (progVar dest.rootVar) (translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))) k)) τ :=
    hasType_bindValSyms_of_noSym (.var (fun σ => (symVar_ne_tmpVar σ 0).symm)) htmp0_vout hk_let
  have hk_call : HasType prog_hllc Γ_base
      (buildCallExpr Ω₀ (tmpVar 0) fnName args backVars
        (bindValSyms v_out (.var (tmpVar 0))
          (.letIn (progVar dest.rootVar) (translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))) k))) τ :=
    hasType_buildCallExpr hfind hargs_base hret hlen_backs
      (fun d h => by rw [tmpVar_inj] at h; omega)
      (fun b hb d => callBackVars_ne_tmpVar fd As (1 + d) b hb) hk_upd
  dsimp only
  cases hbot : v_p.isBot
  · have hΓ_base : Γ_base = (anonVar u, eraseTySharp dest.ty) :: Γ := by
      simp [Γ_base, assignBaseEnv, hbot]
    rw [hΓ_base] at hk_call
    exact .letIn (translatePlace_hasType hdest) hk_call
  · have hΓ_base : Γ_base = Γ := by
      simp [Γ_base, assignBaseEnv, hbot]
    rw [hΓ_base] at hk_call
    exact hk_call

/-! ## 6. Continuation Typing, Refinement & Reorganization Typing, and Main Soundness Theorems -/

/-- All continuation expressions in `K` are well-typed with return type `τ` in `Γ`. -/
inductive ContsWellTyped (prog_hllc : HLLC.Prog) (Γ : TyEnv) : List HLLC.Expr → HLLC.Ty → Prop where
  | nil {τ : HLLC.Ty} :
      ContsWellTyped prog_hllc Γ [] τ
  | cons {k : HLLC.Expr} {ks : List HLLC.Expr} {τ : HLLC.Ty}
      (hk : HasType prog_hllc Γ k τ)
      (hks : ContsWellTyped prog_hllc Γ ks τ) :
      ContsWellTyped prog_hllc Γ (k :: ks) τ

theorem ContsWellTyped.weaken {prog_hllc : HLLC.Prog} {Γ₁ Γ₂ : TyEnv}
    {K : List HLLC.Expr} {τ : HLLC.Ty}
    (hK : ContsWellTyped prog_hllc Γ₁ K τ) (hsub : TyEnv.Sub Γ₁ Γ₂) :
    ContsWellTyped prog_hllc Γ₂ K τ := by
  induction hK with
  | nil => exact .nil
  | cons hk _ ih => exact .cons (HasType.weaken hk hsub) ih

theorem ContsWellTyped.append {prog_hllc : HLLC.Prog} {Γ : TyEnv}
    {K₀ K₁ : List HLLC.Expr} {τ : HLLC.Ty}
    (h₀ : ContsWellTyped prog_hllc Γ K₀ τ)
    (h₁ : ContsWellTyped prog_hllc Γ K₁ τ) :
    ContsWellTyped prog_hllc Γ (K₀ ++ K₁) τ := by
  induction h₀ with
  | nil => exact h₁
  | cons hk _ ih => exact .cons hk (ih h₁)

theorem ContsWellTyped.append_inv {prog_hllc : HLLC.Prog} {Γ : TyEnv}
    {K₀ K₁ : List HLLC.Expr} {τ : HLLC.Ty}
    (h : ContsWellTyped prog_hllc Γ (K₀ ++ K₁) τ) :
    ContsWellTyped prog_hllc Γ K₀ τ ∧ ContsWellTyped prog_hllc Γ K₁ τ := by
  induction K₀ with
  | nil => exact ⟨.nil, h⟩
  | cons k ks ih =>
    cases h with
    | cons hk hrest =>
      obtain ⟨h₀, h₁⟩ := ih hrest
      exact ⟨.cons hk h₀, h₁⟩

theorem ContsWellTyped.get_hasType {prog_hllc : HLLC.Prog} {Γ : TyEnv}
    {K : List HLLC.Expr} {τ : HLLC.Ty}
    (hK : ContsWellTyped prog_hllc Γ K τ) (i : Nat) (hi : i < K.length) :
    HasType prog_hllc Γ (K[i]'hi) τ := by
  induction hK generalizing i with
  | nil => contradiction
  | cons hk _ ih =>
    cases i with
    | zero => exact hk
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)

/-- Per-branch continuation typing: each continuation `K[i]` is well-typed with return type `τ`
    in its corresponding branch typing environment `Γs[i]`. -/
inductive ContsWellTypedEnv (prog_hllc : HLLC.Prog) : List TyEnv → List HLLC.Expr → HLLC.Ty → Prop where
  | nil {τ : HLLC.Ty} :
      ContsWellTypedEnv prog_hllc [] [] τ
  | cons {Γ : TyEnv} {Γs : List TyEnv} {k : HLLC.Expr} {ks : List HLLC.Expr} {τ : HLLC.Ty}
      (hk : HasType prog_hllc Γ k τ)
      (hks : ContsWellTypedEnv prog_hllc Γs ks τ) :
      ContsWellTypedEnv prog_hllc (Γ :: Γs) (k :: ks) τ

theorem ContsWellTypedEnv.length_eq {prog_hllc : HLLC.Prog} {Γs : List TyEnv}
    {K : List HLLC.Expr} {τ : HLLC.Ty}
    (h : ContsWellTypedEnv prog_hllc Γs K τ) :
    Γs.length = K.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem ContsWellTypedEnv.append {prog_hllc : HLLC.Prog} {Γs₀ Γs₁ : List TyEnv}
    {K₀ K₁ : List HLLC.Expr} {τ : HLLC.Ty}
    (h₀ : ContsWellTypedEnv prog_hllc Γs₀ K₀ τ)
    (h₁ : ContsWellTypedEnv prog_hllc Γs₁ K₁ τ) :
    ContsWellTypedEnv prog_hllc (Γs₀ ++ Γs₁) (K₀ ++ K₁) τ := by
  induction h₀ with
  | nil => exact h₁
  | cons hk _ ih => exact .cons hk (ih h₁)

theorem ContsWellTypedEnv.append_inv {prog_hllc : HLLC.Prog} {Γs₀ Γs₁ : List TyEnv}
    {K₀ K₁ : List HLLC.Expr} {τ : HLLC.Ty}
    (hlen : Γs₀.length = K₀.length)
    (h : ContsWellTypedEnv prog_hllc (Γs₀ ++ Γs₁) (K₀ ++ K₁) τ) :
    ContsWellTypedEnv prog_hllc Γs₀ K₀ τ ∧ ContsWellTypedEnv prog_hllc Γs₁ K₁ τ := by
  induction Γs₀ generalizing K₀ with
  | nil =>
    cases K₀ with
    | nil => exact ⟨.nil, h⟩
    | cons _ _ => contradiction
  | cons Γ Γs ih =>
    cases K₀ with
    | nil => contradiction
    | cons k ks =>
      cases h with
      | cons hk hrest =>
        obtain ⟨h₀, h₁⟩ := ih (Nat.succ.inj hlen) hrest
        exact ⟨.cons hk h₀, h₁⟩

theorem ContsWellTypedEnv.get_hasType {prog_hllc : HLLC.Prog} {Γs : List TyEnv}
    {K : List HLLC.Expr} {τ : HLLC.Ty}
    (hK : ContsWellTypedEnv prog_hllc Γs K τ) (i : Nat)
    (hi_Γ : i < Γs.length) (hi_K : i < K.length) :
    HasType prog_hllc (Γs[i]'hi_Γ) (K[i]'hi_K) τ := by
  induction hK generalizing i with
  | nil => contradiction
  | cons hk _ ih =>
    cases i with
    | zero => exact hk
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi_Γ) (Nat.lt_of_succ_lt_succ hi_K)

theorem ContsWellTypedEnv.of_contsWellTyped {prog_hllc : HLLC.Prog} {Γ : TyEnv}
    {K : List HLLC.Expr} {τ : HLLC.Ty}
    (hK : ContsWellTyped prog_hllc Γ K τ) :
    ContsWellTypedEnv prog_hllc (List.replicate K.length Γ) K τ := by
  induction hK with
  | nil => exact .nil
  | cons hk _ ih => exact .cons hk ih

theorem ContsWellTypedEnv.of_contsWellTyped_sub {prog_hllc : HLLC.Prog} {Γ : TyEnv}
    {Γs : List TyEnv} {K : List HLLC.Expr} {τ : HLLC.Ty}
    (hK : ContsWellTyped prog_hllc Γ K τ)
    (hlen : Γs.length = K.length)
    (hsub : ∀ Γ' ∈ Γs, TyEnv.Sub Γ Γ') :
    ContsWellTypedEnv prog_hllc Γs K τ := by
  induction hK generalizing Γs with
  | nil =>
    cases Γs with
    | nil => exact .nil
    | cons _ _ => contradiction
  | cons hk _ ih =>
    cases Γs with
    | nil => contradiction
    | cons Γ' Γs' =>
      exact .cons (HasType.weaken hk (hsub Γ' (.head _)))
        (ih (Nat.succ.inj hlen) (fun Γ'' hmem => hsub Γ'' (.tail Γ' hmem)))

/-! ### Refinement (`StateRelHLLC`) Typing Preservation -/

/-- Well-typedness witness for a `StateRelHLLC Ω₀ Ω₁ k₁ k₀` derivation transforming
    post-environment `Γ₁` (for `k₁`) into pre-environment `Γ₀` (for `k₀`). -/
inductive StateRelWellTyped (prog_hllc : HLLC.Prog) :
    TyEnv → TyEnv → {Ω₀ Ω₁ : State} → {k₁ k₀ : HLLC.Expr} → StateRelHLLC Ω₀ Ω₁ k₁ k₀ → Prop where
  | refl (Γ : TyEnv) (Ω : State) (k : HLLC.Expr) :
      StateRelWellTyped prog_hllc Γ Γ (.refl Ω k)
  | trans {Γ₀ Γ₁ Γ₂ : TyEnv} {Ω₀ Ω₁ Ω₂ : State} {k₀ k₁ k₂ : HLLC.Expr}
      {h₀₁ : StateRelHLLC Ω₀ Ω₁ k₁ k₀} {h₁₂ : StateRelHLLC Ω₁ Ω₂ k₂ k₁}
      (hw₀₁ : StateRelWellTyped prog_hllc Γ₀ Γ₁ h₀₁)
      (hw₁₂ : StateRelWellTyped prog_hllc Γ₁ Γ₂ h₁₂) :
      StateRelWellTyped prog_hllc Γ₀ Γ₂ (.trans h₀₁ h₁₂)
  | toSymbolic {Γ : TyEnv} {Ω_l Ω_r : State} {h : Hole} {v : Val} {σ : SymId} {τ_s : Ty} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some v) (hplain : v.isPlainVal = Bool.true)
      (hfresh : Ω_l.FreshSym σ) (hupd : Ω_l.update h (.sym σ τ_s) = some Ω_r)
      (hsize : v.sizeof = τ_s.sizeof) (hty : v.ty = τ_s) (huniq : h.UniqueAbsIn Ω_l)
      {τ_v : HLLC.Ty}
      (he : HasType prog_hllc Γ (holeOrValToExprHLLC Ω_l h v) τ_v) :
      StateRelWellTyped prog_hllc Γ ((symVar σ, τ_v) :: Γ)
        (.toSymbolic hlook hplain hfresh hupd hsize hty huniq (k_r := k_r))
  | moveValue {Γ : TyEnv} {Ω_l Ω₁ : State} {h : Hole} {v : Val} {u : Unnamed} {τ_b : Ty} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some v) (hnoOuterLoan : v.hasOuterLoan = Bool.false)
      (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
      (hupd : Ω_l.update h (.bot τ_b) = some Ω₁) (hfresh : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ_b.sizeof)
      {τ_v : HLLC.Ty}
      (he : HasType prog_hllc Γ (holeOrValToExprHLLC Ω_l h v) τ_v) :
      StateRelWellTyped prog_hllc Γ ((anonVar u, τ_v) :: Γ)
        (.moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh hsize (k_r := k_r))
  | toAbs {Γ₀ Γ₁ : TyEnv} {Ω_l : State} {u : Unnamed} {v : Val} {As : List RegionAbs} {k_r k_l : HLLC.Expr}
      (hlook : Ω_l (.unnamed u) = some v) (htoAbs : ToAbsHLLC (.var (anonVar u)) v As k_r 0 k_l)
      (hnodup : (As.map RegionAbs.absId).Nodup) (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
      (hcont : ∀ τ, HasType prog_hllc Γ₁ k_r τ →
        HasType prog_hllc Γ₀ k_l τ) :
      StateRelWellTyped prog_hllc Γ₀ Γ₁ (.toAbs hlook htoAbs hnodup hfresh)
  | mergeAbs {Γ₀ Γ₁ : TyEnv} {Ω_l : State} {A₀ A₁ A : RegionAbs} {k_r k_l : HLLC.Expr}
      (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId) (hmerge : MergeAbsHLLC A₀ A₁ A k_r k_l)
      (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
      (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
      (hnoDupShr : ∀ ℓ : Loan,
        A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
          ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
      (hnoDupMut : ∀ ℓ : Loan,
        A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
          ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false)
      (hcont : ∀ τ, HasType prog_hllc Γ₁ k_r τ →
        HasType prog_hllc Γ₀ k_l τ) :
      StateRelWellTyped prog_hllc Γ₀ Γ₁
        (.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut)
  | clearAbs {Γ : TyEnv} {Ω_l : State} {A : RegionAbs} {k_r : HLLC.Expr}
      (hA : Ω_l.findAbs? A.absId = some A) (hempty : A.vals = []) (huniq : Ω_l.UniqueAbsAt A.absId) :
      StateRelWellTyped prog_hllc Γ Γ (.clearAbs hA hempty huniq (k_r := k_r))
  | freshMutLoan {Γ : TyEnv} {Ω_l Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan} {τ_l : Ty} {u : Unnamed} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
      (hupd : Ω_l.update h (.loanMut ℓ τ_l) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ_l.sizeof) (hnotInShr : h.insideSharedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      {τ_v : HLLC.Ty}
      (he : HasType prog_hllc Γ (holeOrValToExprHLLC Ω_l h v) τ_v) :
      StateRelWellTyped prog_hllc Γ ((anonVar u, τ_v) :: Γ)
        (.freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs (k_r := k_r))
  | freshSharedLoan {Γ : TyEnv} {Ω_l Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
      (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
      (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w) (huniq : h.UniqueAbsIn Ω_l)
      (hnotStepShr : ∀ h', h ≠ .step h' .loanShr) :
      StateRelWellTyped prog_hllc Γ Γ
        (.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr (k_r := k_r))
  | reborrowMutBorrow {Γ : TyEnv} {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ_l : Ty} {u : Unnamed} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v)) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
      (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ_l.sizeof) (huniq : h.UniqueAbsIn Ω_l)
      {τ_v : HLLC.Ty}
      (he : HasType prog_hllc Γ (holeOrValToExprHLLC Ω_l h v) τ_v) :
      StateRelWellTyped prog_hllc Γ ((anonVar u, τ_v) :: Γ)
        (.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq (k_r := k_r))
  | freshSharedBorrow {Γ : TyEnv} {Ω_l : State} {h : Hole} {ℓ : Loan} {v : Val} {u : Unnamed} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some (.loanShr ℓ v)) (hfreshAnon : Ω_l (.unnamed u) = none)
      {τ_v : HLLC.Ty}
      (he : HasType prog_hllc Γ (holeOrValToExprHLLC Ω_l h v) τ_v) :
      StateRelWellTyped prog_hllc Γ ((anonVar u, τ_v) :: Γ)
        (.freshSharedBorrow hlook hfreshAnon (k_r := k_r))
  | reborrowSharedLoan {Γ : TyEnv} {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
      (hfreshLoan : Ω_l.FreshLoan ℓ₁) (hfreshAbs : Ω_l.FreshAbsId absId)
      (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
      (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
      (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
      (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
      (hnodupInner : v.allLoansShr.Nodup)
      (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
      (huniq : h_loan.UniqueAbsIn Ω_l)
      (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
      (hnodupSplits : (splits.map Prod.snd).Nodup)
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
      {τ_in : HLLC.Ty}
      (hbind : ∀ {k : HLLC.Expr} {τ : HLLC.Ty},
        HasType prog_hllc (v_fresh.symEnv ++ Γ) k τ →
        HasType prog_hllc Γ (bindValSyms v_fresh (holeOrValToExprHLLC Ω_l h_loan v) k) τ) :
      StateRelWellTyped prog_hllc Γ ((backVar absId, .fn τ_in .unit) :: (v_fresh.symEnv ++ Γ))
        (.reborrowSharedLoan (regions := regions) hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew
          hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits (k_r := k_r))
  | absEndSharedLoan {Γ : TyEnv} {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val} {k_r : HLLC.Expr}
      (hinAbs : h.insideAbs = Bool.true) (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ) (hupd : Ω_l.update h v = some Ω_r)
      (hfreshLoan : Ω_r.FreshLoan ℓ) (huniq : h.UniqueAbsIn Ω_l) :
      StateRelWellTyped prog_hllc Γ Γ
        (.absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq (k_r := k_r))
  | absEndDupSharedBorrow {Γ : TyEnv} {Ω_l : State} {A : RegionAbs} {ℓ : Loan} {pre suf : List Val} {k_r : HLLC.Expr}
      (hA : Ω_l.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [.borrowShr ℓ, .borrowShr ℓ] ++ suf)
      (hloan : ∃ h_loan v_loan, Ω_l.lookup h_loan = some (.loanShr ℓ v_loan))
      (huniq : Ω_l.UniqueAbsAt A.absId) :
      StateRelWellTyped prog_hllc Γ Γ
        (.absEndDupSharedBorrow hA hvals hloan huniq (k_r := k_r))
  | reborrowSharedBorrow {Γ : TyEnv} {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar} {k_r : HLLC.Expr}
      (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
      (hfreshLoan : Ω_l.FreshLoan ℓ₁) (hfreshAbs : Ω_l.FreshAbsId absId)
      (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
      (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
      (hnodupInner : v.allLoansShr.Nodup)
      (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
      (huniq : h_loan.UniqueAbsIn Ω_l)
      (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
      (hnodupSplits : (splits.map Prod.snd).Nodup)
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
      {τ_in : HLLC.Ty}
      (hbind : ∀ {k : HLLC.Expr} {τ : HLLC.Ty},
        HasType prog_hllc (v_fresh.symEnv ++ Γ) k τ →
        HasType prog_hllc Γ (bindValSyms v_fresh (holeOrValToExprHLLC Ω_l h_loan v) k) τ) :
      StateRelWellTyped prog_hllc Γ ((backVar absId, .fn τ_in .unit) :: (v_fresh.symEnv ++ Γ))
        (.reborrowSharedBorrow (regions := regions) hloan hpart hfreshLoan hfreshAbs hupd hrew
          hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits (k_r := k_r))
  | absClearValue {Γ : TyEnv} {Ω_l : State} {A : RegionAbs} {v : Val} {pre suf : List Val} {k_r : HLLC.Expr}
      (hA : Ω_l.findAbs? A.absId = some A) (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hvals : A.vals = pre ++ [v] ++ suf) (huniq : Ω_l.UniqueAbsAt A.absId) :
      StateRelWellTyped prog_hllc Γ Γ (.absClearValue hA hplain hvals huniq (k_r := k_r))
  | absDeconstructPair {Γ : TyEnv} {Ω_l : State} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val} {k_r : HLLC.Expr}
      (hA : Ω_l.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
      (hplain₀ : v₀.hasNoBorrows = Bool.true) (hplain₁ : v₁.hasNoBorrows = Bool.true)
      (huniq : Ω_l.UniqueAbsAt A.absId) :
      StateRelWellTyped prog_hllc Γ Γ (.absDeconstructPair hA hvals hplain₀ hplain₁ huniq (k_r := k_r))
  | absDeconstructSum {Γ : TyEnv} {Ω_l : State} {A : RegionAbs} {w v : Val} {τ_s : Ty} {pre suf : List Val} {k_r : HLLC.Expr}
      (hA : Ω_l.findAbs? A.absId = some A) (hw : w = .left v τ_s ∨ w = .right v τ_s)
      (hvals : A.vals = pre ++ [w] ++ suf) (hplain : v.hasNoBorrows = Bool.true)
      (huniq : Ω_l.UniqueAbsAt A.absId) :
      StateRelWellTyped prog_hllc Γ Γ (.absDeconstructSum hA hw hvals hplain huniq (k_r := k_r))
  | anonValue {Γ : TyEnv} {Ω_l : State} {u : Unnamed} {v : Val} {k_r : HLLC.Expr}
      (hfreshAnon : Ω_l (.unnamed u) = none) (hclear : v.isAnonClearable = Bool.true)
      {τ_v : HLLC.Ty}
      (he : HasType prog_hllc Γ (translateValHLLC Ω_l v) τ_v) :
      StateRelWellTyped prog_hllc Γ ((anonVar u, τ_v) :: Γ)
        (.anonValue hfreshAnon hclear (k_r := k_r))
  | absPerm {Γ : TyEnv} {Ω_l : State} {A : RegionAbs} {vals' : List Val} {k_r : HLLC.Expr}
      (hA : Ω_l.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
      (huniq : Ω_l.UniqueAbsAt A.absId) :
      StateRelWellTyped prog_hllc Γ Γ (.absPerm hA hperm huniq (k_r := k_r))
  | substLoan {Γ : TyEnv} {Ω_l : State} {ℓ_new ℓ_old : Loan} {k_r : HLLC.Expr}
      (hfresh : Ω_l.FreshLoan ℓ_new) (hvalid : Ω_l.ValidSubstLoan ℓ_old) :
      StateRelWellTyped prog_hllc Γ Γ (.substLoan hfresh hvalid (k_r := k_r))

/-- Theorem: `StateRelHLLC` preserves HLLC typing across every refinement step. -/
theorem stateRelHLLC_hasType {prog_hllc : HLLC.Prog} {Γ₀ Γ₁ : TyEnv}
    {Ω₀ Ω₁ : State} {k₁ k₀ : HLLC.Expr} {τ : HLLC.Ty}
    {hrel : StateRelHLLC Ω₀ Ω₁ k₁ k₀}
    (hw : StateRelWellTyped prog_hllc Γ₀ Γ₁ hrel)
    (hk₁ : HasType prog_hllc Γ₁ k₁ τ) :
    HasType prog_hllc Γ₀ k₀ τ := by
  induction hw with
  | refl => exact hk₁
  | trans _ _ ih₀₁ ih₁₂ => exact ih₀₁ (ih₁₂ hk₁)
  | toSymbolic _ _ _ _ _ _ _ he => exact .letIn he hk₁
  | moveValue _ _ _ _ _ _ _ he => exact .letIn he hk₁
  | toAbs _ _ _ _ hcont => exact hcont τ hk₁
  | mergeAbs _ _ _ _ _ _ _ _ _ hcont => exact hcont τ hk₁
  | clearAbs => exact hk₁
  | freshMutLoan _ _ _ _ _ _ _ he => exact .letIn he hk₁
  | freshSharedLoan => exact hk₁
  | reborrowMutBorrow _ _ _ _ _ _ he => exact .letIn he hk₁
  | freshSharedBorrow _ _ he => exact .letIn he hk₁
  | reborrowSharedLoan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbind =>
    exact hbind (.letIn (.val (.lam (.val .litUnit))) hk₁)
  | absEndSharedLoan => exact hk₁
  | absEndDupSharedBorrow => exact hk₁
  | reborrowSharedBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ hbind =>
    exact hbind (.letIn (.val (.lam (.val .litUnit))) hk₁)
  | absClearValue => exact hk₁
  | absDeconstructPair => exact hk₁
  | absDeconstructSum => exact hk₁
  | anonValue _ _ he => exact .letIn he hk₁
  | absPerm => exact hk₁
  | substLoan => exact hk₁

/-! ### Reorganization (`ReorgHLLCM` / `ReorgHLLC`) Typing Preservation -/

theorem Hole.root_not_abs_of_insideAbs_false {h : Hole} (hh : h.insideAbs = Bool.false) :
    ∀ absId idx, h.root ≠ .abs absId idx := by
  induction h with
  | id _ => intro _ _ h; cases h
  | abs _ _ => cases hh
  | step h _ ih => exact ih hh

theorem hasType_applyReorgEndMut_env {prog_hllc : HLLC.Prog} {Ω : State} {Γ : TyEnv}
    {h_loan h_borrow : Hole} {τ_loan τ : HLLC.Ty} {k : HLLC.Expr}
    (hloan : HoleHasType Γ h_loan τ_loan)
    (hbor : ∀ e_v, holeToExprStateHLLC Ω h_borrow = some e_v → HasType prog_hllc Γ e_v τ_loan)
    (hk : HasType prog_hllc Γ k τ) :
    HasType prog_hllc Γ (applyReorgEndMut Ω h_loan h_borrow k) τ := by
  unfold applyReorgEndMut
  cases h_eb : holeToExprStateHLLC Ω h_borrow with
  | none => exact hk
  | some e_v =>
    have he_v : HasType prog_hllc Γ e_v τ_loan := hbor e_v h_eb
    have hnot_abs := Hole.root_not_abs_of_insideAbs_false hloan.insideAbs_false
    obtain ⟨x_root, e_upd, τ_root, hupd_eq, hlook_root, he_upd⟩ :=
      holeUpdateExprHLLC_hasType hloan he_v
    cases h_root : h_loan.root with
    | abs absId idx => exfalso; exact hnot_abs absId idx h_root
    | id ident =>
      dsimp only
      rw [hupd_eq]
      dsimp only
      split
      · exact .letIn he_upd (HasType.weaken hk (TyEnv.Sub.cons_same x_root τ_root hlook_root))
      · exact hk

theorem Val.containsSym_false_of_lookup_freshSym {Ω : State} {h : Hole} {v : Val} {σ : SymId}
    (hlook : Ω.lookup h = some v) (hfresh : Ω.FreshSym σ) :
    v.containsSym σ = Bool.false := by
  induction h generalizing v with
  | id i =>
    rcases Bool.eq_false_or_eq_true (v.containsSym σ) with ht | hf
    · exfalso; exact hfresh (Or.inl ⟨i, v, hlook, ht⟩)
    · exact hf
  | abs id₀ idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      rcases Bool.eq_false_or_eq_true (v.containsSym σ) with ht | hf
      · exfalso
        refine hfresh (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
        simp only [RegionAbs.containsSym, List.any_eq_true]
        exact ⟨v, List.mem_of_getElem? hlook, ht⟩
      · exact hf
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;> have hp := ih ‹_› <;> simp_all [Val.containsSym]

theorem hasType_applyReorgExpandPair {prog_hllc : HLLC.Prog} {Ω : State} {Γ : TyEnv}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {k : HLLC.Expr} {τ : HLLC.Ty}
    (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀)
    (hsym : TyEnv.lookup? Γ (symVar σ) = some (.pair (eraseTySharp τ₀) (eraseTySharp τ₁)))
    (hk : HasType prog_hllc ((symVar σ₁, eraseTySharp τ₁) :: (symVar σ₀, eraseTySharp τ₀) :: Γ) k τ) :
    HasType prog_hllc Γ (applyReorgExpandPair Ω h σ₀ σ₁ k) τ := by
  unfold applyReorgExpandPair holeToExprStateHLLC
  rw [hlook]
  dsimp only [Option.map, Val.stripLoans, Option.getD]
  have hne₀ : symVar σ₀ ≠ symVar σ := by
    intro heq
    have hσ : σ₀ = σ := symVar_inj.mp heq
    subst hσ
    have hc := Val.containsSym_false_of_lookup_freshSym hlook hfresh₀
    simp [Val.containsSym] at hc
  have he_fst : HasType prog_hllc Γ (.fst (.var (symVar σ))) (eraseTySharp τ₀) :=
    .fst (.var hsym)
  have hsym_in_₀ : TyEnv.lookup? ((symVar σ₀, eraseTySharp τ₀) :: Γ) (symVar σ) =
      some (.pair (eraseTySharp τ₀) (eraseTySharp τ₁)) := by
    rw [HLLC.TyEnv.lookup?_cons_ne hne₀]
    exact hsym
  have he_snd : HasType prog_hllc ((symVar σ₀, eraseTySharp τ₀) :: Γ)
      (.snd (.var (symVar σ))) (eraseTySharp τ₁) :=
    .snd (.var hsym_in_₀)
  exact .letIn he_fst (.letIn he_snd hk)

/-- Extract the list of erased pointee types for each `.borrowMut` element in `vs`. -/
def mutBorrowTysOfVals : List Val → List HLLC.Ty
  | [] => []
  | .borrowMut _ v :: rest => eraseTySharp v.ty :: mutBorrowTysOfVals rest
  | _ :: rest => mutBorrowTysOfVals rest

theorem mutBorrowTysOfVals_cons_plain {v : Val} {rest : List Val}
    (hplain : v.hasNoLoansOrBorrows = Bool.true) :
    mutBorrowTysOfVals (v :: rest) = mutBorrowTysOfVals rest := by
  cases v <;> simp_all [mutBorrowTysOfVals, Val.hasNoLoansOrBorrows]

theorem ReleaseAbsValsHLLC.length_pairs_eq_mutBorrowTysOfVals {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs) :
    pairs.length = (mutBorrowTysOfVals vs).length := by
  induction hrel with
  | nil => rfl
  | plain hplain _ ih =>
    rw [mutBorrowTysOfVals_cons_plain hplain]
    exact ih
  | sharedBorrow _ _ ih => exact ih
  | mutBorrow _ _ _ _ _ _ ih => simp [mutBorrowTysOfVals, ih]

theorem State.FreshSym.of_set {Ω : State} {id : Ident} {w : Val} {σ : SymId}
    (hf : (Ω.set id w).FreshSym σ) (hnone : Ω id = none) :
    Ω.FreshSym σ ∧ w.containsSym σ = Bool.false := by
  constructor
  · rintro (⟨id', v, hget, hcon⟩ | hA)
    · have hne : id' ≠ id := fun e => by rw [e, hnone] at hget; cases hget
      exact hf (Or.inl ⟨id', v, by rw [State.set_ne _ _ hne, hget], hcon⟩)
    · exact hf (Or.inr hA)
  · rcases Bool.eq_false_or_eq_true (w.containsSym σ) with ht | hf'
    · exfalso; exact hf (Or.inl ⟨id, w, State.set_self Ω id w, ht⟩)
    · exact hf'

theorem ReleaseAbsValsHLLC.freshSym_of_mem_pairs {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs) {p : Unnamed × SymId}
    (hp : p ∈ pairs) :
    Ω.FreshSym p.2 := by
  induction hrel with
  | nil => cases hp
  | plain _ _ ih => exact ih hp
  | sharedBorrow hfresh _ ih =>
    exact (State.FreshSym.of_set (ih hp) hfresh).1
  | mutBorrow hfreshAnon hfreshSym _ _ _ _ ih =>
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hfreshSym
    · exact (State.FreshSym.of_set (ih hmem) hfreshAnon).1

theorem ReleaseAbsValsHLLC.nodup_pairs_sym {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs) :
    (pairs.map Prod.snd).Nodup := by
  induction hrel with
  | nil => simp
  | plain _ _ ih | sharedBorrow _ _ ih => exact ih
  | @mutBorrow Ω₀ _ ℓ _ _ u σ τ _ hfreshAnon _ hrest _ _ _ ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih⟩
    rintro ⟨⟨u', σ'⟩, hmem, rfl⟩
    have hf := hrest.freshSym_of_mem_pairs hmem
    have hcon := (State.FreshSym.of_set hf hfreshAnon).2
    simp [Val.containsSym] at hcon

/-- Environment produced by `pairs.foldr (fun (u, σ) acc => .letIn (anonVar u) (.var (symVar σ)) acc) k`. -/
def endAbsAliasEnv : List (Unnamed × SymId) → List HLLC.Ty → TyEnv → TyEnv
  | [], _, Γ => Γ
  | (u, _) :: rest, τ :: τs, Γ => endAbsAliasEnv rest τs ((anonVar u, τ) :: Γ)
  | _, _, Γ => Γ

/-- Post-environment produced by `applyReorgEndAbs A pairs k` for `k`. -/
def endAbsEnv (A : RegionAbs) (pairs : List (Unnamed × SymId)) (Γ : TyEnv) : TyEnv :=
  let symVars := pairs.map (fun (_, σ) => symVar σ)
  let τs := mutBorrowTysOfVals A.vals
  endAbsAliasEnv pairs τs (letTupleEnv symVars τs 1 Γ)

theorem hasType_endAbsAliasBindings {prog_hllc : HLLC.Prog}
    (pairs : List (Unnamed × SymId)) (τs : List HLLC.Ty) (Γ : TyEnv) {k : HLLC.Expr} {τ_k : HLLC.Ty}
    (hlen : pairs.length = τs.length)
    (hlook : ∀ u σ τ, ((u, σ), τ) ∈ pairs.zip τs → TyEnv.lookup? Γ (symVar σ) = some τ)
    (hk : HasType prog_hllc (endAbsAliasEnv pairs τs Γ) k τ_k) :
    HasType prog_hllc Γ
      (pairs.foldr (fun (u, σ) acc => HLLC.Expr.letIn (anonVar u) (.var (symVar σ)) acc) k) τ_k := by
  induction pairs generalizing τs Γ with
  | nil =>
    cases τs with
    | nil => exact hk
    | cons _ _ => contradiction
  | cons hd rest ih =>
    rcases hd with ⟨u, σ⟩
    cases τs with
    | nil => contradiction
    | cons τ τs_rest =>
      dsimp [endAbsAliasEnv] at hk ⊢
      have hσ : TyEnv.lookup? Γ (symVar σ) = some τ :=
        hlook u σ τ (by simp)
      refine .letIn (.var hσ) (ih τs_rest ((anonVar u, τ) :: Γ) (Nat.succ.inj hlen) ?_ hk)
      intro u' σ' τ' hmem
      rw [HLLC.TyEnv.lookup?_cons_ne (anonVar_ne_symVar u σ')]
      exact hlook u' σ' τ' (List.mem_cons_of_mem _ hmem)

theorem nodup_map_symVar_of_nodup_snd {pairs : List (Unnamed × SymId)}
    (h : (pairs.map Prod.snd).Nodup) :
    (pairs.map (fun (_, σ) => symVar σ)).Nodup := by
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨u, σ⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h ⊢
    rcases h with ⟨hnot, hrest⟩
    refine ⟨?_, ih hrest⟩
    rintro ⟨⟨u', σ'⟩, hmem, heq⟩
    exact hnot ⟨(u', σ'), hmem, symVar_inj.mp heq⟩

theorem mem_zip_map_symVar {pairs : List (Unnamed × SymId)} {τs : List HLLC.Ty}
    {u : Unnamed} {σ : SymId} {τ : HLLC.Ty}
    (hmem : ((u, σ), τ) ∈ pairs.zip τs) :
    (symVar σ, τ) ∈ (pairs.map (fun (_, σ) => symVar σ)).zip τs := by
  induction pairs generalizing τs with
  | nil => simp at hmem
  | cons p ps ih =>
    cases τs with
    | nil => simp at hmem
    | cons t ts =>
      rcases p with ⟨u₀, σ₀⟩
      rw [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨⟨rfl, rfl⟩, rfl⟩ | hrest
      · simp
      · simp only [List.map_cons, List.zip_cons_cons, List.mem_cons]
        exact Or.inr (ih hrest)

theorem hasType_applyReorgEndAbs {prog_hllc : HLLC.Prog} {Ω Ω' : State} {Γ : TyEnv}
    {A : RegionAbs} {pairs : List (Unnamed × SymId)}
    (hrel : ReleaseAbsValsHLLC (Ω.removeAbs A.absId) A.vals Ω' pairs)
    {k : HLLC.Expr} {τ_k : HLLC.Ty}
    (hback : TyEnv.lookup? Γ (backVar A.absId) = some (.fn .unit (mkTupleTy (mutBorrowTysOfVals A.vals))))
    (hk : HasType prog_hllc (endAbsEnv A pairs Γ) k τ_k) :
    HasType prog_hllc Γ (applyReorgEndAbs A pairs k) τ_k := by
  unfold endAbsEnv at hk
  unfold applyReorgEndAbs
  let symVars := pairs.map (fun (_, σ) => symVar σ)
  let τs := mutBorrowTysOfVals A.vals
  have hlen_pairs : pairs.length = τs.length := hrel.length_pairs_eq_mutBorrowTysOfVals
  have hlen_syms : symVars.length = τs.length := by simp [symVars, hlen_pairs]
  have hcall : HasType prog_hllc Γ (.app (.var (backVar A.absId)) (.val (.lit .unit))) (mkTupleTy τs) :=
    .app (.var hback) (.val .litUnit)
  have hne_tmp : ∀ x ∈ symVars, ∀ d, x ≠ tmpVar (1 + d) := by
    intro x hx d
    simp only [symVars, List.mem_map] at hx
    rcases hx with ⟨⟨_, σ⟩, _, rfl⟩
    exact symVar_ne_tmpVar σ (1 + d)
  apply hasType_letTuple 1 hlen_syms hne_tmp hcall
  apply hasType_endAbsAliasBindings pairs τs (letTupleEnv symVars τs 1 Γ) hlen_pairs ?_ hk
  intro u σ τ hmem
  exact lookup?_letTupleEnv_mem 1 Γ hlen_syms
    (nodup_map_symVar_of_nodup_snd hrel.nodup_pairs_sym)
    (fun x hx j => by
      simp only [symVars, List.mem_map] at hx
      rcases hx with ⟨⟨_, σ'⟩, _, rfl⟩
      exact (symVar_ne_tmpVar σ' j).symm)
    (mem_zip_map_symVar hmem)

/-- Well-typedness witness for a `ReorgHLLCM m Ω₀ Ω₁ k e` derivation transforming
    post-environment `Γ₁` (for `k`) into pre-environment `Γ₀` (for `e`). -/
inductive ReorgWellTyped (prog_hllc : HLLC.Prog) {m : SymMode} :
    TyEnv → TyEnv → {Ω₀ Ω₁ : State} → {k e : HLLC.Expr} → ReorgHLLCM m Ω₀ Ω₁ k e → Prop where
  | endMutBorrow_env {Γ : TyEnv} {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole}
      {ℓ : Loan} {τ_l : Ty} {v : Val} {k : HLLC.Expr}
      (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_l))
      (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
      (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hupd₁ : Ω.update h_borrow .bot = some Ω₁)
      (hupd₂ : Ω₁.update h_loan v = some Ω')
      (hsize : v.sizeof = τ_l.sizeof)
      (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ_l = Bool.true)
      (huniq : h_loan.UniqueAbsIn Ω)
      {τ_loan : HLLC.Ty}
      (hh_loan : HoleHasType Γ h_loan τ_loan)
      (hh_bor : ∀ e_v, holeToExprStateHLLC Ω h_borrow = some e_v → HasType prog_hllc Γ e_v τ_loan) :
      ReorgWellTyped prog_hllc Γ Γ
        (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq (k := k))
  | endMutBorrow_abs {Γ₀ Γ₁ : TyEnv} {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole}
      {ℓ : Loan} {τ_l : Ty} {v : Val} {k : HLLC.Expr}
      (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_l))
      (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
      (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hupd₁ : Ω.update h_borrow .bot = some Ω₁)
      (hupd₂ : Ω₁.update h_loan v = some Ω')
      (hsize : v.sizeof = τ_l.sizeof)
      (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ_l = Bool.true)
      (huniq : h_loan.UniqueAbsIn Ω)
      (hcont : ∀ τ, HasType prog_hllc Γ₁ k τ → HasType prog_hllc Γ₀ (applyReorgEndMut Ω h_loan h_borrow k) τ) :
      ReorgWellTyped prog_hllc Γ₀ Γ₁
        (.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq (k := k))
  | endSharedReservedBorrow {Γ : TyEnv} {Ω Ω' : State} {h h_loan : Hole}
      {ℓ : Loan} {v v' : Val} {k : HLLC.Expr}
      (hlook : Ω.lookup h = some v) (hv : v = .borrowShr ℓ ∨ v = .borrowRes ℓ)
      (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v')) (hupd : Ω.update h .bot = some Ω') :
      ReorgWellTyped prog_hllc Γ Γ
        (.endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd (k := k))
  | endSharedLoan {Γ : TyEnv} {Ω Ω' : State} {h : Hole} {ℓ : Loan} {v : Val} {k : HLLC.Expr}
      (hlook : Ω.lookup h = some (.loanShr ℓ v)) (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
      (hupd : Ω.update h v = some Ω') (hfres_abs : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ)
      (huniq : h.UniqueAbsIn Ω) :
      ReorgWellTyped prog_hllc Γ Γ
        (.endSharedLoan hlook hnoBor hupd hfres_abs huniq (k := k))
  | activateReserved {Γ : TyEnv} {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {h_loan h_borrow : Hole}
      {ℓ : Loan} {τ_l : Ty} {v : Val} {k : HLLC.Expr}
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
      (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ))
      (hloanNotAbs : h_loan.insideAbs = Bool.false) (hborNotAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true) (hnotInShr : h_loan.insideSharedValue = Bool.false)
      (hclear₁ : Ω.update h_borrow .bot = some Ω₁) (hclear₂ : Ω₁.update h_loan v = some Ω₂)
      (hnoLoan : Ω₂.FreshLoan ℓ) (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
      (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ_l) = some Ω') (hsize : v.sizeof = τ_l.sizeof) :
      ReorgWellTyped prog_hllc Γ Γ
        (.activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize (k := k))
  | expandPair {Γ : TyEnv} {Ω Ω' : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {k : HLLC.Expr}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
      (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
      (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
      (huniq : h.UniqueAbsIn Ω)
      (hsym : TyEnv.lookup? Γ (symVar σ) = some (.pair (eraseTySharp τ₀) (eraseTySharp τ₁))) :
      ReorgWellTyped prog_hllc Γ ((symVar σ₁, eraseTySharp τ₁) :: (symVar σ₀, eraseTySharp τ₀) :: Γ)
        (.expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq (k := k))
  | endAbstraction {Γ : TyEnv} {Ω Ω' : State} {A : RegionAbs} {pairs : List (Unnamed × SymId)} {k : HLLC.Expr}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hA : Ω.findAbs? A.absId = some A)
      (hrel : ReleaseAbsValsHLLC (Ω.removeAbs A.absId) A.vals Ω' pairs)
      (huniq : Ω.UniqueAbsAt A.absId)
      (hback : TyEnv.lookup? Γ (backVar A.absId) = some (.fn .unit (mkTupleTy (mutBorrowTysOfVals A.vals)))) :
      ReorgWellTyped prog_hllc Γ (endAbsEnv A pairs Γ)
        (.endAbstraction hm hA hrel huniq (k := k))
  | seq {Γ₀ Γ₁ Γ₂ : TyEnv} {Ω₀ Ω₁ Ω₂ : State} {k e₁ e₂ : HLLC.Expr}
      {h₁ : ReorgHLLCM m Ω₀ Ω₁ e₁ e₂} {h₂ : ReorgHLLCM m Ω₁ Ω₂ k e₁}
      (hw₁ : ReorgWellTyped prog_hllc Γ₀ Γ₁ h₁)
      (hw₂ : ReorgWellTyped prog_hllc Γ₁ Γ₂ h₂) :
      ReorgWellTyped prog_hllc Γ₀ Γ₂ (.seq h₁ h₂)
  | none (Γ : TyEnv) (Ω : State) (k : HLLC.Expr) :
      ReorgWellTyped prog_hllc Γ Γ (.none (Ω := Ω) (k := k))

/-- Theorem: `ReorgHLLCM` preserves HLLC typing across every reorganization step. -/
theorem reorgHLLCM_hasType {prog_hllc : HLLC.Prog} {m : SymMode} {Γ₀ Γ₁ : TyEnv}
    {Ω₀ Ω₁ : State} {k e : HLLC.Expr} {τ : HLLC.Ty}
    {hreorg : ReorgHLLCM m Ω₀ Ω₁ k e}
    (hw : ReorgWellTyped prog_hllc Γ₀ Γ₁ hreorg)
    (hk : HasType prog_hllc Γ₁ k τ) :
    HasType prog_hllc Γ₀ e τ := by
  induction hw with
  | endMutBorrow_env _ _ _ _ _ _ _ _ _ _ hh_loan hh_bor =>
    exact hasType_applyReorgEndMut_env hh_loan hh_bor hk
  | endMutBorrow_abs _ _ _ _ _ _ _ _ _ _ hcont =>
    exact hcont τ hk
  | endSharedReservedBorrow => exact hk
  | endSharedLoan => exact hk
  | activateReserved => exact hk
  | expandPair _ hlook hfresh₀ _ _ _ _ hsym =>
    exact hasType_applyReorgExpandPair hlook hfresh₀ hsym hk
  | endAbstraction _ _ hrel _ hback =>
    exact hasType_applyReorgEndAbs hrel hback hk
  | seq _ _ ih₁ ih₂ =>
    exact ih₁ (ih₂ hk)
  | none => exact hk

/-- Specialization of `reorgHLLCM_hasType` to `ReorgHLLC`. -/
theorem reorgHLLC_hasType {prog_hllc : HLLC.Prog} {Γ₀ Γ₁ : TyEnv}
    {Ω₀ Ω₁ : State} {k e : HLLC.Expr} {τ : HLLC.Ty}
    {hreorg : ReorgHLLC Ω₀ Ω₁ k e}
    (hw : ReorgWellTyped prog_hllc Γ₀ Γ₁ hreorg)
    (hk : HasType prog_hllc Γ₁ k τ) :
    HasType prog_hllc Γ₀ e τ :=
  reorgHLLCM_hasType hw hk

/-! ### Loop Exit Sum Typing (`mkExitSumTy`, `sumInj`, `makeLoopBodyContinuations`, `bindExitVars`, `matchExit`) -/

/-- Type of the `m`-ary exit sum used by `sumInj` and `matchExit`. -/
def mkExitSumTy : Nat → HLLC.Ty → HLLC.Ty
  | 0, τ_acc => τ_acc
  | 1, τ_acc => τ_acc
  | m + 2, τ_acc => .sum τ_acc (mkExitSumTy (m + 1) τ_acc)

theorem hasType_sumInj {prog_hllc : HLLC.Prog} {Γ : TyEnv} {e : HLLC.Expr} {τ_acc : HLLC.Ty}
    (j m : Nat) (he : HasType prog_hllc Γ e τ_acc) :
    HasType prog_hllc Γ (sumInj j m e) (mkExitSumTy m τ_acc) := by
  induction m generalizing j with
  | zero =>
    unfold sumInj mkExitSumTy
    simp [he]
  | succ m' ih =>
    cases m' with
    | zero =>
      unfold sumInj mkExitSumTy
      simp [he]
    | succ m'' =>
      unfold sumInj mkExitSumTy
      have hnot : ¬ (m'' + 2 ≤ 1) := by omega
      simp only [hnot, ↓reduceIte]
      cases j with
      | zero => exact .inl he
      | succ j' => exact .inr (ih j')

theorem hasType_accTupleExpr {prog_hllc : HLLC.Prog} {Γ : TyEnv}
    {accVars : List Var} {accTys : List HLLC.Ty}
    (hargs : ArgsHaveType prog_hllc Γ (accVars.map HLLC.Expr.var) accTys) :
    HasType prog_hllc Γ (accTupleExpr accVars) (mkTupleTy accTys) :=
  hasType_mkTupleExpr hargs

theorem TyEnv.Sub.letTupleEnv {xs : List Var} {τs : List HLLC.Ty} (tmpBase : Nat) {Γ' Γ : TyEnv}
    (hlen : xs.length = τs.length)
    (hsub : TyEnv.Sub Γ' Γ)
    (hxs : ∀ x τ, (x, τ) ∈ xs.zip τs → TyEnv.lookup? Γ' x = some τ)
    (htmp : ∀ j, TyEnv.lookup? Γ' (tmpVar j) = none) :
    TyEnv.Sub Γ' (letTupleEnv xs τs tmpBase Γ) := by
  induction xs generalizing τs tmpBase Γ with
  | nil =>
    cases τs with
    | nil =>
      dsimp [_root_.LeanDev.LLBCSharp.letTupleEnv]
      exact TyEnv.Sub.cons_of_none hsub .unit (htmp tmpBase)
    | cons _ _ => contradiction
  | cons x rest ih =>
    cases τs with
    | nil => contradiction
    | cons τ τs_rest =>
      cases rest with
      | nil =>
        cases τs_rest with
        | nil =>
          dsimp [_root_.LeanDev.LLBCSharp.letTupleEnv]
          exact TyEnv.Sub.cons_of_some hsub (hxs x τ (by simp))
        | cons _ _ => simp at hlen
      | cons x₂ rest' =>
        cases τs_rest with
        | nil => simp at hlen
        | cons τ₂ τs' =>
          dsimp [_root_.LeanDev.LLBCSharp.letTupleEnv]
          exact ih (tmpBase + 1) (Nat.succ.inj hlen)
            (TyEnv.Sub.cons_of_some (TyEnv.Sub.cons_of_none hsub _ (htmp tmpBase)) (hxs x τ (by simp)))
            (fun x' τ' hmem => hxs x' τ' (List.mem_cons_of_mem _ hmem))

theorem matchExit_bindExitVars_cons_cons (e_exit : HLLC.Expr) (accVars : List Var)
    (k₀ k₁ : HLLC.Expr) (ks : List HLLC.Expr) (d : Nat) :
    matchExit e_exit (bindExitVars accVars (k₀ :: k₁ :: ks) d) d =
      .matchSum e_exit (tmpVar (100 + 2 * d))
        (letTuple accVars (.var (tmpVar (100 + 2 * d))) k₀ 1)
        (tmpVar (100 + 2 * d + 1))
        (matchExit (.var (tmpVar (100 + 2 * d + 1))) (bindExitVars accVars (k₁ :: ks) (d + 1)) (d + 1)) := by
  cases ks <;> rfl

theorem hasType_matchExit_bindExitVars_env {prog_hllc : HLLC.Prog} {Γs : List TyEnv} {Γ : TyEnv}
    {accVars : List Var} {accTys : List HLLC.Ty} {τ : HLLC.Ty} {K : List HLLC.Expr} (d : Nat)
    (hlen_acc : accVars.length = accTys.length)
    (hne_acc_tmp : ∀ x ∈ accVars, ∀ j, x ≠ tmpVar (1 + j))
    (hK : ContsWellTypedEnv prog_hllc Γs K τ)
    (hsub : ∀ Γ' ∈ Γs, TyEnv.Sub Γ' Γ)
    (hacc : ∀ Γ' ∈ Γs, ∀ x τ_x, (x, τ_x) ∈ accVars.zip accTys → TyEnv.lookup? Γ' x = some τ_x)
    (htmp : ∀ Γ' ∈ Γs, ∀ j, TyEnv.lookup? Γ' (tmpVar j) = none)
    (hscrut : TyEnv.lookup? Γ (exitScrutVar d) = some (mkExitSumTy K.length (mkTupleTy accTys))) :
    HasType prog_hllc Γ (matchExit (.var (exitScrutVar d)) (bindExitVars accVars K d) d) τ := by
  induction K generalizing Γs d Γ with
  | nil =>
    exact .panic
  | cons k ks ih =>
    cases hK with
    | @cons Γ₀ Γs_rest _ _ _ hk hks =>
      cases ks with
      | nil =>
        have hscrut' : TyEnv.lookup? Γ (exitScrutVar d) = some (mkTupleTy accTys) := by
          simpa [mkExitSumTy] using hscrut
        have hsub_tup : TyEnv.Sub Γ₀ (letTupleEnv accVars accTys 1 Γ) :=
          TyEnv.Sub.letTupleEnv 1 hlen_acc (hsub Γ₀ (.head _))
            (hacc Γ₀ (.head _)) (htmp Γ₀ (.head _))
        have hk_w : HasType prog_hllc (letTupleEnv accVars accTys 1 Γ) k τ :=
          HasType.weaken hk hsub_tup
        dsimp [bindExitVars, matchExit]
        exact hasType_letTuple 1 hlen_acc hne_acc_tmp (.var hscrut') hk_w
      | cons k₂ ks' =>
        rw [matchExit_bindExitVars_cons_cons]
        let τ_acc := mkTupleTy accTys
        let x₀ := tmpVar (100 + 2 * d)
        let x₁ := tmpVar (100 + 2 * d + 1)
        let τ_rest := mkExitSumTy (ks'.length + 1) τ_acc
        have hscrut_sum : HasType prog_hllc Γ (.var (exitScrutVar d)) (.sum τ_acc τ_rest) := by
          have hlook : TyEnv.lookup? Γ (exitScrutVar d) = some (.sum τ_acc τ_rest) := by
            simpa [mkExitSumTy, τ_rest, τ_acc] using hscrut
          exact .var hlook
        have hsub_x₀ : TyEnv.Sub Γ₀ ((x₀, τ_acc) :: Γ) :=
          TyEnv.Sub.cons_of_none (hsub Γ₀ (.head _)) τ_acc (htmp Γ₀ (.head _) (100 + 2 * d))
        have hsub_x₀_tup : TyEnv.Sub Γ₀ (letTupleEnv accVars accTys 1 ((x₀, τ_acc) :: Γ)) :=
          TyEnv.Sub.letTupleEnv 1 hlen_acc hsub_x₀ (hacc Γ₀ (.head _)) (htmp Γ₀ (.head _))
        have hleft : HasType prog_hllc ((x₀, τ_acc) :: Γ) (letTuple accVars (.var x₀) k 1) τ :=
          hasType_letTuple 1 hlen_acc hne_acc_tmp
            (.var (TyEnv.lookup?_cons_self _ _ _))
            (HasType.weaken hk hsub_x₀_tup)
        have hright : HasType prog_hllc ((x₁, τ_rest) :: Γ)
            (matchExit (.var (exitScrutVar (d + 1))) (bindExitVars accVars (k₂ :: ks') (d + 1)) (d + 1)) τ :=
          ih (d + 1) hks
            (fun Γ' hmem => TyEnv.Sub.cons_of_none (hsub Γ' (.tail Γ₀ hmem)) τ_rest
              (htmp Γ' (.tail Γ₀ hmem) (100 + 2 * d + 1)))
            (fun Γ' hmem => hacc Γ' (.tail Γ₀ hmem))
            (fun Γ' hmem => htmp Γ' (.tail Γ₀ hmem))
            (by simp [exitScrutVar, x₁, τ_rest, τ_acc])
        exact .matchSum hscrut_sum hleft hright

/-! ### Mutual Soundness Predicates (`StmtSound`, `ContSound`, `LoopContSound`) -/

mutual

/-- Typing soundness witness for `SymEvalStmtHLLC prog prog_hllc Ω s S K e` from pre-state
    environment `Γ` to per-branch continuation environments `Γs` (`Γs.length = K.length`). -/
inductive StmtSound (prog : Prog) (prog_hllc : HLLC.Prog) :
    TyEnv → List TyEnv → {Ω : State} → {s : Stmt} →
    {S : List (Outcome × State)} → {K : List HLLC.Expr} → {e : HLLC.Expr} →
    SymEvalStmtHLLC prog prog_hllc Ω s S K e → Prop where
  | reorg {Γ₀ Γ₁ : TyEnv} {Γs : List TyEnv} {Ω₀ Ω₁ : State} {s : Stmt}
      {S : List (Outcome × State)} {K : List HLLC.Expr} {e₀ e₁ : HLLC.Expr}
      {hreorg : ReorgHLLC Ω₀ Ω₁ e₁ e₀}
      {heval : SymEvalStmtHLLC prog prog_hllc Ω₁ s S K e₁}
      (hw_reorg : ReorgWellTyped prog_hllc Γ₀ Γ₁ hreorg)
      (hs_eval : StmtSound prog prog_hllc Γ₁ Γs heval) :
      StmtSound prog prog_hllc Γ₀ Γs (.reorg hreorg heval)
  | skip (Γ : TyEnv) (Ω : State) (k : HLLC.Expr) :
      StmtSound prog prog_hllc Γ [Γ] (.skip Ω k)
  | seq {Γ : TyEnv} {Γs₀ Γs : List TyEnv} {Ω : State} {s₀ s₁ : Stmt}
      {S₀ S : List (Outcome × State)} {K₀ K : List HLLC.Expr} {e₀ : HLLC.Expr}
      {heval₀ : SymEvalStmtHLLC prog prog_hllc Ω s₀ S₀ K₀ e₀}
      {hcont : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀}
      (hs₀ : StmtSound prog prog_hllc Γ Γs₀ heval₀)
      (hsc : ContSound prog prog_hllc Γs₀ Γs hcont) :
      StmtSound prog prog_hllc Γ Γs (.seq heval₀ hcont)
  | ifTrue {Γ : TyEnv} {Γs : List TyEnv} {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt}
      {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      (hcond : EvalOp .llbcSharp Ω op .true Ω')
      {heval : SymEvalStmtHLLC prog prog_hllc Ω' s₀ S K e}
      (hs : StmtSound prog prog_hllc Γ Γs heval) :
      StmtSound prog prog_hllc Γ Γs (.ifTrue hcond heval)
  | ifFalse {Γ : TyEnv} {Γs : List TyEnv} {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt}
      {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      (hcond : EvalOp .llbcSharp Ω op .false Ω')
      {heval : SymEvalStmtHLLC prog prog_hllc Ω' s₁ S K e}
      (hs : StmtSound prog prog_hllc Γ Γs heval) :
      StmtSound prog prog_hllc Γ Γs (.ifFalse hcond heval)
  | ifSymbolic {Γ : TyEnv} {Γs₀ Γs₁ : List TyEnv} {Ω Ω' : State} {op : Operand} {v : Val} {σ : SymId}
      {s₀ s₁ : Stmt} {S₀ S₁ : List (Outcome × State)} {K₀ K₁ : List HLLC.Expr} {e₀ e₁ : HLLC.Expr}
      (hcond : EvalOp .llbcSharp Ω op v Ω')
      (hsym : v.stripLoans = .sym σ .bool)
      {heval₀ : SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .true) s₀ S₀ K₀ e₀}
      {heval₁ : SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .false) s₁ S₁ K₁ e₁}
      (hop : OperandHasType Ω Γ op .bool)
      (hs₀ : StmtSound prog prog_hllc Γ Γs₀ heval₀)
      (hs₁ : StmtSound prog prog_hllc Γ Γs₁ heval₁) :
      StmtSound prog prog_hllc Γ (Γs₀ ++ Γs₁) (.ifSymbolic hcond hsym heval₀ heval₁)
  | matchSum {Γ : TyEnv} {Γs : List TyEnv} {Ω : State} {p : Place} {s₀ s₁ s : Stmt} {v : Val}
      {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      (hread : ReadPlace Ω .imm p v) (hbranch : MatchBranch v s₀ s₁ s)
      {heval : SymEvalStmtHLLC prog prog_hllc Ω s S K e}
      (hs : StmtSound prog prog_hllc Γ Γs heval) :
      StmtSound prog prog_hllc Γ Γs (.matchSum hread hbranch heval)
  | matchSymbolic {Γ : TyEnv} {Γs₀ Γs₁ : List TyEnv} {Ω : State} {p : Place} {v : Val}
      {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt}
      {S₀ S₁ : List (Outcome × State)} {K₀ K₁ : List HLLC.Expr} {e₀ e₁ : HLLC.Expr}
      (hread : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
      (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
      {heval₀ : SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)) s₀ S₀ K₀ e₀}
      {heval₁ : SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)) s₁ S₁ K₁ e₁}
      (hp : PlaceHasType Ω Γ p (.sum (eraseTySharp τ₀) (eraseTySharp τ₁)))
      (hs₀ : StmtSound prog prog_hllc ((symVar σ₀, eraseTySharp τ₀) :: Γ) Γs₀ heval₀)
      (hs₁ : StmtSound prog prog_hllc ((symVar σ₁, eraseTySharp τ₁) :: Γ) Γs₁ heval₁) :
      StmtSound prog prog_hllc Γ (Γs₀ ++ Γs₁) (.matchSymbolic hread hsym hfresh₀ hfresh₁ heval₀ heval₁)
  | output (Γ : TyEnv) {Ω : State} {p : Place} {v v' : Val} (k : HLLC.Expr)
      (hread : ReadPlace Ω .imm p v) (hcopy : CopyVal .llbcSharp Ω v v') :
      StmtSound prog prog_hllc Γ [Γ] (.output hread hcopy (k := k))
  | assign {Γ : TyEnv} {Ω Ω' Ω'' : State} {p : Place} {rv : Rval} {h : Hole} {v v_p : Val} {u : Unnamed} {k : HLLC.Expr}
      (hrv : EvalRval .llbcSharp Ω rv v Ω')
      (hres : ResolvePlace Ω' .mut p h) (hlook : Ω'.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω'.update h v = some Ω'')
      (hfresh : Ω'' (.unnamed u) = none) (hsize_p : v_p.sizeof = p.ty.sizeof)
      (hsize_v : v.sizeof = p.ty.sizeof)
      (hp_ty : PlaceHasType Ω Γ p (eraseTySharp p.ty))
      (hrv_ty : ∀ Γ',
        (∀ x, TyEnv.lookup? Γ (progVar x) = TyEnv.lookup? Γ' (progVar x)) →
        (∀ σ, (∀ τ_s, (symVar σ, τ_s) ∉ v.symEnv) → TyEnv.lookup? Γ (symVar σ) = TyEnv.lookup? Γ' (symVar σ)) →
        RvalHasType Ω Γ' rv (eraseTySharp v.ty))
      (hty_eq : eraseTySharp v.ty = eraseTySharp p.ty)
      (hp_sym : PlaceHasType Ω (assignSymEnv rv v Γ) p (eraseTySharp p.ty))
      (hrv_sym : RvalHasType Ω (assignSymEnv rv v Γ) rv (eraseTySharp v.ty)) :
      StmtSound prog prog_hllc Γ [assignEnv p rv v v_p u Γ]
        (.assign hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v (k := k))
  | ret (Γ : TyEnv) (Ω : State) (k : HLLC.Expr) :
      StmtSound prog prog_hllc Γ [Γ] (.ret Ω k)
  | panic (Γ : TyEnv) (Ω : State) (k : HLLC.Expr) :
      StmtSound prog prog_hllc Γ [Γ] (.panic Ω k)
  | brk (Γ : TyEnv) (Ω : State) (i : Nat) (k : HLLC.Expr) :
      StmtSound prog prog_hllc Γ [Γ] (.brk Ω i k)
  | cont (Γ : TyEnv) (Ω : State) (i : Nat) (k : HLLC.Expr) :
      StmtSound prog prog_hllc Γ [Γ] (.cont Ω i k)
  | loop {Γ : TyEnv} {Γs_body Γs : List TyEnv} {Ω : State} {s : Stmt}
      {S_body S : List (Outcome × State)} {K_body K : List HLLC.Expr} {e_body : HLLC.Expr}
      {hbody : SymEvalStmtHLLC prog prog_hllc Ω s S_body K_body e_body}
      {hcont : SymEvalLoopContHLLC prog prog_hllc S_body s S K K_body}
      (hs_body : StmtSound prog prog_hllc Γ Γs_body hbody)
      (hs_cont : LoopContSound prog prog_hllc Γs_body Γs hcont) :
      StmtSound prog prog_hllc Γ Γs (.loop hbody hcont)
  | callSymbolic {Γ : TyEnv} {Ω₀ Ω_n Ω_abs Ω' : State} {dest : Place} {fnName : FunName}
      {args : List Operand} {fd : FunDecl} {argVals : List Val} {As : List RegionAbs}
      {v_out v_p : Val} {h : Hole} {u : Unnamed} {k : HLLC.Expr}
      (hfd : prog.findFun? fnName = some fd)
      (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
      (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
      (habs : Ω_abs = Ω_n.pushAbsList As)
      (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω_abs.update h v_out = some Ω')
      (hfresh : Ω' (.unnamed u) = none) (hsize_p : v_p.sizeof = dest.ty.sizeof)
      (hsize_v : v_out.sizeof = dest.ty.sizeof)
      {fd_hllc : HLLC.FunDecl} {backTys : List HLLC.Ty}
      (hdest : PlaceHasType Ω₀ Γ dest (eraseTySharp dest.ty))
      (hdest_sym : PlaceHasType Ω₀ (v_out.symEnv ++ Γ) dest (eraseTySharp dest.ty))
      (hfind : prog_hllc.findFun? fnName = some fd_hllc)
      (hargs_ty : ArgsHaveType prog_hllc Γ (args.map (translateOperand Ω₀)) (fd_hllc.params.map Prod.snd))
      (hret : fd_hllc.retTy = callRetTy (eraseTySharp dest.ty) backTys)
      (hlen_backs : (callBackVars fd As).length = backTys.length)
      (hty_out : eraseTySharp v_out.ty = eraseTySharp dest.ty) :
      StmtSound prog prog_hllc Γ [callSymbolicEnv dest fd As v_out v_p u backTys Γ]
        (.callSymbolic hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v (k := k))
  | join {Γ : TyEnv} {Γs₀ Γs : List TyEnv} {Ω : State} {s : Stmt}
      {S₀ S : List (Outcome × State)} {K₀ K : List HLLC.Expr} {e : HLLC.Expr}
      {heval : SymEvalStmtHLLC prog prog_hllc Ω s S₀ K₀ e}
      (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
      (hjoin : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧
        StateRelHLLC (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega)))
      (hback : ∀ r Ω₁, (r, Ω₁) ∈ S → ∃ Ω₀' k₁ k₀, (r, Ω₀') ∈ S₀ ∧ StateRelHLLC Ω₀' Ω₁ k₁ k₀)
      (hs : StmtSound prog prog_hllc Γ Γs₀ heval)
      (hlen_Γ₀ : Γs₀.length = K₀.length)
      (hlen_Γ : Γs.length = K.length)
      (hjoin_wt : ∀ (i : Nat) (hi : i < K₀.length), ∃ (j : Nat) (hj : j < K.length)
        (hrel : StateRelHLLC (S₀[i]'(by omega)).2 (S[j]'(by omega)).2 (K[j]'hj) (K₀[i]'hi)),
        StateRelWellTyped prog_hllc (Γs₀[i]'(by omega)) (Γs[j]'(by omega)) hrel) :
      StmtSound prog prog_hllc Γ Γs (.join heval hlen₀ hlen hjoin hback)
  | loopFixpoint {Γ₀ Γ_inv : TyEnv} {Γs_body Γs_exit Γs : List TyEnv}
      {Ω₀ Ω_inv : State} {s : Stmt} {S_body S_exit S : List (Outcome × State)}
      {K_body K_exit K : List HLLC.Expr} {e_body e_loop : HLLC.Expr}
      {accVars : List Var} {accTys : List HLLC.Ty}
      {hinit : StateRelHLLC Ω₀ Ω_inv (buildLoopExpr accVars e_body K_exit) e_loop}
      {hbody : SymEvalStmtHLLC prog prog_hllc Ω_inv s S_body K_body e_body}
      (hlen_body : S_body.length = K_body.length)
      (hinv : ∀ (i : Nat) (hi : i < S_body.length),
        ((S_body[i]'hi).1 = .cont 0 ∧
          StateRelHLLC (S_body[i]'hi).2 Ω_inv (.inl (accTupleExpr accVars)) (K_body[i]'(by omega))) ∨
        (∃ (j : Nat) (hj : j < S_exit.length),
          S_body[i]'hi = S_exit[j]'hj ∧
          K_body[i]'(by omega) = .inr (sumInj j S_exit.length (accTupleExpr accVars))))
      (hexit : ∀ r Ω', (r, Ω') ∈ S_exit → (r, Ω') ∈ S_body)
      {hcont : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit}
      (hw_init : StateRelWellTyped prog_hllc Γ₀ Γ_inv hinit)
      (hs_body : StmtSound prog prog_hllc
        (letTupleEnv accVars accTys 1 ((tmpVar 0, mkTupleTy accTys) :: Γ_inv)) Γs_body hbody)
      (hs_cont : LoopContSound prog prog_hllc Γs_exit Γs hcont)
      (hlen_acc : accVars.length = accTys.length)
      (hne_acc_tmp : ∀ x ∈ accVars, ∀ j, x ≠ tmpVar (1 + j))
      (hacc_inv : ArgsHaveType prog_hllc Γ_inv (accVars.map HLLC.Expr.var) accTys)
      (hlen_Γ_body : Γs_body.length = K_body.length)
      (hlen_exit : S_exit.length = K_exit.length)
      (hbody_wt : ∀ (i : Nat) (hi : i < K_body.length),
        (∃ (hrel : StateRelHLLC (S_body[i]'(by omega)).2 Ω_inv (.inl (accTupleExpr accVars)) (K_body[i]'hi)),
          StateRelWellTyped prog_hllc (Γs_body[i]'(by omega)) Γ_inv hrel) ∨
        (∃ (j : Nat),
          K_body[i]'hi = .inr (sumInj j S_exit.length (accTupleExpr accVars)) ∧
          ArgsHaveType prog_hllc (Γs_body[i]'(by omega)) (accVars.map HLLC.Expr.var) accTys))
      (hsub_exit : ∀ Γ' ∈ Γs_exit, TyEnv.Sub Γ' Γ_inv)
      (hacc_exit : ∀ Γ' ∈ Γs_exit, ∀ x τ_x, (x, τ_x) ∈ accVars.zip accTys → TyEnv.lookup? Γ' x = some τ_x)
      (htmp_exit : ∀ Γ' ∈ Γs_exit, ∀ j, TyEnv.lookup? Γ' (tmpVar j) = none) :
      StmtSound prog prog_hllc Γ₀ Γs (.loopFixpoint hinit hbody hlen_body hinv hexit hcont)
  | postReorg {Γ : TyEnv} {Γs₀ Γs : List TyEnv} {Ω : State} {s : Stmt}
      {S₀ S : List (Outcome × State)} {K₀ K : List HLLC.Expr} {e : HLLC.Expr}
      {heval : SymEvalStmtHLLC prog prog_hllc Ω s S₀ K₀ e}
      (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
      (hreorg : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧
        ReorgHLLC (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega)))
      (hback : ∀ r Ω₁, (r, Ω₁) ∈ S → ∃ Ω₀' k₁ k₀, (r, Ω₀') ∈ S₀ ∧ ReorgHLLC Ω₀' Ω₁ k₁ k₀)
      (hs : StmtSound prog prog_hllc Γ Γs₀ heval)
      (hlen_Γ₀ : Γs₀.length = K₀.length)
      (hlen_Γ : Γs.length = K.length)
      (hreorg_wt : ∀ (i : Nat) (hi : i < K₀.length), ∃ (j : Nat) (hj : j < K.length)
        (hr : ReorgHLLC (S₀[i]'(by omega)).2 (S[j]'(by omega)).2 (K[j]'hj) (K₀[i]'hi)),
        ReorgWellTyped prog_hllc (Γs₀[i]'(by omega)) (Γs[j]'(by omega)) hr) :
      StmtSound prog prog_hllc Γ Γs (.postReorg heval hlen₀ hlen hreorg hback)

/-- Typing soundness witness for `SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀`. -/
inductive ContSound (prog : Prog) (prog_hllc : HLLC.Prog) :
    List TyEnv → List TyEnv → {S₀ : List (Outcome × State)} → {s₁ : Stmt} →
    {S : List (Outcome × State)} → {K K₀ : List HLLC.Expr} →
    SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀ → Prop where
  | nil (s₁ : Stmt) :
      ContSound prog prog_hllc [] [] (.nil s₁)
  | consUnit {Γ : TyEnv} {Γs₀_rest Γs₁ Γs_rest : List TyEnv} {Ω : State}
      {rest S₁ S_rest : List (Outcome × State)} {s₁ : Stmt}
      {K₁ K_rest K₀_rest : List HLLC.Expr} {k_unit : HLLC.Expr}
      {heval₁ : SymEvalStmtHLLC prog prog_hllc Ω s₁ S₁ K₁ k_unit}
      {hrest : SymEvalContHLLC prog prog_hllc rest s₁ S_rest K_rest K₀_rest}
      (hs₁ : StmtSound prog prog_hllc Γ Γs₁ heval₁)
      (hs_rest : ContSound prog prog_hllc Γs₀_rest Γs_rest hrest) :
      ContSound prog prog_hllc (Γ :: Γs₀_rest) (Γs₁ ++ Γs_rest) (.consUnit heval₁ hrest)
  | consNonUnit (Γ : TyEnv) {Γs₀_rest Γs_rest : List TyEnv} {r : Outcome} {Ω : State}
      {rest S_rest : List (Outcome × State)} {s₁ : Stmt}
      {K_rest K₀_rest : List HLLC.Expr} {k : HLLC.Expr} (hr : r ≠ .unit)
      {hrest : SymEvalContHLLC prog prog_hllc rest s₁ S_rest K_rest K₀_rest}
      (hs_rest : ContSound prog prog_hllc Γs₀_rest Γs_rest hrest) :
      ContSound prog prog_hllc (Γ :: Γs₀_rest) (Γ :: Γs_rest) (.consNonUnit hr hrest (k := k))

/-- Typing soundness witness for `SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit`. -/
inductive LoopContSound (prog : Prog) (prog_hllc : HLLC.Prog) :
    List TyEnv → List TyEnv → {S_exit : List (Outcome × State)} → {s : Stmt} →
    {S : List (Outcome × State)} → {K K_exit : List HLLC.Expr} →
    SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit → Prop where
  | nil (s : Stmt) :
      LoopContSound prog prog_hllc [] [] (.nil s)
  | consBreakInner (Γ : TyEnv) {Γs_exit_rest Γs_rest : List TyEnv} {Ω : State}
      {rest S_rest : List (Outcome × State)} {s : Stmt}
      {K_rest K_exit_rest : List HLLC.Expr} {k : HLLC.Expr}
      {hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest}
      (hs_rest : LoopContSound prog prog_hllc Γs_exit_rest Γs_rest hrest) :
      LoopContSound prog prog_hllc (Γ :: Γs_exit_rest) (Γ :: Γs_rest) (.consBreakInner hrest (k := k))
  | consBreakOuter (Γ : TyEnv) {Γs_exit_rest Γs_rest : List TyEnv} {i : Nat} {Ω : State}
      {rest S_rest : List (Outcome × State)} {s : Stmt}
      {K_rest K_exit_rest : List HLLC.Expr} {k : HLLC.Expr}
      {hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest}
      (hs_rest : LoopContSound prog prog_hllc Γs_exit_rest Γs_rest hrest) :
      LoopContSound prog prog_hllc (Γ :: Γs_exit_rest) (Γ :: Γs_rest) (.consBreakOuter hrest (k := k))
  | consContinueInner {Γ : TyEnv} {Γs_exit_rest Γs_loop Γs_rest : List TyEnv} {Ω : State}
      {rest S_loop S_rest : List (Outcome × State)} {s : Stmt}
      {K_loop K_rest K_exit_rest : List HLLC.Expr} {e_loop : HLLC.Expr}
      {hloop : SymEvalStmtHLLC prog prog_hllc Ω (.loop s) S_loop K_loop e_loop}
      {hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest}
      (hs_loop : StmtSound prog prog_hllc Γ Γs_loop hloop)
      (hs_rest : LoopContSound prog prog_hllc Γs_exit_rest Γs_rest hrest) :
      LoopContSound prog prog_hllc (Γ :: Γs_exit_rest) (Γs_loop ++ Γs_rest) (.consContinueInner hloop hrest)
  | consContinueOuter (Γ : TyEnv) {Γs_exit_rest Γs_rest : List TyEnv} {i : Nat} {Ω : State}
      {rest S_rest : List (Outcome × State)} {s : Stmt}
      {K_rest K_exit_rest : List HLLC.Expr} {k : HLLC.Expr}
      {hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest}
      (hs_rest : LoopContSound prog prog_hllc Γs_exit_rest Γs_rest hrest) :
      LoopContSound prog prog_hllc (Γ :: Γs_exit_rest) (Γ :: Γs_rest) (.consContinueOuter hrest (k := k))
  | consPanic (Γ : TyEnv) {Γs_exit_rest Γs_rest : List TyEnv} {Ω : State}
      {rest S_rest : List (Outcome × State)} {s : Stmt}
      {K_rest K_exit_rest : List HLLC.Expr} {k : HLLC.Expr}
      {hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest}
      (hs_rest : LoopContSound prog prog_hllc Γs_exit_rest Γs_rest hrest) :
      LoopContSound prog prog_hllc (Γ :: Γs_exit_rest) (Γ :: Γs_rest) (.consPanic hrest (k := k))
  | consReturn (Γ : TyEnv) {Γs_exit_rest Γs_rest : List TyEnv} {Ω : State}
      {rest S_rest : List (Outcome × State)} {s : Stmt}
      {K_rest K_exit_rest : List HLLC.Expr} {k : HLLC.Expr}
      {hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest}
      (hs_rest : LoopContSound prog prog_hllc Γs_exit_rest Γs_rest hrest) :
      LoopContSound prog prog_hllc (Γ :: Γs_exit_rest) (Γ :: Γs_rest) (.consReturn hrest (k := k))

end

mutual

theorem StmtSound.length_eq {prog : Prog} {prog_hllc : HLLC.Prog}
    {Γ : TyEnv} {Γs : List TyEnv} {Ω : State} {s : Stmt}
    {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    {heval : SymEvalStmtHLLC prog prog_hllc Ω s S K e}
    (hs : StmtSound prog prog_hllc Γ Γs heval) :
    Γs.length = K.length :=
  match hs with
  | .reorg _ hs_eval => hs_eval.length_eq
  | .skip _ _ _ => rfl
  | .seq _ hsc => (hsc.length_eq).2
  | .ifTrue _ hs => hs.length_eq
  | .ifFalse _ hs => hs.length_eq
  | .ifSymbolic _ _ _ hs₀ hs₁ => by
    simp [hs₀.length_eq, hs₁.length_eq]
  | .matchSum _ _ hs => hs.length_eq
  | .matchSymbolic _ _ _ _ _ hs₀ hs₁ => by
    simp [hs₀.length_eq, hs₁.length_eq]
  | .output _ _ _ _ => rfl
  | .assign _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | .ret _ _ _ => rfl
  | .panic _ _ _ => rfl
  | .brk _ _ _ _ => rfl
  | .cont _ _ _ _ => rfl
  | .loop _ hs_cont => (hs_cont.length_eq).2
  | .callSymbolic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | .join _ _ _ _ _ _ hlen_Γ _ => hlen_Γ
  | .loopFixpoint _ _ _ _ _ hs_cont _ _ _ _ _ _ _ _ _ => (hs_cont.length_eq).2
  | .postReorg _ _ _ _ _ _ hlen_Γ _ => hlen_Γ

theorem ContSound.length_eq {prog : Prog} {prog_hllc : HLLC.Prog}
    {Γs₀ Γs : List TyEnv} {S₀ S : List (Outcome × State)} {s₁ : Stmt}
    {K K₀ : List HLLC.Expr}
    {hcont : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀}
    (hsc : ContSound prog prog_hllc Γs₀ Γs hcont) :
    Γs₀.length = K₀.length ∧ Γs.length = K.length :=
  match hsc with
  | .nil _ => ⟨rfl, rfl⟩
  | .consUnit hs₁ hs_rest =>
    let ih₁ := hs₁.length_eq
    let ⟨ih_₀, ih_s⟩ := hs_rest.length_eq
    ⟨by simp [ih_₀], by simp [ih₁, ih_s]⟩
  | .consNonUnit _ _ hs_rest =>
    let ⟨ih_₀, ih_s⟩ := hs_rest.length_eq
    ⟨by simp [ih_₀], by simp [ih_s]⟩

theorem LoopContSound.length_eq {prog : Prog} {prog_hllc : HLLC.Prog}
    {Γs_exit Γs : List TyEnv} {S_exit S : List (Outcome × State)} {s : Stmt}
    {K K_exit : List HLLC.Expr}
    {hcont : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit}
    (hsl : LoopContSound prog prog_hllc Γs_exit Γs hcont) :
    Γs_exit.length = K_exit.length ∧ Γs.length = K.length :=
  match hsl with
  | .nil _ => ⟨rfl, rfl⟩
  | .consBreakInner _ hs_rest =>
    let ⟨ih₁, ih₂⟩ := hs_rest.length_eq
    ⟨by simp [ih₁], by simp [ih₂]⟩
  | .consBreakOuter _ hs_rest =>
    let ⟨ih₁, ih₂⟩ := hs_rest.length_eq
    ⟨by simp [ih₁], by simp [ih₂]⟩
  | .consContinueInner hs_loop hs_rest =>
    let ih_loop := hs_loop.length_eq
    let ⟨ih₁, ih₂⟩ := hs_rest.length_eq
    ⟨by simp [ih₁], by simp [ih_loop, ih₂]⟩
  | .consContinueOuter _ hs_rest =>
    let ⟨ih₁, ih₂⟩ := hs_rest.length_eq
    ⟨by simp [ih₁], by simp [ih₂]⟩
  | .consPanic _ hs_rest =>
    let ⟨ih₁, ih₂⟩ := hs_rest.length_eq
    ⟨by simp [ih₁], by simp [ih₂]⟩
  | .consReturn _ hs_rest =>
    let ⟨ih₁, ih₂⟩ := hs_rest.length_eq
    ⟨by simp [ih₁], by simp [ih₂]⟩

end

theorem contsWellTypedEnv_of_forall_get {prog_hllc : HLLC.Prog} {Γs : List TyEnv}
    {K : List HLLC.Expr} {τ : HLLC.Ty}
    (hlen : Γs.length = K.length)
    (hget : ∀ (i : Nat) (hi : i < K.length), HasType prog_hllc (Γs[i]'(by omega)) (K[i]'hi) τ) :
    ContsWellTypedEnv prog_hllc Γs K τ := by
  induction Γs generalizing K with
  | nil =>
    cases K with
    | nil => exact .nil
    | cons _ _ => contradiction
  | cons Γ rest_Γ ih =>
    cases K with
    | nil => contradiction
    | cons k rest_K =>
      refine .cons (hget 0 (Nat.zero_lt_succ _)) (ih (Nat.succ.inj hlen) ?_)
      intro i hi
      exact hget (i + 1) (Nat.succ_lt_succ hi)

mutual

/-- Key Theorem (per-branch typing environments):
    If `SymEvalStmtHLLC prog prog_hllc Ω s S K e` is typing-sound (`StmtSound`) and the input
    continuations `K` are well-typed in branch environments `Γs` (`ContsWellTypedEnv prog_hllc Γs K τ`),
    then the resulting HLLC expression `e` is well-typed in `Γ` (`HasType prog_hllc Γ e τ`). -/
theorem symEvalStmtHLLC_hasType_env {prog : Prog} {prog_hllc : HLLC.Prog}
    {Γ : TyEnv} {Γs : List TyEnv} {Ω : State} {s : Stmt}
    {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr} {τ : HLLC.Ty}
    {heval : SymEvalStmtHLLC prog prog_hllc Ω s S K e}
    (hs : StmtSound prog prog_hllc Γ Γs heval)
    (hK : ContsWellTypedEnv prog_hllc Γs K τ) :
    HasType prog_hllc Γ e τ :=
  match hs with
  | .reorg hw_reorg hs_eval =>
    reorgHLLC_hasType hw_reorg (symEvalStmtHLLC_hasType_env hs_eval hK)
  | .skip _ _ _ =>
    match hK with
    | .cons hk .nil => hk
  | .seq hs₀ hsc =>
    symEvalStmtHLLC_hasType_env hs₀ (symEvalContHLLC_contsWellTyped_env hsc hK)
  | .ifTrue _ hs =>
    symEvalStmtHLLC_hasType_env hs hK
  | .ifFalse _ hs =>
    symEvalStmtHLLC_hasType_env hs hK
  | .ifSymbolic _ _ hop hs₀ hs₁ =>
    let ⟨hK₀, hK₁⟩ := hK.append_inv hs₀.length_eq
    .ite (translateOperand_hasType hop)
      (symEvalStmtHLLC_hasType_env hs₀ hK₀)
      (symEvalStmtHLLC_hasType_env hs₁ hK₁)
  | .matchSum _ _ hs =>
    symEvalStmtHLLC_hasType_env hs hK
  | .matchSymbolic _ _ _ _ hp hs₀ hs₁ =>
    let ⟨hK₀, hK₁⟩ := hK.append_inv hs₀.length_eq
    .matchSum (translatePlace_hasType hp)
      (symEvalStmtHLLC_hasType_env hs₀ hK₀)
      (symEvalStmtHLLC_hasType_env hs₁ hK₁)
  | .output _ _ _ _ =>
    match hK with
    | .cons hk .nil => hk
  | .assign hrv _ _ _ _ _ _ _ hp_ty hrv_ty hty_eq hp_sym hrv_sym =>
    match hK with
    | .cons hk .nil =>
      hasType_applyAssignHLLC hrv hp_ty hrv_ty hty_eq hp_sym hrv_sym hk
  | .ret _ _ _ =>
    match hK with
    | .cons hk .nil => hk
  | .panic _ _ _ =>
    .panic
  | .brk _ _ _ _ =>
    match hK with
    | .cons hk .nil => hk
  | .cont _ _ _ _ =>
    match hK with
    | .cons hk .nil => hk
  | .loop hs_body hs_cont =>
    symEvalStmtHLLC_hasType_env hs_body (symEvalLoopContHLLC_contsWellTyped_env hs_cont hK)
  | .callSymbolic _ _ _ _ _ _ _ _ _ _ _ hdest hdest_sym hfind hargs_ty hret hlen_backs hty_out =>
    match hK with
    | .cons hk .nil =>
      hasType_applyCallSymbolicHLLC hdest hdest_sym hfind hargs_ty hret hlen_backs hty_out hk
  | .join _ _ _ _ hs hlen_Γ₀ _ hjoin_wt =>
    have hK₀ : ContsWellTypedEnv prog_hllc _ _ τ :=
      contsWellTypedEnv_of_forall_get hlen_Γ₀ (fun i hi => by
        obtain ⟨j, hj, hrel, hw_rel⟩ := hjoin_wt i hi
        exact stateRelHLLC_hasType hw_rel (hK.get_hasType j (by omega) hj))
    symEvalStmtHLLC_hasType_env hs hK₀
  | .loopFixpoint (S_exit := S_exit) (K_body := K_body) (K_exit := K_exit) (e_body := e_body)
      (accVars := accVars) (accTys := accTys)
      _ _ _ hw_init hs_body hs_cont hlen_acc hne_acc_tmp hacc_inv hlen_Γ_body hlen_exit hbody_wt
      hsub_exit hacc_exit htmp_exit =>
    let τ_acc := mkTupleTy accTys
    have hK_exit : ContsWellTypedEnv prog_hllc _ K_exit τ :=
      symEvalLoopContHLLC_contsWellTyped_env hs_cont hK
    have hK_body_wt : ContsWellTypedEnv prog_hllc _ K_body (.sum τ_acc (mkExitSumTy S_exit.length τ_acc)) :=
      contsWellTypedEnv_of_forall_get hlen_Γ_body (fun i hi => by
        rcases hbody_wt i hi with ⟨hrel, hw_rel⟩ | ⟨j, hKb_eq, hargs_i⟩
        · exact stateRelHLLC_hasType hw_rel (.inl (hasType_accTupleExpr hacc_inv))
        · rw [hKb_eq]
          exact .inr (hasType_sumInj j S_exit.length (hasType_accTupleExpr hargs_i)))
    have he_body : HasType prog_hllc (letTupleEnv accVars accTys 1 ((tmpVar 0, τ_acc) :: _)) e_body
        (.sum τ_acc (mkExitSumTy S_exit.length τ_acc)) :=
      symEvalStmtHLLC_hasType_env hs_body hK_body_wt
    have he_body_K : HasType prog_hllc (letTupleEnv accVars accTys 1 ((tmpVar 0, τ_acc) :: _)) e_body
        (.sum τ_acc (mkExitSumTy K_exit.length τ_acc)) := by
      rw [← hlen_exit]
      exact he_body
    have he_body_unpacked : HasType prog_hllc ((tmpVar 0, τ_acc) :: _)
        (letTuple accVars (.var (tmpVar 0)) e_body 1)
        (.sum τ_acc (mkExitSumTy K_exit.length τ_acc)) :=
      hasType_letTuple 1 hlen_acc hne_acc_tmp (.var (TyEnv.lookup?_cons_self _ _ _)) he_body_K
    have hloop_ty : HasType prog_hllc _
        (.loop (accTupleExpr accVars) (tmpVar 0) (letTuple accVars (.var (tmpVar 0)) e_body 1))
        (mkExitSumTy K_exit.length τ_acc) :=
      .loop (hasType_accTupleExpr hacc_inv) he_body_unpacked
    have hmatch_ty : HasType prog_hllc ((tmpVar 99, mkExitSumTy K_exit.length τ_acc) :: _)
        (matchExit (.var (tmpVar 99)) (bindExitVars accVars K_exit 0) 0) τ :=
      hasType_matchExit_bindExitVars_env 0 hlen_acc hne_acc_tmp hK_exit
        (fun Γ' hmem => TyEnv.Sub.cons_of_none (hsub_exit Γ' hmem) _ (htmp_exit Γ' hmem 99))
        hacc_exit htmp_exit
        (by simp [exitScrutVar, τ_acc])
    stateRelHLLC_hasType hw_init (.letIn hloop_ty hmatch_ty)
  | .postReorg _ _ _ _ hs hlen_Γ₀ _ hreorg_wt =>
    have hK₀ : ContsWellTypedEnv prog_hllc _ _ τ :=
      contsWellTypedEnv_of_forall_get hlen_Γ₀ (fun i hi => by
        obtain ⟨j, hj, hr, hw_r⟩ := hreorg_wt i hi
        exact reorgHLLC_hasType hw_r (hK.get_hasType j (by omega) hj))
    symEvalStmtHLLC_hasType_env hs hK₀

/-- Continuation typing preservation for `SymEvalContHLLC`. -/
theorem symEvalContHLLC_contsWellTyped_env {prog : Prog} {prog_hllc : HLLC.Prog}
    {Γs₀ Γs : List TyEnv} {S₀ S : List (Outcome × State)} {s₁ : Stmt}
    {K K₀ : List HLLC.Expr} {τ : HLLC.Ty}
    {hcont : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀}
    (hsc : ContSound prog prog_hllc Γs₀ Γs hcont)
    (hK : ContsWellTypedEnv prog_hllc Γs K τ) :
    ContsWellTypedEnv prog_hllc Γs₀ K₀ τ :=
  match hsc with
  | .nil _ => .nil
  | .consUnit hs₁ hs_rest =>
    let ⟨hK₁, hK_rest⟩ := hK.append_inv hs₁.length_eq
    .cons (symEvalStmtHLLC_hasType_env hs₁ hK₁)
      (symEvalContHLLC_contsWellTyped_env hs_rest hK_rest)
  | .consNonUnit _ _ hs_rest =>
    match hK with
    | .cons hk hK_rest =>
      .cons hk (symEvalContHLLC_contsWellTyped_env hs_rest hK_rest)

/-- Loop continuation typing preservation for `SymEvalLoopContHLLC`. -/
theorem symEvalLoopContHLLC_contsWellTyped_env {prog : Prog} {prog_hllc : HLLC.Prog}
    {Γs_exit Γs : List TyEnv} {S_exit S : List (Outcome × State)} {s : Stmt}
    {K K_exit : List HLLC.Expr} {τ : HLLC.Ty}
    {hcont : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit}
    (hs_cont : LoopContSound prog prog_hllc Γs_exit Γs hcont)
    (hK : ContsWellTypedEnv prog_hllc Γs K τ) :
    ContsWellTypedEnv prog_hllc Γs_exit K_exit τ :=
  match hs_cont with
  | .nil _ => .nil
  | .consBreakInner _ hs_rest =>
    match hK with
    | .cons hk hK_rest =>
      .cons hk (symEvalLoopContHLLC_contsWellTyped_env hs_rest hK_rest)
  | .consBreakOuter _ hs_rest =>
    match hK with
    | .cons hk hK_rest =>
      .cons hk (symEvalLoopContHLLC_contsWellTyped_env hs_rest hK_rest)
  | .consContinueInner hs_loop hs_rest =>
    let ⟨hK_loop, hK_rest⟩ := hK.append_inv hs_loop.length_eq
    .cons (symEvalStmtHLLC_hasType_env hs_loop hK_loop)
      (symEvalLoopContHLLC_contsWellTyped_env hs_rest hK_rest)
  | .consContinueOuter _ hs_rest =>
    match hK with
    | .cons hk hK_rest =>
      .cons hk (symEvalLoopContHLLC_contsWellTyped_env hs_rest hK_rest)
  | .consPanic _ hs_rest =>
    match hK with
    | .cons hk hK_rest =>
      .cons hk (symEvalLoopContHLLC_contsWellTyped_env hs_rest hK_rest)
  | .consReturn _ hs_rest =>
    match hK with
    | .cons hk hK_rest =>
      .cons hk (symEvalLoopContHLLC_contsWellTyped_env hs_rest hK_rest)

end

/-- Key Theorem (uniform continuation environment):
    If `SymEvalStmtHLLC prog prog_hllc Ω s S K e` is typing-sound (`StmtSound prog prog_hllc Γ Γs heval`),
    every branch environment `Γ' ∈ Γs` extends `Γ` (`TyEnv.Sub Γ Γ'`), and the input continuations `K`
    are well-typed in `Γ` (`ContsWellTyped prog_hllc Γ K τ`), then the resulting HLLC program `e`
    is well-typed in `Γ` (`HasType prog_hllc Γ e τ`). -/
theorem symEvalStmtHLLC_hasType {prog : Prog} {prog_hllc : HLLC.Prog}
    {Γ : TyEnv} {Γs : List TyEnv} {Ω : State} {s : Stmt}
    {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr} {τ : HLLC.Ty}
    {heval : SymEvalStmtHLLC prog prog_hllc Ω s S K e}
    (hs : StmtSound prog prog_hllc Γ Γs heval)
    (hsub : ∀ Γ' ∈ Γs, TyEnv.Sub Γ Γ')
    (hK : ContsWellTyped prog_hllc Γ K τ) :
    HasType prog_hllc Γ e τ :=
  symEvalStmtHLLC_hasType_env hs (ContsWellTypedEnv.of_contsWellTyped_sub hK hs.length_eq hsub)

/-! ### Top-Level Function Borrow Checking Typing (`BorrowChecksHLLC` -> `FunWellTyped`) -/

/-- Environment produced by `initSymWrapHLLC fd absIds paramVals e_body` for `e_body`. -/
def initSymAbsEnv : List AbsId → List HLLC.Ty → TyEnv → TyEnv
  | absId :: rest, τ_id :: τs, Γ => initSymAbsEnv rest τs ((backVar absId, .fn τ_id τ_id) :: Γ)
  | _, _, Γ => Γ

def initSymParamSymsEnv : List (Var × Val) → TyEnv → TyEnv
  | (_, v_param) :: rest, Γ => initSymParamSymsEnv rest (v_param.symEnv ++ Γ)
  | [], Γ => Γ

def initSymEnv (fd : FunDecl) (absIds : List AbsId) (absDomTys : List HLLC.Ty)
    (paramVals : List Val) (Γ : TyEnv) : TyEnv :=
  initSymAbsEnv absIds absDomTys (initSymParamSymsEnv ((fd.params.map Prod.fst).zip paramVals) Γ)

theorem hasType_initSymAbsBindings {prog_hllc : HLLC.Prog}
    (absIds : List AbsId) (absDomTys : List HLLC.Ty) (Γ : TyEnv)
    {e_body : HLLC.Expr} {τ : HLLC.Ty}
    (hlen : absIds.length = absDomTys.length)
    (hbody : HasType prog_hllc (initSymAbsEnv absIds absDomTys Γ) e_body τ) :
    HasType prog_hllc Γ
      (absIds.foldr (fun absId acc =>
        HLLC.Expr.letIn (backVar absId) (.val (.lam (tmpVar 0) (.var (tmpVar 0)))) acc) e_body) τ := by
  induction absIds generalizing absDomTys Γ with
  | nil =>
    cases absDomTys with
    | nil => exact hbody
    | cons _ _ => contradiction
  | cons absId rest ih =>
    cases absDomTys with
    | nil => contradiction
    | cons τ_id τs_rest =>
      dsimp [initSymAbsEnv] at hbody ⊢
      have hlam : HasType prog_hllc Γ (.val (.lam (tmpVar 0) (.var (tmpVar 0)))) (.fn τ_id τ_id) :=
        .val (.lam (.var (TyEnv.lookup?_cons_self (tmpVar 0) τ_id [])))
      exact .letIn hlam (ih τs_rest ((backVar absId, .fn τ_id τ_id) :: Γ) (Nat.succ.inj hlen) hbody)

theorem hasType_initSymParamBindings {prog_hllc : HLLC.Prog}
    (pairs : List (Var × Val)) (Γ : TyEnv) {e_inner : HLLC.Expr} {τ : HLLC.Ty}
    (hlook : ∀ x v_param, (x, v_param) ∈ pairs → TyEnv.lookup? Γ (progVar x) = some (eraseTySharp v_param.ty))
    (hinner : HasType prog_hllc (initSymParamSymsEnv pairs Γ) e_inner τ) :
    HasType prog_hllc Γ
      (pairs.foldr (fun (x, v_param) acc => bindValSyms v_param (.var (progVar x)) acc) e_inner) τ := by
  induction pairs generalizing Γ with
  | nil => exact hinner
  | cons hd rest ih =>
    rcases hd with ⟨x, v_param⟩
    dsimp [initSymParamSymsEnv] at hinner ⊢
    have hx : HasType prog_hllc Γ (.var (progVar x)) (eraseTySharp v_param.ty) :=
      .var (hlook x v_param (.head _))
    refine hasType_bindValSyms_of_noSym (.var (progVar_ne_symVar x)) hx ?_
    refine ih (v_param.symEnv ++ Γ) ?_ hinner
    intro x' v' hmem
    rw [lookup?_symEnv_append_of_ne_symVar v_param Γ (progVar_ne_symVar x')]
    exact hlook x' v' (.tail (x, v_param) hmem)

theorem hasType_initSymWrapHLLC {prog_hllc : HLLC.Prog} {fd : FunDecl}
    {absIds : List AbsId} {absDomTys : List HLLC.Ty} {paramVals : List Val}
    {Γ : TyEnv} {e_body : HLLC.Expr} {τ : HLLC.Ty}
    (hlen_abs : absIds.length = absDomTys.length)
    (hlook_params : ∀ x v_param, (x, v_param) ∈ (fd.params.map Prod.fst).zip paramVals →
      TyEnv.lookup? Γ (progVar x) = some (eraseTySharp v_param.ty))
    (hbody : HasType prog_hllc (initSymEnv fd absIds absDomTys paramVals Γ) e_body τ) :
    HasType prog_hllc Γ (initSymWrapHLLC fd absIds paramVals e_body) τ := by
  unfold initSymEnv at hbody
  unfold initSymWrapHLLC
  apply hasType_initSymParamBindings ((fd.params.map Prod.fst).zip paramVals) Γ hlook_params
  exact hasType_initSymAbsBindings absIds absDomTys _ hlen_abs hbody

/-- Backward closure types of `fd` as computed in `eraseReturnTy fd`. -/
def fdBackTys (fd : FunDecl) : List HLLC.Ty :=
  fd.regions.map (fun ρ =>
    HLLC.Ty.fn
      (mkTupleTy (fd.retTy.mutBorrowTysAt ρ))
      (mkTupleTy ((fd.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowTysAt ρ))))

theorem hasType_finalContHLLC {prog_hllc : HLLC.Prog} {fd : FunDecl} {absIds : List AbsId}
    {Γ₁ : TyEnv}
    (hret_var : fd.retTy ≠ .unit → TyEnv.lookup? Γ₁ (progVar fd.retVar) = some (eraseTySharp fd.retTy))
    (hbacks : fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.true →
      ArgsHaveType prog_hllc Γ₁ (absIds.map (fun id => HLLC.Expr.var (backVar id))) (fdBackTys fd)) :
    HasType prog_hllc Γ₁ (finalContHLLC fd absIds) (eraseReturnTy fd) := by
  have he_ret : HasType prog_hllc Γ₁
      (if fd.retTy == .unit then HLLC.Expr.val (.lit .unit) else HLLC.Expr.var (progVar fd.retVar))
      (eraseTySharp fd.retTy) := by
    cases h_u : (fd.retTy == .unit)
    · have hne : fd.retTy ≠ .unit := by
        intro heq; rw [heq] at h_u; simp at h_u
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact .var (hret_var hne)
    · have heq : fd.retTy = .unit := eq_of_beq h_u
      simp only [↓reduceIte, heq, eraseTySharp_unit]
      exact .val .litUnit
  unfold finalContHLLC eraseReturnTy
  cases h_mut : fd.params.any (fun (_, τ) => τ.hasMutBorrows)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact he_ret
  · simp only [↓reduceIte]
    have hargs := hbacks h_mut
    cases absIds with
    | nil =>
      cases h_regs : fd.regions with
      | nil =>
        exact he_ret
      | cons _ _ =>
        unfold fdBackTys at hargs
        rw [h_regs] at hargs
        cases hargs
    | cons id₀ ids =>
      cases h_regs : fd.regions with
      | nil =>
        unfold fdBackTys at hargs
        rw [h_regs] at hargs
        cases hargs
      | cons ρ₀ ρs =>
        have htup : HasType prog_hllc Γ₁
            (mkTupleExpr ((id₀ :: ids).map (fun id => HLLC.Expr.var (backVar id))))
            (mkTupleTy (fdBackTys fd)) :=
          hasType_mkTupleExpr hargs
        unfold fdBackTys at htup
        rw [h_regs] at htup
        exact .pair he_ret htup

/-- Top-level Theorem: If `BorrowChecksHLLC prog prog_hllc fd fd_hllc` holds and its symbolic
    body evaluation and returning-branch refinements are typing-sound, then `fd_hllc` is a
    well-typed HLLC function (`HLLC.FunWellTyped prog_hllc fd_hllc`). -/
theorem borrowChecksHLLC_funWellTyped {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl}
    {absIds : List AbsId} {A_ext : RegionVar → List Val} {paramVals : List Val}
    {Ω₀ : State} {S : List (Outcome × State)} {K : List HLLC.Expr} {e_body : HLLC.Expr}
    {absDomTys : List HLLC.Ty} {Γs : List TyEnv}
    (_hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (heval : SymEvalStmtHLLC prog prog_hllc Ω₀ fd.body S K e_body)
    (_hlen : S.length = K.length)
    (hbody_eq : fd_hllc.body = initSymWrapHLLC fd absIds paramVals e_body)
    (_hparams_eq : fd_hllc.params = fd.params.map (fun (x, τ) => (progVar x, eraseTySharp τ)))
    (hret_eq : fd_hllc.retTy = eraseReturnTy fd)
    (hlen_abs : absIds.length = absDomTys.length)
    (hlook_params : ∀ x v_param, (x, v_param) ∈ (fd.params.map Prod.fst).zip paramVals →
      TyEnv.lookup? fd_hllc.params (progVar x) = some (eraseTySharp v_param.ty))
    (hs_body : StmtSound prog prog_hllc (initSymEnv fd absIds absDomTys paramVals fd_hllc.params) Γs heval)
    (hbranches : ∀ (i : Nat) (hi : i < K.length),
      HasType prog_hllc (Γs[i]'(by have := hs_body.length_eq; omega)) (K[i]'hi) (eraseReturnTy fd)) :
    HLLC.FunWellTyped prog_hllc fd_hllc := by
  unfold HLLC.FunWellTyped
  rw [hbody_eq, hret_eq]
  apply hasType_initSymWrapHLLC hlen_abs hlook_params
  have hK : ContsWellTypedEnv prog_hllc Γs K (eraseReturnTy fd) :=
    contsWellTypedEnv_of_forall_get hs_body.length_eq hbranches
  exact symEvalStmtHLLC_hasType_env hs_body hK

end LeanDev.LLBCSharp




