import LeanDev.LLBCSharp.Basic.Syntax
import LeanDev.LLBCSharp.Basic.Val
import LeanDev.LLBCSharp.Basic.State
import LeanDev.LLBCSharp.Basic.Holes
import LeanDev.LLBCSharp.Basic.Semantics
import LeanDev.LLBCSharp.SimulationHLLCCont
import LeanDev.HLLC

namespace LeanDev.LLBCSharp
open LeanDev.HLLC (TyEnv HasType ValHasType ArgsHaveType FunWellTyped ProgWellTyped)

/-! ## 1. Root Types and Typing Environment Helpers -/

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

/-! ## 2. Place Typing and Place Updates -/

/-- A place `p` is well-typed under typing environment `Γ` with HLLC type `τ`. -/
inductive PlaceHasType (Γ : TyEnv) : Place → HLLC.Ty → Prop where
  | var (x : Var) (τ : Ty) (hlook : TyEnv.lookup? Γ x = some (eraseTySharp τ)) :
      PlaceHasType Γ (.var x τ) (eraseTySharp τ)
  | deref {p : Place} {τ : Ty} (hp : PlaceHasType Γ p (eraseTySharp τ)) :
      PlaceHasType Γ (.deref p) (eraseTySharp τ)
  | fst {p : Place} {τ₀ τ₁ : Ty} (hp : PlaceHasType Γ p (.pair (eraseTySharp τ₀) (eraseTySharp τ₁))) :
      PlaceHasType Γ (.proj p .fst) (eraseTySharp τ₀)
  | snd {p : Place} {τ₀ τ₁ : Ty} (hp : PlaceHasType Γ p (.pair (eraseTySharp τ₀) (eraseTySharp τ₁))) :
      PlaceHasType Γ (.proj p .snd) (eraseTySharp τ₁)

/-- Translating a well-typed place yields a well-typed HLLC expression. -/
theorem translatePlace_hasType {prog_hllc : HLLC.Prog} {Γ : TyEnv} {p : Place} {τ : HLLC.Ty}
    (hp : PlaceHasType Γ p τ) :
    HasType prog_hllc Γ (translatePlace p) τ := by
  induction hp with
  | var x τ hlook =>
    exact .var hlook
  | deref hp ih =>
    exact ih
  | fst hp ih =>
    exact .fst ih
  | snd hp ih =>
    exact .snd ih

/-- Functional update of a place preserves the root variable's type. -/
theorem translatePlaceUpdate_hasType {prog_hllc : HLLC.Prog} {Γ : TyEnv} {p : Place} {τ : HLLC.Ty}
    (hp : PlaceHasType Γ p τ) {rhs : HLLC.Expr} (hrhs : HasType prog_hllc Γ rhs τ) :
    HasType prog_hllc Γ (translatePlaceUpdate p rhs) (eraseTySharp p.rootTy) := by
  induction hp generalizing rhs with
  | var x τ hlook =>
    exact hrhs
  | deref hp ih =>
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

/-- A well-typed place lookup reveals the type of its root variable in `Γ`. -/
theorem PlaceHasType.root_lookup {Γ : TyEnv} {p : Place} {τ : HLLC.Ty}
    (hp : PlaceHasType Γ p τ) :
    TyEnv.lookup? Γ p.rootVar = some (eraseTySharp p.rootTy) := by
  induction hp with
  | var x τ hlook => exact hlook
  | deref _ ih => exact ih
  | fst _ ih => exact ih
  | snd _ ih => exact ih

/-- Well-typed places allow context extension with their root variable. -/
theorem PlaceHasType.sub_cons_root {Γ : TyEnv} {p : Place} {τ : HLLC.Ty}
    (hp : PlaceHasType Γ p τ) :
    TyEnv.Sub Γ ((p.rootVar, eraseTySharp p.rootTy) :: Γ) :=
  TyEnv.Sub.cons_same p.rootVar (eraseTySharp p.rootTy) hp.root_lookup

/-! ## 3. Operand and Rvalue Typing -/

/-- An operand `op` is well-typed under typing environment `Γ` with HLLC type `τ`. -/
inductive OperandHasType (Γ : TyEnv) : Operand → HLLC.Ty → Prop where
  | move {p : Place} {τ : HLLC.Ty} (hp : PlaceHasType Γ p τ) :
      OperandHasType Γ (.move p) τ
  | copy {p : Place} {τ : HLLC.Ty} (hp : PlaceHasType Γ p τ) :
      OperandHasType Γ (.copy p) τ
  | litBool (b : Bool) :
      OperandHasType Γ (.lit (.bool b)) .bool
  | litInt (n : Int) :
      OperandHasType Γ (.lit (.int n)) .int
  | litUnit :
      OperandHasType Γ (.lit .unit) .unit
  | pair {op₀ op₁ : Operand} {τ₀ τ₁ : HLLC.Ty}
      (h₀ : OperandHasType Γ op₀ τ₀)
      (h₁ : OperandHasType Γ op₁ τ₁) :
      OperandHasType Γ (.pair op₀ op₁) (.pair τ₀ τ₁)
  | left {op : Operand} {τ₀ : HLLC.Ty} (τ₁ : Ty)
      (h : OperandHasType Γ op τ₀) :
      OperandHasType Γ (.left op τ₁) (.sum τ₀ (eraseTySharp τ₁))
  | right {op : Operand} (τ₀ : Ty) {τ₁ : HLLC.Ty}
      (h : OperandHasType Γ op τ₁) :
      OperandHasType Γ (.right op τ₀) (.sum (eraseTySharp τ₀) τ₁)

/-- Translating a well-typed operand yields a well-typed HLLC expression. -/
theorem translateOperand_hasType {prog_hllc : HLLC.Prog} {Γ : TyEnv} {op : Operand} {τ : HLLC.Ty}
    (hop : OperandHasType Γ op τ) :
    HasType prog_hllc Γ (translateOperand op) τ := by
  induction hop with
  | move hp => exact translatePlace_hasType hp
  | copy hp => exact translatePlace_hasType hp
  | litBool b => exact .val (.litBool b)
  | litInt n => exact .val (.litInt n)
  | litUnit => exact .val .litUnit
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ _ ih => exact .inl ih
  | right _ _ ih => exact .inr ih

/-- An assignable rvalue `rv` is well-typed under typing environment `Γ` with HLLC type `τ`. -/
inductive RvalHasType (Γ : TyEnv) : Rval → HLLC.Ty → Prop where
  | op {op : Operand} {τ : HLLC.Ty} (h : OperandHasType Γ op τ) :
      RvalHasType Γ (.op op) τ
  | unop {uop : UnOp} {op : Operand} {τ_in τ_out : HLLC.Ty}
      (hop : OperandHasType Γ op τ_in)
      (huop : HLLC.UnOpHasType (translateUnOp uop) τ_in τ_out) :
      RvalHasType Γ (.unop uop op) τ_out
  | binop {bop : BinOp} {op₀ op₁ : Operand} {τ₀ τ₁ τ_out : HLLC.Ty}
      (h₀ : OperandHasType Γ op₀ τ₀)
      (h₁ : OperandHasType Γ op₁ τ₁)
      (hbop : HLLC.BinOpHasType (translateBinOp bop) τ₀ τ₁ τ_out) :
      RvalHasType Γ (.binop bop op₀ op₁) τ_out
  | mutBorrow {p : Place} {τ : HLLC.Ty} (hp : PlaceHasType Γ p τ) :
      RvalHasType Γ (.mutBorrow p) τ
  | sharedBorrow {p : Place} {τ : HLLC.Ty} (hp : PlaceHasType Γ p τ) :
      RvalHasType Γ (.sharedBorrow p) τ
  | reservedBorrow {p : Place} {τ : HLLC.Ty} (hp : PlaceHasType Γ p τ) :
      RvalHasType Γ (.reservedBorrow p) τ
  | rawPtr {p : Place} {τ : HLLC.Ty} (hp : PlaceHasType Γ p τ) :
      RvalHasType Γ (.rawPtr p) τ

/-- Translating a well-typed rvalue yields a well-typed HLLC expression. -/
theorem translateRval_hasType {prog_hllc : HLLC.Prog} {Γ : TyEnv} {rv : Rval} {τ : HLLC.Ty}
    (hrv : RvalHasType Γ rv τ) :
    HasType prog_hllc Γ (translateRval rv) τ := by
  induction hrv with
  | op h => exact translateOperand_hasType h
  | unop hop huop => exact .unop (translateOperand_hasType hop) huop
  | binop h₀ h₁ hbop => exact .binop (translateOperand_hasType h₀) (translateOperand_hasType h₁) hbop
  | mutBorrow hp => exact translatePlace_hasType hp
  | sharedBorrow hp => exact translatePlace_hasType hp
  | reservedBorrow hp => exact translatePlace_hasType hp
  | rawPtr hp => exact translatePlace_hasType hp

/-! ## 4. State Typing Environment Relation -/

theorem PlaceHasType.weaken {Γ₁ Γ₂ : TyEnv} {p : Place} {τ : HLLC.Ty}
    (hp : PlaceHasType Γ₁ p τ) (hsub : TyEnv.Sub Γ₁ Γ₂) :
    PlaceHasType Γ₂ p τ := by
  induction hp with
  | var x τ hlook => exact .var x τ (hsub _ _ hlook)
  | deref _ ih => exact .deref ih
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih

theorem OperandHasType.weaken {Γ₁ Γ₂ : TyEnv} {op : Operand} {τ : HLLC.Ty}
    (hop : OperandHasType Γ₁ op τ) (hsub : TyEnv.Sub Γ₁ Γ₂) :
    OperandHasType Γ₂ op τ := by
  induction hop with
  | move hp => exact .move (hp.weaken hsub)
  | copy hp => exact .copy (hp.weaken hsub)
  | litBool b => exact .litBool b
  | litInt n => exact .litInt n
  | litUnit => exact .litUnit
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ₁ _ ih => exact .left τ₁ ih
  | right τ₀ _ ih => exact .right τ₀ ih

theorem RvalHasType.weaken {Γ₁ Γ₂ : TyEnv} {rv : Rval} {τ : HLLC.Ty}
    (hrv : RvalHasType Γ₁ rv τ) (hsub : TyEnv.Sub Γ₁ Γ₂) :
    RvalHasType Γ₂ rv τ := by
  induction hrv with
  | op h => exact .op (h.weaken hsub)
  | unop hop huop => exact .unop (hop.weaken hsub) huop
  | binop h₀ h₁ hbop => exact .binop (h₀.weaken hsub) (h₁.weaken hsub) hbop
  | mutBorrow hp => exact .mutBorrow (hp.weaken hsub)
  | sharedBorrow hp => exact .sharedBorrow (hp.weaken hsub)
  | reservedBorrow hp => exact .reservedBorrow (hp.weaken hsub)
  | rawPtr hp => exact .rawPtr (hp.weaken hsub)

/-- Typing relation connecting an LLBC# state `Ω` with an HLLC typing environment `Γ`:
    all places, operands, and rvalues accessible in `Ω` have well-typed functional translations in `Γ`. -/
def StateTyEnv (_prog_hllc : HLLC.Prog) (Ω : State) (Γ : TyEnv) : Prop :=
  (∀ {p : Place} {v : Val}, ReadPlace Ω .imm p v → PlaceHasType Γ p (eraseTySharp p.ty)) ∧
  (∀ {p : Place} {h : Hole}, ResolvePlace Ω .mut p h → PlaceHasType Γ p (eraseTySharp p.ty)) ∧
  (∀ {op : Operand} {v : Val} {Ω' : State}, EvalOp .llbcSharp Ω op v Ω' → OperandHasType Γ op (eraseTySharp v.ty)) ∧
  (∀ {rv : Rval} {v : Val} {Ω' : State}, EvalRval .llbcSharp Ω rv v Ω' → RvalHasType Γ rv (eraseTySharp v.ty))

theorem StateTyEnv.place_hasType {prog_hllc : HLLC.Prog} {Ω : State} {Γ : TyEnv}
    (hΩ : StateTyEnv prog_hllc Ω Γ) {p : Place} {v : Val} (hread : ReadPlace Ω .imm p v) :
    PlaceHasType Γ p (eraseTySharp p.ty) :=
  hΩ.1 hread

theorem StateTyEnv.resolve_hasType {prog_hllc : HLLC.Prog} {Ω : State} {Γ : TyEnv}
    (hΩ : StateTyEnv prog_hllc Ω Γ) {p : Place} {h : Hole} (hres : ResolvePlace Ω .mut p h) :
    PlaceHasType Γ p (eraseTySharp p.ty) :=
  hΩ.2.1 hres

theorem StateTyEnv.evalOp_hasType {prog_hllc : HLLC.Prog} {Ω : State} {Γ : TyEnv}
    (hΩ : StateTyEnv prog_hllc Ω Γ) {op : Operand} {v : Val} {Ω' : State}
    (heval : EvalOp .llbcSharp Ω op v Ω') :
    OperandHasType Γ op (eraseTySharp v.ty) :=
  hΩ.2.2.1 heval

theorem StateTyEnv.evalRval_hasType {prog_hllc : HLLC.Prog} {Ω : State} {Γ : TyEnv}
    (hΩ : StateTyEnv prog_hllc Ω Γ) {rv : Rval} {v : Val} {Ω' : State}
    (heval : EvalRval .llbcSharp Ω rv v Ω') :
    RvalHasType Γ rv (eraseTySharp v.ty) :=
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

/-! ## 5. Continuation Well-Typedness -/

/-- Well-typed continuation vector `K` for branch exit outcomes and states `S`:
    each continuation `k` is well-typed of type `τ` under typing environment `Γ`. -/
inductive ContsWellTyped (prog_hllc : HLLC.Prog) (τ : HLLC.Ty) :
    TyEnv → List (Outcome × State) → List HLLC.Expr → Prop where
  | nil (Γ : TyEnv) :
      ContsWellTyped prog_hllc τ Γ [] []
  | cons {r : Outcome} {Ω : State} {k : HLLC.Expr} {S_rest : List (Outcome × State)} {K_rest : List HLLC.Expr} {Γ : TyEnv}
      (hk : HasType prog_hllc Γ k τ)
      (hrest : ContsWellTyped prog_hllc τ Γ S_rest K_rest) :
      ContsWellTyped prog_hllc τ Γ ((r, Ω) :: S_rest) (k :: K_rest)
  | consPanic {Ω : State} {k : HLLC.Expr} {S_rest : List (Outcome × State)} {K_rest : List HLLC.Expr} {Γ : TyEnv}
      (hrest : ContsWellTyped prog_hllc τ Γ S_rest K_rest) :
      ContsWellTyped prog_hllc τ Γ ((.panic, Ω) :: S_rest) (k :: K_rest)

theorem ContsWellTyped.length_eq {prog_hllc : HLLC.Prog} {τ : HLLC.Ty} {Γ : TyEnv}
    {S : List (Outcome × State)} {K : List HLLC.Expr}
    (h : ContsWellTyped prog_hllc τ Γ S K) :
    S.length = K.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | consPanic _ ih => simp [ih]

theorem ContsWellTyped.append {prog_hllc : HLLC.Prog} {τ : HLLC.Ty} {Γ : TyEnv}
    {S₀ S₁ : List (Outcome × State)} {K₀ K₁ : List HLLC.Expr}
    (h₀ : ContsWellTyped prog_hllc τ Γ S₀ K₀) (h₁ : ContsWellTyped prog_hllc τ Γ S₁ K₁) :
    ContsWellTyped prog_hllc τ Γ (S₀ ++ S₁) (K₀ ++ K₁) := by
  induction h₀ with
  | nil => exact h₁
  | cons hk hrest ih => exact .cons hk (ih h₁)
  | consPanic hrest ih => exact .consPanic (ih h₁)

theorem ContsWellTyped.append_inv {prog_hllc : HLLC.Prog} {τ : HLLC.Ty} {Γ : TyEnv}
    {S₀ S₁ : List (Outcome × State)} {K₀ K₁ : List HLLC.Expr}
    (hlen : S₀.length = K₀.length)
    (h : ContsWellTyped prog_hllc τ Γ (S₀ ++ S₁) (K₀ ++ K₁)) :
    ContsWellTyped prog_hllc τ Γ S₀ K₀ ∧ ContsWellTyped prog_hllc τ Γ S₁ K₁ := by
  induction S₀ generalizing K₀ with
  | nil =>
    cases K₀ with
    | nil => exact ⟨.nil _, h⟩
    | cons => contradiction
  | cons hd tl ih =>
    cases K₀ with
    | nil => contradiction
    | cons k K_tl =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append] at h
      cases hd with
      | mk r Ω =>
        cases h with
        | cons hk hrest =>
          obtain ⟨ih₀, ih₁⟩ := ih hlen hrest
          exact ⟨.cons hk ih₀, ih₁⟩
        | consPanic hrest =>
          obtain ⟨ih₀, ih₁⟩ := ih hlen hrest
          exact ⟨.consPanic ih₀, ih₁⟩

theorem ContsWellTyped.weaken {prog_hllc : HLLC.Prog} {τ : HLLC.Ty} {Γ₁ Γ₂ : TyEnv}
    {S : List (Outcome × State)} {K : List HLLC.Expr}
    (h : ContsWellTyped prog_hllc τ Γ₁ S K) (hsub : TyEnv.Sub Γ₁ Γ₂) :
    ContsWellTyped prog_hllc τ Γ₂ S K := by
  induction h with
  | nil => exact .nil _
  | cons hk hrest ih => exact .cons (HasType.weaken hk hsub) (ih hsub)
  | consPanic hrest ih => exact .consPanic (ih hsub)

/-! ## 6. Statement Typing Step Lemmas -/

theorem symEvalStmtHLLC_skip {prog_hllc : HLLC.Prog} {Γ : TyEnv} {Ω : State} {k : HLLC.Expr} {τ : HLLC.Ty}
    (hK : ContsWellTyped prog_hllc τ Γ [(.unit, Ω)] [k]) :
    HasType prog_hllc Γ k τ := by
  cases hK with
  | cons hk _ => exact hk

theorem symEvalStmtHLLC_ret {prog_hllc : HLLC.Prog} {Γ : TyEnv} {Ω : State} {k : HLLC.Expr} {τ : HLLC.Ty}
    (hK : ContsWellTyped prog_hllc τ Γ [(.ret, Ω)] [k]) :
    HasType prog_hllc Γ k τ := by
  cases hK with
  | cons hk _ => exact hk

theorem symEvalStmtHLLC_panic {prog_hllc : HLLC.Prog} {Γ : TyEnv} {τ : HLLC.Ty} :
    HasType prog_hllc Γ .panic τ :=
  .panic

theorem symEvalStmtHLLC_output {prog_hllc : HLLC.Prog} {Γ : TyEnv} {Ω : State} {k : HLLC.Expr} {τ : HLLC.Ty}
    (hK : ContsWellTyped prog_hllc τ Γ [(.unit, Ω)] [k]) :
    HasType prog_hllc Γ k τ := by
  cases hK with
  | cons hk _ => exact hk

theorem symEvalStmtHLLC_brk {prog_hllc : HLLC.Prog} {Γ : TyEnv} {Ω : State} {i : Nat} {k : HLLC.Expr} {τ : HLLC.Ty}
    (hK : ContsWellTyped prog_hllc τ Γ [(.brk i, Ω)] [k]) :
    HasType prog_hllc Γ k τ := by
  cases hK with
  | cons hk _ => exact hk

theorem symEvalStmtHLLC_cont {prog_hllc : HLLC.Prog} {Γ : TyEnv} {Ω : State} {i : Nat} {k : HLLC.Expr} {τ : HLLC.Ty}
    (hK : ContsWellTyped prog_hllc τ Γ [(.cont i, Ω)] [k]) :
    HasType prog_hllc Γ k τ := by
  cases hK with
  | cons hk _ => exact hk

theorem symEvalStmtHLLC_assign {prog_hllc : HLLC.Prog} {Γ : TyEnv} {p : Place} {rv : Rval}
    {k : HLLC.Expr} {τ : HLLC.Ty}
    (hp : PlaceHasType Γ p (eraseTySharp p.ty))
    (hrv : RvalHasType Γ rv (eraseTySharp p.ty))
    (hk : HasType prog_hllc ((p.rootVar, eraseTySharp p.rootTy) :: Γ) k τ) :
    HasType prog_hllc Γ (.letIn p.rootVar (translatePlaceUpdate p (translateRval rv)) k) τ := by
  apply HasType.letIn ?_ hk
  exact translatePlaceUpdate_hasType hp (translateRval_hasType hrv)

theorem symEvalStmtHLLC_assign_of_conts {prog_hllc : HLLC.Prog} {Γ : TyEnv} {Ω : State}
    {p : Place} {rv : Rval} {k : HLLC.Expr} {τ : HLLC.Ty}
    (hp : PlaceHasType Γ p (eraseTySharp p.ty))
    (hrv : RvalHasType Γ rv (eraseTySharp p.ty))
    (hK : ContsWellTyped prog_hllc τ Γ [(.unit, Ω)] [k]) :
    HasType prog_hllc Γ (.letIn p.rootVar (translatePlaceUpdate p (translateRval rv)) k) τ := by
  cases hK with
  | cons hk _ =>
    exact symEvalStmtHLLC_assign hp hrv (HasType.weaken hk hp.sub_cons_root)

theorem symEvalStmtHLLC_assignRet {prog_hllc : HLLC.Prog} {Γ : TyEnv} {Ω : State} {k : HLLC.Expr} {τ : HLLC.Ty}
    (hK : ContsWellTyped prog_hllc τ Γ [(.unit, Ω)] [k]) :
    HasType prog_hllc Γ k τ := by
  cases hK with
  | cons hk _ => exact hk

theorem symEvalStmtHLLC_ifSymbolic {prog_hllc : HLLC.Prog} {Γ : TyEnv} {op : Operand}
    {e₀ e₁ : HLLC.Expr} {τ : HLLC.Ty}
    (hop : OperandHasType Γ op .bool)
    (he₀ : HasType prog_hllc Γ e₀ τ)
    (he₁ : HasType prog_hllc Γ e₁ τ) :
    HasType prog_hllc Γ (.ite (translateOperand op) e₀ e₁) τ :=
  .ite (translateOperand_hasType hop) he₀ he₁

theorem symEvalStmtHLLC_matchSymbolic {prog_hllc : HLLC.Prog} {Γ : TyEnv} {p : Place}
    {τ₀ τ₁ : Ty} {x₀ x₁ : Var} {e₀ e₁ : HLLC.Expr} {τ : HLLC.Ty}
    (hp : PlaceHasType Γ p (.sum (eraseTySharp τ₀) (eraseTySharp τ₁)))
    (he₀ : HasType prog_hllc ((x₀, eraseTySharp τ₀) :: Γ) e₀ τ)
    (he₁ : HasType prog_hllc ((x₁, eraseTySharp τ₁) :: Γ) e₁ τ) :
    HasType prog_hllc Γ (.matchSum (translatePlace p) x₀ e₀ x₁ e₁) τ :=
  .matchSum (translatePlace_hasType hp) he₀ he₁

theorem symEvalStmtHLLC_reorgEndMut {prog_hllc : HLLC.Prog} {Γ : TyEnv} {x : Var}
    {rhs e : HLLC.Expr} {τ_x τ : HLLC.Ty}
    (hrhs : HasType prog_hllc Γ rhs τ_x)
    (he : HasType prog_hllc ((x, τ_x) :: Γ) e τ) :
    HasType prog_hllc Γ (.letIn x rhs e) τ :=
  .letIn hrhs he

theorem hasType_letPair {prog_hllc : HLLC.Prog} {Γ : TyEnv} {x y : Var} {e₁ e₂ : HLLC.Expr}
    {τ₁ τ₂ τ : HLLC.Ty} {tmp : Var}
    (he₁ : HasType prog_hllc Γ e₁ (.pair τ₁ τ₂))
    (htmp_x : tmp ≠ x) (_htmp_y : tmp ≠ y)
    (htmp : TyEnv.lookup? Γ tmp = none)
    (he₂ : HasType prog_hllc ((y, τ₂) :: (x, τ₁) :: Γ) e₂ τ) :
    HasType prog_hllc Γ (HLLC.Expr.letPair x y e₁ e₂ tmp) τ := by
  dsimp [HLLC.Expr.letPair]
  have h_tmp_sub : TyEnv.Sub Γ ((tmp, .pair τ₁ τ₂) :: Γ) :=
    TyEnv.Sub.cons_fresh tmp (.pair τ₁ τ₂) htmp
  have h_var_tmp : HasType prog_hllc ((tmp, .pair τ₁ τ₂) :: Γ) (.var tmp) (.pair τ₁ τ₂) :=
    .var (TyEnv.lookup?_cons_self tmp (.pair τ₁ τ₂) Γ)
  have h_fst : HasType prog_hllc ((tmp, .pair τ₁ τ₂) :: Γ) (.fst (.var tmp)) τ₁ :=
    .fst h_var_tmp
  have h_tmp_in_x : TyEnv.lookup? ((x, τ₁) :: (tmp, .pair τ₁ τ₂) :: Γ) tmp = some (.pair τ₁ τ₂) := by
    rw [HLLC.TyEnv.lookup?_cons_ne (Ne.symm htmp_x)]
    exact TyEnv.lookup?_cons_self tmp (.pair τ₁ τ₂) Γ
  have h_snd : HasType prog_hllc ((x, τ₁) :: (tmp, .pair τ₁ τ₂) :: Γ) (.snd (.var tmp)) τ₂ :=
    .snd (.var h_tmp_in_x)
  have h_sub_y : TyEnv.Sub ((y, τ₂) :: (x, τ₁) :: Γ) ((y, τ₂) :: (x, τ₁) :: (tmp, .pair τ₁ τ₂) :: Γ) :=
    h_tmp_sub.cons x τ₁ |>.cons y τ₂
  have he₂_weak : HasType prog_hllc ((y, τ₂) :: (x, τ₁) :: (tmp, .pair τ₁ τ₂) :: Γ) e₂ τ :=
    HasType.weaken he₂ h_sub_y
  exact .letIn he₁ (.letIn h_fst (.letIn h_snd he₂_weak))

theorem symEvalStmtHLLC_reorgEndAbs {prog_hllc : HLLC.Prog} {Γ : TyEnv}
    {x y : Var} {absId : AbsId} {p : Var} {e : HLLC.Expr} {τ : HLLC.Ty} {τ₁ τ₂ : HLLC.Ty}
    (hback : HasType prog_hllc Γ (.app (.var s!"back_{absId}") (.var p)) (.pair τ₁ τ₂))
    (htmp_x : "_pair_tmp" ≠ x) (htmp_y : "_pair_tmp" ≠ y)
    (htmp : TyEnv.lookup? Γ "_pair_tmp" = none)
    (he : HasType prog_hllc ((y, τ₂) :: (x, τ₁) :: Γ) e τ) :
    HasType prog_hllc Γ (HLLC.Expr.letPair x y (.app (.var s!"back_{absId}") (.var p)) e) τ :=
  hasType_letPair hback htmp_x htmp_y htmp he

theorem symEvalStmtHLLC_buildCallExpr {prog_hllc : HLLC.Prog} {Γ : TyEnv}
    {dest : Var} {fnName : FunName} {args : List Operand} {k : HLLC.Expr} {τ : HLLC.Ty}
    {fd_hllc : HLLC.FunDecl}
    (hfind : prog_hllc.findFun? fnName = some fd_hllc)
    (hargs : ArgsHaveType prog_hllc Γ (args.map translateOperand) (fd_hllc.params.map Prod.snd))
    (hk : HasType prog_hllc ((dest, fd_hllc.retTy) :: Γ) k τ) :
    HasType prog_hllc Γ (buildCallExpr dest fnName args [] k) τ := by
  dsimp [buildCallExpr]
  exact .letIn (.call hfind hargs) hk

theorem Val.stripLoans_ty (v : Val) : v.stripLoans.ty = v.ty := by
  induction v with
  | loanShr _ _ ih => simp [stripLoans, ty, ih]
  | _ => rfl

mutual

/-- Typing soundness invariant for `SymEvalStmtHLLC` derivations (Rule 6 of instructions):
    every evaluation step is well-typed under state context `StateTyEnv` and typing environment `Γ`. -/
inductive StmtSound (prog_hllc : HLLC.Prog) (Γ : TyEnv) (τ : HLLC.Ty) :
    ∀ {prog : Prog} {Ω : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr},
    SymEvalStmtHLLC prog prog_hllc Ω s S K e → Prop where
  | skip {prog : Prog} {Ω : State} {k : HLLC.Expr} :
      StmtSound prog_hllc Γ τ (SymEvalStmtHLLC.skip (prog := prog) (prog_hllc := prog_hllc) Ω k)
  | ret {prog : Prog} {Ω : State} {k : HLLC.Expr} :
      StmtSound prog_hllc Γ τ (SymEvalStmtHLLC.ret (prog := prog) (prog_hllc := prog_hllc) Ω k)
  | panic {prog : Prog} {Ω : State} {k : HLLC.Expr} :
      StmtSound prog_hllc Γ τ (SymEvalStmtHLLC.panic (prog := prog) (prog_hllc := prog_hllc) Ω k)
  | brk {prog : Prog} {Ω : State} {i : Nat} {k : HLLC.Expr} :
      StmtSound prog_hllc Γ τ (SymEvalStmtHLLC.brk (prog := prog) (prog_hllc := prog_hllc) Ω i k)
  | cont {prog : Prog} {Ω : State} {i : Nat} {k : HLLC.Expr} :
      StmtSound prog_hllc Γ τ (SymEvalStmtHLLC.cont (prog := prog) (prog_hllc := prog_hllc) Ω i k)
  | output {prog : Prog} {Ω : State} {p : Place} {v v' : Val} {k : HLLC.Expr}
      (hread : ReadPlace Ω .imm p v) (hcopy : CopyVal .llbcSharp Ω v v') :
      StmtSound prog_hllc Γ τ (SymEvalStmtHLLC.output (prog := prog) (prog_hllc := prog_hllc) (k := k) hread hcopy)
  | assign {prog : Prog} {Ω Ω' Ω'' : State} {p : Place} {rv : Rval} {h : Hole} {v v_p : Val} {u : Unnamed} {k : HLLC.Expr}
      (hrv : EvalRval .llbcSharp Ω rv v Ω') (hres : ResolvePlace Ω' .mut p h) (hlook : Ω'.lookup h = some v_p)
      (hover : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω'.update h v = some Ω'') (hfresh : Ω'' (.unnamed u) = none)
      (hsz_p : v_p.sizeof = p.ty.sizeof) (hsz_v : v.sizeof = p.ty.sizeof)
      (hty : eraseTySharp v.ty = eraseTySharp p.ty := by first | rfl | assumption) :
      StmtSound prog_hllc Γ τ (SymEvalStmtHLLC.assign (prog := prog) (prog_hllc := prog_hllc) (k := k) hrv hres hlook hover hupd hfresh hsz_p hsz_v)
  | assignRet {prog : Prog} {Ω Ω' Ω'' : State} {p : Place} {rv : Rval} {h : Hole} {v v_p : Val} {u : Unnamed} {k : HLLC.Expr}
      (hrv : EvalRval .llbcSharp Ω rv v Ω') (hres : ResolvePlace Ω' .mut p h) (hlook : Ω'.lookup h = some v_p)
      (hover : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω'.update h v = some Ω'') (hfresh : Ω'' (.unnamed u) = none)
      (hsz_p : v_p.sizeof = p.ty.sizeof) (hsz_v : v.sizeof = p.ty.sizeof) :
      StmtSound prog_hllc Γ τ (SymEvalStmtHLLC.assignRet (prog := prog) (prog_hllc := prog_hllc) (k := k) hrv hres hlook hover hupd hfresh hsz_p hsz_v)
  | ifTrue {prog : Prog} {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      (hcond : EvalOp .llbcSharp Ω op .true Ω') (heval : SymEvalStmtHLLC prog prog_hllc Ω' s₀ S K e)
      (ih : StmtSound prog_hllc Γ τ heval) :
      StmtSound prog_hllc Γ τ (.ifTrue hcond heval)
  | ifFalse {prog : Prog} {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      (hcond : EvalOp .llbcSharp Ω op .false Ω') (heval : SymEvalStmtHLLC prog prog_hllc Ω' s₁ S K e)
      (ih : StmtSound prog_hllc Γ τ heval) :
      StmtSound prog_hllc Γ τ (.ifFalse hcond heval)
  | ifSymbolic {prog : Prog} {Ω Ω' : State} {op : Operand} {v : Val} {σ : SymId} {s₀ s₁ : Stmt} {S₀ S₁ : List (Outcome × State)}
      {K₀ K₁ : List HLLC.Expr} {e₀ e₁ : HLLC.Expr} (hcond : EvalOp .llbcSharp Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
      (heval₀ : SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .true) s₀ S₀ K₀ e₀)
      (heval₁ : SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .false) s₁ S₁ K₁ e₁)
      (ih₀ : StmtSound prog_hllc Γ τ heval₀) (ih₁ : StmtSound prog_hllc Γ τ heval₁) :
      StmtSound prog_hllc Γ τ (.ifSymbolic hcond hsym heval₀ heval₁)
  | matchSum {prog : Prog} {Ω : State} {p : Place} {s₀ s₁ s : Stmt} {v : Val} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      (hread : ReadPlace Ω .imm p v) (hbranch : MatchBranch v s₀ s₁ s) (heval : SymEvalStmtHLLC prog prog_hllc Ω s S K e)
      (ih : StmtSound prog_hllc Γ τ heval) :
      StmtSound prog_hllc Γ τ (.matchSum hread hbranch heval)
  | matchSymbolic {prog : Prog} {Ω : State} {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt}
      {S₀ S₁ : List (Outcome × State)} {K₀ K₁ : List HLLC.Expr} {e₀ e₁ : HLLC.Expr} {x₀ x₁ : Var}
      (hread : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
      (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
      (heval₀ : SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)) s₀ S₀ K₀ e₀)
      (heval₁ : SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)) s₁ S₁ K₁ e₁)
      (ih₀ : HasType prog_hllc ((x₀, eraseTySharp τ₀) :: Γ) e₀ τ)
      (ih₁ : HasType prog_hllc ((x₁, eraseTySharp τ₁) :: Γ) e₁ τ)
      (hp_ty : p.ty = Ty.sum τ₀ τ₁ := by first | rfl | assumption) :
      StmtSound prog_hllc Γ τ (.matchSymbolic (x₀ := x₀) (x₁ := x₁) hread hsym hfresh₀ hfresh₁ heval₀ heval₁)
  | seq {prog : Prog} {Ω : State} {s₀ s₁ : Stmt} {S₀ S : List (Outcome × State)} {K₀ K : List HLLC.Expr} {e₀ : HLLC.Expr}
      (heval₀ : SymEvalStmtHLLC prog prog_hllc Ω s₀ S₀ K₀ e₀) (hcont : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀)
      (ih₀ : StmtSound prog_hllc Γ τ heval₀) (ih₁ : ContSound prog_hllc Γ τ hcont) :
      StmtSound prog_hllc Γ τ (.seq heval₀ hcont)
  | loop {prog : Prog} {Ω : State} {s : Stmt} {S_body S : List (Outcome × State)} {K_body K : List HLLC.Expr} {e_body : HLLC.Expr}
      (hbody : SymEvalStmtHLLC prog prog_hllc Ω s S_body K_body e_body)
      (hcont : SymEvalLoopContHLLC prog prog_hllc S_body s S K K_body)
      (ih₀ : StmtSound prog_hllc Γ τ hbody) (ih₁ : LoopContSound prog_hllc Γ τ hcont) :
      StmtSound prog_hllc Γ τ (.loop hbody hcont)
  | reorg {prog : Prog} {Ω₀ Ω₁ : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      (hreorg : Reorg .llbcSharp Ω₀ Ω₁) (heval : SymEvalStmtHLLC prog prog_hllc Ω₁ s S K e)
      (ih : StmtSound prog_hllc Γ τ heval) :
      StmtSound prog_hllc Γ τ (.reorg hreorg heval)
  | reorgEndMut {prog : Prog} {Ω₀ Ω₁ : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      {x : Var} {rhs : HLLC.Expr}
      (hreorg : Reorg .llbcSharp Ω₀ Ω₁) (heval : SymEvalStmtHLLC prog prog_hllc Ω₁ s S K e)
      {τ_x : HLLC.Ty} (hrhs : HasType prog_hllc Γ rhs τ_x) (he : HasType prog_hllc ((x, τ_x) :: Γ) e τ) :
      StmtSound prog_hllc Γ τ (.reorgEndMut (x := x) (rhs := rhs) hreorg heval)
  | reorgEndAbs {prog : Prog} {Ω₀ Ω₁ : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      {x y : Var} {absId : AbsId} {p : Var}
      (hreorg : Reorg .llbcSharp Ω₀ Ω₁) (heval : SymEvalStmtHLLC prog prog_hllc Ω₁ s S K e)
      {τ₁ τ₂ : HLLC.Ty} (hback : HasType prog_hllc Γ (.app (.var s!"back_{absId}") (.var p)) (.pair τ₁ τ₂))
      (htmp_x : "_pair_tmp" ≠ x) (htmp_y : "_pair_tmp" ≠ y) (htmp : TyEnv.lookup? Γ "_pair_tmp" = none)
      (he : HasType prog_hllc ((y, τ₂) :: (x, τ₁) :: Γ) e τ) :
      StmtSound prog_hllc Γ τ (.reorgEndAbs (x := x) (y := y) (absId := absId) (p := p) hreorg heval)
  | callSymbolic {prog : Prog} {Ω₀ Ω_n Ω_abs Ω' : State} {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      {argVals : List Val} {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed} {k : HLLC.Expr}
      (hfd : prog.findFun? fnName = some fd) (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
      (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out) (habs : Ω_abs = Ω_n.pushAbsList As)
      (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
      (hover : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω_abs.update h v_out = some Ω')
      (hfresh : Ω' (.unnamed u) = none) (hsz_p : v_p.sizeof = dest.ty.sizeof) (hsz_v : v_out.sizeof = dest.ty.sizeof)
      {fd_hllc : HLLC.FunDecl} (hfind : prog_hllc.findFun? fnName = some fd_hllc)
      (hargs_ty : ArgsHaveType prog_hllc Γ (args.map translateOperand) (fd_hllc.params.map Prod.snd))
      (hret : eraseTySharp dest.rootTy = fd_hllc.retTy) :
      StmtSound prog_hllc Γ τ (.callSymbolic (backVars := []) hfd hargs hinst habs hres hlook hover hupd hfresh hsz_p hsz_v)
  | join {prog : Prog} {Ω : State} {s : Stmt} {S₀ S : List (Outcome × State)} {K₀ K : List HLLC.Expr} {e : HLLC.Expr}
      (heval : SymEvalStmtHLLC prog prog_hllc Ω s S₀ K₀ e)
      (hjoin : ∀ r Ω₀, (r, Ω₀) ∈ S₀ → ∃ Ω₁, (r, Ω₁) ∈ S ∧ StateRel Ω₀ Ω₁)
      (hback : ∀ r Ω₁, (r, Ω₁) ∈ S → ∃ Ω₀, (r, Ω₀) ∈ S₀ ∧ StateRel Ω₀ Ω₁)
      (hlen : S.length = K.length) (hK₀ : ContsWellTyped prog_hllc τ Γ S₀ K₀)
      (ih : StmtSound prog_hllc Γ τ heval) :
      StmtSound prog_hllc Γ τ (.join heval hjoin hback hlen)
  | loopFixpoint {prog : Prog} {Ω₀ Ω_inv : State} {s : Stmt} {S_body S_exit S : List (Outcome × State)}
      {x_acc : Var} {e_init e_body : HLLC.Expr} {K_body K_exit K : List HLLC.Expr}
      (hinit : StateRel Ω₀ Ω_inv) (hbody : SymEvalStmtHLLC prog prog_hllc Ω_inv s S_body K_body e_body)
      (hinv : ∀ r Ω', (r, Ω') ∈ S_body → (r = .cont 0 ∧ StateRel Ω' Ω_inv) ∨ (r, Ω') ∈ S_exit)
      (hexit : ∀ r Ω', (r, Ω') ∈ S_exit → (r, Ω') ∈ S_body)
      (hcont : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit)
      (hloop_typed : HasType prog_hllc Γ (.letIn "_exit" (.loop e_init x_acc e_body) (matchExit (.var "_exit") (bindExitVars x_acc K 0))) τ) :
      StmtSound prog_hllc Γ τ (.loopFixpoint (x_acc := x_acc) (e_init := e_init) (e_body := e_body) hinit hbody hinv hexit hcont)

inductive ContSound (prog_hllc : HLLC.Prog) (Γ : TyEnv) (τ : HLLC.Ty) :
    ∀ {prog : Prog} {S₀ : List (Outcome × State)} {s₁ : Stmt} {S : List (Outcome × State)}
      {K K₀ : List HLLC.Expr}, SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀ → Prop where
  | nil {prog : Prog} (s₁ : Stmt) :
      ContSound prog_hllc Γ τ (.nil (prog := prog) (prog_hllc := prog_hllc) s₁)
  | consUnit {prog : Prog} {Ω : State} {rest S₁ S_rest : List (Outcome × State)} {s₁ : Stmt}
      {K₁ K_rest K₀_rest : List HLLC.Expr} {k_unit : HLLC.Expr}
      (heval₁ : SymEvalStmtHLLC prog prog_hllc Ω s₁ S₁ K₁ k_unit)
      (hrest : SymEvalContHLLC prog prog_hllc rest s₁ S_rest K_rest K₀_rest)
      (ih₁ : StmtSound prog_hllc Γ τ heval₁)
      (ih_rest : ContSound prog_hllc Γ τ hrest) :
      ContSound prog_hllc Γ τ (.consUnit heval₁ hrest)
  | consNonUnit {prog : Prog} {r : Outcome} {Ω : State} {rest S_rest : List (Outcome × State)} {s₁ : Stmt}
      {K_rest K₀_rest : List HLLC.Expr} {k : HLLC.Expr} (hr : r ≠ .unit)
      (hrest : SymEvalContHLLC prog prog_hllc rest s₁ S_rest K_rest K₀_rest)
      (ih_rest : ContSound prog_hllc Γ τ hrest) :
      ContSound prog_hllc Γ τ (.consNonUnit hr hrest)

inductive LoopContSound (prog_hllc : HLLC.Prog) (Γ : TyEnv) (τ : HLLC.Ty) :
    ∀ {prog : Prog} {S_exit : List (Outcome × State)} {s : Stmt} {S : List (Outcome × State)}
      {K K_exit : List HLLC.Expr}, SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit → Prop where
  | nil {prog : Prog} (s : Stmt) :
      LoopContSound prog_hllc Γ τ (.nil (prog := prog) (prog_hllc := prog_hllc) s)
  | consBreakInner {prog : Prog} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
      {K_rest K_exit_rest : List HLLC.Expr} {k : HLLC.Expr}
      (hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest)
      (ih : LoopContSound prog_hllc Γ τ hrest) :
      LoopContSound prog_hllc Γ τ (.consBreakInner hrest)
  | consBreakOuter {prog : Prog} {i : Nat} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
      {K_rest K_exit_rest : List HLLC.Expr} {k : HLLC.Expr}
      (hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest)
      (ih : LoopContSound prog_hllc Γ τ hrest) :
      LoopContSound prog_hllc Γ τ (.consBreakOuter hrest)
  | consPanic {prog : Prog} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
      {K_rest K_exit_rest : List HLLC.Expr} {k : HLLC.Expr}
      (hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest)
      (ih : LoopContSound prog_hllc Γ τ hrest) :
      LoopContSound prog_hllc Γ τ (.consPanic hrest)
  | consReturn {prog : Prog} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
      {K_rest K_exit_rest : List HLLC.Expr} {k : HLLC.Expr}
      (hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest)
      (ih : LoopContSound prog_hllc Γ τ hrest) :
      LoopContSound prog_hllc Γ τ (.consReturn hrest)
  | consContinueOuter {prog : Prog} {i : Nat} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
      {K_rest K_exit_rest : List HLLC.Expr} {k : HLLC.Expr}
      (hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest)
      (ih : LoopContSound prog_hllc Γ τ hrest) :
      LoopContSound prog_hllc Γ τ (.consContinueOuter hrest)
  | consContinueInner {prog : Prog} {Ω : State} {rest S_loop S_rest : List (Outcome × State)} {s : Stmt}
      {K_loop K_rest K_exit_rest : List HLLC.Expr} {e_loop : HLLC.Expr}
      (hloop : SymEvalStmtHLLC prog prog_hllc Ω (.loop s) S_loop K_loop e_loop)
      (hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest)
      (ih_loop : StmtSound prog_hllc Γ τ hloop)
      (ih_rest : LoopContSound prog_hllc Γ τ hrest) :
      LoopContSound prog_hllc Γ τ (.consContinueInner hloop hrest)

end

mutual

/-- Main Theorem (Goal 2): Symbolic statement evaluation produces well-typed HLLC expressions
    under well-typed state context `StateTyEnv` and well-typed continuations `ContsWellTyped`. -/
theorem symEvalStmtHLLC_hasType {prog : Prog} {prog_hllc : HLLC.Prog} {Γ : TyEnv} {τ : HLLC.Ty}
    {Ω : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    {heval : SymEvalStmtHLLC prog prog_hllc Ω s S K e}
    (hsound : StmtSound prog_hllc Γ τ heval)
    (hΩ : ∀ Ω', StateTyEnv prog_hllc Ω' Γ)
    (hK : ContsWellTyped prog_hllc τ Γ S K) :
    HasType prog_hllc Γ e τ := match hsound with
  | .skip => symEvalStmtHLLC_skip hK
  | .ret => symEvalStmtHLLC_ret hK
  | .panic => symEvalStmtHLLC_panic
  | .brk => symEvalStmtHLLC_brk hK
  | .cont => symEvalStmtHLLC_cont hK
  | .output hread hcopy => symEvalStmtHLLC_output hK
  | .assignRet hrv hres hlook hover hupd hfresh hsz_p hsz_v => symEvalStmtHLLC_assignRet hK
  | .assign (hty := hty) hrv hres hlook hover hupd hfresh hsz_p hsz_v => by
      have hrv_ty := (hΩ _).evalRval_hasType hrv
      rw [hty] at hrv_ty
      exact symEvalStmtHLLC_assign_of_conts ((hΩ _).resolve_hasType hres) hrv_ty hK
  | .ifTrue hcond heval ih =>
      symEvalStmtHLLC_hasType ih hΩ hK
  | .ifFalse hcond heval ih =>
      symEvalStmtHLLC_hasType ih hΩ hK
  | .ifSymbolic (v := v) hcond hsym heval₀ heval₁ ih₀ ih₁ => by
      have ⟨hK₀, hK₁⟩ := ContsWellTyped.append_inv (SymEvalStmtHLLC.length_eq heval₀) hK
      have hop := (hΩ _).evalOp_hasType hcond
      have hty_eq : v.ty = Ty.bool := by
        rw [← Val.stripLoans_ty, hsym]
        rfl
      have hop' := hop
      rw [hty_eq] at hop'
      exact symEvalStmtHLLC_ifSymbolic hop' (symEvalStmtHLLC_hasType ih₀ hΩ hK₀) (symEvalStmtHLLC_hasType ih₁ hΩ hK₁)
  | .matchSum hread hbranch heval ih =>
      symEvalStmtHLLC_hasType ih hΩ hK
  | .matchSymbolic (p := p) (τ₀ := τ₀) (τ₁ := τ₁) (hp_ty := hp_ty) hread hsym hfresh₀ hfresh₁ heval₀ heval₁ ih₀ ih₁ => by
      have hp := (hΩ _).place_hasType hread
      rw [hp_ty] at hp
      exact symEvalStmtHLLC_matchSymbolic hp ih₀ ih₁
  | .seq heval₀ hcont ih₀ ih₁ =>
      symEvalStmtHLLC_hasType ih₀ hΩ (symEvalContHLLC_contsWellTyped ih₁ hΩ hK)
  | .loop hbody hcont ih₀ ih₁ =>
      symEvalStmtHLLC_hasType ih₀ hΩ (symEvalLoopContHLLC_contsWellTyped ih₁ hΩ hK)
  | .reorg hreorg heval ih =>
      symEvalStmtHLLC_hasType ih hΩ hK
  | .reorgEndMut hreorg heval hrhs he =>
      symEvalStmtHLLC_reorgEndMut hrhs he
  | .reorgEndAbs hreorg heval hback htmp_x htmp_y htmp he =>
      symEvalStmtHLLC_reorgEndAbs hback htmp_x htmp_y htmp he
  | .callSymbolic (dest := dest) hfd hargs hinst habs hres hlook hover hupd hfresh hsz_p hsz_v hfind hargs_ty hret => by
      cases hK with
      | cons hk _ =>
        have hp := (hΩ _).resolve_hasType hres
        have hk_weak := HasType.weaken hk hp.sub_cons_root
        rw [hret] at hk_weak
        exact symEvalStmtHLLC_buildCallExpr hfind hargs_ty hk_weak
  | .join heval hjoin hback hlen hK₀ ih =>
      symEvalStmtHLLC_hasType ih hΩ hK₀
  | .loopFixpoint hinit hbody hinv hexit hcont hloop_typed =>
      hloop_typed

theorem symEvalContHLLC_contsWellTyped {prog : Prog} {prog_hllc : HLLC.Prog} {Γ : TyEnv} {τ : HLLC.Ty}
    {S₀ : List (Outcome × State)} {s₁ : Stmt} {S : List (Outcome × State)}
    {K K₀ : List HLLC.Expr} {hcont : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀}
    (hsound : ContSound prog_hllc Γ τ hcont)
    (hΩ : ∀ Ω', StateTyEnv prog_hllc Ω' Γ)
    (hK : ContsWellTyped prog_hllc τ Γ S K) :
    ContsWellTyped prog_hllc τ Γ S₀ K₀ := match hsound with
  | .nil _ => .nil _
  | .consUnit heval₁ hrest ih₁ ih_rest => by
      have ⟨hK₁, hK_rest⟩ := ContsWellTyped.append_inv (SymEvalStmtHLLC.length_eq heval₁) hK
      have hk_unit := symEvalStmtHLLC_hasType ih₁ hΩ hK₁
      have hrest_wt := symEvalContHLLC_contsWellTyped ih_rest hΩ hK_rest
      exact .cons hk_unit hrest_wt
  | .consNonUnit hr hrest ih_rest => by
      cases hK with
      | cons hk hrest_K => exact .cons hk (symEvalContHLLC_contsWellTyped ih_rest hΩ hrest_K)
      | consPanic hrest_K => exact .consPanic (symEvalContHLLC_contsWellTyped ih_rest hΩ hrest_K)

theorem symEvalLoopContHLLC_contsWellTyped {prog : Prog} {prog_hllc : HLLC.Prog} {Γ : TyEnv} {τ : HLLC.Ty}
    {S_exit : List (Outcome × State)} {s : Stmt} {S : List (Outcome × State)}
    {K K_exit : List HLLC.Expr} {hcont : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit}
    (hsound : LoopContSound prog_hllc Γ τ hcont)
    (hΩ : ∀ Ω', StateTyEnv prog_hllc Ω' Γ)
    (hK : ContsWellTyped prog_hllc τ Γ S K) :
    ContsWellTyped prog_hllc τ Γ S_exit K_exit := match hsound with
  | .nil _ => .nil _
  | .consBreakInner hrest ih => by
      cases hK with
      | cons hk hrest_K => exact .cons hk (symEvalLoopContHLLC_contsWellTyped ih hΩ hrest_K)
  | .consBreakOuter hrest ih => by
      cases hK with
      | cons hk hrest_K => exact .cons hk (symEvalLoopContHLLC_contsWellTyped ih hΩ hrest_K)
  | .consPanic hrest ih => by
      cases hK with
      | cons hk hrest_K => exact .cons hk (symEvalLoopContHLLC_contsWellTyped ih hΩ hrest_K)
      | consPanic hrest_K => exact .consPanic (symEvalLoopContHLLC_contsWellTyped ih hΩ hrest_K)
  | .consReturn hrest ih => by
      cases hK with
      | cons hk hrest_K => exact .cons hk (symEvalLoopContHLLC_contsWellTyped ih hΩ hrest_K)
  | .consContinueOuter hrest ih => by
      cases hK with
      | cons hk hrest_K => exact .cons hk (symEvalLoopContHLLC_contsWellTyped ih hΩ hrest_K)
  | .consContinueInner hloop hrest ih_loop ih_rest => by
      have ⟨hK_loop, hK_rest⟩ := ContsWellTyped.append_inv (SymEvalStmtHLLC.length_eq hloop) hK
      have he_loop := symEvalStmtHLLC_hasType ih_loop hΩ hK_loop
      have hrest_wt := symEvalLoopContHLLC_contsWellTyped ih_rest hΩ hK_rest
      exact .cons he_loop hrest_wt

end





