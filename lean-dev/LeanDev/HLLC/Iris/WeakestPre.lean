/-
  Syntactic Greatest-Fixpoint Weakest Precondition (`wp`) for `HLLC` in `IProp GF`
  (`LeanDev/HLLC/Iris/WeakestPre.lean`).

  Defines a single weakest precondition `wp E prog e Φ : IProp GF` directly over Iris's
  `IProp GF` (for any `{hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]`) and mask
  `E : CoPset`, supporting non-mask-changing fancy updates `|={E}=>` before and after every step
  and bubbling `panic` outcomes (`RtVal := .val v | .panic`):
  - Non-recursive constructs (`val`, `lam`, `panic`, `var`, `unop`, `binop`, `pair`, `fst`, `snd`,
    `inl`, `inr`, `matchSum`, `ite`, `letIn`, plus argument evaluation) recurse directly on syntax
    (`synSize`) via `wpStep` / `wpStepArgs`.
  - Potentially recursive jumps (`app`, `call`, `loop` re-entry) tie the knot via Iris's
    greatest fixed point `bi_greatest_fixpoint` (using a Coyoneda continuation wrapper `callK`
    so `BIMonoPred` holds despite nested continuations, then collapsing `callK` via `wp_wand_fupd`).
-/
import LeanDev.HLLC.Iris.Syntax
import Iris.BI
import Iris.BI.Lib.Fixpoint
import Iris.Std.CoPset
import Iris.Instances.IProp
import Iris.Instances.Lib.FUpd
import Iris.Instances.Lib.Invariants
import Iris.ProofMode

namespace LeanDev.HLLC.Iris

open LeanDev.LLBC (Var FunName Lit UnOp BinOp)
open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.OFE _root_.Iris.ProofMode

/-! ## 0. Non-Mask-Changing Fancy-Update (`|={E}=>`) Helper Lemmas -/

section FUpdHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {E : CoPset}

theorem fupd_idem_eq {P : IProp GF} :
    iprop(|={E}=> |={E}=> P) = iprop(|={E}=> P) :=
  BIBase.BiEntails.to_eq fupd_idem

theorem fupd_intro_wand {P : IProp GF} :
    ⊢ P ={E}=∗ P :=
  entails_wand fupd_intro

theorem fupd_wand_wand {P Q : IProp GF} :
    ⊢ (P -∗ Q) -∗ (|={E}=> P) ={E}=∗ Q :=
  entails_wand (wand_intro fupd_wand_left)

theorem fupd_wand_fupd_wand {P Q : IProp GF} :
    ⊢ (P ={E}=∗ Q) -∗ (|={E}=> P) ={E}=∗ Q :=
  entails_wand (wand_intro (fupd_wand_left.trans fupd_trans))

theorem fupd_false_wand {P : IProp GF} :
    P ⊢ (|={E}=> False) ={E}=∗ False :=
  wand_intro sep_elim_right

end FUpdHelpers

/-! ## 0b. Magic-Primitive Iris Specifications (`MagicSpecs`, `HoareMagicSpec`, `HasMagicSpecs`) -/

section MagicSpecsDef

/-- General Iris WP-transformer table for `HLLC.Expr.magic`.
    Each magic operation `op : MagicName` at annotated return type `retTy : Ty` is interpreted at
    mask `E : CoPset` and argument values `vs : List Val` as a predicate transformer
    `Post GF → IProp GF` satisfying non-expansiveness, fancy-update wand, fancy-update absorption,
    and mask monotonicity. -/
structure MagicSpecs {hlc : HasLC} (GF : BundledGFunctors) [InvGS_gen hlc GF] where
  run : MagicName → Ty → CoPset → List Val → Post GF → IProp GF
  ne : ∀ (op : MagicName) (retTy : Ty) (E : CoPset) (vs : List Val) (n : Nat) {Φ₁ Φ₂ : Post GF},
    (∀ r, Φ₁ r ≡{n}≡ Φ₂ r) → run op retTy E vs Φ₁ ≡{n}≡ run op retTy E vs Φ₂
  wand_fupd : ∀ (op : MagicName) (retTy : Ty) (E : CoPset) (vs : List Val) (Φ Ψ : Post GF),
    ⊢ (∀ r, Φ r ={E}=∗ Ψ r) -∗ run op retTy E vs Φ ={E}=∗ run op retTy E vs Ψ
  fupd_absorb : ∀ (op : MagicName) (retTy : Ty) (E : CoPset) (vs : List Val) (Φ : Post GF),
    iprop(|={E}=> run op retTy E vs Φ) ⊢ run op retTy E vs Φ
  mask_mono : ∀ (op : MagicName) (retTy : Ty) {E₁ E₂ : CoPset}, E₁ ⊆ E₂ →
    ∀ (vs : List Val) (Φ : Post GF),
    run op retTy E₁ vs Φ ⊢ run op retTy E₂ vs Φ

namespace MagicSpecs

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

theorem wand (MSpecs : MagicSpecs GF) (op : MagicName) (retTy : Ty) (E : CoPset)
    (vs : List Val) (Φ Ψ : Post GF) :
    ⊢ (∀ r, Φ r -∗ Ψ r) -∗ MSpecs.run op retTy E vs Φ -∗ MSpecs.run op retTy E vs Ψ := by
  iintro Hw H
  ihave H' : (|={E}=> MSpecs.run op retTy E vs Ψ) $$ [Hw H]
  · iapply (MSpecs.wand_fupd op retTy E vs Φ Ψ) $$ [Hw] H
    iintro %r Hr
    iapply fupd_intro_wand
    iapply Hw $$ Hr
  exact MSpecs.fupd_absorb op retTy E vs Ψ

theorem fupd_absorb_eq (MSpecs : MagicSpecs GF) (op : MagicName) (retTy : Ty) (E : CoPset)
    (vs : List Val) (Φ : Post GF) :
    iprop(|={E}=> MSpecs.run op retTy E vs Φ) = MSpecs.run op retTy E vs Φ :=
  BIBase.BiEntails.to_eq ⟨MSpecs.fupd_absorb op retTy E vs Φ, fupd_intro⟩

/-- Empty magic specification table: any magic call reduces to `|={E}=> False`. -/
def empty : MagicSpecs GF where
  run _ _ E _ _ := iprop(|={E}=> False)
  ne _ _ _ _ _ _ _ _ := .rfl
  wand_fupd _ _ _ _ _ _ := wand_intro (sep_elim_right.trans (wand_intro (sep_elim_right.trans fupd_intro)))
  fupd_absorb _ _ _ _ _ := by rw [fupd_idem_eq]
  mask_mono _ _ _ _ hsub _ _ := fupd_mask_mono hsub

instance : Inhabited (MagicSpecs GF) := ⟨MagicSpecs.empty⟩

end MagicSpecs

/-- Hoare-pair specification of a single magic primitive, quantified over an index `Idx`
    and parameterized by the call's annotated return type `Ty`. -/
structure HoareMagicSpec (GF : BundledGFunctors) where
  Idx  : Type
  Pre  : Idx → Ty → List Val → IProp GF
  Post : Idx → Ty → List Val → RtVal → IProp GF

namespace HoareMagicSpec

/-- Non-indexed Hoare-pair specification (independent of `retTy`). -/
def mkSimple {GF : BundledGFunctors}
    (Pre : List Val → IProp GF) (Post : List Val → RtVal → IProp GF) : HoareMagicSpec GF where
  Idx := Unit
  Pre _ _ := Pre
  Post _ _ := Post

/-- Pure non-indexed Hoare-pair specification (independent of `retTy`). -/
def mkPure {GF : BundledGFunctors}
    (pre : List Val → Prop) (post : List Val → RtVal → Prop) : HoareMagicSpec GF :=
  mkSimple (fun vs => iprop(⌜pre vs⌝)) (fun vs r => iprop(⌜post vs r⌝))

end HoareMagicSpec

namespace MagicSpecs

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

/-- Build a `MagicSpecs` table from a map of `HoareMagicSpec`s (unmapped ops get `|={E}=> False`). -/
def ofHoareTable (tbl : MagicName → Option (HoareMagicSpec GF)) : MagicSpecs GF where
  run op retTy E vs Φ :=
    match tbl op with
    | some s => iprop(|={E}=> ∃ i : s.Idx, s.Pre i retTy vs ∗ (∀ r, s.Post i retTy vs r ={E}=∗ Φ r))
    | none => iprop(|={E}=> False)
  ne op retTy E vs n Φ₁ Φ₂ hΦ := by
    cases tbl op with
    | none => exact .rfl
    | some s =>
      refine BIFUpdate.ne.ne (exists_ne fun i => sep_ne.ne .rfl ?_)
      exact forall_ne fun r => wand_ne.ne .rfl (BIFUpdate.ne.ne (hΦ r))
  wand_fupd op retTy E vs Φ Ψ := by
    cases tbl op with
    | none => exact wand_intro (sep_elim_right.trans (wand_intro (sep_elim_right.trans fupd_intro)))
    | some s =>
      iintro Hw H
      imod H
      icases H with ⟨%i, HPre, HPost⟩
      imodintro
      imodintro
      iexists i
      isplitl [HPre]
      · iexact HPre
      · iintro %r HP
        ihave Hr := HPost $$ %r HP
        imod Hr
        iapply Hw $$ Hr
  fupd_absorb op retTy E vs Φ := by
    cases tbl op <;> simp only [fupd_idem_eq] <;> exact .rfl
  mask_mono op retTy {E₁ E₂} hsub vs Φ := by
    cases tbl op with
    | none => exact fupd_mask_mono hsub
    | some s =>
      refine (fupd_mask_mono hsub).trans (fupd_mono (exists_mono fun i => sep_mono_right ?_))
      exact forall_mono fun r => wand_mono_right (fupd_mask_mono hsub)

/-- `MagicSpecs` containing a single named `HoareMagicSpec`. -/
def single (op : MagicName) (s : HoareMagicSpec GF) : MagicSpecs GF :=
  ofHoareTable (fun op' => if op' == op then some s else none)

end MagicSpecs

/-- Carrier typeclass for ambient `MagicSpecs` (intentionally has NO global instance).
    `pureShr` records whether ambient region abstractions additionally support `wpM`-free
    shared-token release (disabled inside callers of `emitBack = true` external functions). -/
class HasMagicSpecs {hlc : HasLC} (GF : BundledGFunctors) [InvGS_gen hlc GF] where
  mspecs : MagicSpecs GF
  pureShr : Bool := Bool.true

/-- Read `pureShr` from the ambient `[HasMagicSpecs GF]` instance. -/
abbrev pureShrM {hlc : HasLC} (GF : BundledGFunctors) [InvGS_gen hlc GF] [s : HasMagicSpecs GF] : Bool :=
  s.pureShr

end MagicSpecsDef

/-! ## 1. Syntactic Recursion Layer (`wpStep` and `wpStepArgs`) -/

mutual
  /-- One-epoch syntactic weakest precondition for `HLLC.Expr` at mask `E : CoPset`.
      Recursively reduces all non-jumping expression formers by substitution and `bindVal`,
      wrapping every leaf outcome and continuation jump (`app`, `call`, `loop`) in `|={E}=>`. -/
  def wpStep {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
      (MSpecs : MagicSpecs GF)
      (E : CoPset) (prog : Prog) (k : Cont GF) (e : Expr) (Φ : Post GF) : IProp GF :=
    match e with
    | .val v => iprop(|={E}=> Φ (.val v))
    | .lam x body => iprop(|={E}=> Φ (.val (.lam x body)))
    | .panic => iprop(|={E}=> Φ .panic)
    | .ub => iprop(|={E}=> False)
    | .var _ => iprop(|={E}=> False)
    | .unop op e₀ =>
        wpStep MSpecs E prog k e₀ (bindVal Φ fun v =>
          match evalUnOp op v with
          | some v' => iprop(|={E}=> Φ (.val v'))
          | none => iprop(|={E}=> False))
    | .binop op e₀ e₁ =>
        wpStep MSpecs E prog k e₀ (bindVal Φ fun v₀ =>
          wpStep MSpecs E prog k e₁ (bindVal Φ fun v₁ =>
            match evalBinOp op v₀ v₁ with
            | some v' => iprop(|={E}=> Φ (.val v'))
            | none => iprop(|={E}=> False)))
    | .pair e₀ e₁ =>
        wpStep MSpecs E prog k e₀ (bindVal Φ fun v₀ =>
          wpStep MSpecs E prog k e₁ (bindVal Φ fun v₁ =>
            iprop(|={E}=> Φ (.val (.pair v₀ v₁)))))
    | .fst e₀ =>
        wpStep MSpecs E prog k e₀ (bindVal Φ fun v =>
          match v with
          | .pair v₀ _ => iprop(|={E}=> Φ (.val v₀))
          | _ => iprop(|={E}=> False))
    | .snd e₀ =>
        wpStep MSpecs E prog k e₀ (bindVal Φ fun v =>
          match v with
          | .pair _ v₁ => iprop(|={E}=> Φ (.val v₁))
          | _ => iprop(|={E}=> False))
    | .inl e₀ =>
        wpStep MSpecs E prog k e₀ (bindVal Φ fun v => iprop(|={E}=> Φ (.val (.inl v))))
    | .inr e₀ =>
        wpStep MSpecs E prog k e₀ (bindVal Φ fun v => iprop(|={E}=> Φ (.val (.inr v))))
    | .matchSum e₀ x₀ e_inl x₁ e_inr =>
        wpStep MSpecs E prog k e₀ (bindVal Φ fun v =>
          match v with
          | .inl v₀ => wpStep MSpecs E prog k (e_inl.subst x₀ v₀) Φ
          | .inr v₁ => wpStep MSpecs E prog k (e_inr.subst x₁ v₁) Φ
          | _ => iprop(|={E}=> False))
    | .ite ec et ee =>
        wpStep MSpecs E prog k ec (bindVal Φ fun v =>
          match v with
          | .lit (.bool Bool.true) => wpStep MSpecs E prog k et Φ
          | .lit (.bool Bool.false) => wpStep MSpecs E prog k ee Φ
          | _ => iprop(|={E}=> False))
    | .letIn x e₁ e₂ =>
        wpStep MSpecs E prog k e₁ (bindVal Φ fun v₁ =>
          wpStep MSpecs E prog k (e₂.subst x v₁) Φ)
    | .app ef ea =>
        wpStep MSpecs E prog k ef (bindVal Φ fun vf =>
          wpStep MSpecs E prog k ea (bindVal Φ fun va =>
            match vf with
            | .lam x body => iprop(|={E}=> k (body.subst x va) Φ)
            | _ => iprop(|={E}=> False)))
    | .call fn args =>
        wpStepArgs MSpecs E prog k args Φ fun vs =>
          match prog.findFun? fn with
          | some fd =>
              if fd.params.length = vs.length then
                iprop(|={E}=> k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Φ)
              else
                iprop(|={E}=> False)
          | none => iprop(|={E}=> False)
    | .magic op retTy args =>
        wpStepArgs MSpecs E prog k args Φ (fun vs => iprop(|={E}=> MSpecs.run op retTy E vs Φ))
    | .loop e_init x_acc e_body =>
        wpStep MSpecs E prog k e_init (bindVal Φ fun v_init =>
          wpStep MSpecs E prog k (e_body.subst x_acc v_init) (bindVal Φ fun v_step =>
            match v_step with
            | .inr v_out => iprop(|={E}=> Φ (.val v_out))
            | .inl v_next => iprop(|={E}=> k (.loop (.val v_next) x_acc e_body) Φ)
            | _ => iprop(|={E}=> False)))
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  /-- Left-to-right syntactic evaluation of call argument lists at mask `E : CoPset`. -/
  def wpStepArgs {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
      (MSpecs : MagicSpecs GF)
      (E : CoPset) (prog : Prog) (k : Cont GF) (es : List Expr)
      (Φ_panic : Post GF) (K_vals : List Val → IProp GF) : IProp GF :=
    match es with
    | [] => iprop(|={E}=> K_vals [])
    | e :: rest =>
        wpStep MSpecs E prog k e (bindVal Φ_panic fun v =>
          wpStepArgs MSpecs E prog k rest Φ_panic fun vs => K_vals (v :: vs))
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

/-! ### Simp Unfolding Lemmas and `fupd` Absorption for `wpStep` and `wpStepArgs` -/

section WpStepEquations

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
  {MSpecs : MagicSpecs GF} {E : CoPset} {prog : Prog} {k : Cont GF}

@[simp] theorem wpStep_val (v : Val) (Φ : Post GF) :
    wpStep MSpecs E prog k (.val v) Φ = iprop(|={E}=> Φ (.val v)) := by rw [wpStep]

@[simp] theorem wpStep_lam (x : Var) (body : Expr) (Φ : Post GF) :
    wpStep MSpecs E prog k (.lam x body) Φ = iprop(|={E}=> Φ (.val (.lam x body))) := by rw [wpStep]

@[simp] theorem wpStep_panic (Φ : Post GF) :
    wpStep MSpecs E prog k .panic Φ = iprop(|={E}=> Φ .panic) := by rw [wpStep]

@[simp] theorem wpStep_ub (Φ : Post GF) :
    wpStep MSpecs E prog k .ub Φ = iprop(|={E}=> False) := by rw [wpStep]

@[simp] theorem wpStep_var (x : Var) (Φ : Post GF) :
    wpStep MSpecs E prog k (.var x) Φ = iprop(|={E}=> False) := by rw [wpStep]

@[simp] theorem wpStep_unop (op : UnOp) (e₀ : Expr) (Φ : Post GF) :
    wpStep MSpecs E prog k (.unop op e₀) Φ =
      wpStep MSpecs E prog k e₀ (bindVal Φ fun v =>
        match evalUnOp op v with
        | some v' => iprop(|={E}=> Φ (.val v'))
        | none => iprop(|={E}=> False)) := by rw [wpStep]

@[simp] theorem wpStep_binop (op : BinOp) (e₀ e₁ : Expr) (Φ : Post GF) :
    wpStep MSpecs E prog k (.binop op e₀ e₁) Φ =
      wpStep MSpecs E prog k e₀ (bindVal Φ fun v₀ =>
        wpStep MSpecs E prog k e₁ (bindVal Φ fun v₁ =>
          match evalBinOp op v₀ v₁ with
          | some v' => iprop(|={E}=> Φ (.val v'))
          | none => iprop(|={E}=> False))) := by rw [wpStep]

@[simp] theorem wpStep_pair (e₀ e₁ : Expr) (Φ : Post GF) :
    wpStep MSpecs E prog k (.pair e₀ e₁) Φ =
      wpStep MSpecs E prog k e₀ (bindVal Φ fun v₀ =>
        wpStep MSpecs E prog k e₁ (bindVal Φ fun v₁ =>
          iprop(|={E}=> Φ (.val (.pair v₀ v₁))))) := by rw [wpStep]

@[simp] theorem wpStep_fst (e₀ : Expr) (Φ : Post GF) :
    wpStep MSpecs E prog k (.fst e₀) Φ =
      wpStep MSpecs E prog k e₀ (bindVal Φ fun v =>
        match v with
        | .pair v₀ _ => iprop(|={E}=> Φ (.val v₀))
        | _ => iprop(|={E}=> False)) := by rw [wpStep]

@[simp] theorem wpStep_snd (e₀ : Expr) (Φ : Post GF) :
    wpStep MSpecs E prog k (.snd e₀) Φ =
      wpStep MSpecs E prog k e₀ (bindVal Φ fun v =>
        match v with
        | .pair _ v₁ => iprop(|={E}=> Φ (.val v₁))
        | _ => iprop(|={E}=> False)) := by rw [wpStep]

@[simp] theorem wpStep_inl (e₀ : Expr) (Φ : Post GF) :
    wpStep MSpecs E prog k (.inl e₀) Φ =
      wpStep MSpecs E prog k e₀ (bindVal Φ fun v => iprop(|={E}=> Φ (.val (.inl v)))) := by rw [wpStep]

@[simp] theorem wpStep_inr (e₀ : Expr) (Φ : Post GF) :
    wpStep MSpecs E prog k (.inr e₀) Φ =
      wpStep MSpecs E prog k e₀ (bindVal Φ fun v => iprop(|={E}=> Φ (.val (.inr v)))) := by rw [wpStep]

@[simp] theorem wpStep_matchSum (e₀ : Expr) (x₀ : Var) (e_inl : Expr) (x₁ : Var) (e_inr : Expr)
    (Φ : Post GF) :
    wpStep MSpecs E prog k (.matchSum e₀ x₀ e_inl x₁ e_inr) Φ =
      wpStep MSpecs E prog k e₀ (bindVal Φ fun v =>
        match v with
        | .inl v₀ => wpStep MSpecs E prog k (e_inl.subst x₀ v₀) Φ
        | .inr v₁ => wpStep MSpecs E prog k (e_inr.subst x₁ v₁) Φ
        | _ => iprop(|={E}=> False)) := by rw [wpStep]

@[simp] theorem wpStep_ite (ec et ee : Expr) (Φ : Post GF) :
    wpStep MSpecs E prog k (.ite ec et ee) Φ =
      wpStep MSpecs E prog k ec (bindVal Φ fun v =>
        match v with
        | .lit (.bool Bool.true) => wpStep MSpecs E prog k et Φ
        | .lit (.bool Bool.false) => wpStep MSpecs E prog k ee Φ
        | _ => iprop(|={E}=> False)) := by rw [wpStep]

@[simp] theorem wpStep_letIn (x : Var) (e₁ e₂ : Expr) (Φ : Post GF) :
    wpStep MSpecs E prog k (.letIn x e₁ e₂) Φ =
      wpStep MSpecs E prog k e₁ (bindVal Φ fun v₁ =>
        wpStep MSpecs E prog k (e₂.subst x v₁) Φ) := by rw [wpStep]

@[simp] theorem wpStep_app (ef ea : Expr) (Φ : Post GF) :
    wpStep MSpecs E prog k (.app ef ea) Φ =
      wpStep MSpecs E prog k ef (bindVal Φ fun vf =>
        wpStep MSpecs E prog k ea (bindVal Φ fun va =>
          match vf with
          | .lam x body => iprop(|={E}=> k (body.subst x va) Φ)
          | _ => iprop(|={E}=> False))) := by rw [wpStep]

@[simp] theorem wpStep_call (fn : FunName) (args : List Expr) (Φ : Post GF) :
    wpStep MSpecs E prog k (.call fn args) Φ =
      wpStepArgs MSpecs E prog k args Φ (fun vs =>
        match prog.findFun? fn with
        | some fd =>
            if fd.params.length = vs.length then
              iprop(|={E}=> k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Φ)
            else
              iprop(|={E}=> False)
        | none => iprop(|={E}=> False)) := by rw [wpStep]

@[simp] theorem wpStep_magic (op : MagicName) (retTy : Ty) (args : List Expr) (Φ : Post GF) :
    wpStep MSpecs E prog k (.magic op retTy args) Φ =
      wpStepArgs MSpecs E prog k args Φ (fun vs => iprop(|={E}=> MSpecs.run op retTy E vs Φ)) := by
  rw [wpStep]

@[simp] theorem wpStep_loop (e_init : Expr) (x_acc : Var) (e_body : Expr) (Φ : Post GF) :
    wpStep MSpecs E prog k (.loop e_init x_acc e_body) Φ =
      wpStep MSpecs E prog k e_init (bindVal Φ fun v_init =>
        wpStep MSpecs E prog k (e_body.subst x_acc v_init) (bindVal Φ fun v_step =>
          match v_step with
          | .inr v_out => iprop(|={E}=> Φ (.val v_out))
          | .inl v_next => iprop(|={E}=> k (.loop (.val v_next) x_acc e_body) Φ)
          | _ => iprop(|={E}=> False))) := by rw [wpStep]

@[simp] theorem wpStepArgs_nil (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    wpStepArgs MSpecs E prog k [] Φ_panic K_vals = iprop(|={E}=> K_vals []) := by rw [wpStepArgs]

@[simp] theorem wpStepArgs_cons (e : Expr) (rest : List Expr)
    (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    wpStepArgs MSpecs E prog k (e :: rest) Φ_panic K_vals =
      wpStep MSpecs E prog k e (bindVal Φ_panic fun v =>
        wpStepArgs MSpecs E prog k rest Φ_panic fun vs => K_vals (v :: vs)) := by rw [wpStepArgs]

mutual
  /-- Every outcome leaf of `wpStep MSpecs E` is wrapped in `|={E}=>`, so `|={E}=>` absorbs into `wpStep MSpecs E`. -/
  theorem fupd_wpStep (e : Expr) (Φ : Post GF) :
      iprop(|={E}=> wpStep MSpecs E prog k e Φ) = wpStep MSpecs E prog k e Φ := by
    match e with
    | .val _ | .lam _ _ | .panic | .ub | .var _ =>
        simp only [wpStep_val, wpStep_lam, wpStep_panic, wpStep_ub, wpStep_var, fupd_idem_eq]
    | .unop _ e₀ => simp only [wpStep_unop]; exact fupd_wpStep e₀ _
    | .binop _ e₀ _ => simp only [wpStep_binop]; exact fupd_wpStep e₀ _
    | .pair e₀ _ => simp only [wpStep_pair]; exact fupd_wpStep e₀ _
    | .fst e₀ => simp only [wpStep_fst]; exact fupd_wpStep e₀ _
    | .snd e₀ => simp only [wpStep_snd]; exact fupd_wpStep e₀ _
    | .inl e₀ => simp only [wpStep_inl]; exact fupd_wpStep e₀ _
    | .inr e₀ => simp only [wpStep_inr]; exact fupd_wpStep e₀ _
    | .matchSum e₀ _ _ _ _ => simp only [wpStep_matchSum]; exact fupd_wpStep e₀ _
    | .ite ec _ _ => simp only [wpStep_ite]; exact fupd_wpStep ec _
    | .letIn _ e₁ _ => simp only [wpStep_letIn]; exact fupd_wpStep e₁ _
    | .app ef _ => simp only [wpStep_app]; exact fupd_wpStep ef _
    | .call _ args => simp only [wpStep_call]; exact fupd_wpStepArgs args Φ _
    | .magic _ _ args => simp only [wpStep_magic]; exact fupd_wpStepArgs args Φ _
    | .loop e_init _ _ => simp only [wpStep_loop]; exact fupd_wpStep e_init _
  termination_by synSize e
  decreasing_by
    all_goals simp_wf; simp only [synSize]; omega

  /-- Fancy-update absorption for `wpStepArgs MSpecs E`. -/
  theorem fupd_wpStepArgs (es : List Expr) (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
      iprop(|={E}=> wpStepArgs MSpecs E prog k es Φ_panic K_vals) =
        wpStepArgs MSpecs E prog k es Φ_panic K_vals := by
    match es with
    | [] => simp only [wpStepArgs_nil, fupd_idem_eq]
    | e :: _ => simp only [wpStepArgs_cons]; exact fupd_wpStep e _
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

attribute [simp] fupd_wpStep fupd_wpStepArgs

@[simp] theorem wpStepArgs_valExprs (vs : List Val)
    (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    wpStepArgs MSpecs E prog k (EctxItem.valExprs vs) Φ_panic K_vals = iprop(|={E}=> K_vals vs) := by
  induction vs generalizing K_vals with
  | nil => simp
  | cons v vs ih => simp [ih, fupd_idem_eq]

end WpStepEquations

/-! ## 2. Non-Expansiveness, Wand, Monotonicity, and Mask Monotonicity of `wpStep` -/

section WpStepProperties

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

theorem bindVal_ne {n : Nat} {Φ₁ Φ₂ : Post GF} {f₁ f₂ : Val → IProp GF}
    (hΦ : ∀ r, Φ₁ r ≡{n}≡ Φ₂ r) (hf : ∀ v, f₁ v ≡{n}≡ f₂ v) (r : RtVal) :
    bindVal Φ₁ f₁ r ≡{n}≡ bindVal Φ₂ f₂ r := by
  cases r with
  | panic => exact hΦ .panic
  | val v => exact hf v

mutual
  theorem wpStep_ne {MSpecs : MagicSpecs GF} {E : CoPset} {prog : Prog} {n : Nat} {k₁ k₂ : Cont GF}
      (hk : ∀ (e : Expr) {Φ₁ Φ₂ : Post GF},
        (∀ r, Φ₁ r ≡{n}≡ Φ₂ r) → k₁ e Φ₁ ≡{n}≡ k₂ e Φ₂)
      (e : Expr) {Φ₁ Φ₂ : Post GF}
      (hΦ : ∀ r, Φ₁ r ≡{n}≡ Φ₂ r) :
      wpStep MSpecs E prog k₁ e Φ₁ ≡{n}≡ wpStep MSpecs E prog k₂ e Φ₂ := by
    match e with
    | .val v => simp only [wpStep_val]; exact BIFUpdate.ne.ne (hΦ (.val v))
    | .lam x body => simp only [wpStep_lam]; exact BIFUpdate.ne.ne (hΦ (.val (.lam x body)))
    | .panic => simp only [wpStep_panic]; exact BIFUpdate.ne.ne (hΦ .panic)
    | .ub => simp only [wpStep_ub]; exact .rfl
    | .var _ => simp only [wpStep_var]; exact .rfl
    | .unop op e₀ =>
        simp only [wpStep_unop]
        refine wpStep_ne hk e₀ (bindVal_ne hΦ fun v => ?_)
        cases evalUnOp op v with
        | none => exact .rfl
        | some v' => exact BIFUpdate.ne.ne (hΦ (.val v'))
    | .binop op e₀ e₁ =>
        simp only [wpStep_binop]
        refine wpStep_ne hk e₀ (bindVal_ne hΦ fun v₀ => ?_)
        refine wpStep_ne hk e₁ (bindVal_ne hΦ fun v₁ => ?_)
        cases evalBinOp op v₀ v₁ with
        | none => exact .rfl
        | some v' => exact BIFUpdate.ne.ne (hΦ (.val v'))
    | .pair e₀ e₁ =>
        simp only [wpStep_pair]
        refine wpStep_ne hk e₀ (bindVal_ne hΦ fun v₀ => ?_)
        exact wpStep_ne hk e₁
          (bindVal_ne hΦ fun v₁ => BIFUpdate.ne.ne (hΦ (.val (.pair v₀ v₁))))
    | .fst e₀ =>
        simp only [wpStep_fst]
        refine wpStep_ne hk e₀ (bindVal_ne hΦ fun v => ?_)
        cases v with
        | pair v₀ _ => exact BIFUpdate.ne.ne (hΦ (.val v₀))
        | _ => exact .rfl
    | .snd e₀ =>
        simp only [wpStep_snd]
        refine wpStep_ne hk e₀ (bindVal_ne hΦ fun v => ?_)
        cases v with
        | pair _ v₁ => exact BIFUpdate.ne.ne (hΦ (.val v₁))
        | _ => exact .rfl
    | .inl e₀ =>
        simp only [wpStep_inl]
        exact wpStep_ne hk e₀ (bindVal_ne hΦ fun v => BIFUpdate.ne.ne (hΦ (.val (.inl v))))
    | .inr e₀ =>
        simp only [wpStep_inr]
        exact wpStep_ne hk e₀ (bindVal_ne hΦ fun v => BIFUpdate.ne.ne (hΦ (.val (.inr v))))
    | .matchSum e₀ x₀ e_inl x₁ e_inr =>
        simp only [wpStep_matchSum]
        refine wpStep_ne hk e₀ (bindVal_ne hΦ fun v => ?_)
        cases v with
        | inl v₀ => exact wpStep_ne hk (e_inl.subst x₀ v₀) hΦ
        | inr v₁ => exact wpStep_ne hk (e_inr.subst x₁ v₁) hΦ
        | _ => exact .rfl
    | .ite ec et ee =>
        simp only [wpStep_ite]
        refine wpStep_ne hk ec (bindVal_ne hΦ fun v => ?_)
        cases v with
        | lit l =>
          cases l with
          | bool b =>
            cases b with
            | true => exact wpStep_ne hk et hΦ
            | false => exact wpStep_ne hk ee hΦ
          | _ => exact .rfl
        | _ => exact .rfl
    | .letIn x e₁ e₂ =>
        simp only [wpStep_letIn]
        exact wpStep_ne hk e₁ (bindVal_ne hΦ fun v₁ => wpStep_ne hk (e₂.subst x v₁) hΦ)
    | .app ef ea =>
        simp only [wpStep_app]
        refine wpStep_ne hk ef (bindVal_ne hΦ fun vf => ?_)
        refine wpStep_ne hk ea (bindVal_ne hΦ fun va => ?_)
        cases vf with
        | lam x body => exact BIFUpdate.ne.ne (hk (body.subst x va) hΦ)
        | _ => exact .rfl
    | .call fn args =>
        simp only [wpStep_call]
        refine wpStepArgs_ne hk args hΦ fun vs => ?_
        cases prog.findFun? fn with
        | none => exact .rfl
        | some fd =>
          by_cases hlen : fd.params.length = vs.length <;> simp only [hlen, ↓reduceIte]
          · exact BIFUpdate.ne.ne (hk _ hΦ)
          · exact .rfl
    | .magic op retTy args =>
        simp only [wpStep_magic]
        refine wpStepArgs_ne hk args hΦ fun vs => ?_
        exact BIFUpdate.ne.ne (MSpecs.ne op retTy E vs n hΦ)
    | .loop e_init x_acc e_body =>
        simp only [wpStep_loop]
        refine wpStep_ne hk e_init (bindVal_ne hΦ fun v_init => ?_)
        refine wpStep_ne hk (e_body.subst x_acc v_init) (bindVal_ne hΦ fun v_step => ?_)
        cases v_step with
        | inr v_out => exact BIFUpdate.ne.ne (hΦ (.val v_out))
        | inl v_next => exact BIFUpdate.ne.ne (hk (.loop (.val v_next) x_acc e_body) hΦ)
        | _ => exact .rfl
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  theorem wpStepArgs_ne {MSpecs : MagicSpecs GF} {E : CoPset} {prog : Prog} {n : Nat} {k₁ k₂ : Cont GF}
      (hk : ∀ (e : Expr) {Φ₁ Φ₂ : Post GF},
        (∀ r, Φ₁ r ≡{n}≡ Φ₂ r) → k₁ e Φ₁ ≡{n}≡ k₂ e Φ₂)
      (es : List Expr) {Φ₁ Φ₂ : Post GF} {K₁ K₂ : List Val → IProp GF}
      (hΦ : ∀ r, Φ₁ r ≡{n}≡ Φ₂ r) (hK : ∀ vs, K₁ vs ≡{n}≡ K₂ vs) :
      wpStepArgs MSpecs E prog k₁ es Φ₁ K₁ ≡{n}≡ wpStepArgs MSpecs E prog k₂ es Φ₂ K₂ := by
    match es with
    | [] => simp only [wpStepArgs_nil]; exact BIFUpdate.ne.ne (hK [])
    | e :: rest =>
        simp only [wpStepArgs_cons]
        refine wpStep_ne hk e (bindVal_ne hΦ fun v => ?_)
        exact wpStepArgs_ne hk rest hΦ fun vs => hK (v :: vs)
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

mutual
  /-- If `k` satisfies fancy-update wand `wand_fupd`, then `wpStep MSpecs E prog k` satisfies `wand_fupd`. -/
  theorem wpStep_wand_fupd {MSpecs : MagicSpecs GF} {E : CoPset} {prog : Prog} {k : Cont GF}
      (hk : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
      (e : Expr) (Φ₁ Φ₂ : Post GF) :
      ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ wpStep MSpecs E prog k e Φ₁ -∗ wpStep MSpecs E prog k e Φ₂ := by
    match e with
    | .val v =>
        simp only [wpStep_val]
        iintro Hw H; iapply fupd_wand_fupd_wand $$ [Hw] H; iapply Hw
    | .lam x body =>
        simp only [wpStep_lam]
        iintro Hw H; iapply fupd_wand_fupd_wand $$ [Hw] H; iapply Hw
    | .panic =>
        simp only [wpStep_panic]
        iintro Hw H; iapply fupd_wand_fupd_wand $$ [Hw] H; iapply Hw
    | .ub =>
        simp only [wpStep_ub]; iintro _; exact fupd_false_wand
    | .var _ =>
        simp only [wpStep_var]; iintro _; exact fupd_false_wand
    | .unop op e₀ =>
        simp only [wpStep_unop]
        iintro Hw H
        iapply (wpStep_wand_fupd hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases evalUnOp op v with
          | none => rw [fupd_idem_eq]; exact fupd_false_wand
          | some v' => rw [fupd_idem_eq]; iapply fupd_wand_fupd_wand; iapply Hw
    | .binop op e₀ e₁ =>
        simp only [wpStep_binop]
        iintro Hw H
        iapply (wpStep_wand_fupd hk e₀) $$ [Hw] H
        iintro %r₀; cases r₀ with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v₀ =>
          dsimp only [bindVal]; rw [fupd_wpStep]
          iapply (wpStep_wand_fupd hk e₁) $$ [Hw]
          iintro %r₁; cases r₁ with
          | panic => dsimp only [bindVal]; iapply Hw
          | val v₁ =>
            dsimp only [bindVal]
            cases evalBinOp op v₀ v₁ with
            | none => rw [fupd_idem_eq]; exact fupd_false_wand
            | some v' => rw [fupd_idem_eq]; iapply fupd_wand_fupd_wand; iapply Hw
    | .pair e₀ e₁ =>
        simp only [wpStep_pair]
        iintro Hw H
        iapply (wpStep_wand_fupd hk e₀) $$ [Hw] H
        iintro %r₀; cases r₀ with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v₀ =>
          dsimp only [bindVal]; rw [fupd_wpStep]
          iapply (wpStep_wand_fupd hk e₁) $$ [Hw]
          iintro %r₁; cases r₁ with
          | panic => dsimp only [bindVal]; iapply Hw
          | val v₁ =>
            dsimp only [bindVal]; rw [fupd_idem_eq]
            iapply fupd_wand_fupd_wand; iapply Hw
    | .fst e₀ =>
        simp only [wpStep_fst]
        iintro Hw H; iapply (wpStep_wand_fupd hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases v with
          | pair v₀ _ => rw [fupd_idem_eq]; iapply fupd_wand_fupd_wand; iapply Hw
          | _ => rw [fupd_idem_eq]; exact fupd_false_wand
    | .snd e₀ =>
        simp only [wpStep_snd]
        iintro Hw H; iapply (wpStep_wand_fupd hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases v with
          | pair _ v₁ => rw [fupd_idem_eq]; iapply fupd_wand_fupd_wand; iapply Hw
          | _ => rw [fupd_idem_eq]; exact fupd_false_wand
    | .inl e₀ =>
        simp only [wpStep_inl]
        iintro Hw H; iapply (wpStep_wand_fupd hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v => dsimp only [bindVal]; rw [fupd_idem_eq]; iapply fupd_wand_fupd_wand; iapply Hw
    | .inr e₀ =>
        simp only [wpStep_inr]
        iintro Hw H; iapply (wpStep_wand_fupd hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v => dsimp only [bindVal]; rw [fupd_idem_eq]; iapply fupd_wand_fupd_wand; iapply Hw
    | .matchSum e₀ x₀ e_inl x₁ e_inr =>
        simp only [wpStep_matchSum]
        iintro Hw H; iapply (wpStep_wand_fupd hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases v with
          | inl v₀ => rw [fupd_wpStep]; iapply (wpStep_wand_fupd hk (e_inl.subst x₀ v₀)) $$ Hw
          | inr v₁ => rw [fupd_wpStep]; iapply (wpStep_wand_fupd hk (e_inr.subst x₁ v₁)) $$ Hw
          | _ => rw [fupd_idem_eq]; exact fupd_false_wand
    | .ite ec et ee =>
        simp only [wpStep_ite]
        iintro Hw H; iapply (wpStep_wand_fupd hk ec) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases v with
          | lit l =>
            cases l with
            | bool b =>
              cases b with
              | true => rw [fupd_wpStep]; iapply (wpStep_wand_fupd hk et) $$ Hw
              | false => rw [fupd_wpStep]; iapply (wpStep_wand_fupd hk ee) $$ Hw
            | _ => rw [fupd_idem_eq]; exact fupd_false_wand
          | _ => rw [fupd_idem_eq]; exact fupd_false_wand
    | .letIn x e₁ e₂ =>
        simp only [wpStep_letIn]
        iintro Hw H; iapply (wpStep_wand_fupd hk e₁) $$ [Hw] H
        iintro %r₁; cases r₁ with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v₁ => dsimp only [bindVal]; rw [fupd_wpStep]; iapply (wpStep_wand_fupd hk (e₂.subst x v₁)) $$ Hw
    | .app ef ea =>
        simp only [wpStep_app]
        iintro Hw H; iapply (wpStep_wand_fupd hk ef) $$ [Hw] H
        iintro %rf; cases rf with
        | panic => dsimp only [bindVal]; iapply Hw
        | val vf =>
          dsimp only [bindVal]; rw [fupd_wpStep]
          iapply (wpStep_wand_fupd hk ea) $$ [Hw]
          iintro %ra; cases ra with
          | panic => dsimp only [bindVal]; iapply Hw
          | val va =>
            dsimp only [bindVal]
            cases vf with
            | lam x body =>
              rw [fupd_idem_eq]; iapply fupd_wand_wand
              iapply (hk (body.subst x va) Φ₁ Φ₂) $$ Hw
            | _ => rw [fupd_idem_eq]; exact fupd_false_wand
    | .call fn args =>
        simp only [wpStep_call]
        iintro Hw H; iapply (wpStepArgs_wand_fupd hk args) $$ [Hw] H
        iintro %o; cases o with
        | none => dsimp only []; iapply Hw
        | some vs =>
          dsimp only []
          cases prog.findFun? fn with
          | none => rw [fupd_idem_eq]; exact fupd_false_wand
          | some fd =>
            dsimp only []; split
            · rw [fupd_idem_eq]; iapply fupd_wand_wand; iapply (hk _ Φ₁ Φ₂) $$ Hw
            · rw [fupd_idem_eq]; exact fupd_false_wand
    | .magic op retTy args =>
        simp only [wpStep_magic]
        iintro Hw H; iapply (wpStepArgs_wand_fupd hk args) $$ [Hw] H
        iintro %o; cases o with
        | none => dsimp only []; iapply Hw
        | some vs =>
          dsimp only []
          rw [fupd_idem_eq]
          iapply fupd_wand_fupd_wand
          iapply (MSpecs.wand_fupd op retTy E vs Φ₁ Φ₂) $$ Hw
    | .loop e_init x_acc e_body =>
        simp only [wpStep_loop]
        iintro Hw H; iapply (wpStep_wand_fupd hk e_init) $$ [Hw] H
        iintro %r_init; cases r_init with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v_init =>
          dsimp only [bindVal]; rw [fupd_wpStep]
          iapply (wpStep_wand_fupd hk (e_body.subst x_acc v_init)) $$ [Hw]
          iintro %r_step; cases r_step with
          | panic => dsimp only [bindVal]; iapply Hw
          | val v_step =>
            dsimp only [bindVal]
            cases v_step with
            | inr v_out => rw [fupd_idem_eq]; iapply fupd_wand_fupd_wand; iapply Hw
            | inl v_next =>
              rw [fupd_idem_eq]; iapply fupd_wand_wand
              iapply (hk (.loop (.val v_next) x_acc e_body) Φ₁ Φ₂) $$ Hw
            | _ => rw [fupd_idem_eq]; exact fupd_false_wand
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  theorem wpStepArgs_wand_fupd {MSpecs : MagicSpecs GF} {E : CoPset} {prog : Prog} {k : Cont GF}
      (hk : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
      (es : List Expr) (Φ₁ Φ₂ : Post GF) (K₁ K₂ : List Val → IProp GF) :
      ⊢ (∀ o : Option (List Val),
          match o with
          | none => Φ₁ .panic ={E}=∗ Φ₂ .panic
          | some vs => K₁ vs ={E}=∗ K₂ vs) -∗
        wpStepArgs MSpecs E prog k es Φ₁ K₁ -∗ wpStepArgs MSpecs E prog k es Φ₂ K₂ := by
    match es with
    | [] =>
        simp only [wpStepArgs_nil]
        iintro Hand H; iapply fupd_wand_fupd_wand $$ [Hand] H; iapply Hand $$ %(some [])
    | e :: rest =>
        simp only [wpStepArgs_cons]
        iintro Hand H; iapply (wpStep_wand_fupd hk e) $$ [Hand] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hand $$ %none
        | val v =>
          dsimp only [bindVal]; rw [fupd_wpStepArgs]
          iapply (wpStepArgs_wand_fupd hk rest) $$ [Hand]
          iintro %o; cases o with
          | none => dsimp only []; iapply Hand $$ %none
          | some vs => dsimp only []; iapply Hand $$ %(some (v :: vs))
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

mutual
  /-- If `k` satisfies `wand`, then `wpStep MSpecs E prog k` satisfies `wand` (linearly in the wand). -/
  theorem wpStep_wand {MSpecs : MagicSpecs GF} {E : CoPset} {prog : Prog} {k : Cont GF}
      (hk : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
      (e : Expr) (Φ₁ Φ₂ : Post GF) :
      ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ wpStep MSpecs E prog k e Φ₁ -∗ wpStep MSpecs E prog k e Φ₂ := by
    match e with
    | .val v =>
        simp only [wpStep_val]
        iintro Hw H; iapply fupd_wand_wand $$ [Hw] H; iapply Hw
    | .lam x body =>
        simp only [wpStep_lam]
        iintro Hw H; iapply fupd_wand_wand $$ [Hw] H; iapply Hw
    | .panic =>
        simp only [wpStep_panic]
        iintro Hw H; iapply fupd_wand_wand $$ [Hw] H; iapply Hw
    | .ub =>
        simp only [wpStep_ub]; iintro _; exact fupd_false_wand
    | .var _ =>
        simp only [wpStep_var]; iintro _; exact fupd_false_wand
    | .unop op e₀ =>
        simp only [wpStep_unop]
        iintro Hw H; iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases evalUnOp op v with
          | none => exact fupd_false_wand
          | some v' => iapply fupd_wand_wand; iapply Hw
    | .binop op e₀ e₁ =>
        simp only [wpStep_binop]
        iintro Hw H; iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r₀; cases r₀ with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v₀ =>
          dsimp only [bindVal]; iapply (wpStep_wand hk e₁) $$ [Hw]
          iintro %r₁; cases r₁ with
          | panic => dsimp only [bindVal]; iapply Hw
          | val v₁ =>
            dsimp only [bindVal]
            cases evalBinOp op v₀ v₁ with
            | none => exact fupd_false_wand
            | some v' => iapply fupd_wand_wand; iapply Hw
    | .pair e₀ e₁ =>
        simp only [wpStep_pair]
        iintro Hw H; iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r₀; cases r₀ with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v₀ =>
          dsimp only [bindVal]; iapply (wpStep_wand hk e₁) $$ [Hw]
          iintro %r₁; cases r₁ with
          | panic => dsimp only [bindVal]; iapply Hw
          | val v₁ => dsimp only [bindVal]; iapply fupd_wand_wand; iapply Hw
    | .fst e₀ =>
        simp only [wpStep_fst]
        iintro Hw H; iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases v with
          | pair v₀ _ => iapply fupd_wand_wand; iapply Hw
          | _ => exact fupd_false_wand
    | .snd e₀ =>
        simp only [wpStep_snd]
        iintro Hw H; iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases v with
          | pair _ v₁ => iapply fupd_wand_wand; iapply Hw
          | _ => exact fupd_false_wand
    | .inl e₀ =>
        simp only [wpStep_inl]
        iintro Hw H; iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v => dsimp only [bindVal]; iapply fupd_wand_wand; iapply Hw
    | .inr e₀ =>
        simp only [wpStep_inr]
        iintro Hw H; iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v => dsimp only [bindVal]; iapply fupd_wand_wand; iapply Hw
    | .matchSum e₀ x₀ e_inl x₁ e_inr =>
        simp only [wpStep_matchSum]
        iintro Hw H; iapply (wpStep_wand hk e₀) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases v with
          | inl v₀ => iapply (wpStep_wand hk (e_inl.subst x₀ v₀)) $$ Hw
          | inr v₁ => iapply (wpStep_wand hk (e_inr.subst x₁ v₁)) $$ Hw
          | _ => exact fupd_false_wand
    | .ite ec et ee =>
        simp only [wpStep_ite]
        iintro Hw H; iapply (wpStep_wand hk ec) $$ [Hw] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v =>
          dsimp only [bindVal]
          cases v with
          | lit l =>
            cases l with
            | bool b =>
              cases b with
              | true => iapply (wpStep_wand hk et) $$ Hw
              | false => iapply (wpStep_wand hk ee) $$ Hw
            | _ => exact fupd_false_wand
          | _ => exact fupd_false_wand
    | .letIn x e₁ e₂ =>
        simp only [wpStep_letIn]
        iintro Hw H; iapply (wpStep_wand hk e₁) $$ [Hw] H
        iintro %r₁; cases r₁ with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v₁ => dsimp only [bindVal]; iapply (wpStep_wand hk (e₂.subst x v₁)) $$ Hw
    | .app ef ea =>
        simp only [wpStep_app]
        iintro Hw H; iapply (wpStep_wand hk ef) $$ [Hw] H
        iintro %rf; cases rf with
        | panic => dsimp only [bindVal]; iapply Hw
        | val vf =>
          dsimp only [bindVal]; iapply (wpStep_wand hk ea) $$ [Hw]
          iintro %ra; cases ra with
          | panic => dsimp only [bindVal]; iapply Hw
          | val va =>
            dsimp only [bindVal]
            cases vf with
            | lam x body => iapply fupd_wand_wand; iapply (hk (body.subst x va) Φ₁ Φ₂) $$ Hw
            | _ => exact fupd_false_wand
    | .call fn args =>
        simp only [wpStep_call]
        iintro Hw H; iapply (wpStepArgs_wand hk args) $$ [Hw] H
        iintro %o; cases o with
        | none => dsimp only []; iapply Hw
        | some vs =>
          dsimp only []
          cases prog.findFun? fn with
          | none => exact fupd_false_wand
          | some fd =>
            dsimp only []; split
            · iapply fupd_wand_wand; iapply (hk _ Φ₁ Φ₂) $$ Hw
            · exact fupd_false_wand
    | .magic op retTy args =>
        simp only [wpStep_magic]
        iintro Hw H; iapply (wpStepArgs_wand hk args) $$ [Hw] H
        iintro %o; cases o with
        | none => dsimp only []; iapply Hw
        | some vs =>
          dsimp only []
          iapply fupd_wand_wand
          iapply (MSpecs.wand op retTy E vs Φ₁ Φ₂) $$ Hw
    | .loop e_init x_acc e_body =>
        simp only [wpStep_loop]
        iintro Hw H; iapply (wpStep_wand hk e_init) $$ [Hw] H
        iintro %r_init; cases r_init with
        | panic => dsimp only [bindVal]; iapply Hw
        | val v_init =>
          dsimp only [bindVal]; iapply (wpStep_wand hk (e_body.subst x_acc v_init)) $$ [Hw]
          iintro %r_step; cases r_step with
          | panic => dsimp only [bindVal]; iapply Hw
          | val v_step =>
            dsimp only [bindVal]
            cases v_step with
            | inr v_out => iapply fupd_wand_wand; iapply Hw
            | inl v_next =>
              iapply fupd_wand_wand
              iapply (hk (.loop (.val v_next) x_acc e_body) Φ₁ Φ₂) $$ Hw
            | _ => exact fupd_false_wand
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  theorem wpStepArgs_wand {MSpecs : MagicSpecs GF} {E : CoPset} {prog : Prog} {k : Cont GF}
      (hk : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
      (es : List Expr) (Φ₁ Φ₂ : Post GF) (K₁ K₂ : List Val → IProp GF) :
      ⊢ (∀ o : Option (List Val),
          match o with
          | none => Φ₁ .panic -∗ Φ₂ .panic
          | some vs => K₁ vs -∗ K₂ vs) -∗
        wpStepArgs MSpecs E prog k es Φ₁ K₁ -∗ wpStepArgs MSpecs E prog k es Φ₂ K₂ := by
    match es with
    | [] =>
        simp only [wpStepArgs_nil]
        iintro Hand H; iapply fupd_wand_wand $$ [Hand] H; iapply Hand $$ %(some [])
    | e :: rest =>
        simp only [wpStepArgs_cons]
        iintro Hand H; iapply (wpStep_wand hk e) $$ [Hand] H
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iapply Hand $$ %none
        | val v =>
          dsimp only [bindVal]; iapply (wpStepArgs_wand hk rest) $$ [Hand]
          iintro %o; cases o with
          | none => dsimp only []; iapply Hand $$ %none
          | some vs => dsimp only []; iapply Hand $$ %(some (v :: vs))
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

mutual
  /-- Monotonicity of `wpStep MSpecs E` in the continuation `k`, assuming `k₂` satisfies `wand`. -/
  theorem wpStep_mono_cont {MSpecs : MagicSpecs GF} {E : CoPset} {prog : Prog} {k₁ k₂ : Cont GF}
      (hk₂ : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k₂ e Φ₁ -∗ k₂ e Φ₂)
      (e : Expr) (Φ : Post GF) :
      ⊢ □ (∀ e' Ψ, k₁ e' Ψ -∗ k₂ e' Ψ) -∗ wpStep MSpecs E prog k₁ e Φ -∗ wpStep MSpecs E prog k₂ e Φ := by
    match e with
    | .val _ | .lam _ _ | .panic | .ub | .var _ =>
        simp only [wpStep_val, wpStep_lam, wpStep_panic, wpStep_ub, wpStep_var]
        iintro _ $
    | .unop op e₀ =>
        simp only [wpStep_unop]
        iintro #Hm H; iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
    | .binop op e₀ e₁ =>
        simp only [wpStep_binop]
        iintro #Hm H
        ihave H' : wpStep MSpecs E prog k₂ e₀ (bindVal Φ fun v₀ =>
            wpStep MSpecs E prog k₁ e₁ (bindVal Φ fun v₁ =>
              match evalBinOp op v₀ v₁ with
              | some v' => iprop(|={E}=> Φ (.val v'))
              | none => iprop(|={E}=> False))) $$ [H]
        · iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
        iapply (wpStep_wand hk₂ e₀) $$ [] H'
        iintro %r₀; cases r₀ with
        | panic => dsimp only [bindVal]; iintro $
        | val v₀ => dsimp only [bindVal]; iapply (wpStep_mono_cont hk₂ e₁) $$ Hm
    | .pair e₀ e₁ =>
        simp only [wpStep_pair]
        iintro #Hm H
        ihave H' : wpStep MSpecs E prog k₂ e₀ (bindVal Φ fun v₀ =>
            wpStep MSpecs E prog k₁ e₁ (bindVal Φ fun v₁ => iprop(|={E}=> Φ (.val (.pair v₀ v₁))))) $$ [H]
        · iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
        iapply (wpStep_wand hk₂ e₀) $$ [] H'
        iintro %r₀; cases r₀ with
        | panic => dsimp only [bindVal]; iintro $
        | val v₀ => dsimp only [bindVal]; iapply (wpStep_mono_cont hk₂ e₁) $$ Hm
    | .fst e₀ =>
        simp only [wpStep_fst]; iintro #Hm H; iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
    | .snd e₀ =>
        simp only [wpStep_snd]; iintro #Hm H; iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
    | .inl e₀ =>
        simp only [wpStep_inl]; iintro #Hm H; iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
    | .inr e₀ =>
        simp only [wpStep_inr]; iintro #Hm H; iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
    | .matchSum e₀ x₀ e_inl x₁ e_inr =>
        simp only [wpStep_matchSum]
        iintro #Hm H
        ihave H' : wpStep MSpecs E prog k₂ e₀ (bindVal Φ fun v =>
            match v with
            | .inl v₀ => wpStep MSpecs E prog k₁ (e_inl.subst x₀ v₀) Φ
            | .inr v₁ => wpStep MSpecs E prog k₁ (e_inr.subst x₁ v₁) Φ
            | _ => iprop(|={E}=> False)) $$ [H]
        · iapply (wpStep_mono_cont hk₂ e₀) $$ Hm H
        iapply (wpStep_wand hk₂ e₀) $$ [] H'
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iintro $
        | val v =>
          dsimp only [bindVal]
          cases v with
          | inl v₀ => iapply (wpStep_mono_cont hk₂ (e_inl.subst x₀ v₀)) $$ Hm
          | inr v₁ => iapply (wpStep_mono_cont hk₂ (e_inr.subst x₁ v₁)) $$ Hm
          | _ => iintro $
    | .ite ec et ee =>
        simp only [wpStep_ite]
        iintro #Hm H
        ihave H' : wpStep MSpecs E prog k₂ ec (bindVal Φ fun v =>
            match v with
            | .lit (.bool Bool.true) => wpStep MSpecs E prog k₁ et Φ
            | .lit (.bool Bool.false) => wpStep MSpecs E prog k₁ ee Φ
            | _ => iprop(|={E}=> False)) $$ [H]
        · iapply (wpStep_mono_cont hk₂ ec) $$ Hm H
        iapply (wpStep_wand hk₂ ec) $$ [] H'
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iintro $
        | val v =>
          dsimp only [bindVal]
          cases v with
          | lit l =>
            cases l with
            | bool b =>
              cases b with
              | true => iapply (wpStep_mono_cont hk₂ et) $$ Hm
              | false => iapply (wpStep_mono_cont hk₂ ee) $$ Hm
            | _ => iintro $
          | _ => iintro $
    | .letIn x e₁ e₂ =>
        simp only [wpStep_letIn]
        iintro #Hm H
        ihave H' : wpStep MSpecs E prog k₂ e₁ (bindVal Φ fun v₁ =>
            wpStep MSpecs E prog k₁ (e₂.subst x v₁) Φ) $$ [H]
        · iapply (wpStep_mono_cont hk₂ e₁) $$ Hm H
        iapply (wpStep_wand hk₂ e₁) $$ [] H'
        iintro %r₁; cases r₁ with
        | panic => dsimp only [bindVal]; iintro $
        | val v₁ => dsimp only [bindVal]; iapply (wpStep_mono_cont hk₂ (e₂.subst x v₁)) $$ Hm
    | .app ef ea =>
        simp only [wpStep_app]
        iintro #Hm H
        ihave H' : wpStep MSpecs E prog k₂ ef (bindVal Φ fun vf =>
            wpStep MSpecs E prog k₁ ea (bindVal Φ fun va =>
              match vf with
              | .lam x body => iprop(|={E}=> k₁ (body.subst x va) Φ)
              | _ => iprop(|={E}=> False))) $$ [H]
        · iapply (wpStep_mono_cont hk₂ ef) $$ Hm H
        iapply (wpStep_wand hk₂ ef) $$ [] H'
        iintro %rf; cases rf with
        | panic => dsimp only [bindVal]; iintro $
        | val vf =>
          dsimp only [bindVal]
          iintro Hea
          ihave Hea₂ : wpStep MSpecs E prog k₂ ea (bindVal Φ fun va =>
              match vf with
              | .lam x body => iprop(|={E}=> k₁ (body.subst x va) Φ)
              | _ => iprop(|={E}=> False)) $$ [Hea]
          · iapply (wpStep_mono_cont hk₂ ea) $$ Hm Hea
          iapply (wpStep_wand hk₂ ea) $$ [] Hea₂
          iintro %ra; cases ra with
          | panic => dsimp only [bindVal]; iintro $
          | val va =>
            dsimp only [bindVal]
            cases vf with
            | lam x body => iapply fupd_wand_wand; iapply Hm
            | _ => iintro $
    | .call fn args =>
        simp only [wpStep_call]
        iintro #Hm H
        ihave H' : wpStepArgs MSpecs E prog k₂ args Φ (fun vs =>
            match prog.findFun? fn with
            | some fd =>
                if fd.params.length = vs.length then
                  iprop(|={E}=> k₁ (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Φ)
                else iprop(|={E}=> False)
            | none => iprop(|={E}=> False)) $$ [H]
        · iapply (wpStepArgs_mono_cont hk₂ args) $$ Hm H
        iapply (wpStepArgs_wand hk₂ args) $$ [] H'
        iintro %o; cases o with
        | none => dsimp only []; iintro $
        | some vs =>
          dsimp only []
          cases prog.findFun? fn with
          | none => iintro $
          | some fd =>
            dsimp only []; split
            · iapply fupd_wand_wand; iapply Hm
            · iintro $
    | .magic op _ args =>
        simp only [wpStep_magic]
        iintro #Hm H
        iapply (wpStepArgs_mono_cont hk₂ args) $$ Hm H
    | .loop e_init x_acc e_body =>
        simp only [wpStep_loop]
        iintro #Hm H
        ihave H' : wpStep MSpecs E prog k₂ e_init (bindVal Φ fun v_init =>
            wpStep MSpecs E prog k₁ (e_body.subst x_acc v_init) (bindVal Φ fun v_step =>
              match v_step with
              | .inr v_out => iprop(|={E}=> Φ (.val v_out))
              | .inl v_next => iprop(|={E}=> k₁ (.loop (.val v_next) x_acc e_body) Φ)
              | _ => iprop(|={E}=> False))) $$ [H]
        · iapply (wpStep_mono_cont hk₂ e_init) $$ Hm H
        iapply (wpStep_wand hk₂ e_init) $$ [] H'
        iintro %r_init; cases r_init with
        | panic => dsimp only [bindVal]; iintro $
        | val v_init =>
          dsimp only [bindVal]
          iintro Hbody₁
          ihave Hbody₂ : wpStep MSpecs E prog k₂ (e_body.subst x_acc v_init) (bindVal Φ fun v_step =>
              match v_step with
              | .inr v_out => iprop(|={E}=> Φ (.val v_out))
              | .inl v_next => iprop(|={E}=> k₁ (.loop (.val v_next) x_acc e_body) Φ)
              | _ => iprop(|={E}=> False)) $$ [Hbody₁]
          · iapply (wpStep_mono_cont hk₂ (e_body.subst x_acc v_init)) $$ Hm Hbody₁
          iapply (wpStep_wand hk₂ (e_body.subst x_acc v_init)) $$ [] Hbody₂
          iintro %r_step; cases r_step with
          | panic => dsimp only [bindVal]; iintro $
          | val v_step =>
            dsimp only [bindVal]
            cases v_step with
            | inr v_out => iintro $
            | inl v_next => iapply fupd_wand_wand; iapply Hm
            | _ => iintro $
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  theorem wpStepArgs_mono_cont {MSpecs : MagicSpecs GF} {E : CoPset} {prog : Prog} {k₁ k₂ : Cont GF}
      (hk₂ : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k₂ e Φ₁ -∗ k₂ e Φ₂)
      (es : List Expr) (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
      ⊢ □ (∀ e' Ψ, k₁ e' Ψ -∗ k₂ e' Ψ) -∗
        wpStepArgs MSpecs E prog k₁ es Φ_panic K_vals -∗ wpStepArgs MSpecs E prog k₂ es Φ_panic K_vals := by
    match es with
    | [] => simp only [wpStepArgs_nil]; iintro _ $
    | e :: rest =>
        simp only [wpStepArgs_cons]
        iintro #Hm H
        ihave H' : wpStep MSpecs E prog k₂ e (bindVal Φ_panic fun v =>
            wpStepArgs MSpecs E prog k₁ rest Φ_panic fun vs => K_vals (v :: vs)) $$ [H]
        · iapply (wpStep_mono_cont hk₂ e) $$ Hm H
        iapply (wpStep_wand hk₂ e) $$ [] H'
        iintro %r; cases r with
        | panic => dsimp only [bindVal]; iintro $
        | val v => dsimp only [bindVal]; iapply (wpStepArgs_mono_cont hk₂ rest) $$ Hm
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

private theorem bindVal_mono {Φ₁ Φ₂ : Post GF} {f₁ f₂ : Val → IProp GF}
    (hΦ : Φ₁ .panic ⊢ Φ₂ .panic) (hf : ∀ v, f₁ v ⊢ f₂ v) (r : RtVal) :
    bindVal Φ₁ f₁ r ⊢ bindVal Φ₂ f₂ r := by
  cases r with
  | panic => exact hΦ
  | val v => exact hf v

theorem wpStep_mono_post {MSpecs : MagicSpecs GF} {E : CoPset} {prog : Prog} {k : Cont GF}
    (hk : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
    (e : Expr) {Φ₁ Φ₂ : Post GF} (hΦ : ∀ r, Φ₁ r ⊢ Φ₂ r) :
    wpStep MSpecs E prog k e Φ₁ ⊢ wpStep MSpecs E prog k e Φ₂ := by
  iintro H; iapply (wpStep_wand hk e) $$ [] H; iintro %r Hr; exact hΦ r

theorem wpStepArgs_mono_post {MSpecs : MagicSpecs GF} {E : CoPset} {prog : Prog} {k : Cont GF}
    (hk : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
    (es : List Expr) {Φ₁ Φ₂ : Post GF} {K₁ K₂ : List Val → IProp GF}
    (hΦ : Φ₁ .panic ⊢ Φ₂ .panic) (hK : ∀ vs, K₁ vs ⊢ K₂ vs) :
    wpStepArgs MSpecs E prog k es Φ₁ K₁ ⊢ wpStepArgs MSpecs E prog k es Φ₂ K₂ := by
  iintro H; iapply (wpStepArgs_wand hk es) $$ [] H
  iintro %o; cases o with
  | none => dsimp only []; iintro Hr; exact hΦ
  | some vs => dsimp only []; iintro Hvs; exact hK vs

private theorem cont_wand_of_wand_fupd {E : CoPset} {k : Cont GF}
    (hk : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
    (e : Expr) (Φ₁ Φ₂ : Post GF) :
    ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂ := by
  iintro Hw Hk
  iapply (hk e Φ₁ Φ₂) $$ [Hw] Hk
  iintro %r Hr
  ihave H₂ := Hw $$ %r Hr
  exact fupd_intro

mutual
  theorem wpStep_mask_mono_same {MSpecs : MagicSpecs GF} {E₁ E₂ : CoPset} {prog : Prog} {k : Cont GF}
      (hE : E₁ ⊆ E₂)
      (hk : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
      (e : Expr) (Φ : Post GF) :
      wpStep MSpecs E₁ prog k e Φ ⊢ wpStep MSpecs E₂ prog k e Φ := by
    match e with
    | .val _ | .lam _ _ | .panic | .ub | .var _ =>
        simp only [wpStep_val, wpStep_lam, wpStep_panic, wpStep_ub, wpStep_var]; exact fupd_mask_mono hE
    | .unop op e₀ =>
        simp only [wpStep_unop]
        refine (wpStep_mask_mono_same hE hk e₀ _).trans
          (wpStep_mono_post hk e₀ (bindVal_mono .rfl fun v => ?_))
        cases evalUnOp op v <;> exact fupd_mask_mono hE
    | .binop op e₀ e₁ =>
        simp only [wpStep_binop]
        refine (wpStep_mask_mono_same hE hk e₀ _).trans
          (wpStep_mono_post hk e₀ (bindVal_mono .rfl fun v₀ => ?_))
        refine (wpStep_mask_mono_same hE hk e₁ _).trans
          (wpStep_mono_post hk e₁ (bindVal_mono .rfl fun v₁ => ?_))
        cases evalBinOp op v₀ v₁ <;> exact fupd_mask_mono hE
    | .pair e₀ e₁ =>
        simp only [wpStep_pair]
        refine (wpStep_mask_mono_same hE hk e₀ _).trans
          (wpStep_mono_post hk e₀ (bindVal_mono .rfl fun v₀ => ?_))
        exact (wpStep_mask_mono_same hE hk e₁ _).trans
          (wpStep_mono_post hk e₁ (bindVal_mono .rfl fun _ => fupd_mask_mono hE))
    | .fst e₀ =>
        simp only [wpStep_fst]
        refine (wpStep_mask_mono_same hE hk e₀ _).trans
          (wpStep_mono_post hk e₀ (bindVal_mono .rfl fun v => ?_))
        cases v <;> exact fupd_mask_mono hE
    | .snd e₀ =>
        simp only [wpStep_snd]
        refine (wpStep_mask_mono_same hE hk e₀ _).trans
          (wpStep_mono_post hk e₀ (bindVal_mono .rfl fun v => ?_))
        cases v <;> exact fupd_mask_mono hE
    | .inl e₀ =>
        simp only [wpStep_inl]
        exact (wpStep_mask_mono_same hE hk e₀ _).trans
          (wpStep_mono_post hk e₀ (bindVal_mono .rfl fun _ => fupd_mask_mono hE))
    | .inr e₀ =>
        simp only [wpStep_inr]
        exact (wpStep_mask_mono_same hE hk e₀ _).trans
          (wpStep_mono_post hk e₀ (bindVal_mono .rfl fun _ => fupd_mask_mono hE))
    | .matchSum e₀ x₀ e_inl x₁ e_inr =>
        simp only [wpStep_matchSum]
        refine (wpStep_mask_mono_same hE hk e₀ _).trans
          (wpStep_mono_post hk e₀ (bindVal_mono .rfl fun v => ?_))
        cases v with
        | inl v₀ => exact wpStep_mask_mono_same hE hk (e_inl.subst x₀ v₀) Φ
        | inr v₁ => exact wpStep_mask_mono_same hE hk (e_inr.subst x₁ v₁) Φ
        | _ => exact fupd_mask_mono hE
    | .ite ec et ee =>
        simp only [wpStep_ite]
        refine (wpStep_mask_mono_same hE hk ec _).trans
          (wpStep_mono_post hk ec (bindVal_mono .rfl fun v => ?_))
        cases v with
        | lit l =>
          cases l with
          | bool b =>
            cases b with
            | true => exact wpStep_mask_mono_same hE hk et Φ
            | false => exact wpStep_mask_mono_same hE hk ee Φ
          | _ => exact fupd_mask_mono hE
        | _ => exact fupd_mask_mono hE
    | .letIn x e₁ e₂ =>
        simp only [wpStep_letIn]
        exact (wpStep_mask_mono_same hE hk e₁ _).trans
          (wpStep_mono_post hk e₁
            (bindVal_mono .rfl fun v₁ => wpStep_mask_mono_same hE hk (e₂.subst x v₁) Φ))
    | .app ef ea =>
        simp only [wpStep_app]
        refine (wpStep_mask_mono_same hE hk ef _).trans
          (wpStep_mono_post hk ef (bindVal_mono .rfl fun vf => ?_))
        refine (wpStep_mask_mono_same hE hk ea _).trans
          (wpStep_mono_post hk ea (bindVal_mono .rfl fun va => ?_))
        cases vf <;> exact fupd_mask_mono hE
    | .call fn args =>
        simp only [wpStep_call]
        refine (wpStepArgs_mask_mono_same hE hk args _ _).trans
          (wpStepArgs_mono_post hk args .rfl fun vs => ?_)
        cases prog.findFun? fn with
        | none => exact fupd_mask_mono hE
        | some fd =>
          by_cases hlen : fd.params.length = vs.length <;>
            simp only [hlen, ↓reduceIte] <;> exact fupd_mask_mono hE
    | .magic op retTy args =>
        simp only [wpStep_magic]
        refine (wpStepArgs_mask_mono_same hE hk args _ _).trans
          (wpStepArgs_mono_post hk args .rfl fun vs => ?_)
        exact (fupd_mask_mono hE).trans (fupd_mono (MSpecs.mask_mono op retTy hE vs Φ))
    | .loop e_init x_acc e_body =>
        simp only [wpStep_loop]
        refine (wpStep_mask_mono_same hE hk e_init _).trans
          (wpStep_mono_post hk e_init (bindVal_mono .rfl fun v_init => ?_))
        refine (wpStep_mask_mono_same hE hk (e_body.subst x_acc v_init) _).trans
          (wpStep_mono_post hk (e_body.subst x_acc v_init) (bindVal_mono .rfl fun v_step => ?_))
        cases v_step <;> exact fupd_mask_mono hE
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  theorem wpStepArgs_mask_mono_same {MSpecs : MagicSpecs GF} {E₁ E₂ : CoPset} {prog : Prog} {k : Cont GF}
      (hE : E₁ ⊆ E₂)
      (hk : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
      (es : List Expr) (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
      wpStepArgs MSpecs E₁ prog k es Φ_panic K_vals ⊢ wpStepArgs MSpecs E₂ prog k es Φ_panic K_vals := by
    match es with
    | [] => simp only [wpStepArgs_nil]; exact fupd_mask_mono hE
    | e :: rest =>
        simp only [wpStepArgs_cons]
        exact (wpStep_mask_mono_same hE hk e _).trans
          (wpStep_mono_post hk e
            (bindVal_mono .rfl fun _ => wpStepArgs_mask_mono_same hE hk rest _ _))
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

/-- Combined mask (`E₁ ⊆ E₂`) and continuation (`k₁ → k₂`) monotonicity of `wpStep`. -/
theorem wpStep_mask_mono {MSpecs : MagicSpecs GF} {E₁ E₂ : CoPset} {prog : Prog} {k₁ k₂ : Cont GF}
    (hE : E₁ ⊆ E₂)
    (hk₂ : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r ={E₂}=∗ Φ₂ r) -∗ k₂ e Φ₁ -∗ k₂ e Φ₂)
    (e : Expr) (Φ : Post GF) :
    ⊢ □ (∀ e' Ψ, k₁ e' Ψ -∗ k₂ e' Ψ) -∗ wpStep MSpecs E₁ prog k₁ e Φ -∗ wpStep MSpecs E₂ prog k₂ e Φ := by
  iintro #Hm H₁
  ihave H₂ : wpStep MSpecs E₁ prog k₂ e Φ $$ [H₁]
  · iapply (wpStep_mono_cont (cont_wand_of_wand_fupd hk₂) e Φ) $$ Hm H₁
  exact sep_elim_right.trans (wpStep_mask_mono_same hE (cont_wand_of_wand_fupd hk₂) e Φ)

end WpStepProperties

/-! ## 3. Greatest Fixed Point Definition of `wp` and `wpArgs` -/

section FixpointDef

instance instOFEVal : OFE Val := OFE.ofDiscrete _
instance instOFEExpr : OFE Expr := OFE.ofDiscrete _
instance instOFERtVal : OFE RtVal := OFE.ofDiscrete _

/-- Argument pair `(e, Φ)` for the greatest-fixpoint functional. -/
abbrev WpArgs (GF : BundledGFunctors) := Expr × Post GF

/-- Coyoneda continuation wrapper baking fancy-update postcondition monotonicity (`wand_fupd`)
    into recursive calls so `wpPre` is a `BIMonoPred` despite nested continuations. -/
@[implicit_reducible]
def callK {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (X : WpArgs GF → IProp GF) : Cont GF :=
  fun e Φ => iprop(∃ Ψ : Post GF, X (e, Ψ) ∗ (∀ r, Ψ r ={E}=∗ Φ r))

section CallKLemmas

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

theorem callK_ne₂ {E : CoPset} {n : Nat} {X₁ X₂ : WpArgs GF → IProp GF}
    (hX : ∀ a, X₁ a ≡{n}≡ X₂ a)
    (e : Expr) {Φ₁ Φ₂ : Post GF}
    (hΦ : ∀ r, Φ₁ r ≡{n}≡ Φ₂ r) :
    callK E X₁ e Φ₁ ≡{n}≡ callK E X₂ e Φ₂ := by
  refine exists_ne fun Ψ => sep_ne.ne (hX (e, Ψ)) ?_
  exact forall_ne fun r => wand_ne.ne .rfl (BIFUpdate.ne.ne (hΦ r))

theorem callK_ne {E : CoPset} (X : WpArgs GF → IProp GF)
    (e : Expr) {n : Nat} {Φ₁ Φ₂ : Post GF}
    (hΦ : ∀ r, Φ₁ r ≡{n}≡ Φ₂ r) :
    callK E X e Φ₁ ≡{n}≡ callK E X e Φ₂ :=
  callK_ne₂ (fun _ => .rfl) e hΦ

theorem callK_wand_fupd {E : CoPset} (X : WpArgs GF → IProp GF)
    (e : Expr) (Φ₁ Φ₂ : Post GF) :
    ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ callK E X e Φ₁ -∗ callK E X e Φ₂ := by
  dsimp only [callK]
  iintro Hw ⟨%Ψ, HX, HΨ⟩
  iexists Ψ; iframe HX
  iintro %r Hr
  iapply fupd_wand_fupd_wand $$ [Hw] [HΨ Hr]
  · iapply Hw
  · iapply HΨ $$ Hr

theorem callK_wand {E : CoPset} (X : WpArgs GF → IProp GF)
    (e : Expr) (Φ₁ Φ₂ : Post GF) :
    ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ callK E X e Φ₁ -∗ callK E X e Φ₂ :=
  cont_wand_of_wand_fupd (callK_wand_fupd X) e Φ₁ Φ₂

theorem callK_mono {E : CoPset} {X Y : WpArgs GF → IProp GF} :
    ⊢ □ (∀ a, X a -∗ Y a) -∗ ∀ e Φ, callK E X e Φ -∗ callK E Y e Φ := by
  dsimp only [callK]
  iintro #HXY %e %Φ ⟨%Ψ, HX, HΨ⟩
  iexists Ψ
  isplitl [HX]
  · iapply HXY $$ HX
  · iexact HΨ

theorem callK_mask_mono {E₁ E₂ : CoPset} (hE : E₁ ⊆ E₂)
    (X : WpArgs GF → IProp GF) (e : Expr) (Φ : Post GF) :
    callK E₁ X e Φ ⊢ callK E₂ X e Φ := by
  dsimp only [callK]
  iintro ⟨%Ψ, HX, HΨ⟩
  iexists Ψ; iframe HX
  iintro %r Hr
  ihave H₁ := HΨ $$ %r Hr
  exact fupd_mask_mono hE

end CallKLemmas

/-- Pre-fixpoint functor for `HLLC`'s syntactic weakest precondition in `IProp GF`. -/
@[implicit_reducible]
def wpPre {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpecs : MagicSpecs GF) (E : CoPset) (prog : Prog)
    (X : WpArgs GF → IProp GF) : WpArgs GF → IProp GF
  | (e, Φ) => wpStep MSpecs E prog (callK E X) e Φ

instance instNonExpansiveWpPre {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpecs : MagicSpecs GF) (E : CoPset) (prog : Prog) :
    OFE.NonExpansive (wpPre (GF := GF) MSpecs E prog) where
  ne {_ _ _} hX := fun ⟨e, _⟩ =>
    wpStep_ne (fun e' {_ _} hΨ => callK_ne₂ hX e' hΨ) e (fun _ => .rfl)

instance instBIMonoPredWpPre {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpecs : MagicSpecs GF) (E : CoPset) (prog : Prog) :
    BIMonoPred (wpPre (GF := GF) MSpecs E prog) where
  mono_pred {X Y _ _} := by
    iintro #HXY %a HX
    rcases a with ⟨e, Φ⟩
    dsimp only [wpPre]
    iapply (wpStep_mono_cont (callK_wand Y) e Φ) $$ [] HX
    iapply callK_mono $$ HXY
  mono_pred_ne {X _} :=
    { ne := fun {_} ⟨e₁, _⟩ ⟨e₂, _⟩ ⟨he, hΦ⟩ => by
        obtain rfl : e₁ = e₂ := he
        exact wpStep_ne (fun e' {_ _} hΨ => callK_ne X e' hΨ) e₁ hΦ }

/-- **Parameterized Greatest-Fixpoint Weakest Precondition (`wpWith`) for `HLLC` in `IProp GF`**,
    parameterized by a magic-primitive specification table `MSpecs : MagicSpecs GF`. -/
def wpWith {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpecs : MagicSpecs GF) (E : CoPset) (prog : Prog) (e : Expr) (Φ : Post GF) : IProp GF :=
  bi_greatest_fixpoint (wpPre MSpecs E prog) (e, Φ)

/-- `wpWith MSpecs E prog e` is non-expansive in its postcondition `Φ : Post GF`. -/
instance instNonExpansiveWpWith {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpecs : MagicSpecs GF) (E : CoPset) (prog : Prog) (e : Expr) :
    OFE.NonExpansive (wpWith (GF := GF) MSpecs E prog e) where
  ne {_ _ _} hΦ :=
    (inferInstance : OFE.NonExpansive (bi_greatest_fixpoint (wpPre (GF := GF) MSpecs E prog))).ne ⟨rfl, hΦ⟩

/-- Left-to-right argument-list weakest precondition accompanying `wpWith`. -/
def wpArgsWith {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpecs : MagicSpecs GF) (E : CoPset) (prog : Prog) (es : List Expr)
    (Φ_panic : Post GF) (K_vals : List Val → IProp GF) : IProp GF :=
  wpStepArgs MSpecs E prog (wpWith MSpecs E prog) es Φ_panic K_vals

theorem wpArgsWith_ne {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {MSpecs : MagicSpecs GF} {E : CoPset} {prog : Prog} (es : List Expr)
    {n : Nat} {Φ₁ Φ₂ : Post GF} {K₁ K₂ : List Val → IProp GF}
    (hΦ : ∀ r, Φ₁ r ≡{n}≡ Φ₂ r) (hK : ∀ vs, K₁ vs ≡{n}≡ K₂ vs) :
    wpArgsWith MSpecs E prog es Φ₁ K₁ ≡{n}≡ wpArgsWith MSpecs E prog es Φ₂ K₂ :=
  wpStepArgs_ne (fun e' {_ _} hΨ => (instNonExpansiveWpWith MSpecs E prog e').ne hΨ) es hΦ hK

/-- **Syntactic Greatest-Fixpoint Weakest Precondition (`wp`) for `HLLC` in `IProp GF`**
    with the empty magic table (`MagicSpecs.empty`), supporting non-mask-changing fancy updates
    `|={E}=>` before and after every step. -/
abbrev wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (prog : Prog) (e : Expr) (Φ : Post GF) : IProp GF :=
  wpWith MagicSpecs.empty E prog e Φ

/-- Left-to-right argument-list weakest precondition accompanying `wp`. -/
abbrev wpArgs {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (prog : Prog) (es : List Expr)
    (Φ_panic : Post GF) (K_vals : List Val → IProp GF) : IProp GF :=
  wpArgsWith MagicSpecs.empty E prog es Φ_panic K_vals

/-- Weakest precondition using an ambient `[HasMagicSpecs GF]` instance. -/
abbrev wpM {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [HasMagicSpecs GF]
    (E : CoPset) (prog : Prog) (e : Expr) (Φ : Post GF) : IProp GF :=
  wpWith HasMagicSpecs.mspecs E prog e Φ

/-- Left-to-right argument-list weakest precondition accompanying `wpM`. -/
abbrev wpArgsM {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [HasMagicSpecs GF]
    (E : CoPset) (prog : Prog) (es : List Expr)
    (Φ_panic : Post GF) (K_vals : List Val → IProp GF) : IProp GF :=
  wpArgsWith HasMagicSpecs.mspecs E prog es Φ_panic K_vals

theorem wpArgs_ne {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : CoPset} {prog : Prog} (es : List Expr)
    {n : Nat} {Φ₁ Φ₂ : Post GF} {K₁ K₂ : List Val → IProp GF}
    (hΦ : ∀ r, Φ₁ r ≡{n}≡ Φ₂ r) (hK : ∀ vs, K₁ vs ≡{n}≡ K₂ vs) :
    wpArgs E prog es Φ₁ K₁ ≡{n}≡ wpArgs E prog es Φ₂ K₂ :=
  wpArgsWith_ne es hΦ hK

instance fromAssumption_greatest_fixpoint_wpWith {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {MSpecs : MagicSpecs GF} {E : CoPset} {prog : Prog} {e : Expr} {Φ : Post GF} (p : Bool) :
    FromAssumption p .in (bi_greatest_fixpoint (wpPre MSpecs E prog) (e, Φ))
      (wpWith MSpecs E prog e Φ) where
  from_assumption := intuitionisticallyIf_elim

instance intoWand_greatest_fixpoint_wpWith {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {MSpecs : MagicSpecs GF} {E : CoPset} {prog : Prog} {e : Expr} {Φ : Post GF}
    (p q : Bool) (P P' : IProp GF) [h : FromAssumption q (WandMode.matching .result).argIO P P'] :
    IntoWand p q iprop(P' -∗ bi_greatest_fixpoint (wpPre MSpecs E prog) (e, Φ))
      (WandMode.matching .result) P (wpWith MSpecs E prog e Φ) where
  into_wand :=
    intuitionisticallyIf_elim.trans <|
      wand_intro <| (sep_mono_right h.from_assumption).trans wand_elim_left

/-- Notations `HLLC_WP[prog] e @ E {{ r, Q }}`, `HLLC_WP[prog] e @ E {{ Φ }}`,
    `HLLC_WP[prog] e {{ r, Q }}`, and `HLLC_WP[prog] e {{ Φ }}` (mask defaults to `⊤`),
    as well as `HLLC_WP[prog; MSpecs] ...` for explicit `MagicSpecs`. -/
scoped syntax "HLLC_WP[" term "] " term:max " @ " term " {{ " ident ", " term " }}" : term
scoped syntax "HLLC_WP[" term "] " term:max " @ " term " {{ " term " }}" : term
scoped syntax "HLLC_WP[" term "] " term:max " {{ " ident ", " term " }}" : term
scoped syntax "HLLC_WP[" term "] " term:max " {{ " term " }}" : term
scoped syntax "HLLC_WP[" term "; " term "] " term:max " @ " term " {{ " ident ", " term " }}" : term
scoped syntax "HLLC_WP[" term "; " term "] " term:max " @ " term " {{ " term " }}" : term
scoped syntax "HLLC_WP[" term "; " term "] " term:max " {{ " ident ", " term " }}" : term
scoped syntax "HLLC_WP[" term "; " term "] " term:max " {{ " term " }}" : term

macro_rules
  | `(HLLC_WP[$prog] $e @ $E {{ $r:ident, $Q }}) => ``(wp $E $prog $e (fun $r => iprop($Q)))
  | `(HLLC_WP[$prog] $e @ $E {{ $Φ }}) => ``(wp $E $prog $e $Φ)
  | `(HLLC_WP[$prog] $e {{ $r:ident, $Q }}) => ``(wp ⊤ $prog $e (fun $r => iprop($Q)))
  | `(HLLC_WP[$prog] $e {{ $Φ }}) => ``(wp ⊤ $prog $e $Φ)
  | `(HLLC_WP[$prog; $ms] $e @ $E {{ $r:ident, $Q }}) => ``(wpWith $ms $E $prog $e (fun $r => iprop($Q)))
  | `(HLLC_WP[$prog; $ms] $e @ $E {{ $Φ }}) => ``(wpWith $ms $E $prog $e $Φ)
  | `(HLLC_WP[$prog; $ms] $e {{ $r:ident, $Q }}) => ``(wpWith $ms ⊤ $prog $e (fun $r => iprop($Q)))
  | `(HLLC_WP[$prog; $ms] $e {{ $Φ }}) => ``(wpWith $ms ⊤ $prog $e $Φ)

/-! ## 4. Core Structural Rules, `fupd` Absorption, Mask Monotonicity, and ProofMode Instances -/

section StructuralRules

section SameMask

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
  {MSpecs : MagicSpecs GF} {E : CoPset} {prog : Prog}

/-- Unfolding `wpWith` once to `wpStep MSpecs E prog (callK E ...)`. -/
theorem wpWith_unfold_callK (e : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog e Φ =
      wpStep MSpecs E prog (callK E (fun a => wpWith MSpecs E prog a.1 a.2)) e Φ :=
  greatest_fixpoint_unfold (F := wpPre MSpecs E prog) (x := (e, Φ))

theorem wp_unfold_callK (e : Expr) (Φ : Post GF) :
    wp E prog e Φ = wpStep MagicSpecs.empty E prog (callK E (fun a => wp E prog a.1 a.2)) e Φ :=
  wpWith_unfold_callK e Φ

/-- **`WP-wand-fupd`**: postcondition weakening with fancy update `Φ₁ r ={E}=∗ Φ₂ r`. -/
theorem wpWith_wand_fupd {e : Expr} {Φ₁ Φ₂ : Post GF} :
    ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ wpWith MSpecs E prog e Φ₁ -∗ wpWith MSpecs E prog e Φ₂ := by
  rw [wpWith_unfold_callK e Φ₁, wpWith_unfold_callK e Φ₂]
  exact wpStep_wand_fupd (callK_wand_fupd _) e Φ₁ Φ₂

theorem wp_wand_fupd {e : Expr} {Φ₁ Φ₂ : Post GF} :
    ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ wp E prog e Φ₁ -∗ wp E prog e Φ₂ :=
  wpWith_wand_fupd

/-- **`WP-wand`**: postcondition weakening via a separating magic wand. -/
theorem wpWith_wand {e : Expr} {Φ₁ Φ₂ : Post GF} :
    ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ wpWith MSpecs E prog e Φ₁ -∗ wpWith MSpecs E prog e Φ₂ :=
  cont_wand_of_wand_fupd (fun _ _ _ => wpWith_wand_fupd) e Φ₁ Φ₂

theorem wp_wand {e : Expr} {Φ₁ Φ₂ : Post GF} :
    ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ wp E prog e Φ₁ -∗ wp E prog e Φ₂ :=
  wpWith_wand

/-- Swapped **`WP-wand`** (`wpWith` first, wand second), matching Iris's `wp_wand`. -/
theorem wpWith_wand' {e : Expr} {Φ₁ Φ₂ : Post GF} :
    wpWith MSpecs E prog e Φ₁ ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ wpWith MSpecs E prog e Φ₂ := by
  iintro Hwp Hw
  iapply wpWith_wand $$ Hw Hwp

theorem wp_wand' {e : Expr} {Φ₁ Φ₂ : Post GF} :
    wp E prog e Φ₁ ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ wp E prog e Φ₂ :=
  wpWith_wand'

/-- Swapped **`WP-wand-fupd`** (`wpWith` first, wand second). -/
theorem wpWith_wand_fupd' {e : Expr} {Φ₁ Φ₂ : Post GF} :
    wpWith MSpecs E prog e Φ₁ ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ wpWith MSpecs E prog e Φ₂ := by
  iintro Hwp Hw
  iapply wpWith_wand_fupd $$ Hw Hwp

theorem wp_wand_fupd' {e : Expr} {Φ₁ Φ₂ : Post GF} :
    wp E prog e Φ₁ ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ wp E prog e Φ₂ :=
  wpWith_wand_fupd'

/-- Meta-level postcondition monotonicity of `wpWith`. -/
theorem wpWith_mono {e : Expr} {Φ₁ Φ₂ : Post GF} (h : ∀ r, Φ₁ r ⊢ Φ₂ r) :
    wpWith MSpecs E prog e Φ₁ ⊢ wpWith MSpecs E prog e Φ₂ := by
  iintro Hwp
  iapply wpWith_wand $$ [] Hwp
  iintro %r Hr
  exact h r

theorem wp_mono {e : Expr} {Φ₁ Φ₂ : Post GF} (h : ∀ r, Φ₁ r ⊢ Φ₂ r) :
    wp E prog e Φ₁ ⊢ wp E prog e Φ₂ :=
  wpWith_mono h

/-- Meta-level fancy-update postcondition monotonicity of `wpWith`. -/
theorem wpWith_mono_fupd {e : Expr} {Φ₁ Φ₂ : Post GF} (h : ∀ r, Φ₁ r ⊢ |={E}=> Φ₂ r) :
    wpWith MSpecs E prog e Φ₁ ⊢ wpWith MSpecs E prog e Φ₂ := by
  iintro Hwp
  iapply wpWith_wand_fupd $$ [] Hwp
  iintro %r Hr
  exact h r

theorem wp_mono_fupd {e : Expr} {Φ₁ Φ₂ : Post GF} (h : ∀ r, Φ₁ r ⊢ |={E}=> Φ₂ r) :
    wp E prog e Φ₁ ⊢ wp E prog e Φ₂ :=
  wpWith_mono_fupd h

/-- **`WP-frame-l`**: framing a spatial resource `P` on the left. -/
theorem wpWith_frame_l {P : IProp GF} {e : Expr} {Φ : Post GF} :
    P ∗ wpWith MSpecs E prog e Φ ⊢ wpWith MSpecs E prog e (fun r => iprop(P ∗ Φ r)) := by
  iintro ⟨HP, Hwp⟩
  iapply wpWith_wand $$ [HP] Hwp
  iintro %r HΦ
  iframe HP HΦ

theorem wp_frame_l {P : IProp GF} {e : Expr} {Φ : Post GF} :
    P ∗ wp E prog e Φ ⊢ wp E prog e (fun r => iprop(P ∗ Φ r)) :=
  wpWith_frame_l

/-- **`WP-frame-r`**: framing a spatial resource `P` on the right. -/
theorem wpWith_frame_r {P : IProp GF} {e : Expr} {Φ : Post GF} :
    wpWith MSpecs E prog e Φ ∗ P ⊢ wpWith MSpecs E prog e (fun r => iprop(Φ r ∗ P)) := by
  iintro ⟨Hwp, HP⟩
  iapply wpWith_wand $$ [HP] Hwp
  iintro %r HΦ
  iframe HΦ HP

theorem wp_frame_r {P : IProp GF} {e : Expr} {Φ : Post GF} :
    wp E prog e Φ ∗ P ⊢ wp E prog e (fun r => iprop(Φ r ∗ P)) :=
  wpWith_frame_r

/-- Because `wpWith` satisfies `wpWith_wand_fupd`, the Coyoneda wrapper `callK E` collapses to `wpWith MSpecs E`. -/
theorem callK_wpWith_eq :
    callK (GF := GF) E (fun a => wpWith MSpecs E prog a.1 a.2) = wpWith MSpecs E prog := by
  funext e Φ
  apply BIBase.BiEntails.to_eq
  constructor
  · dsimp only [callK]
    iintro ⟨%Ψ, Hwp, Hw⟩
    iapply wpWith_wand_fupd $$ Hw Hwp
  · dsimp only [callK]
    iintro Hwp
    iexists Φ; iframe Hwp
    iintro %_ Hr
    exact fupd_intro

theorem callK_wp_eq :
    callK (GF := GF) E (fun a => wp E prog a.1 a.2) = wp E prog :=
  callK_wpWith_eq

/-- **Master Fixed-Point Equation**: `wpWith MSpecs E prog` is an exact fixed point of `wpStep MSpecs E prog`. -/
theorem wpWith_eq_wpStep (e : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog e Φ = wpStep MSpecs E prog (wpWith MSpecs E prog) e Φ := by
  rw [wpWith_unfold_callK, callK_wpWith_eq]

theorem wp_eq_wpStep (e : Expr) (Φ : Post GF) :
    wp E prog e Φ = wpStep MagicSpecs.empty E prog (wp E prog) e Φ :=
  wpWith_eq_wpStep e Φ

/-- **Fancy-Update Absorption Before `wpWith`**: `(|={E}=> wpWith MSpecs E prog e Φ) = wpWith MSpecs E prog e Φ`. -/
@[simp] theorem fupd_wpWith (e : Expr) (Φ : Post GF) :
    iprop(|={E}=> wpWith MSpecs E prog e Φ) = wpWith MSpecs E prog e Φ := by
  rw [wpWith_eq_wpStep, fupd_wpStep]

@[simp] theorem fupd_wp (e : Expr) (Φ : Post GF) :
    iprop(|={E}=> wp E prog e Φ) = wp E prog e Φ :=
  fupd_wpWith e Φ

/-- **Fancy-Update Absorption Before `wpArgsWith`**: `(|={E}=> wpArgsWith MSpecs E prog es Φ K) = wpArgsWith MSpecs E prog es Φ K`. -/
@[simp] theorem fupd_wpArgsWith (es : List Expr) (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    iprop(|={E}=> wpArgsWith MSpecs E prog es Φ_panic K_vals) =
      wpArgsWith MSpecs E prog es Φ_panic K_vals :=
  fupd_wpStepArgs es Φ_panic K_vals

@[simp] theorem fupd_wpArgs (es : List Expr) (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    iprop(|={E}=> wpArgs E prog es Φ_panic K_vals) = wpArgs E prog es Φ_panic K_vals :=
  fupd_wpArgsWith es Φ_panic K_vals

/-- **Postcondition Congruence Modulo `|={E}=>`**: if `(|={E}=> Φ₁ r) = (|={E}=> Φ₂ r)` for all `r`,
    then `wpWith MSpecs E prog e Φ₁ = wpWith MSpecs E prog e Φ₂`. -/
theorem wpWith_congr_fupd {e : Expr} {Φ₁ Φ₂ : Post GF}
    (hΦ : ∀ r, iprop(|={E}=> Φ₁ r) = iprop(|={E}=> Φ₂ r)) :
    wpWith MSpecs E prog e Φ₁ = wpWith MSpecs E prog e Φ₂ := by
  apply BIBase.BiEntails.to_eq
  constructor
  · exact wpWith_mono_fupd fun r => by rw [← hΦ r]; exact fupd_intro
  · exact wpWith_mono_fupd fun r => by rw [hΦ r]; exact fupd_intro

theorem wp_congr_fupd {e : Expr} {Φ₁ Φ₂ : Post GF}
    (hΦ : ∀ r, iprop(|={E}=> Φ₁ r) = iprop(|={E}=> Φ₂ r)) :
    wp E prog e Φ₁ = wp E prog e Φ₂ :=
  wpWith_congr_fupd hΦ

/-- **Fancy-Update Absorption in Postcondition**: `wpWith MSpecs E prog e (fun r => |={E}=> Φ r) = wpWith MSpecs E prog e Φ`. -/
@[simp] theorem wpWith_fupd (e : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog e (fun r => iprop(|={E}=> Φ r)) = wpWith MSpecs E prog e Φ :=
  wpWith_congr_fupd fun _ => fupd_idem_eq

@[simp] theorem wp_fupd (e : Expr) (Φ : Post GF) :
    wp E prog e (fun r => iprop(|={E}=> Φ r)) = wp E prog e Φ :=
  wpWith_fupd e Φ

/-- ProofMode `Frame` instance so `iframe` frames directly into `wpWith MSpecs E prog e Φ` (and `wp`, `wpM`). -/
instance frameWpWith {p : Bool} {R : IProp GF} {e : Expr} {Φ Ψ : Post GF}
    [H : ∀ r, FrameInstantiateExistDisabled p R (Φ r) (Ψ r)] :
    Frame p R (wpWith MSpecs E prog e Φ) (wpWith MSpecs E prog e Ψ) where
  frame :=
    wpWith_frame_l.trans (wpWith_mono fun r => (H r).frame_instantiatiate_exist_disabled.frame)

/-- ProofMode `ElimModal` instance so `imod` eliminates `|={E}=> P` directly into `wpWith MSpecs E prog e Φ`. -/
instance (priority := default + 10) elimModalFupdWpWith {p : Bool} {io : InOut}
    {P : IProp GF} {e : Expr} {Φ : Post GF} :
    ElimModal True p io false iprop(|={E}=> P) P
      (wpWith MSpecs E prog e Φ) (wpWith MSpecs E prog e Φ) where
  elim_modal _ := by
    calc
      iprop(□?p (|={E}=> P) ∗ (P -∗ wpWith MSpecs E prog e Φ))
        ⊢ (|={E}=> P) ∗ (P -∗ wpWith MSpecs E prog e Φ) := sep_mono_left intuitionisticallyIf_elim
      _ ⊢ |={E}=> wpWith MSpecs E prog e Φ := fupd_wand_right
      _ ⊢ wpWith MSpecs E prog e Φ := by rw [fupd_wpWith]

/-- ProofMode `ElimModal` instance eliminating basic updates `|==> P` into `wpWith MSpecs E prog e Φ`. -/
instance (priority := default + 10) elimModalBupdWpWith {p : Bool} {io : InOut}
    {P : IProp GF} {e : Expr} {Φ : Post GF} :
    ElimModal True p io false iprop(|==> P) P
      (wpWith MSpecs E prog e Φ) (wpWith MSpecs E prog e Φ) where
  elim_modal _ :=
    (sep_mono_left (intuitionisticallyIf_mono (BIUpdateFUpdate.fupd_of_bupd (E := E)))).trans
      ((elimModalFupdWpWith (MSpecs := MSpecs) (io := io)).elim_modal trivial)

/-- ProofMode `AddModal` instance for `wpWith MSpecs E prog e Φ` (used by `ispecialize` subgoals). -/
instance addModalFupdWpWith {P : IProp GF} {e : Expr} {Φ : Post GF} :
    AddModal iprop(|={E}=> P) P (wpWith MSpecs E prog e Φ) where
  add_modal := by
    refine fupd_wand_right.trans ?_
    rw [fupd_wpWith]

/-- ProofMode `IsExcept0` instance on `wpWith MSpecs E prog e Φ` (strips `◇` / timeless `▷`). -/
instance isExcept0WpWith {e : Expr} {Φ : Post GF} :
    IsExcept0 (wpWith MSpecs E prog e Φ) where
  is_except0 := by
    calc
      iprop(◇ wpWith MSpecs E prog e Φ)
        ⊢ ◇ |={E}=> wpWith MSpecs E prog e Φ := except0_mono fupd_intro
      _ ⊢ |={E}=> wpWith MSpecs E prog e Φ := BIFUpdate.except0
      _ ⊢ wpWith MSpecs E prog e Φ := by rw [fupd_wpWith]

/-- ProofMode `ElimAcc` instance on `wpWith MSpecs E prog e Φ` for opening non-mask-changing accessors. -/
instance elimAccWpWith {X : Type _} (α β : X → IProp GF) (γ : X → Option (IProp GF))
    {e : Expr} {Φ : Post GF} :
    ElimAcc True (fupd E E) (fupd E E) α β γ (wpWith MSpecs E prog e Φ)
      (fun x => wpWith MSpecs E prog e (fun r => iprop(|={E}=> β x ∗ (γ x -∗? Φ r)))) where
  elim_acc := by
    dsimp only [accessor, BIBase.wandM, Option.getD]
    iintro %_ Hinner >⟨%x, Hα, Hclose⟩
    rw [← wpWith_fupd (MSpecs := MSpecs) (E := E) (prog := prog) e Φ]
    iapply wpWith_wand' $$ [Hinner Hα]
    · iapply Hinner $$ Hα
    · iintro %r >⟨Hβ, HΦ⟩
      ispecialize Hclose $$ Hβ
      imod Hclose
      imodintro
      cases γ x with
      | none => iexact HΦ
      | some R => iapply HΦ $$ Hclose

/-- ProofMode `Frame` instance so `iframe` frames directly into `wp` without unfolding `wp` to `wpWith`. -/
instance (priority := default + 20) frameWp {p : Bool} {R : IProp GF} {e : Expr} {Φ Ψ : Post GF}
    [H : ∀ r, FrameInstantiateExistDisabled p R (Φ r) (Ψ r)] :
    Frame p R (wp E prog e Φ) (wp E prog e Ψ) :=
  frameWpWith

/-- ProofMode `ElimModal` instance so `imod` eliminates `|={E}=> P` into `wp` without unfolding `wp`. -/
instance (priority := default + 20) elimModalFupdWp {p : Bool} {io : InOut}
    {P : IProp GF} {e : Expr} {Φ : Post GF} :
    ElimModal True p io false iprop(|={E}=> P) P (wp E prog e Φ) (wp E prog e Φ) :=
  elimModalFupdWpWith

/-- ProofMode `ElimModal` instance eliminating `|==> P` into `wp` without unfolding `wp`. -/
instance (priority := default + 20) elimModalBupdWp {p : Bool} {io : InOut}
    {P : IProp GF} {e : Expr} {Φ : Post GF} :
    ElimModal True p io false iprop(|==> P) P (wp E prog e Φ) (wp E prog e Φ) :=
  elimModalBupdWpWith

/-- ProofMode `AddModal` instance for `wp` without unfolding `wp`. -/
instance (priority := default + 20) addModalFupdWp {P : IProp GF} {e : Expr} {Φ : Post GF} :
    AddModal iprop(|={E}=> P) P (wp E prog e Φ) :=
  addModalFupdWpWith

/-- ProofMode `IsExcept0` instance on `wp` without unfolding `wp`. -/
instance (priority := default + 20) isExcept0Wp {e : Expr} {Φ : Post GF} :
    IsExcept0 (wp E prog e Φ) :=
  isExcept0WpWith

/-- ProofMode `ElimAcc` instance on `wp` without unfolding `wp`. -/
instance (priority := default + 20) elimAccWp {X : Type _} (α β : X → IProp GF)
    (γ : X → Option (IProp GF)) {e : Expr} {Φ : Post GF} :
    ElimAcc True (fupd E E) (fupd E E) α β γ (wp E prog e Φ)
      (fun x => wp E prog e (fun r => iprop(|={E}=> β x ∗ (γ x -∗? Φ r)))) :=
  elimAccWpWith α β γ

/-- ProofMode `Frame` instance for `wpM` without unfolding `wpM`. -/
instance (priority := default + 20) frameWpM [HasMagicSpecs GF] {p : Bool} {R : IProp GF}
    {e : Expr} {Φ Ψ : Post GF} [H : ∀ r, FrameInstantiateExistDisabled p R (Φ r) (Ψ r)] :
    Frame p R (wpM E prog e Φ) (wpM E prog e Ψ) :=
  frameWpWith

/-- ProofMode `ElimModal` instance eliminating `|={E}=> P` into `wpM` without unfolding `wpM`. -/
instance (priority := default + 20) elimModalFupdWpM [HasMagicSpecs GF] {p : Bool} {io : InOut}
    {P : IProp GF} {e : Expr} {Φ : Post GF} :
    ElimModal True p io false iprop(|={E}=> P) P (wpM E prog e Φ) (wpM E prog e Φ) :=
  elimModalFupdWpWith

/-- ProofMode `ElimModal` instance eliminating `|==> P` into `wpM` without unfolding `wpM`. -/
instance (priority := default + 20) elimModalBupdWpM [HasMagicSpecs GF] {p : Bool} {io : InOut}
    {P : IProp GF} {e : Expr} {Φ : Post GF} :
    ElimModal True p io false iprop(|==> P) P (wpM E prog e Φ) (wpM E prog e Φ) :=
  elimModalBupdWpWith

/-- ProofMode `AddModal` instance for `wpM` without unfolding `wpM`. -/
instance (priority := default + 20) addModalFupdWpM [HasMagicSpecs GF] {P : IProp GF}
    {e : Expr} {Φ : Post GF} :
    AddModal iprop(|={E}=> P) P (wpM E prog e Φ) :=
  addModalFupdWpWith

/-- ProofMode `IsExcept0` instance on `wpM` without unfolding `wpM`. -/
instance (priority := default + 20) isExcept0WpM [HasMagicSpecs GF] {e : Expr} {Φ : Post GF} :
    IsExcept0 (wpM E prog e Φ) :=
  isExcept0WpWith

/-- ProofMode `ElimAcc` instance on `wpM` without unfolding `wpM`. -/
instance (priority := default + 20) elimAccWpM [HasMagicSpecs GF] {X : Type _}
    (α β : X → IProp GF) (γ : X → Option (IProp GF)) {e : Expr} {Φ : Post GF} :
    ElimAcc True (fupd E E) (fupd E E) α β γ (wpM E prog e Φ)
      (fun x => wpM E prog e (fun r => iprop(|={E}=> β x ∗ (γ x -∗? Φ r)))) :=
  elimAccWpWith α β γ

mutual
  private theorem wpStep_empty_to_wpStep {k : Cont GF}
      (hk : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
      (e : Expr) (Φ : Post GF) :
      wpStep MagicSpecs.empty E prog k e Φ ⊢ wpStep MSpecs E prog k e Φ := by
    match e with
    | .val _ | .lam _ _ | .panic | .ub | .var _ =>
        simp only [wpStep_val, wpStep_lam, wpStep_panic, wpStep_ub, wpStep_var]; exact .rfl
    | .unop op e₀ =>
        simp only [wpStep_unop]
        exact wpStep_empty_to_wpStep hk e₀ _
    | .binop op e₀ e₁ =>
        simp only [wpStep_binop]
        exact (wpStep_empty_to_wpStep hk e₀ _).trans
          (wpStep_mono_post hk e₀ (bindVal_mono .rfl fun _ => wpStep_empty_to_wpStep hk e₁ _))
    | .pair e₀ e₁ =>
        simp only [wpStep_pair]
        exact (wpStep_empty_to_wpStep hk e₀ _).trans
          (wpStep_mono_post hk e₀ (bindVal_mono .rfl fun _ => wpStep_empty_to_wpStep hk e₁ _))
    | .fst e₀ =>
        simp only [wpStep_fst]; exact wpStep_empty_to_wpStep hk e₀ _
    | .snd e₀ =>
        simp only [wpStep_snd]; exact wpStep_empty_to_wpStep hk e₀ _
    | .inl e₀ =>
        simp only [wpStep_inl]; exact wpStep_empty_to_wpStep hk e₀ _
    | .inr e₀ =>
        simp only [wpStep_inr]; exact wpStep_empty_to_wpStep hk e₀ _
    | .matchSum e₀ x₀ e_inl x₁ e_inr =>
        simp only [wpStep_matchSum]
        refine (wpStep_empty_to_wpStep hk e₀ _).trans
          (wpStep_mono_post hk e₀ (bindVal_mono .rfl fun v => ?_))
        cases v with
        | inl v₀ => exact wpStep_empty_to_wpStep hk (e_inl.subst x₀ v₀) Φ
        | inr v₁ => exact wpStep_empty_to_wpStep hk (e_inr.subst x₁ v₁) Φ
        | _ => exact .rfl
    | .ite ec et ee =>
        simp only [wpStep_ite]
        refine (wpStep_empty_to_wpStep hk ec _).trans
          (wpStep_mono_post hk ec (bindVal_mono .rfl fun v => ?_))
        cases v with
        | lit l =>
          cases l with
          | bool b =>
            cases b with
            | true => exact wpStep_empty_to_wpStep hk et Φ
            | false => exact wpStep_empty_to_wpStep hk ee Φ
          | _ => exact .rfl
        | _ => exact .rfl
    | .letIn x e₁ e₂ =>
        simp only [wpStep_letIn]
        exact (wpStep_empty_to_wpStep hk e₁ _).trans
          (wpStep_mono_post hk e₁
            (bindVal_mono .rfl fun v₁ => wpStep_empty_to_wpStep hk (e₂.subst x v₁) Φ))
    | .app ef ea =>
        simp only [wpStep_app]
        exact (wpStep_empty_to_wpStep hk ef _).trans
          (wpStep_mono_post hk ef (bindVal_mono .rfl fun _ => wpStep_empty_to_wpStep hk ea _))
    | .call fn args =>
        simp only [wpStep_call]
        exact wpStepArgs_empty_to_wpStepArgs hk args _ _
    | .magic op retTy args =>
        simp only [wpStep_magic]
        refine (wpStepArgs_empty_to_wpStepArgs hk args _ _).trans
          (wpStepArgs_mono_post hk args .rfl fun vs => fupd_mono ?_)
        dsimp only [MagicSpecs.empty]
        exact (fupd_mono (pure_elim False .rfl nofun)).trans (MSpecs.fupd_absorb op retTy E vs Φ)
    | .loop e_init x_acc e_body =>
        simp only [wpStep_loop]
        exact (wpStep_empty_to_wpStep hk e_init _).trans
          (wpStep_mono_post hk e_init
            (bindVal_mono .rfl fun v_init => wpStep_empty_to_wpStep hk (e_body.subst x_acc v_init) _))
  termination_by synSize e
  decreasing_by
    all_goals
      simp_wf
      try simp only [synSize_subst]
      simp only [synSize]
      omega

  private theorem wpStepArgs_empty_to_wpStepArgs {k : Cont GF}
      (hk : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r -∗ Φ₂ r) -∗ k e Φ₁ -∗ k e Φ₂)
      (es : List Expr) (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
      wpStepArgs MagicSpecs.empty E prog k es Φ_panic K_vals ⊢
        wpStepArgs MSpecs E prog k es Φ_panic K_vals := by
    match es with
    | [] => simp only [wpStepArgs_nil]; exact .rfl
    | e :: rest =>
        simp only [wpStepArgs_cons]
        exact (wpStep_empty_to_wpStep hk e _).trans
          (wpStep_mono_post hk e
            (bindVal_mono .rfl fun _ => wpStepArgs_empty_to_wpStepArgs hk rest _ _))
  termination_by synSizeList es
  decreasing_by
    all_goals simp_wf; simp only [synSizeList]; omega
end

/-- Lifting a magic-free specification (`wp`) to any `MagicSpecs` table (`wpWith MSpecs`). -/
theorem wp_to_wpWith {e : Expr} {Φ : Post GF} :
    wp E prog e Φ ⊢ wpWith MSpecs E prog e Φ := by
  dsimp only [wp, wpWith]
  iintro Hwp
  iapply (greatest_fixpoint_strong_mono (wpPre MagicSpecs.empty E prog) (wpPre MSpecs E prog))
    $$ [] %(e, Φ) Hwp
  iintro !> %X %a Hpre
  rcases a with ⟨e', Φ'⟩
  dsimp only [wpPre]
  exact wpStep_empty_to_wpStep (callK_wand X) e' Φ'

end SameMask

section MaskMono

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : MagicSpecs GF} {prog : Prog}

/-- **Mask Monotonicity of `wpWith`**: if `E₁ ⊆ E₂`, then `wpWith MSpecs E₁ prog e Φ ⊢ wpWith MSpecs E₂ prog e Φ`. -/
theorem wpWith_mask_mono {E₁ E₂ : CoPset} {e : Expr} {Φ : Post GF} (hE : E₁ ⊆ E₂) :
    wpWith MSpecs E₁ prog e Φ ⊢ wpWith MSpecs E₂ prog e Φ := by
  dsimp only [wpWith]
  iintro Hwp
  iapply (greatest_fixpoint_strong_mono (wpPre MSpecs E₁ prog) (wpPre MSpecs E₂ prog)) $$ [] %(e, Φ) Hwp
  iintro !> %X %a Hpre
  rcases a with ⟨e', Φ'⟩
  dsimp only [wpPre]
  iapply (wpStep_mask_mono hE (callK_wand_fupd X) e' Φ') $$ [] Hpre
  iintro !> %e'' %Ψ Hk
  exact callK_mask_mono hE X e'' Ψ

theorem wp_mask_mono {E₁ E₂ : CoPset} {e : Expr} {Φ : Post GF} (hE : E₁ ⊆ E₂) :
    wp E₁ prog e Φ ⊢ wp E₂ prog e Φ :=
  wpWith_mask_mono hE

/-- Lift a specification `⊢ wpWith MSpecs E₁ prog e Ψ` to mask `E₂` when `E₁ ⊆ E₂`. -/
theorem wpWith_spec_mask_mono {E₁ E₂ : CoPset} {e : Expr} {Ψ : Post GF}
    (hE : E₁ ⊆ E₂) (h : ⊢ wpWith MSpecs E₁ prog e Ψ) : ⊢ wpWith MSpecs E₂ prog e Ψ :=
  h.trans (wpWith_mask_mono hE)

theorem wp_spec_mask_mono {E₁ E₂ : CoPset} {e : Expr} {Ψ : Post GF}
    (hE : E₁ ⊆ E₂) (h : ⊢ wp E₁ prog e Ψ) : ⊢ wp E₂ prog e Ψ :=
  wpWith_spec_mask_mono hE h

end MaskMono

end StructuralRules

/-! ## 5. Exact Syntactic Unfolding Equations for Every `HLLC.Expr` Constructor -/

section WpUnfold

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : MagicSpecs GF}
  {E : CoPset} {prog : Prog}

@[simp] theorem wpWith_val (v : Val) (Φ : Post GF) :
    wpWith MSpecs E prog (.val v) Φ = iprop(|={E}=> Φ (.val v)) := by
  rw [wpWith_eq_wpStep, wpStep_val]

@[simp] theorem wp_val (v : Val) (Φ : Post GF) :
    wp E prog (.val v) Φ = iprop(|={E}=> Φ (.val v)) :=
  wpWith_val v Φ

@[simp] theorem wpWith_lam (x : Var) (body : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (.lam x body) Φ = iprop(|={E}=> Φ (.val (.lam x body))) := by
  rw [wpWith_eq_wpStep, wpStep_lam]

@[simp] theorem wp_lam (x : Var) (body : Expr) (Φ : Post GF) :
    wp E prog (.lam x body) Φ = iprop(|={E}=> Φ (.val (.lam x body))) :=
  wpWith_lam x body Φ

@[simp] theorem wpWith_panic (Φ : Post GF) :
    wpWith MSpecs E prog .panic Φ = iprop(|={E}=> Φ .panic) := by
  rw [wpWith_eq_wpStep, wpStep_panic]

@[simp] theorem wp_panic (Φ : Post GF) :
    wp E prog .panic Φ = iprop(|={E}=> Φ .panic) :=
  wpWith_panic Φ

@[simp] theorem wpWith_ub (Φ : Post GF) :
    wpWith MSpecs E prog .ub Φ = iprop(|={E}=> False) := by
  rw [wpWith_eq_wpStep, wpStep_ub]

@[simp] theorem wp_ub (Φ : Post GF) :
    wp E prog .ub Φ = iprop(|={E}=> False) :=
  wpWith_ub Φ

@[simp] theorem wpWith_var (x : Var) (Φ : Post GF) :
    wpWith MSpecs E prog (.var x) Φ = iprop(|={E}=> False) := by
  rw [wpWith_eq_wpStep, wpStep_var]

@[simp] theorem wp_var (x : Var) (Φ : Post GF) :
    wp E prog (.var x) Φ = iprop(|={E}=> False) :=
  wpWith_var x Φ

theorem wpWith_unop (op : UnOp) (e₀ : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (.unop op e₀) Φ =
      wpWith MSpecs E prog e₀ (bindVal Φ fun v =>
        match evalUnOp op v with
        | some v' => iprop(|={E}=> Φ (.val v'))
        | none => iprop(|={E}=> False)) := by
  rw [wpWith_eq_wpStep, wpStep_unop, ← wpWith_eq_wpStep]

theorem wp_unop (op : UnOp) (e₀ : Expr) (Φ : Post GF) :
    wp E prog (.unop op e₀) Φ =
      wp E prog e₀ (bindVal Φ fun v =>
        match evalUnOp op v with
        | some v' => iprop(|={E}=> Φ (.val v'))
        | none => iprop(|={E}=> False)) :=
  wpWith_unop op e₀ Φ

@[simp] theorem wpWith_unop_val {op : UnOp} {v v' : Val} (hop : evalUnOp op v = some v')
    (Φ : Post GF) :
    wpWith MSpecs E prog (.unop op (.val v)) Φ = iprop(|={E}=> Φ (.val v')) := by
  simp [wpWith_unop, hop, fupd_idem_eq]

@[simp] theorem wp_unop_val {op : UnOp} {v v' : Val} (hop : evalUnOp op v = some v')
    (Φ : Post GF) :
    wp E prog (.unop op (.val v)) Φ = iprop(|={E}=> Φ (.val v')) :=
  wpWith_unop_val hop Φ

theorem wpWith_binop (op : BinOp) (e₀ e₁ : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (.binop op e₀ e₁) Φ =
      wpWith MSpecs E prog e₀ (bindVal Φ fun v₀ =>
        wpWith MSpecs E prog e₁ (bindVal Φ fun v₁ =>
          match evalBinOp op v₀ v₁ with
          | some v' => iprop(|={E}=> Φ (.val v'))
          | none => iprop(|={E}=> False))) := by
  rw [wpWith_eq_wpStep, wpStep_binop, ← wpWith_eq_wpStep]
  congr 1; funext r₀; cases r₀ with
  | panic => rfl
  | val v₀ => simp only [bindVal_val, ← wpWith_eq_wpStep]

theorem wp_binop (op : BinOp) (e₀ e₁ : Expr) (Φ : Post GF) :
    wp E prog (.binop op e₀ e₁) Φ =
      wp E prog e₀ (bindVal Φ fun v₀ =>
        wp E prog e₁ (bindVal Φ fun v₁ =>
          match evalBinOp op v₀ v₁ with
          | some v' => iprop(|={E}=> Φ (.val v'))
          | none => iprop(|={E}=> False))) :=
  wpWith_binop op e₀ e₁ Φ

@[simp] theorem wpWith_binop_val {op : BinOp} {v₀ v₁ v' : Val}
    (hop : evalBinOp op v₀ v₁ = some v') (Φ : Post GF) :
    wpWith MSpecs E prog (.binop op (.val v₀) (.val v₁)) Φ = iprop(|={E}=> Φ (.val v')) := by
  simp [wpWith_binop, hop, fupd_idem_eq]

@[simp] theorem wp_binop_val {op : BinOp} {v₀ v₁ v' : Val}
    (hop : evalBinOp op v₀ v₁ = some v') (Φ : Post GF) :
    wp E prog (.binop op (.val v₀) (.val v₁)) Φ = iprop(|={E}=> Φ (.val v')) :=
  wpWith_binop_val hop Φ

theorem wpWith_pair (e₀ e₁ : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (.pair e₀ e₁) Φ =
      wpWith MSpecs E prog e₀ (bindVal Φ fun v₀ =>
        wpWith MSpecs E prog e₁ (bindVal Φ fun v₁ =>
          iprop(|={E}=> Φ (.val (.pair v₀ v₁))))) := by
  rw [wpWith_eq_wpStep, wpStep_pair, ← wpWith_eq_wpStep]
  congr 1; funext r₀; cases r₀ with
  | panic => rfl
  | val v₀ => simp only [bindVal_val, ← wpWith_eq_wpStep]

theorem wp_pair (e₀ e₁ : Expr) (Φ : Post GF) :
    wp E prog (.pair e₀ e₁) Φ =
      wp E prog e₀ (bindVal Φ fun v₀ =>
        wp E prog e₁ (bindVal Φ fun v₁ =>
          iprop(|={E}=> Φ (.val (.pair v₀ v₁))))) :=
  wpWith_pair e₀ e₁ Φ

@[simp] theorem wpWith_pair_val (v₀ v₁ : Val) (Φ : Post GF) :
    wpWith MSpecs E prog (.pair (.val v₀) (.val v₁)) Φ = iprop(|={E}=> Φ (.val (.pair v₀ v₁))) := by
  simp [wpWith_pair, fupd_idem_eq]

@[simp] theorem wp_pair_val (v₀ v₁ : Val) (Φ : Post GF) :
    wp E prog (.pair (.val v₀) (.val v₁)) Φ = iprop(|={E}=> Φ (.val (.pair v₀ v₁))) :=
  wpWith_pair_val v₀ v₁ Φ

theorem wpWith_fst (e₀ : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (.fst e₀) Φ =
      wpWith MSpecs E prog e₀ (bindVal Φ fun v =>
        match v with
        | .pair v₀ _ => iprop(|={E}=> Φ (.val v₀))
        | _ => iprop(|={E}=> False)) := by
  rw [wpWith_eq_wpStep, wpStep_fst, ← wpWith_eq_wpStep]

theorem wp_fst (e₀ : Expr) (Φ : Post GF) :
    wp E prog (.fst e₀) Φ =
      wp E prog e₀ (bindVal Φ fun v =>
        match v with
        | .pair v₀ _ => iprop(|={E}=> Φ (.val v₀))
        | _ => iprop(|={E}=> False)) :=
  wpWith_fst e₀ Φ

@[simp] theorem wpWith_fst_val (v₀ v₁ : Val) (Φ : Post GF) :
    wpWith MSpecs E prog (.fst (.val (.pair v₀ v₁))) Φ = iprop(|={E}=> Φ (.val v₀)) := by
  simp [wpWith_fst, fupd_idem_eq]

@[simp] theorem wp_fst_val (v₀ v₁ : Val) (Φ : Post GF) :
    wp E prog (.fst (.val (.pair v₀ v₁))) Φ = iprop(|={E}=> Φ (.val v₀)) :=
  wpWith_fst_val v₀ v₁ Φ

theorem wpWith_snd (e₀ : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (.snd e₀) Φ =
      wpWith MSpecs E prog e₀ (bindVal Φ fun v =>
        match v with
        | .pair _ v₁ => iprop(|={E}=> Φ (.val v₁))
        | _ => iprop(|={E}=> False)) := by
  rw [wpWith_eq_wpStep, wpStep_snd, ← wpWith_eq_wpStep]

theorem wp_snd (e₀ : Expr) (Φ : Post GF) :
    wp E prog (.snd e₀) Φ =
      wp E prog e₀ (bindVal Φ fun v =>
        match v with
        | .pair _ v₁ => iprop(|={E}=> Φ (.val v₁))
        | _ => iprop(|={E}=> False)) :=
  wpWith_snd e₀ Φ

@[simp] theorem wpWith_snd_val (v₀ v₁ : Val) (Φ : Post GF) :
    wpWith MSpecs E prog (.snd (.val (.pair v₀ v₁))) Φ = iprop(|={E}=> Φ (.val v₁)) := by
  simp [wpWith_snd, fupd_idem_eq]

@[simp] theorem wp_snd_val (v₀ v₁ : Val) (Φ : Post GF) :
    wp E prog (.snd (.val (.pair v₀ v₁))) Φ = iprop(|={E}=> Φ (.val v₁)) :=
  wpWith_snd_val v₀ v₁ Φ

theorem wpWith_inl (e₀ : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (.inl e₀) Φ =
      wpWith MSpecs E prog e₀ (bindVal Φ fun v => iprop(|={E}=> Φ (.val (.inl v)))) := by
  rw [wpWith_eq_wpStep, wpStep_inl, ← wpWith_eq_wpStep]

theorem wp_inl (e₀ : Expr) (Φ : Post GF) :
    wp E prog (.inl e₀) Φ =
      wp E prog e₀ (bindVal Φ fun v => iprop(|={E}=> Φ (.val (.inl v)))) :=
  wpWith_inl e₀ Φ

@[simp] theorem wpWith_inl_val (v : Val) (Φ : Post GF) :
    wpWith MSpecs E prog (.inl (.val v)) Φ = iprop(|={E}=> Φ (.val (.inl v))) := by
  simp [wpWith_inl, fupd_idem_eq]

@[simp] theorem wp_inl_val (v : Val) (Φ : Post GF) :
    wp E prog (.inl (.val v)) Φ = iprop(|={E}=> Φ (.val (.inl v))) :=
  wpWith_inl_val v Φ

theorem wpWith_inr (e₀ : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (.inr e₀) Φ =
      wpWith MSpecs E prog e₀ (bindVal Φ fun v => iprop(|={E}=> Φ (.val (.inr v)))) := by
  rw [wpWith_eq_wpStep, wpStep_inr, ← wpWith_eq_wpStep]

theorem wp_inr (e₀ : Expr) (Φ : Post GF) :
    wp E prog (.inr e₀) Φ =
      wp E prog e₀ (bindVal Φ fun v => iprop(|={E}=> Φ (.val (.inr v)))) :=
  wpWith_inr e₀ Φ

@[simp] theorem wpWith_inr_val (v : Val) (Φ : Post GF) :
    wpWith MSpecs E prog (.inr (.val v)) Φ = iprop(|={E}=> Φ (.val (.inr v))) := by
  simp [wpWith_inr, fupd_idem_eq]

@[simp] theorem wp_inr_val (v : Val) (Φ : Post GF) :
    wp E prog (.inr (.val v)) Φ = iprop(|={E}=> Φ (.val (.inr v))) :=
  wpWith_inr_val v Φ

theorem wpWith_matchSum (e₀ : Expr) (x₀ : Var) (e_inl : Expr) (x₁ : Var) (e_inr : Expr)
    (Φ : Post GF) :
    wpWith MSpecs E prog (.matchSum e₀ x₀ e_inl x₁ e_inr) Φ =
      wpWith MSpecs E prog e₀ (bindVal Φ fun v =>
        match v with
        | .inl v₀ => wpWith MSpecs E prog (e_inl.subst x₀ v₀) Φ
        | .inr v₁ => wpWith MSpecs E prog (e_inr.subst x₁ v₁) Φ
        | _ => iprop(|={E}=> False)) := by
  rw [wpWith_eq_wpStep, wpStep_matchSum, ← wpWith_eq_wpStep]
  congr 1; funext r; cases r with
  | panic => rfl
  | val v => cases v <;> simp only [bindVal_val, ← wpWith_eq_wpStep]

theorem wp_matchSum (e₀ : Expr) (x₀ : Var) (e_inl : Expr) (x₁ : Var) (e_inr : Expr)
    (Φ : Post GF) :
    wp E prog (.matchSum e₀ x₀ e_inl x₁ e_inr) Φ =
      wp E prog e₀ (bindVal Φ fun v =>
        match v with
        | .inl v₀ => wp E prog (e_inl.subst x₀ v₀) Φ
        | .inr v₁ => wp E prog (e_inr.subst x₁ v₁) Φ
        | _ => iprop(|={E}=> False)) :=
  wpWith_matchSum e₀ x₀ e_inl x₁ e_inr Φ

@[simp] theorem wpWith_matchSum_inl (v₀ : Val) (x₀ : Var) (e_inl : Expr) (x₁ : Var) (e_inr : Expr)
    (Φ : Post GF) :
    wpWith MSpecs E prog (.matchSum (.val (.inl v₀)) x₀ e_inl x₁ e_inr) Φ =
      wpWith MSpecs E prog (e_inl.subst x₀ v₀) Φ := by
  simp [wpWith_matchSum]

@[simp] theorem wp_matchSum_inl (v₀ : Val) (x₀ : Var) (e_inl : Expr) (x₁ : Var) (e_inr : Expr)
    (Φ : Post GF) :
    wp E prog (.matchSum (.val (.inl v₀)) x₀ e_inl x₁ e_inr) Φ =
      wp E prog (e_inl.subst x₀ v₀) Φ :=
  wpWith_matchSum_inl v₀ x₀ e_inl x₁ e_inr Φ

@[simp] theorem wpWith_matchSum_inr (v₁ : Val) (x₀ : Var) (e_inl : Expr) (x₁ : Var) (e_inr : Expr)
    (Φ : Post GF) :
    wpWith MSpecs E prog (.matchSum (.val (.inr v₁)) x₀ e_inl x₁ e_inr) Φ =
      wpWith MSpecs E prog (e_inr.subst x₁ v₁) Φ := by
  simp [wpWith_matchSum]

@[simp] theorem wp_matchSum_inr (v₁ : Val) (x₀ : Var) (e_inl : Expr) (x₁ : Var) (e_inr : Expr)
    (Φ : Post GF) :
    wp E prog (.matchSum (.val (.inr v₁)) x₀ e_inl x₁ e_inr) Φ =
      wp E prog (e_inr.subst x₁ v₁) Φ :=
  wpWith_matchSum_inr v₁ x₀ e_inl x₁ e_inr Φ

theorem wpWith_ite (ec et ee : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (.ite ec et ee) Φ =
      wpWith MSpecs E prog ec (bindVal Φ fun v =>
        match v with
        | .lit (.bool Bool.true) => wpWith MSpecs E prog et Φ
        | .lit (.bool Bool.false) => wpWith MSpecs E prog ee Φ
        | _ => iprop(|={E}=> False)) := by
  rw [wpWith_eq_wpStep, wpStep_ite, ← wpWith_eq_wpStep]
  congr 1; funext r; cases r with
  | panic => rfl
  | val v =>
    cases v with
    | lit l =>
      cases l with
      | bool b => cases b <;> simp only [bindVal_val, ← wpWith_eq_wpStep]
      | _ => rfl
    | _ => rfl

theorem wp_ite (ec et ee : Expr) (Φ : Post GF) :
    wp E prog (.ite ec et ee) Φ =
      wp E prog ec (bindVal Φ fun v =>
        match v with
        | .lit (.bool Bool.true) => wp E prog et Φ
        | .lit (.bool Bool.false) => wp E prog ee Φ
        | _ => iprop(|={E}=> False)) :=
  wpWith_ite ec et ee Φ

@[simp] theorem wpWith_ite_true (et ee : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (.ite (.bool Bool.true) et ee) Φ = wpWith MSpecs E prog et Φ := by
  simp [wpWith_ite]

@[simp] theorem wp_ite_true (et ee : Expr) (Φ : Post GF) :
    wp E prog (.ite (.bool Bool.true) et ee) Φ = wp E prog et Φ :=
  wpWith_ite_true et ee Φ

@[simp] theorem wpWith_ite_false (et ee : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (.ite (.bool Bool.false) et ee) Φ = wpWith MSpecs E prog ee Φ := by
  simp [wpWith_ite]

@[simp] theorem wp_ite_false (et ee : Expr) (Φ : Post GF) :
    wp E prog (.ite (.bool Bool.false) et ee) Φ = wp E prog ee Φ :=
  wpWith_ite_false et ee Φ

theorem wpWith_letIn (x : Var) (e₁ e₂ : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (.letIn x e₁ e₂) Φ =
      wpWith MSpecs E prog e₁ (bindVal Φ fun v₁ =>
        wpWith MSpecs E prog (e₂.subst x v₁) Φ) := by
  rw [wpWith_eq_wpStep, wpStep_letIn, ← wpWith_eq_wpStep]
  congr 1; funext r₁; cases r₁ with
  | panic => rfl
  | val v₁ => simp only [bindVal_val, ← wpWith_eq_wpStep]

theorem wp_letIn (x : Var) (e₁ e₂ : Expr) (Φ : Post GF) :
    wp E prog (.letIn x e₁ e₂) Φ =
      wp E prog e₁ (bindVal Φ fun v₁ =>
        wp E prog (e₂.subst x v₁) Φ) :=
  wpWith_letIn x e₁ e₂ Φ

@[simp] theorem wpWith_letIn_val (x : Var) (v₁ : Val) (e₂ : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (.letIn x (.val v₁) e₂) Φ = wpWith MSpecs E prog (e₂.subst x v₁) Φ := by
  simp [wpWith_letIn]

@[simp] theorem wp_letIn_val (x : Var) (v₁ : Val) (e₂ : Expr) (Φ : Post GF) :
    wp E prog (.letIn x (.val v₁) e₂) Φ = wp E prog (e₂.subst x v₁) Φ :=
  wpWith_letIn_val x v₁ e₂ Φ

theorem wpWith_seq (e₁ e₂ : Expr) (he₂ : e₂.hasVar "_" = Bool.false) (Φ : Post GF) :
    wpWith MSpecs E prog (.seq e₁ e₂) Φ =
      wpWith MSpecs E prog e₁ (bindVal Φ fun _ => wpWith MSpecs E prog e₂ Φ) := by
  have hsub : ∀ v : Val, e₂.subst "_" v = e₂ := fun v =>
    subst_of_hasVar_false "_" v e₂ he₂
  simp [Expr.seq, wpWith_letIn, hsub]

theorem wp_seq (e₁ e₂ : Expr) (he₂ : e₂.hasVar "_" = Bool.false) (Φ : Post GF) :
    wp E prog (.seq e₁ e₂) Φ =
      wp E prog e₁ (bindVal Φ fun _ => wp E prog e₂ Φ) :=
  wpWith_seq e₁ e₂ he₂ Φ

@[simp] theorem wpWith_assert_true (Φ : Post GF) :
    wpWith MSpecs E prog (.assert_ (.bool Bool.true)) Φ = iprop(|={E}=> Φ .unit) := by
  simp [Expr.assert_]

@[simp] theorem wp_assert_true (Φ : Post GF) :
    wp E prog (.assert_ (.bool Bool.true)) Φ = iprop(|={E}=> Φ .unit) :=
  wpWith_assert_true Φ

@[simp] theorem wpWith_assert_false (Φ : Post GF) :
    wpWith MSpecs E prog (.assert_ (.bool Bool.false)) Φ = iprop(|={E}=> Φ .panic) := by
  simp [Expr.assert_]

@[simp] theorem wp_assert_false (Φ : Post GF) :
    wp E prog (.assert_ (.bool Bool.false)) Φ = iprop(|={E}=> Φ .panic) :=
  wpWith_assert_false Φ

theorem wpWith_app (ef ea : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (.app ef ea) Φ =
      wpWith MSpecs E prog ef (bindVal Φ fun vf =>
        wpWith MSpecs E prog ea (bindVal Φ fun va =>
          match vf with
          | .lam x body => wpWith MSpecs E prog (body.subst x va) Φ
          | _ => iprop(|={E}=> False))) := by
  rw [wpWith_eq_wpStep, wpStep_app, ← wpWith_eq_wpStep]
  congr 1; funext rf; cases rf with
  | panic => rfl
  | val vf =>
    simp only [bindVal_val, ← wpWith_eq_wpStep]
    congr 1; funext ra; cases ra with
    | panic => rfl
    | val va => cases vf <;> simp only [bindVal_val, fupd_wpWith]

theorem wp_app (ef ea : Expr) (Φ : Post GF) :
    wp E prog (.app ef ea) Φ =
      wp E prog ef (bindVal Φ fun vf =>
        wp E prog ea (bindVal Φ fun va =>
          match vf with
          | .lam x body => wp E prog (body.subst x va) Φ
          | _ => iprop(|={E}=> False))) :=
  wpWith_app ef ea Φ

@[simp] theorem wpWith_app_val (x : Var) (body : Expr) (va : Val) (Φ : Post GF) :
    wpWith MSpecs E prog (.app (.val (.lam x body)) (.val va)) Φ =
      wpWith MSpecs E prog (body.subst x va) Φ := by
  simp [wpWith_app]

@[simp] theorem wp_app_val (x : Var) (body : Expr) (va : Val) (Φ : Post GF) :
    wp E prog (.app (.val (.lam x body)) (.val va)) Φ =
      wp E prog (body.subst x va) Φ :=
  wpWith_app_val x body va Φ

@[simp] theorem wpArgsWith_nil (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    wpArgsWith MSpecs E prog [] Φ_panic K_vals = iprop(|={E}=> K_vals []) := by
  simp [wpArgsWith]

@[simp] theorem wpArgs_nil (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    wpArgs E prog [] Φ_panic K_vals = iprop(|={E}=> K_vals []) :=
  wpArgsWith_nil Φ_panic K_vals

@[simp] theorem wpArgsWith_cons (e : Expr) (rest : List Expr)
    (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    wpArgsWith MSpecs E prog (e :: rest) Φ_panic K_vals =
      wpWith MSpecs E prog e (bindVal Φ_panic fun v =>
        wpArgsWith MSpecs E prog rest Φ_panic fun vs => K_vals (v :: vs)) := by
  dsimp only [wpArgsWith]
  rw [wpStepArgs_cons, ← wpWith_eq_wpStep]

@[simp] theorem wpArgs_cons (e : Expr) (rest : List Expr)
    (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    wpArgs E prog (e :: rest) Φ_panic K_vals =
      wp E prog e (bindVal Φ_panic fun v =>
        wpArgs E prog rest Φ_panic fun vs => K_vals (v :: vs)) :=
  wpArgsWith_cons e rest Φ_panic K_vals

@[simp] theorem wpArgsWith_valExprs (vs : List Val)
    (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    wpArgsWith MSpecs E prog (EctxItem.valExprs vs) Φ_panic K_vals = iprop(|={E}=> K_vals vs) := by
  simp [wpArgsWith]

@[simp] theorem wpArgs_valExprs (vs : List Val)
    (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    wpArgs E prog (EctxItem.valExprs vs) Φ_panic K_vals = iprop(|={E}=> K_vals vs) :=
  wpArgsWith_valExprs vs Φ_panic K_vals

theorem wpArgsWith_append (es₁ es₂ : List Expr)
    (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    wpArgsWith MSpecs E prog (es₁ ++ es₂) Φ_panic K_vals =
      wpArgsWith MSpecs E prog es₁ Φ_panic (fun vs₁ =>
        wpArgsWith MSpecs E prog es₂ Φ_panic (fun vs₂ => K_vals (vs₁ ++ vs₂))) := by
  induction es₁ generalizing K_vals with
  | nil =>
      simp only [List.nil_append, wpArgsWith_nil, fupd_wpArgsWith]
  | cons e rest ih =>
      simp only [List.cons_append, wpArgsWith_cons]
      congr 1; funext r; cases r with
      | panic => rfl
      | val v => simp only [bindVal_val, ih]

theorem wpArgs_append (es₁ es₂ : List Expr)
    (Φ_panic : Post GF) (K_vals : List Val → IProp GF) :
    wpArgs E prog (es₁ ++ es₂) Φ_panic K_vals =
      wpArgs E prog es₁ Φ_panic (fun vs₁ =>
        wpArgs E prog es₂ Φ_panic (fun vs₂ => K_vals (vs₁ ++ vs₂))) :=
  wpArgsWith_append es₁ es₂ Φ_panic K_vals

theorem wpWith_call (fn : FunName) (args : List Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (.call fn args) Φ =
      wpArgsWith MSpecs E prog args Φ (fun vs =>
        match prog.findFun? fn with
        | some fd =>
            if fd.params.length = vs.length then
              wpWith MSpecs E prog (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Φ
            else
              iprop(|={E}=> False)
        | none => iprop(|={E}=> False)) := by
  rw [wpWith_eq_wpStep, wpStep_call]
  dsimp only [wpArgsWith]
  congr 1; funext vs
  cases prog.findFun? fn with
  | none => rfl
  | some fd => by_cases hlen : fd.params.length = vs.length <;> simp only [hlen, ↓reduceIte, fupd_wpWith]

theorem wp_call (fn : FunName) (args : List Expr) (Φ : Post GF) :
    wp E prog (.call fn args) Φ =
      wpArgs E prog args Φ (fun vs =>
        match prog.findFun? fn with
        | some fd =>
            if fd.params.length = vs.length then
              wp E prog (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Φ
            else
              iprop(|={E}=> False)
        | none => iprop(|={E}=> False)) :=
  wpWith_call fn args Φ

theorem wpWith_call_vals {fn : FunName} {fd : FunDecl} {vs : List Val}
    (hfind : prog.findFun? fn = some fd) (hlen : fd.params.length = vs.length) (Φ : Post GF) :
    wpWith MSpecs E prog (.call fn (EctxItem.valExprs vs)) Φ =
      wpWith MSpecs E prog (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Φ := by
  simp [wpWith_call, hfind, hlen]

theorem wp_call_vals {fn : FunName} {fd : FunDecl} {vs : List Val}
    (hfind : prog.findFun? fn = some fd) (hlen : fd.params.length = vs.length) (Φ : Post GF) :
    wp E prog (.call fn (EctxItem.valExprs vs)) Φ =
      wp E prog (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Φ :=
  wpWith_call_vals hfind hlen Φ

/-- Unfolding `wpWith` on `.magic op retTy args`: evaluate arguments left-to-right, then apply
    `MSpecs.run op retTy E vs Φ`. -/
theorem wpWith_magic (op : MagicName) (retTy : Ty) (args : List Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (.magic op retTy args) Φ =
      wpArgsWith MSpecs E prog args Φ (fun vs => iprop(|={E}=> MSpecs.run op retTy E vs Φ)) := by
  rw [wpWith_eq_wpStep, wpStep_magic]
  rfl

/-- Unfolding `wpWith` on `.magic op retTy (valExprs vs)`: directly `MSpecs.run op retTy E vs Φ`. -/
@[simp] theorem wpWith_magic_valExprs (op : MagicName) (retTy : Ty) (vs : List Val) (Φ : Post GF) :
    wpWith MSpecs E prog (.magic op retTy (EctxItem.valExprs vs)) Φ =
      MSpecs.run op retTy E vs Φ := by
  rw [wpWith_magic, wpArgsWith_valExprs, fupd_idem_eq, MSpecs.fupd_absorb_eq]

/-- Exact unfolding of a `MagicSpecs.ofHoareTable` magic primitive on evaluated arguments. -/
theorem wpWith_magic_hoare_eq {tbl : MagicName → Option (HoareMagicSpec GF)}
    {op : MagicName} {retTy : Ty} {s : HoareMagicSpec GF}
    (hfind : tbl op = some s) (vs : List Val) (Φ : Post GF) :
    wpWith (MagicSpecs.ofHoareTable tbl) E prog (.magic op retTy (EctxItem.valExprs vs)) Φ =
      iprop(|={E}=> ∃ i : s.Idx, s.Pre i retTy vs ∗ (∀ r, s.Post i retTy vs r ={E}=∗ Φ r)) := by
  rw [wpWith_magic_valExprs]
  dsimp only [MagicSpecs.ofHoareTable]
  rw [hfind]

/-- Hoare-triple introduction rule for a `MagicSpecs.ofHoareTable` magic primitive. -/
theorem wpWith_magic_hoare {tbl : MagicName → Option (HoareMagicSpec GF)}
    {op : MagicName} {retTy : Ty} {s : HoareMagicSpec GF}
    (hfind : tbl op = some s) (vs : List Val) (i : s.Idx) (Φ : Post GF) :
    s.Pre i retTy vs ∗ (∀ r, s.Post i retTy vs r ={E}=∗ Φ r) ⊢
      wpWith (MagicSpecs.ofHoareTable tbl) E prog (.magic op retTy (EctxItem.valExprs vs)) Φ := by
  rw [wpWith_magic_hoare_eq hfind]
  iintro ⟨Hpre, Hpost⟩
  imodintro
  iexists i
  iframe Hpre Hpost

theorem wpWith_loop (e_init : Expr) (x_acc : Var) (e_body : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (.loop e_init x_acc e_body) Φ =
      wpWith MSpecs E prog e_init (bindVal Φ fun v_init =>
        wpWith MSpecs E prog (e_body.subst x_acc v_init) (bindVal Φ fun v_step =>
          match v_step with
          | .inr v_out => iprop(|={E}=> Φ (.val v_out))
          | .inl v_next => wpWith MSpecs E prog (.loop (.val v_next) x_acc e_body) Φ
          | _ => iprop(|={E}=> False))) := by
  rw [wpWith_eq_wpStep, wpStep_loop, ← wpWith_eq_wpStep]
  congr 1; funext r_init; cases r_init with
  | panic => rfl
  | val v_init =>
    simp only [bindVal_val, ← wpWith_eq_wpStep]
    congr 1; funext r_step; cases r_step with
    | panic => rfl
    | val v_step => cases v_step <;> simp only [bindVal_val, fupd_wpWith]

theorem wp_loop (e_init : Expr) (x_acc : Var) (e_body : Expr) (Φ : Post GF) :
    wp E prog (.loop e_init x_acc e_body) Φ =
      wp E prog e_init (bindVal Φ fun v_init =>
        wp E prog (e_body.subst x_acc v_init) (bindVal Φ fun v_step =>
          match v_step with
          | .inr v_out => iprop(|={E}=> Φ (.val v_out))
          | .inl v_next => wp E prog (.loop (.val v_next) x_acc e_body) Φ
          | _ => iprop(|={E}=> False))) :=
  wpWith_loop e_init x_acc e_body Φ

theorem wpWith_loop_val (v_init : Val) (x_acc : Var) (e_body : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (.loop (.val v_init) x_acc e_body) Φ =
      wpWith MSpecs E prog (e_body.subst x_acc v_init) (bindVal Φ fun v_step =>
        match v_step with
        | .inr v_out => iprop(|={E}=> Φ (.val v_out))
        | .inl v_next => wpWith MSpecs E prog (.loop (.val v_next) x_acc e_body) Φ
        | _ => iprop(|={E}=> False)) := by
  rw [wpWith_loop, wpWith_val, bindVal_val, fupd_wpWith]

theorem wp_loop_val (v_init : Val) (x_acc : Var) (e_body : Expr) (Φ : Post GF) :
    wp E prog (.loop (.val v_init) x_acc e_body) Φ =
      wp E prog (e_body.subst x_acc v_init) (bindVal Φ fun v_step =>
        match v_step with
        | .inr v_out => iprop(|={E}=> Φ (.val v_out))
        | .inl v_next => wp E prog (.loop (.val v_next) x_acc e_body) Φ
        | _ => iprop(|={E}=> False)) :=
  wpWith_loop_val v_init x_acc e_body Φ

end WpUnfold

/-! ## 6. `WP-bind` and Panic Bubbling Across Evaluation Contexts -/

section WpBind

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : MagicSpecs GF}
  {E : CoPset} {prog : Prog}

/-- **`WP-bind` for a single `EctxItem`** (holds as an exact equality `=`!). -/
theorem wpWith_bind_fillItem (Ki : EctxItem) (e : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (Ki.fillItem e) Φ =
      wpWith MSpecs E prog e (bindVal Φ fun v => wpWith MSpecs E prog (Ki.fillItem (.val v)) Φ) := by
  cases Ki with
  | unop op =>
      simp only [EctxItem.fillItem, wpWith_unop, wpWith_val, bindVal_val]
      congr 1; funext r; cases r with
      | panic => rfl
      | val v => cases h : evalUnOp op v <;> simp only [bindVal_val, h, fupd_idem_eq]
  | binopL op e₁ =>
      simp only [EctxItem.fillItem, wpWith_binop, wpWith_val, bindVal_val, fupd_wpWith]
  | binopR op v₀ =>
      simp only [EctxItem.fillItem, wpWith_binop, wpWith_val, bindVal_val, fupd_wpWith]
      congr 1; funext r; cases r with
      | panic => rfl
      | val v₁ => cases h : evalBinOp op v₀ v₁ <;> simp only [bindVal_val, h, fupd_idem_eq]
  | pairL e₁ =>
      simp only [EctxItem.fillItem, wpWith_pair, wpWith_val, bindVal_val, fupd_wpWith]
  | pairR v₀ =>
      simp only [EctxItem.fillItem, wpWith_pair, wpWith_val, bindVal_val, fupd_wpWith, fupd_idem_eq]
  | fst =>
      simp only [EctxItem.fillItem, wpWith_fst, wpWith_val, bindVal_val]
      congr 1; funext r; cases r with
      | panic => rfl
      | val v => cases v <;> simp only [bindVal_val, fupd_idem_eq]
  | snd =>
      simp only [EctxItem.fillItem, wpWith_snd, wpWith_val, bindVal_val]
      congr 1; funext r; cases r with
      | panic => rfl
      | val v => cases v <;> simp only [bindVal_val, fupd_idem_eq]
  | inl =>
      simp only [EctxItem.fillItem, wpWith_inl, wpWith_val, bindVal_val, fupd_idem_eq]
  | inr =>
      simp only [EctxItem.fillItem, wpWith_inr, wpWith_val, bindVal_val, fupd_idem_eq]
  | matchSum x₀ e₀ x₁ e₁ =>
      simp only [EctxItem.fillItem, wpWith_matchSum, wpWith_val, bindVal_val]
      congr 1; funext r; cases r with
      | panic => rfl
      | val v => cases v <;> simp only [bindVal_val, fupd_wpWith, fupd_idem_eq]
  | ite et ee =>
      simp only [EctxItem.fillItem, wpWith_ite, wpWith_val, bindVal_val]
      congr 1; funext r; cases r with
      | panic => rfl
      | val v =>
        cases v with
        | lit l =>
          cases l with
          | bool b => cases b <;> simp only [bindVal_val, fupd_wpWith]
          | _ => simp only [bindVal_val, fupd_idem_eq]
        | _ => simp only [bindVal_val, fupd_idem_eq]
  | letIn x e₂ =>
      simp only [EctxItem.fillItem, wpWith_letIn, wpWith_val, bindVal_val, fupd_wpWith]
  | appL ea =>
      simp only [EctxItem.fillItem, wpWith_app, wpWith_val, bindVal_val, fupd_wpWith]
  | appR vf =>
      simp only [EctxItem.fillItem, wpWith_app, wpWith_val, bindVal_val, fupd_wpWith]
      congr 1; funext r; cases r with
      | panic => rfl
      | val va => cases vf <;> simp only [bindVal_val, fupd_wpWith, fupd_idem_eq]
  | callArg fn before after =>
      simp only [EctxItem.fillItem, wpWith_call, wpArgsWith_append, wpArgsWith_valExprs,
        wpArgsWith_cons, wpWith_val, bindVal_val, fupd_wpWith, fupd_wpArgsWith]
  | magicArg op retTy before after =>
      simp only [EctxItem.fillItem, wpWith_magic, wpArgsWith_append, wpArgsWith_valExprs,
        wpArgsWith_cons, wpWith_val, bindVal_val, fupd_wpWith, fupd_wpArgsWith]
  | loopInit x_acc e_body =>
      dsimp only [EctxItem.fillItem]
      rw [wpWith_loop]
      congr 1; funext r; cases r with
      | panic => rfl
      | val v => dsimp only [bindVal]; rw [wpWith_loop_val]

theorem wp_bind_fillItem (Ki : EctxItem) (e : Expr) (Φ : Post GF) :
    wp E prog (Ki.fillItem e) Φ =
      wp E prog e (bindVal Φ fun v => wp E prog (Ki.fillItem (.val v)) Φ) :=
  wpWith_bind_fillItem Ki e Φ

/-- **`WP-bind` for arbitrary multi-frame evaluation contexts `K : Ectx`** (as equality `=`). -/
theorem wpWith_bind_eq (K : Ectx) (e : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (K.fill e) Φ =
      wpWith MSpecs E prog e (bindVal Φ fun v => wpWith MSpecs E prog (K.fill (.val v)) Φ) := by
  induction K generalizing e with
  | nil =>
    simp only [Ectx.fill_nil, wpWith_val]
    refine (wpWith_congr_fupd fun r => ?_).symm
    cases r <;> simp [fupd_idem_eq]
  | cons Ki rest ih =>
    rw [Ectx.fill_cons, ih, wpWith_bind_fillItem]
    congr 1; funext r; cases r with
    | panic => rfl
    | val v => dsimp only [bindVal, Ectx.fill_cons]; exact (ih (Ki.fillItem (.val v))).symm

theorem wp_bind_eq (K : Ectx) (e : Expr) (Φ : Post GF) :
    wp E prog (K.fill e) Φ =
      wp E prog e (bindVal Φ fun v => wp E prog (K.fill (.val v)) Φ) :=
  wpWith_bind_eq K e Φ

/-- **`WP-bind` bi-entailment** matching Iris's `BindAbstractWP.wp_bind`. -/
theorem wpWith_bind (K : Ectx) (e : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog e (bindVal Φ fun v => wpWith MSpecs E prog (K.fill (.val v)) Φ) ⊣⊢
      wpWith MSpecs E prog (K.fill e) Φ :=
  BI.equiv_iff.mp (wpWith_bind_eq K e Φ).symm

theorem wp_bind (K : Ectx) (e : Expr) (Φ : Post GF) :
    wp E prog e (bindVal Φ fun v => wp E prog (K.fill (.val v)) Φ) ⊣⊢
      wp E prog (K.fill e) Φ :=
  wpWith_bind K e Φ

/-- Panic immediately bubbles out of any single evaluation context item `Ki`. -/
@[simp] theorem wpWith_fillItem_panic (Ki : EctxItem) (Φ : Post GF) :
    wpWith MSpecs E prog (Ki.fillItem .panic) Φ = iprop(|={E}=> Φ .panic) := by
  rw [wpWith_bind_fillItem, wpWith_panic, bindVal_panic]

@[simp] theorem wp_fillItem_panic (Ki : EctxItem) (Φ : Post GF) :
    wp E prog (Ki.fillItem .panic) Φ = iprop(|={E}=> Φ .panic) :=
  wpWith_fillItem_panic Ki Φ

/-- Panic immediately bubbles out of any evaluation context `K : Ectx`. -/
@[simp] theorem wpWith_fill_panic (K : Ectx) (Φ : Post GF) :
    wpWith MSpecs E prog (K.fill .panic) Φ = iprop(|={E}=> Φ .panic) := by
  rw [wpWith_bind_eq, wpWith_panic, bindVal_panic]

@[simp] theorem wp_fill_panic (K : Ectx) (Φ : Post GF) :
    wp E prog (K.fill .panic) Φ = iprop(|={E}=> Φ .panic) :=
  wpWith_fill_panic K Φ

/-- Undefined behavior `.ub` inside any single evaluation context item `Ki` reduces to `|={E}=> False`. -/
@[simp] theorem wpWith_fillItem_ub (Ki : EctxItem) (Φ : Post GF) :
    wpWith MSpecs E prog (Ki.fillItem .ub) Φ = iprop(|={E}=> False) := by
  rw [wpWith_bind_fillItem, wpWith_ub]

@[simp] theorem wp_fillItem_ub (Ki : EctxItem) (Φ : Post GF) :
    wp E prog (Ki.fillItem .ub) Φ = iprop(|={E}=> False) :=
  wpWith_fillItem_ub Ki Φ

/-- Undefined behavior `.ub` inside any evaluation context `K : Ectx` reduces to `|={E}=> False`. -/
@[simp] theorem wpWith_fill_ub (K : Ectx) (Φ : Post GF) :
    wpWith MSpecs E prog (K.fill .ub) Φ = iprop(|={E}=> False) := by
  rw [wpWith_bind_eq, wpWith_ub]

@[simp] theorem wp_fill_ub (K : Ectx) (Φ : Post GF) :
    wp E prog (K.fill .ub) Φ = iprop(|={E}=> False) :=
  wpWith_fill_ub K Φ

end WpBind

/-! ## 7. Coinduction Rules Without `▷` (Loops & Recursive Functions) -/

section WpCoind

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : MagicSpecs GF}
  {E : CoPset} {prog : Prog}

/-- **General Indexed Coinduction Principle (`wpWith_coind_indexed`)**:
    proves `Pre i -∗ wpWith MSpecs E prog (target i) (PostSpec i)` simultaneously for a family `i : ι`
    without needing `▷` (later) or `[NonExpansive]` side conditions on `Pre` / `PostSpec`. -/
theorem wpWith_coind_indexed {ι : Type _}
    (target : ι → Expr) (Pre : ι → IProp GF) (PostSpec : ι → Post GF) :
    ⊢ □ (∀ (rec_k : Cont GF)
          (_ : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ rec_k e Φ₁ -∗ rec_k e Φ₂),
          □ (∀ e Φ, wpWith MSpecs E prog e Φ -∗ rec_k e Φ) -∗
          □ (∀ j Φ, Pre j -∗ (∀ r, PostSpec j r ={E}=∗ Φ r) -∗ rec_k (target j) Φ) -∗
          ∀ i, Pre i -∗ wpStep MSpecs E prog rec_k (target i) (PostSpec i)) -∗
      ∀ i, Pre i -∗ wpWith MSpecs E prog (target i) (PostSpec i) := by
  let Ψ_inv : WpArgs GF → IProp GF := fun (e, Ψ) =>
    iprop(∃ (i : ι) (_ : e = target i), Pre i ∗ (∀ r, PostSpec i r ={E}=∗ Ψ r))
  letI instNeΨ : NonExpansive Ψ_inv := by
    refine ⟨fun {n} ⟨e₁, Ψ₁⟩ ⟨e₂, Ψ₂⟩ ⟨he, hΨ⟩ => ?_⟩
    obtain rfl : e₁ = e₂ := he
    refine exists_ne fun i => exists_ne fun _ => sep_ne.ne .rfl ?_
    exact forall_ne fun r => wand_ne.ne .rfl (BIFUpdate.ne.ne (hΨ r))
  let pacoF : (WpArgs GF → IProp GF) → (WpArgs GF → IProp GF) :=
    fun X a => iprop(Ψ_inv a ∨ wpPre MSpecs E prog X a)
  letI instMonoPaco : BIMonoPred pacoF := by
    refine ⟨?_, ?_⟩
    · intro X Y _ _
      iintro #HXY %a ⟨HΨ | HX⟩
      · ileft; iexact HΨ
      · iright
        iapply (mono_pred (F := wpPre MSpecs E prog) (Φ := X)) $$ HXY HX
    · intro X _
      refine ⟨fun {n} a₁ a₂ ha => ?_⟩
      exact or_ne.ne (instNeΨ.ne ha) ((mono_pred_ne (F := wpPre MSpecs E prog) (Φ := X)).ne ha)
  let G : WpArgs GF → IProp GF := bi_greatest_fixpoint pacoF
  iintro #Hstep %i₀ HPre₀
  ihave Hpaco : (∀ a, Ψ_inv a -∗ bi_greatest_fixpoint (wpPre MSpecs E prog) a) $$ []
  · iapply (greatest_fixpoint_paco (wpPre MSpecs E prog) Ψ_inv)
    iintro !> %a HΨ
    rcases a with ⟨e, Ψ⟩
    icases HΨ with ⟨%i, %he, HPre, Hpost⟩
    subst he
    ihave Hwp_to_G : □ (∀ e' Φ', wpWith MSpecs E prog e' Φ' -∗ callK E G e' Φ') $$ []
    · dsimp only [wpWith, callK, G]
      iintro !> %e' %Φ' Hwp
      iexists Φ'
      isplitl [Hwp]
      · iapply (greatest_fixpoint_strong_mono (wpPre MSpecs E prog) pacoF) $$ [] %(e', Φ') Hwp
        iintro !> %_ %_ Hpre; iright; iexact Hpre
      · iintro %_; iapply fupd_intro_wand
    icases Hwp_to_G with #Hwp_to_G
    ihave Hrec_G : □ (∀ j Φ', Pre j -∗ (∀ r, PostSpec j r ={E}=∗ Φ' r) -∗ callK E G (target j) Φ') $$ []
    · iintro !> %j %Φ' HPre_j Hpost_j
      dsimp only [callK, G]
      iexists Φ'
      isplitl [HPre_j Hpost_j]
      · iapply (greatest_fixpoint_unfold_mpr pacoF)
        dsimp only [pacoF, Ψ_inv]
        ileft
        iexists j, rfl
        iframe HPre_j Hpost_j
      · iintro %_; iapply fupd_intro_wand
    icases Hrec_G with #Hrec_G
    ihave Hbody : wpStep MSpecs E prog (callK E G) (target i) (PostSpec i) $$ [HPre]
    · iapply Hstep $$ %(callK E G) %(callK_wand_fupd G) [] [] %i HPre
      · iintro !>; iexact Hwp_to_G
      · iintro !>; iexact Hrec_G
    have hpre :
        wpPre MSpecs E prog (bi_greatest_fixpoint fun Ψ a => iprop(Ψ_inv a ∨ wpPre MSpecs E prog Ψ a)) (target i, Ψ) =
          wpStep MSpecs E prog (callK E G) (target i) Ψ := rfl
    rw [hpre]
    iapply (wpStep_wand_fupd (callK_wand_fupd G) (target i)) $$ [Hpost] Hbody
    iexact Hpost
  dsimp only [wpWith]
  iapply Hpaco $$ %(target i₀, PostSpec i₀)
  dsimp only [Ψ_inv]
  iexists i₀, rfl
  iframe HPre₀
  iintro %_; iapply fupd_intro_wand

theorem wp_coind_indexed {ι : Type _}
    (target : ι → Expr) (Pre : ι → IProp GF) (PostSpec : ι → Post GF) :
    ⊢ □ (∀ (rec_k : Cont GF)
          (_ : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ rec_k e Φ₁ -∗ rec_k e Φ₂),
          □ (∀ e Φ, wp E prog e Φ -∗ rec_k e Φ) -∗
          □ (∀ j Φ, Pre j -∗ (∀ r, PostSpec j r ={E}=∗ Φ r) -∗ rec_k (target j) Φ) -∗
          ∀ i, Pre i -∗ wpStep MagicSpecs.empty E prog rec_k (target i) (PostSpec i)) -∗
      ∀ i, Pre i -∗ wp E prog (target i) (PostSpec i) :=
  wpWith_coind_indexed target Pre PostSpec

/-- **Loop Invariant Rule (`wpWith_loop_inv`, no `▷` needed, with `|={E}=>` allowed on branches)**. -/
theorem wpWith_loop_inv (Inv : Val → IProp GF) (x_acc : Var) (e_body : Expr) (Φ : Post GF) :
    ⊢ □ (∀ v : Val, Inv v -∗
          wpWith MSpecs E prog (e_body.subst x_acc v) (bindVal Φ fun v_step =>
            match v_step with
            | .inr v_out => iprop(|={E}=> Φ (.val v_out))
            | .inl v_next => iprop(|={E}=> Inv v_next)
            | _ => iprop(|={E}=> False))) -∗
      ∀ v₀ : Val, Inv v₀ -∗ wpWith MSpecs E prog (.loop (.val v₀) x_acc e_body) Φ := by
  iintro #Hbody %v₀ HInv₀
  ihave Hcoind : (∀ v : Val, Inv v -∗ wpWith MSpecs E prog (.loop (.val v) x_acc e_body) Φ) $$ []
  · iapply wpWith_coind_indexed (ι := Val)
      (target := fun v => .loop (.val v) x_acc e_body)
      (Pre := Inv)
      (PostSpec := fun _ => Φ)
    iintro !> %rec_k %hrec_wand #Hlift #Hrec %v HInv
    simp only [wpStep_loop, wpStep_val, bindVal_val, fupd_wpStep]
    ihave Hb : wpStep MSpecs E prog (wpWith MSpecs E prog) (e_body.subst x_acc v) (bindVal Φ fun v_step =>
        match v_step with
        | .inr v_out => iprop(|={E}=> Φ (.val v_out))
        | .inl v_next => iprop(|={E}=> Inv v_next)
        | _ => iprop(|={E}=> False)) $$ [HInv]
    · rw [← wpWith_eq_wpStep]
      iapply Hbody $$ %v HInv
    ihave Hb' : wpStep MSpecs E prog rec_k (e_body.subst x_acc v) (bindVal Φ fun v_step =>
        match v_step with
        | .inr v_out => iprop(|={E}=> Φ (.val v_out))
        | .inl v_next => iprop(|={E}=> Inv v_next)
        | _ => iprop(|={E}=> False)) $$ [Hb]
    · iapply (wpStep_mono_cont (cont_wand_of_wand_fupd hrec_wand) (e_body.subst x_acc v)) $$ Hlift Hb
    iapply (wpStep_wand_fupd hrec_wand (e_body.subst x_acc v)) $$ [] Hb'
    iintro %r_step; cases r_step with
    | panic => dsimp only [bindVal]; iapply fupd_intro_wand
    | val v_step =>
      dsimp only [bindVal]
      cases v_step with
      | inr v_out => rw [fupd_idem_eq]; iintro H; iexact H
      | inl v_next =>
        rw [fupd_idem_eq]
        iintro HMInv
        iapply fupd_wand_wand $$ [] HMInv
        iintro HInv_next
        iapply Hrec $$ %v_next %Φ HInv_next
        iintro %_; iapply fupd_intro_wand
      | _ => rw [fupd_idem_eq]; iintro H; iexact H
  iapply Hcoind $$ %v₀ HInv₀

theorem wp_loop_inv (Inv : Val → IProp GF) (x_acc : Var) (e_body : Expr) (Φ : Post GF) :
    ⊢ □ (∀ v : Val, Inv v -∗
          wp E prog (e_body.subst x_acc v) (bindVal Φ fun v_step =>
            match v_step with
            | .inr v_out => iprop(|={E}=> Φ (.val v_out))
            | .inl v_next => iprop(|={E}=> Inv v_next)
            | _ => iprop(|={E}=> False))) -∗
      ∀ v₀ : Val, Inv v₀ -∗ wp E prog (.loop (.val v₀) x_acc e_body) Φ :=
  wpWith_loop_inv Inv x_acc e_body Φ

/-- **Loop Invariant Rule (`wpWith_loop_inv'`, direct postcondition branches without explicit `|={E}=>`)**. -/
theorem wpWith_loop_inv' (Inv : Val → IProp GF) (x_acc : Var) (e_body : Expr) (Φ : Post GF) :
    ⊢ □ (∀ v : Val, Inv v -∗
          wpWith MSpecs E prog (e_body.subst x_acc v) (bindVal Φ fun v_step =>
            match v_step with
            | .inr v_out => Φ (.val v_out)
            | .inl v_next => Inv v_next
            | _ => iprop(False))) -∗
      ∀ v₀ : Val, Inv v₀ -∗ wpWith MSpecs E prog (.loop (.val v₀) x_acc e_body) Φ := by
  iintro #Hbody %v₀ HInv₀
  iapply wpWith_loop_inv Inv x_acc e_body Φ $$ [] %v₀ HInv₀
  iintro !> %v HInv
  ihave Hb := Hbody $$ %v HInv
  iapply wpWith_wand $$ [] Hb
  iintro %r; cases r with
  | panic => dsimp only [bindVal]; iintro H; iexact H
  | val v_step => dsimp only [bindVal]; cases v_step <;> iapply fupd_intro_wand

theorem wp_loop_inv' (Inv : Val → IProp GF) (x_acc : Var) (e_body : Expr) (Φ : Post GF) :
    ⊢ □ (∀ v : Val, Inv v -∗
          wp E prog (e_body.subst x_acc v) (bindVal Φ fun v_step =>
            match v_step with
            | .inr v_out => Φ (.val v_out)
            | .inl v_next => Inv v_next
            | _ => iprop(False))) -∗
      ∀ v₀ : Val, Inv v₀ -∗ wp E prog (.loop (.val v₀) x_acc e_body) Φ :=
  wpWith_loop_inv' Inv x_acc e_body Φ

/-- **Recursive Function Coinduction Rule (`wpWith_call_coind`, no `▷` needed)**. -/
theorem wpWith_call_coind {fn : FunName} {fd : FunDecl}
    (hfind : prog.findFun? fn = some fd)
    (Pre : List Val → IProp GF) (PostSpec : List Val → Post GF) :
    ⊢ □ (∀ (rec_k : Cont GF)
          (_ : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ rec_k e Φ₁ -∗ rec_k e Φ₂),
          □ (∀ e Φ, wpWith MSpecs E prog e Φ -∗ rec_k e Φ) -∗
          □ (∀ (vs : List Val) (_ : fd.params.length = vs.length) (Φ : Post GF),
              Pre vs -∗ (∀ r, PostSpec vs r ={E}=∗ Φ r) -∗
              rec_k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Φ) -∗
          ∀ (vs : List Val) (_ : fd.params.length = vs.length),
            Pre vs -∗
            wpStep MSpecs E prog rec_k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) (PostSpec vs)) -∗
      ∀ (vs : List Val) (_ : fd.params.length = vs.length),
        Pre vs -∗
        wpWith MSpecs E prog (.call fn (EctxItem.valExprs vs)) (PostSpec vs) := by
  let ArgIdx := { vs : List Val // fd.params.length = vs.length }
  iintro #Hstep %vs₀ %hlen₀ HPre₀
  rw [wpWith_call_vals hfind hlen₀]
  ihave Hcoind : (∀ idx : ArgIdx,
      Pre idx.val -∗
        wpWith MSpecs E prog (fd.body.substMany ((fd.params.map Prod.fst).zip idx.val)) (PostSpec idx.val)) $$ []
  · iapply wpWith_coind_indexed (ι := ArgIdx)
      (target := fun idx => fd.body.substMany ((fd.params.map Prod.fst).zip idx.val))
      (Pre := fun idx => Pre idx.val)
      (PostSpec := fun idx => PostSpec idx.val)
    iintro !> %rec_k %hrec_wand #Hlift #Hrec %idx HPre
    rcases idx with ⟨vs, hlen⟩
    iapply Hstep $$ %rec_k %hrec_wand Hlift [] %vs %hlen HPre
    iintro !> %vs' %hlen' %Φ' HPre' Hpost'
    iapply Hrec $$ %(⟨vs', hlen'⟩ : ArgIdx) %Φ' HPre' Hpost'
  iapply Hcoind $$ %(⟨vs₀, hlen₀⟩ : ArgIdx) HPre₀

theorem wp_call_coind {fn : FunName} {fd : FunDecl}
    (hfind : prog.findFun? fn = some fd)
    (Pre : List Val → IProp GF) (PostSpec : List Val → Post GF) :
    ⊢ □ (∀ (rec_k : Cont GF)
          (_ : ∀ e (Φ₁ Φ₂ : Post GF), ⊢ (∀ r, Φ₁ r ={E}=∗ Φ₂ r) -∗ rec_k e Φ₁ -∗ rec_k e Φ₂),
          □ (∀ e Φ, wp E prog e Φ -∗ rec_k e Φ) -∗
          □ (∀ (vs : List Val) (_ : fd.params.length = vs.length) (Φ : Post GF),
              Pre vs -∗ (∀ r, PostSpec vs r ={E}=∗ Φ r) -∗
              rec_k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Φ) -∗
          ∀ (vs : List Val) (_ : fd.params.length = vs.length),
            Pre vs -∗
            wpStep MagicSpecs.empty E prog rec_k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) (PostSpec vs)) -∗
      ∀ (vs : List Val) (_ : fd.params.length = vs.length),
        Pre vs -∗
        wp E prog (.call fn (EctxItem.valExprs vs)) (PostSpec vs) :=
  wpWith_call_coind hfind Pre PostSpec

end WpCoind

/-! ## 8. Pure Reduction Steps Under Evaluation Contexts (Tactic Support) -/

section WpPureSteps

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : MagicSpecs GF}
  {E : CoPset} {prog : Prog}

/-- Congruence of `wpWith` under an evaluation context `K` for any postcondition-uniform
    equation `∀ Ψ, wpWith MSpecs E prog e Ψ = wpWith MSpecs E prog e' Ψ` (e.g. a pure reduction step `e ↦ e'`). -/
theorem wpWith_ctx_congr (K : Ectx) {e e' : Expr}
    (h : ∀ Ψ : Post GF, wpWith MSpecs E prog e Ψ = wpWith MSpecs E prog e' Ψ) (Φ : Post GF) :
    wpWith MSpecs E prog (K.fill e) Φ = wpWith MSpecs E prog (K.fill e') Φ := by
  rw [wpWith_bind_eq, h, ← wpWith_bind_eq]

theorem wp_ctx_congr (K : Ectx) {e e' : Expr}
    (h : ∀ Ψ : Post GF, wp E prog e Ψ = wp E prog e' Ψ) (Φ : Post GF) :
    wp E prog (K.fill e) Φ = wp E prog (K.fill e') Φ :=
  wpWith_ctx_congr K h Φ

/-- `wpWith_ctx_congr` composed with a syntactic normalisation `e' = e''` of the reduct. -/
theorem wpWith_pure_step (K : Ectx) {e e' e'' : Expr}
    (h : ∀ Ψ : Post GF, wpWith MSpecs E prog e Ψ = wpWith MSpecs E prog e' Ψ)
    (h' : e' = e'') (Φ : Post GF) :
    wpWith MSpecs E prog (K.fill e) Φ = wpWith MSpecs E prog (K.fill e'') Φ := by
  subst h'; exact wpWith_ctx_congr K h Φ

theorem wp_pure_step (K : Ectx) {e e' e'' : Expr}
    (h : ∀ Ψ : Post GF, wp E prog e Ψ = wp E prog e' Ψ) (h' : e' = e'') (Φ : Post GF) :
    wp E prog (K.fill e) Φ = wp E prog (K.fill e'') Φ :=
  wpWith_pure_step K h h' Φ

theorem wpWith_step_lam (x : Var) (body : Expr) (Ψ : Post GF) :
    wpWith MSpecs E prog (.lam x body) Ψ = wpWith MSpecs E prog (.val (.lam x body)) Ψ := by
  rw [wpWith_lam, wpWith_val]

theorem wp_step_lam (x : Var) (body : Expr) (Ψ : Post GF) :
    wp E prog (.lam x body) Ψ = wp E prog (.val (.lam x body)) Ψ :=
  wpWith_step_lam x body Ψ

theorem wpWith_step_unop {op : UnOp} {v v' : Val} (hop : evalUnOp op v = some v') (Ψ : Post GF) :
    wpWith MSpecs E prog (.unop op (.val v)) Ψ = wpWith MSpecs E prog (.val v') Ψ := by
  rw [wpWith_unop_val hop, wpWith_val]

theorem wp_step_unop {op : UnOp} {v v' : Val} (hop : evalUnOp op v = some v') (Ψ : Post GF) :
    wp E prog (.unop op (.val v)) Ψ = wp E prog (.val v') Ψ :=
  wpWith_step_unop hop Ψ

theorem wpWith_step_binop {op : BinOp} {v₀ v₁ v' : Val} (hop : evalBinOp op v₀ v₁ = some v')
    (Ψ : Post GF) :
    wpWith MSpecs E prog (.binop op (.val v₀) (.val v₁)) Ψ = wpWith MSpecs E prog (.val v') Ψ := by
  rw [wpWith_binop_val hop, wpWith_val]

theorem wp_step_binop {op : BinOp} {v₀ v₁ v' : Val} (hop : evalBinOp op v₀ v₁ = some v')
    (Ψ : Post GF) :
    wp E prog (.binop op (.val v₀) (.val v₁)) Ψ = wp E prog (.val v') Ψ :=
  wpWith_step_binop hop Ψ

theorem wpWith_step_pair (v₀ v₁ : Val) (Ψ : Post GF) :
    wpWith MSpecs E prog (.pair (.val v₀) (.val v₁)) Ψ =
      wpWith MSpecs E prog (.val (.pair v₀ v₁)) Ψ := by
  rw [wpWith_pair_val, wpWith_val]

theorem wp_step_pair (v₀ v₁ : Val) (Ψ : Post GF) :
    wp E prog (.pair (.val v₀) (.val v₁)) Ψ = wp E prog (.val (.pair v₀ v₁)) Ψ :=
  wpWith_step_pair v₀ v₁ Ψ

theorem wpWith_step_fst (v₀ v₁ : Val) (Ψ : Post GF) :
    wpWith MSpecs E prog (.fst (.val (.pair v₀ v₁))) Ψ = wpWith MSpecs E prog (.val v₀) Ψ := by
  rw [wpWith_fst_val, wpWith_val]

theorem wp_step_fst (v₀ v₁ : Val) (Ψ : Post GF) :
    wp E prog (.fst (.val (.pair v₀ v₁))) Ψ = wp E prog (.val v₀) Ψ :=
  wpWith_step_fst v₀ v₁ Ψ

theorem wpWith_step_snd (v₀ v₁ : Val) (Ψ : Post GF) :
    wpWith MSpecs E prog (.snd (.val (.pair v₀ v₁))) Ψ = wpWith MSpecs E prog (.val v₁) Ψ := by
  rw [wpWith_snd_val, wpWith_val]

theorem wp_step_snd (v₀ v₁ : Val) (Ψ : Post GF) :
    wp E prog (.snd (.val (.pair v₀ v₁))) Ψ = wp E prog (.val v₁) Ψ :=
  wpWith_step_snd v₀ v₁ Ψ

theorem wpWith_step_inl (v : Val) (Ψ : Post GF) :
    wpWith MSpecs E prog (.inl (.val v)) Ψ = wpWith MSpecs E prog (.val (.inl v)) Ψ := by
  rw [wpWith_inl_val, wpWith_val]

theorem wp_step_inl (v : Val) (Ψ : Post GF) :
    wp E prog (.inl (.val v)) Ψ = wp E prog (.val (.inl v)) Ψ :=
  wpWith_step_inl v Ψ

theorem wpWith_step_inr (v : Val) (Ψ : Post GF) :
    wpWith MSpecs E prog (.inr (.val v)) Ψ = wpWith MSpecs E prog (.val (.inr v)) Ψ := by
  rw [wpWith_inr_val, wpWith_val]

theorem wp_step_inr (v : Val) (Ψ : Post GF) :
    wp E prog (.inr (.val v)) Ψ = wp E prog (.val (.inr v)) Ψ :=
  wpWith_step_inr v Ψ

theorem wpWith_step_matchSum_inl (v₀ : Val) (x₀ : Var) (e₀ : Expr) (x₁ : Var) (e₁ : Expr)
    (Ψ : Post GF) :
    wpWith MSpecs E prog (.matchSum (.val (.inl v₀)) x₀ e₀ x₁ e₁) Ψ =
      wpWith MSpecs E prog (e₀.subst x₀ v₀) Ψ :=
  wpWith_matchSum_inl v₀ x₀ e₀ x₁ e₁ Ψ

theorem wp_step_matchSum_inl (v₀ : Val) (x₀ : Var) (e₀ : Expr) (x₁ : Var) (e₁ : Expr)
    (Ψ : Post GF) :
    wp E prog (.matchSum (.val (.inl v₀)) x₀ e₀ x₁ e₁) Ψ = wp E prog (e₀.subst x₀ v₀) Ψ :=
  wpWith_step_matchSum_inl v₀ x₀ e₀ x₁ e₁ Ψ

theorem wpWith_step_matchSum_inr (v₁ : Val) (x₀ : Var) (e₀ : Expr) (x₁ : Var) (e₁ : Expr)
    (Ψ : Post GF) :
    wpWith MSpecs E prog (.matchSum (.val (.inr v₁)) x₀ e₀ x₁ e₁) Ψ =
      wpWith MSpecs E prog (e₁.subst x₁ v₁) Ψ :=
  wpWith_matchSum_inr v₁ x₀ e₀ x₁ e₁ Ψ

theorem wp_step_matchSum_inr (v₁ : Val) (x₀ : Var) (e₀ : Expr) (x₁ : Var) (e₁ : Expr)
    (Ψ : Post GF) :
    wp E prog (.matchSum (.val (.inr v₁)) x₀ e₀ x₁ e₁) Ψ = wp E prog (e₁.subst x₁ v₁) Ψ :=
  wpWith_step_matchSum_inr v₁ x₀ e₀ x₁ e₁ Ψ

theorem wpWith_step_ite_true {b : Bool} (hb : b = Bool.true) (et ee : Expr) (Ψ : Post GF) :
    wpWith MSpecs E prog (.ite (.val (.lit (.bool b))) et ee) Ψ = wpWith MSpecs E prog et Ψ := by
  subst hb; exact wpWith_ite_true et ee Ψ

theorem wp_step_ite_true {b : Bool} (hb : b = Bool.true) (et ee : Expr) (Ψ : Post GF) :
    wp E prog (.ite (.val (.lit (.bool b))) et ee) Ψ = wp E prog et Ψ :=
  wpWith_step_ite_true hb et ee Ψ

theorem wpWith_step_ite_false {b : Bool} (hb : b = Bool.false) (et ee : Expr) (Ψ : Post GF) :
    wpWith MSpecs E prog (.ite (.val (.lit (.bool b))) et ee) Ψ = wpWith MSpecs E prog ee Ψ := by
  subst hb; exact wpWith_ite_false et ee Ψ

theorem wp_step_ite_false {b : Bool} (hb : b = Bool.false) (et ee : Expr) (Ψ : Post GF) :
    wp E prog (.ite (.val (.lit (.bool b))) et ee) Ψ = wp E prog ee Ψ :=
  wpWith_step_ite_false hb et ee Ψ

theorem wpWith_step_letIn (x : Var) (v : Val) (e₂ : Expr) (Ψ : Post GF) :
    wpWith MSpecs E prog (.letIn x (.val v) e₂) Ψ = wpWith MSpecs E prog (e₂.subst x v) Ψ :=
  wpWith_letIn_val x v e₂ Ψ

theorem wp_step_letIn (x : Var) (v : Val) (e₂ : Expr) (Ψ : Post GF) :
    wp E prog (.letIn x (.val v) e₂) Ψ = wp E prog (e₂.subst x v) Ψ :=
  wpWith_step_letIn x v e₂ Ψ

theorem wpWith_step_app (x : Var) (body : Expr) (va : Val) (Ψ : Post GF) :
    wpWith MSpecs E prog (.app (.val (.lam x body)) (.val va)) Ψ =
      wpWith MSpecs E prog (body.subst x va) Ψ :=
  wpWith_app_val x body va Ψ

theorem wp_step_app (x : Var) (body : Expr) (va : Val) (Ψ : Post GF) :
    wp E prog (.app (.val (.lam x body)) (.val va)) Ψ = wp E prog (body.subst x va) Ψ :=
  wpWith_step_app x body va Ψ

theorem wpWith_step_call {fn : FunName} {fd : FunDecl} {vs : List Val}
    (hfind : prog.findFun? fn = some fd) (hlen : fd.params.length = vs.length) (Ψ : Post GF) :
    wpWith MSpecs E prog (.call fn (EctxItem.valExprs vs)) Ψ =
      wpWith MSpecs E prog (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Ψ :=
  wpWith_call_vals hfind hlen Ψ

theorem wp_step_call {fn : FunName} {fd : FunDecl} {vs : List Val}
    (hfind : prog.findFun? fn = some fd) (hlen : fd.params.length = vs.length) (Ψ : Post GF) :
    wp E prog (.call fn (EctxItem.valExprs vs)) Ψ =
      wp E prog (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) Ψ :=
  wpWith_step_call hfind hlen Ψ

theorem wpWith_step_loop {v_init : Val} {x_acc : Var} {e_body e_body' : Expr}
    (hsub : e_body.subst x_acc v_init = e_body') (Ψ : Post GF) :
    wpWith MSpecs E prog (.loop (.val v_init) x_acc e_body) Ψ =
      wpWith MSpecs E prog (.matchSum e_body'
        x_acc (.loop (.var x_acc) x_acc e_body)
        x_acc (.var x_acc)) Ψ := by
  subst hsub
  rw [wpWith_loop_val, wpWith_matchSum]
  congr 1; funext r; cases r with
  | panic => rfl
  | val v => cases v <;> simp [Expr.subst, wpWith_val]

theorem wp_step_loop {v_init : Val} {x_acc : Var} {e_body e_body' : Expr}
    (hsub : e_body.subst x_acc v_init = e_body') (Ψ : Post GF) :
    wp E prog (.loop (.val v_init) x_acc e_body) Ψ =
      wp E prog (.matchSum e_body'
        x_acc (.loop (.var x_acc) x_acc e_body)
        x_acc (.var x_acc)) Ψ :=
  wpWith_step_loop hsub Ψ

/-- A `panic` inside any evaluation context bubbles up to the root in one step. -/
theorem wpWith_step_panic_ctx (K : Ectx) (Φ : Post GF) :
    wpWith MSpecs E prog (K.fill .panic) Φ = wpWith MSpecs E prog .panic Φ := by
  rw [wpWith_fill_panic, wpWith_panic]

theorem wp_step_panic_ctx (K : Ectx) (Φ : Post GF) :
    wp E prog (K.fill .panic) Φ = wp E prog .panic Φ :=
  wpWith_step_panic_ctx K Φ

end WpPureSteps

theorem subst_var_self (x : Var) (v : Val) :
    Expr.subst x v (.var x) = .val v := by
  simp [Expr.subst]

theorem subst_loop_self (x : Var) (v : Val) (e_body : Expr) :
    Expr.subst x v (.loop (.var x) x e_body) = .loop (.val v) x e_body := by
  simp [Expr.subst]

/-! ## 9. Function-Level `WP-bind` (`IsEctx`) -/

section WpBindCtx

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : MagicSpecs GF}
  {E : CoPset} {prog : Prog}

/-- **`WP-bind` for function-level evaluation contexts** (exact equality `=`). -/
theorem wpWith_bind_ctx_eq (K : Expr → Expr) [h : IsEctx K] (e : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (K e) Φ =
      wpWith MSpecs E prog e (bindVal Φ fun v => wpWith MSpecs E prog (K (.val v)) Φ) := by
  rw [h.fill_eq e, wpWith_bind_eq]
  congr 1; funext r; cases r with
  | panic => rfl
  | val v => simp only [bindVal_val, h.fill_eq]

theorem wp_bind_ctx_eq (K : Expr → Expr) [h : IsEctx K] (e : Expr) (Φ : Post GF) :
    wp E prog (K e) Φ = wp E prog e (bindVal Φ fun v => wp E prog (K (.val v)) Φ) :=
  wpWith_bind_ctx_eq K e Φ

/-- **`WP-bind` for function-level evaluation contexts** as a bi-entailment. -/
theorem wpWith_bind_ctx (K : Expr → Expr) [IsEctx K] (e : Expr) (Φ : Post GF) :
    wpWith MSpecs E prog (K e) Φ ⊣⊢
      wpWith MSpecs E prog e (bindVal Φ fun v => wpWith MSpecs E prog (K (.val v)) Φ) :=
  BI.equiv_iff.mp (wpWith_bind_ctx_eq K e Φ)

theorem wp_bind_ctx (K : Expr → Expr) [IsEctx K] (e : Expr) (Φ : Post GF) :
    wp E prog (K e) Φ ⊣⊢ wp E prog e (bindVal Φ fun v => wp E prog (K (.val v)) Φ) :=
  wpWith_bind_ctx K e Φ

/-- **`WP-bind` with a single result continuation under fancy update `|={E}=>`**. -/
theorem wpWith_bind_wand_result_fupd (K : Expr → Expr) [IsEctx K] {e : Expr} {Φ Ψ : Post GF} :
    wpWith MSpecs E prog e Ψ ∗ (∀ r, Ψ r ={E}=∗ bindVal Φ (fun v => wpWith MSpecs E prog (K (.val v)) Φ) r) ⊢
      wpWith MSpecs E prog (K e) Φ := by
  rw [wpWith_bind_ctx_eq K]
  iintro ⟨Hwp, Hk⟩
  iapply wpWith_wand_fupd $$ Hk Hwp

theorem wp_bind_wand_result_fupd (K : Expr → Expr) [IsEctx K] {e : Expr} {Φ Ψ : Post GF} :
    wp E prog e Ψ ∗ (∀ r, Ψ r ={E}=∗ bindVal Φ (fun v => wp E prog (K (.val v)) Φ) r) ⊢
      wp E prog (K e) Φ :=
  wpWith_bind_wand_result_fupd K

/-- **`WP-bind` with a single result continuation**. -/
theorem wpWith_bind_wand_result (K : Expr → Expr) [IsEctx K] {e : Expr} {Φ Ψ : Post GF} :
    wpWith MSpecs E prog e Ψ ∗ (∀ r, Ψ r -∗ bindVal Φ (fun v => wpWith MSpecs E prog (K (.val v)) Φ) r) ⊢
      wpWith MSpecs E prog (K e) Φ := by
  rw [wpWith_bind_ctx_eq K]
  iintro ⟨Hwp, Hk⟩
  iapply wpWith_wand $$ Hk Hwp

theorem wp_bind_wand_result (K : Expr → Expr) [IsEctx K] {e : Expr} {Φ Ψ : Post GF} :
    wp E prog e Ψ ∗ (∀ r, Ψ r -∗ bindVal Φ (fun v => wp E prog (K (.val v)) Φ) r) ⊢
      wp E prog (K e) Φ :=
  wpWith_bind_wand_result K

end WpBindCtx

/-! ## 10. Specification Chaining -/

section SpecChaining

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : MagicSpecs GF}
  {E : CoPset} {prog : Prog}

/-- **Core pure-spec chaining**: a spec with a *pure* postcondition `⌜φ r⌝`
    can be used in any context `P`: it suffices to establish `Ψ r` from `P` for every `r` with `φ r`. -/
theorem wpWith_pure_spec_entails {P : IProp GF} {e : Expr} {φ : RtVal → Prop} {Ψ : Post GF}
    (hwp : ⊢@{IProp GF} wpWith MSpecs E prog e (fun r => iprop(⌜φ r⌝)))
    (hcont : ∀ r, φ r → (P ⊢ Ψ r)) :
    P ⊢ wpWith MSpecs E prog e Ψ := by
  refine emp_sep.2.trans ((sep_mono_left hwp).trans (wpWith_frame_r.trans (wpWith_mono fun r => ?_)))
  exact pure_elim (φ r) sep_elim_left fun h => sep_elim_right.trans (hcont r h)

theorem wp_pure_spec_entails {P : IProp GF} {e : Expr} {φ : RtVal → Prop} {Ψ : Post GF}
    (hwp : ⊢@{IProp GF} wp E prog e (fun r => iprop(⌜φ r⌝)))
    (hcont : ∀ r, φ r → (P ⊢ Ψ r)) :
    P ⊢ wp E prog e Ψ :=
  wpWith_pure_spec_entails hwp hcont

/-- **Core pure-spec chaining with fancy update `|={E}=>` in continuation** (`P ⊢ |={E}=> Ψ r`). -/
theorem wpWith_pure_spec_entails_fupd {P : IProp GF} {e : Expr} {φ : RtVal → Prop} {Ψ : Post GF}
    (hwp : ⊢@{IProp GF} wpWith MSpecs E prog e (fun r => iprop(⌜φ r⌝)))
    (hcont : ∀ r, φ r → (P ⊢ |={E}=> Ψ r)) :
    P ⊢ wpWith MSpecs E prog e Ψ := by
  rw [← wpWith_fupd (MSpecs := MSpecs) (E := E) (prog := prog) e Ψ]
  exact wpWith_pure_spec_entails hwp hcont

theorem wp_pure_spec_entails_fupd {P : IProp GF} {e : Expr} {φ : RtVal → Prop} {Ψ : Post GF}
    (hwp : ⊢@{IProp GF} wp E prog e (fun r => iprop(⌜φ r⌝)))
    (hcont : ∀ r, φ r → (P ⊢ |={E}=> Ψ r)) :
    P ⊢ wp E prog e Ψ :=
  wpWith_pure_spec_entails_fupd hwp hcont

/-- **`WP-bind` with explicit continuation wands**. -/
theorem wpWith_bind_wand (K : Expr → Expr) [IsEctx K] {e : Expr} {Φ Ψ : Post GF} :
    wpWith MSpecs E prog e Ψ ∗ (∀ v, Ψ (.val v) -∗ wpWith MSpecs E prog (K (.val v)) Φ) ∗
      (Ψ .panic ={E}=∗ Φ .panic) ⊢ wpWith MSpecs E prog (K e) Φ := by
  refine (sep_mono_right (forall_intro fun r => ?_)).trans (wpWith_bind_wand_result_fupd K)
  rcases r with v | _
  · dsimp only [bindVal]; rw [fupd_wpWith]; exact sep_elim_left.trans (forall_elim v)
  · exact sep_elim_right

theorem wp_bind_wand (K : Expr → Expr) [IsEctx K] {e : Expr} {Φ Ψ : Post GF} :
    wp E prog e Ψ ∗ (∀ v, Ψ (.val v) -∗ wp E prog (K (.val v)) Φ) ∗
      (Ψ .panic ={E}=∗ Φ .panic) ⊢ wp E prog (K e) Φ :=
  wpWith_bind_wand K

/-- Chain an arbitrary (possibly spatial) specification `⊢ wpWith MSpecs E prog e Ψ` into an
    evaluation context `K`. -/
theorem wpWith_bind_spec (K : Expr → Expr) [IsEctx K] {P : IProp GF} {e : Expr} {Φ Ψ : Post GF}
    (hspec : ⊢ wpWith MSpecs E prog e Ψ)
    (hcont : P ⊢ ∀ v, Ψ (.val v) -∗ wpWith MSpecs E prog (K (.val v)) Φ)
    (hpanic : Ψ .panic ⊢ |={E}=> Φ .panic) :
    P ⊢ wpWith MSpecs E prog (K e) Φ := by
  refine .trans ?_ (wpWith_bind_wand K (Ψ := Ψ))
  refine emp_sep.2.trans (sep_mono hspec ?_)
  refine .trans ?_ (sep_mono hcont (entails_wand_emp hpanic))
  exact sep_emp.2

theorem wp_bind_spec (K : Expr → Expr) [IsEctx K] {P : IProp GF} {e : Expr} {Φ Ψ : Post GF}
    (hspec : ⊢ wp E prog e Ψ)
    (hcont : P ⊢ ∀ v, Ψ (.val v) -∗ wp E prog (K (.val v)) Φ)
    (hpanic : Ψ .panic ⊢ |={E}=> Φ .panic) :
    P ⊢ wp E prog (K e) Φ :=
  wpWith_bind_spec K hspec hcont hpanic

/-- Chain an arbitrary specification `⊢ wpWith MSpecs E prog e₁ Ψ` into `let x = e₁ in e₂`. -/
theorem wpWith_letIn_spec {P : IProp GF} {x : Var} {e₁ e₂ : Expr} {Φ Ψ : Post GF}
    (hspec : ⊢ wpWith MSpecs E prog e₁ Ψ)
    (hcont : P ⊢ ∀ v, Ψ (.val v) -∗ wpWith MSpecs E prog (e₂.subst x v) Φ)
    (hpanic : Ψ .panic ⊢ |={E}=> Φ .panic) :
    P ⊢ wpWith MSpecs E prog (.letIn x e₁ e₂) Φ := by
  refine wpWith_bind_spec (fun e => Expr.letIn x e e₂) hspec ?_ hpanic
  simp only [wpWith_letIn_val]
  exact hcont

theorem wp_letIn_spec {P : IProp GF} {x : Var} {e₁ e₂ : Expr} {Φ Ψ : Post GF}
    (hspec : ⊢ wp E prog e₁ Ψ)
    (hcont : P ⊢ ∀ v, Ψ (.val v) -∗ wp E prog (e₂.subst x v) Φ)
    (hpanic : Ψ .panic ⊢ |={E}=> Φ .panic) :
    P ⊢ wp E prog (.letIn x e₁ e₂) Φ :=
  wpWith_letIn_spec hspec hcont hpanic

/-- Pure spec chaining under a function-level evaluation context, in context `P`. -/
theorem wpWith_bind_pure_entails (K : Expr → Expr) [IsEctx K] {P : IProp GF} {e : Expr}
    {φ : RtVal → Prop} {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wpWith MSpecs E prog e (fun r => iprop(⌜φ r⌝)))
    (hnot_panic : ¬ φ .panic)
    (hcont : ∀ v, φ (.val v) → (P ⊢ wpWith MSpecs E prog (K (.val v)) Φ)) :
    P ⊢ wpWith MSpecs E prog (K e) Φ := by
  rw [wpWith_bind_ctx_eq K]
  refine wpWith_pure_spec_entails hwp fun r hr => ?_
  cases r with
  | panic => exact (hnot_panic hr).elim
  | val v => exact hcont v hr

theorem wp_bind_pure_entails (K : Expr → Expr) [IsEctx K] {P : IProp GF} {e : Expr}
    {φ : RtVal → Prop} {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wp E prog e (fun r => iprop(⌜φ r⌝)))
    (hnot_panic : ¬ φ .panic)
    (hcont : ∀ v, φ (.val v) → (P ⊢ wp E prog (K (.val v)) Φ)) :
    P ⊢ wp E prog (K e) Φ :=
  wpWith_bind_pure_entails K hwp hnot_panic hcont

/-- **Pure spec chaining** under a function-level evaluation context `K`. -/
theorem wpWith_bind_pure {K : Expr → Expr} [IsEctx K] {e : Expr}
    {φ : RtVal → Prop} {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wpWith MSpecs E prog e (fun r => iprop(⌜φ r⌝)))
    (hnot_panic : ¬ φ .panic)
    (hcont : ∀ v, φ (.val v) → (⊢@{IProp GF} wpWith MSpecs E prog (K (.val v)) Φ)) :
    ⊢@{IProp GF} wpWith MSpecs E prog (K e) Φ :=
  wpWith_bind_pure_entails K hwp hnot_panic hcont

theorem wp_bind_pure {K : Expr → Expr} [IsEctx K] {e : Expr}
    {φ : RtVal → Prop} {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wp E prog e (fun r => iprop(⌜φ r⌝)))
    (hnot_panic : ¬ φ .panic)
    (hcont : ∀ v, φ (.val v) → (⊢@{IProp GF} wp E prog (K (.val v)) Φ)) :
    ⊢@{IProp GF} wp E prog (K e) Φ :=
  wpWith_bind_pure hwp hnot_panic hcont

/-- Exact-value spec chaining under a function-level evaluation context, in context `P`. -/
theorem wpWith_bind_eq_val_entails (K : Expr → Expr) [IsEctx K] {P : IProp GF} {e : Expr} {v : Val}
    {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wpWith MSpecs E prog e (fun r => iprop(⌜r = .val v⌝)))
    (hcont : P ⊢ wpWith MSpecs E prog (K (.val v)) Φ) :
    P ⊢ wpWith MSpecs E prog (K e) Φ :=
  wpWith_bind_pure_entails K hwp nofun fun _ hv => by cases hv; exact hcont

theorem wp_bind_eq_val_entails (K : Expr → Expr) [IsEctx K] {P : IProp GF} {e : Expr} {v : Val}
    {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wp E prog e (fun r => iprop(⌜r = .val v⌝)))
    (hcont : P ⊢ wp E prog (K (.val v)) Φ) :
    P ⊢ wp E prog (K e) Φ :=
  wpWith_bind_eq_val_entails K hwp hcont

/-- **Exact-value spec chaining** under a function-level evaluation context `K`. -/
theorem wpWith_bind_eq_val {K : Expr → Expr} [IsEctx K] {e : Expr} {v : Val}
    {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wpWith MSpecs E prog e (fun r => iprop(⌜r = .val v⌝)))
    (hcont : ⊢@{IProp GF} wpWith MSpecs E prog (K (.val v)) Φ) :
    ⊢@{IProp GF} wpWith MSpecs E prog (K e) Φ :=
  wpWith_bind_eq_val_entails K hwp hcont

theorem wp_bind_eq_val {K : Expr → Expr} [IsEctx K] {e : Expr} {v : Val}
    {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wp E prog e (fun r => iprop(⌜r = .val v⌝)))
    (hcont : ⊢@{IProp GF} wp E prog (K (.val v)) Φ) :
    ⊢@{IProp GF} wp E prog (K e) Φ :=
  wpWith_bind_eq_val hwp hcont

/-- Pure spec chaining through `let x = e₁ in e₂`, in context `P`. -/
theorem wpWith_letIn_pure_entails {P : IProp GF} {x : Var} {e₁ e₂ : Expr} {φ : RtVal → Prop}
    {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wpWith MSpecs E prog e₁ (fun r => iprop(⌜φ r⌝)))
    (hnot_panic : ¬ φ .panic)
    (hcont : ∀ v, φ (.val v) → (P ⊢ wpWith MSpecs E prog (e₂.subst x v) Φ)) :
    P ⊢ wpWith MSpecs E prog (.letIn x e₁ e₂) Φ := by
  rw [wpWith_letIn]
  refine wpWith_pure_spec_entails hwp fun r hr => ?_
  cases r with
  | panic => exact (hnot_panic hr).elim
  | val v => exact hcont v hr

theorem wp_letIn_pure_entails {P : IProp GF} {x : Var} {e₁ e₂ : Expr} {φ : RtVal → Prop}
    {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wp E prog e₁ (fun r => iprop(⌜φ r⌝)))
    (hnot_panic : ¬ φ .panic)
    (hcont : ∀ v, φ (.val v) → (P ⊢ wp E prog (e₂.subst x v) Φ)) :
    P ⊢ wp E prog (.letIn x e₁ e₂) Φ :=
  wpWith_letIn_pure_entails hwp hnot_panic hcont

/-- **Pure spec chaining through `let`**: the pervasive sequencing construct of HLLC programs. -/
theorem wpWith_letIn_pure {x : Var} {e₁ e₂ : Expr} {φ : RtVal → Prop} {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wpWith MSpecs E prog e₁ (fun r => iprop(⌜φ r⌝)))
    (hnot_panic : ¬ φ .panic := by nofun)
    (hcont : ∀ v, φ (.val v) → (⊢@{IProp GF} wpWith MSpecs E prog (e₂.subst x v) Φ)) :
    ⊢@{IProp GF} wpWith MSpecs E prog (.letIn x e₁ e₂) Φ :=
  wpWith_letIn_pure_entails hwp hnot_panic hcont

theorem wp_letIn_pure {x : Var} {e₁ e₂ : Expr} {φ : RtVal → Prop} {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wp E prog e₁ (fun r => iprop(⌜φ r⌝)))
    (hnot_panic : ¬ φ .panic := by nofun)
    (hcont : ∀ v, φ (.val v) → (⊢@{IProp GF} wp E prog (e₂.subst x v) Φ)) :
    ⊢@{IProp GF} wp E prog (.letIn x e₁ e₂) Φ :=
  wpWith_letIn_pure hwp hnot_panic hcont

/-- Exact-value spec chaining through `let x = e₁ in e₂`, in context `P`. -/
theorem wpWith_letIn_eq_val_entails {P : IProp GF} {x : Var} {e₁ e₂ : Expr} {v : Val} {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wpWith MSpecs E prog e₁ (fun r => iprop(⌜r = .val v⌝)))
    (hcont : P ⊢ wpWith MSpecs E prog (e₂.subst x v) Φ) :
    P ⊢ wpWith MSpecs E prog (.letIn x e₁ e₂) Φ :=
  wpWith_letIn_pure_entails hwp nofun fun _ hv => by cases hv; exact hcont

theorem wp_letIn_eq_val_entails {P : IProp GF} {x : Var} {e₁ e₂ : Expr} {v : Val} {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wp E prog e₁ (fun r => iprop(⌜r = .val v⌝)))
    (hcont : P ⊢ wp E prog (e₂.subst x v) Φ) :
    P ⊢ wp E prog (.letIn x e₁ e₂) Φ :=
  wpWith_letIn_eq_val_entails hwp hcont

/-- **Exact-value spec chaining through `let`**. -/
theorem wpWith_letIn_eq_val {x : Var} {e₁ e₂ : Expr} {v : Val} {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wpWith MSpecs E prog e₁ (fun r => iprop(⌜r = .val v⌝)))
    (hcont : ⊢@{IProp GF} wpWith MSpecs E prog (e₂.subst x v) Φ) :
    ⊢@{IProp GF} wpWith MSpecs E prog (.letIn x e₁ e₂) Φ :=
  wpWith_letIn_eq_val_entails hwp hcont

theorem wp_letIn_eq_val {x : Var} {e₁ e₂ : Expr} {v : Val} {Φ : Post GF}
    (hwp : ⊢@{IProp GF} wp E prog e₁ (fun r => iprop(⌜r = .val v⌝)))
    (hcont : ⊢@{IProp GF} wp E prog (e₂.subst x v) Φ) :
    ⊢@{IProp GF} wp E prog (.letIn x e₁ e₂) Φ :=
  wpWith_letIn_eq_val hwp hcont

/-- Finishing a value goal with a pure postcondition. -/
theorem wpWith_val_pure {P : IProp GF} {v : Val} {φ : RtVal → Prop} (h : φ (.val v)) :
    P ⊢ wpWith MSpecs E prog (.val v) (fun r => iprop(⌜φ r⌝)) := by
  rw [wpWith_val]; exact (pure_intro h).trans fupd_intro

theorem wp_val_pure {P : IProp GF} {v : Val} {φ : RtVal → Prop} (h : φ (.val v)) :
    P ⊢ wp E prog (.val v) (fun r => iprop(⌜φ r⌝)) :=
  wpWith_val_pure h

end SpecChaining

/-! ## 11. Pure Loop Invariants -/

/-- Pure postcondition of a loop body w.r.t. a pure invariant `Inv` and the loop's own
    pure postcondition `φ`: `inl v_next` must re-establish `Inv v_next`, `inr v_out` must satisfy
    `φ (.val v_out)`, and a panic must satisfy `φ .panic`. -/
def LoopPost (Inv : Val → Prop) (φ : RtVal → Prop) : RtVal → Prop
  | .val (.inl v_next) => Inv v_next
  | .val (.inr v_out) => φ (.val v_out)
  | .panic => φ .panic
  | .val _ => False

@[simp] theorem LoopPost_inl (Inv : Val → Prop) (φ : RtVal → Prop) (v : Val) :
    LoopPost Inv φ (.val (.inl v)) = Inv v := rfl
@[simp] theorem LoopPost_inr (Inv : Val → Prop) (φ : RtVal → Prop) (v : Val) :
    LoopPost Inv φ (.val (.inr v)) = φ (.val v) := rfl
@[simp] theorem LoopPost_panic (Inv : Val → Prop) (φ : RtVal → Prop) :
    LoopPost Inv φ .panic = φ .panic := rfl
@[simp] theorem LoopPost_lit (Inv : Val → Prop) (φ : RtVal → Prop) (l : Lit) :
    LoopPost Inv φ (.val (.lit l)) = False := rfl
@[simp] theorem LoopPost_pair (Inv : Val → Prop) (φ : RtVal → Prop) (v₀ v₁ : Val) :
    LoopPost Inv φ (.val (.pair v₀ v₁)) = False := rfl
@[simp] theorem LoopPost_lam (Inv : Val → Prop) (φ : RtVal → Prop) (x : Var) (body : Expr) :
    LoopPost Inv φ (.val (.lam x body)) = False := rfl

/-- Pure loop-body postcondition when the loop is used as a (non-panicking) value producer:
    `inr v_out` must satisfy `ψ v_out`. -/
def LoopPostVal (Inv : Val → Prop) (ψ : Val → Prop) : RtVal → Prop
  | .val (.inl v_next) => Inv v_next
  | .val (.inr v_out) => ψ v_out
  | _ => False

@[simp] theorem LoopPostVal_inl (Inv : Val → Prop) (ψ : Val → Prop) (v : Val) :
    LoopPostVal Inv ψ (.val (.inl v)) = Inv v := rfl
@[simp] theorem LoopPostVal_inr (Inv : Val → Prop) (ψ : Val → Prop) (v : Val) :
    LoopPostVal Inv ψ (.val (.inr v)) = ψ v := rfl
@[simp] theorem LoopPostVal_panic (Inv : Val → Prop) (ψ : Val → Prop) :
    LoopPostVal Inv ψ .panic = False := rfl
@[simp] theorem LoopPostVal_lit (Inv : Val → Prop) (ψ : Val → Prop) (l : Lit) :
    LoopPostVal Inv ψ (.val (.lit l)) = False := rfl
@[simp] theorem LoopPostVal_pair (Inv : Val → Prop) (ψ : Val → Prop) (v₀ v₁ : Val) :
    LoopPostVal Inv ψ (.val (.pair v₀ v₁)) = False := rfl
@[simp] theorem LoopPostVal_lam (Inv : Val → Prop) (ψ : Val → Prop) (x : Var) (body : Expr) :
    LoopPostVal Inv ψ (.val (.lam x body)) = False := rfl

/-- Loop-body postcondition (in `IProp GF`) for a pure invariant `Inv` and an arbitrary loop
    postcondition `Φ`. -/
def loopPost {GF : BundledGFunctors} (Inv : Val → Prop) (Φ : Post GF) : Post GF
  | .val (.inl v_next) => iprop(⌜Inv v_next⌝)
  | .val (.inr v_out) => Φ (.val v_out)
  | .panic => Φ .panic
  | .val _ => iprop(False)

@[simp] theorem loopPost_inl {GF : BundledGFunctors} (Inv : Val → Prop) (Φ : Post GF) (v : Val) :
    loopPost Inv Φ (.val (.inl v)) = iprop(⌜Inv v⌝) := rfl
@[simp] theorem loopPost_inr {GF : BundledGFunctors} (Inv : Val → Prop) (Φ : Post GF) (v : Val) :
    loopPost Inv Φ (.val (.inr v)) = Φ (.val v) := rfl
@[simp] theorem loopPost_panic {GF : BundledGFunctors} (Inv : Val → Prop) (Φ : Post GF) :
    loopPost Inv Φ .panic = Φ .panic := rfl
@[simp] theorem loopPost_lit {GF : BundledGFunctors} (Inv : Val → Prop) (Φ : Post GF) (l : Lit) :
    loopPost Inv Φ (.val (.lit l)) = iprop(False) := rfl
@[simp] theorem loopPost_pair {GF : BundledGFunctors} (Inv : Val → Prop) (Φ : Post GF) (v₀ v₁ : Val) :
    loopPost Inv Φ (.val (.pair v₀ v₁)) = iprop(False) := rfl
@[simp] theorem loopPost_lam {GF : BundledGFunctors} (Inv : Val → Prop) (Φ : Post GF) (x : Var) (body : Expr) :
    loopPost Inv Φ (.val (.lam x body)) = iprop(False) := rfl

/-- Converting a pure `LoopPost` body postcondition into `loopPost`. -/
theorem loopPost_of_LoopPost {GF : BundledGFunctors} (Inv : Val → Prop) (φ : RtVal → Prop) (r : RtVal) :
    (iprop(⌜LoopPost Inv φ r⌝) : IProp GF) ⊢ loopPost Inv (fun r => iprop(⌜φ r⌝)) r := by
  rcases r with w | _
  · cases w <;> exact .rfl
  · exact .rfl

/-- `LoopPostVal Inv ψ` is `LoopPost Inv` for the value-only postcondition `∃ v, r = .val v ∧ ψ v`. -/
theorem LoopPostVal_imp_LoopPost (Inv : Val → Prop) (ψ : Val → Prop) (r : RtVal)
    (h : LoopPostVal Inv ψ r) : LoopPost Inv (fun r => ∃ v, r = .val v ∧ ψ v) r := by
  rcases r with w | _
  · cases w with
    | inl v => exact h
    | inr v => exact ⟨v, rfl, h⟩
    | _ => exact h.elim
  · exact h.elim

section PureLoops

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {MSpecs : MagicSpecs GF}
  {E : CoPset} {prog : Prog}

/-- **Pure loop invariant rule (arbitrary postcondition `Φ`)**: if `Inv v₀` holds and
    every body iteration from an `Inv`-state satisfies `loopPost Inv Φ`, then the loop satisfies `Φ`. -/
theorem wpWith_loop_inv_pure (Inv : Val → Prop) {x_acc : Var} {e_body : Expr} {v₀ : Val}
    {Φ : Post GF} (hinit : Inv v₀)
    (hbody : ∀ v, Inv v → ⊢ wpWith MSpecs E prog (e_body.subst x_acc v) (loopPost Inv Φ)) :
    ⊢ wpWith MSpecs E prog (.loop (.val v₀) x_acc e_body) Φ := by
  iapply (wpWith_loop_inv' (MSpecs := MSpecs) (E := E) (prog := prog)
      (fun v => iprop(⌜Inv v⌝)) x_acc e_body Φ) $$ [] %v₀
  · iintro !> %v %hv
    refine affine.trans ((hbody v hv).trans (wpWith_mono fun r => ?_))
    rcases r with w | _
    · cases w <;> exact .rfl
    · exact .rfl
  · exact pure_intro hinit

theorem wp_loop_inv_pure (Inv : Val → Prop) {x_acc : Var} {e_body : Expr} {v₀ : Val}
    {Φ : Post GF} (hinit : Inv v₀)
    (hbody : ∀ v, Inv v → ⊢ wp E prog (e_body.subst x_acc v) (loopPost Inv Φ)) :
    ⊢ wp E prog (.loop (.val v₀) x_acc e_body) Φ :=
  wpWith_loop_inv_pure Inv hinit hbody

/-- **Pure loop invariant rule for pure postconditions `⌜φ r⌝`**. -/
theorem wpWith_loop_pure_inv (Inv : Val → Prop) {x_acc : Var} {e_body : Expr} {v₀ : Val}
    {φ : RtVal → Prop} (hinit : Inv v₀)
    (hbody : ∀ v, Inv v →
      ⊢@{IProp GF} wpWith MSpecs E prog (e_body.subst x_acc v) (fun r => iprop(⌜LoopPost Inv φ r⌝))) :
    ⊢@{IProp GF} wpWith MSpecs E prog (.loop (.val v₀) x_acc e_body) (fun r => iprop(⌜φ r⌝)) :=
  wpWith_loop_inv_pure Inv hinit fun v hv =>
    (hbody v hv).trans (wpWith_mono fun r => loopPost_of_LoopPost Inv φ r)

theorem wp_loop_pure_inv (Inv : Val → Prop) {x_acc : Var} {e_body : Expr} {v₀ : Val}
    {φ : RtVal → Prop} (hinit : Inv v₀)
    (hbody : ∀ v, Inv v →
      ⊢@{IProp GF} wp E prog (e_body.subst x_acc v) (fun r => iprop(⌜LoopPost Inv φ r⌝))) :
    ⊢@{IProp GF} wp E prog (.loop (.val v₀) x_acc e_body) (fun r => iprop(⌜φ r⌝)) :=
  wpWith_loop_pure_inv Inv hinit hbody

/-- **Pure loop invariant rule for `let x = loop (val v₀) (x_acc => e_body) in e₂`**. -/
theorem wpWith_letIn_loop_inv {P : IProp GF} {x x_acc : Var} {e_body e₂ : Expr} {v₀ : Val}
    {Φ : Post GF} (Inv : Val → Prop) (ψ : Val → Prop) (hinit : Inv v₀)
    (hbody : ∀ v, Inv v →
      ⊢@{IProp GF} wpWith MSpecs E prog (e_body.subst x_acc v) (fun r => iprop(⌜LoopPostVal Inv ψ r⌝)))
    (hcont : ∀ v_out, ψ v_out → (P ⊢ wpWith MSpecs E prog (e₂.subst x v_out) Φ)) :
    P ⊢ wpWith MSpecs E prog (.letIn x (.loop (.val v₀) x_acc e_body) e₂) Φ := by
  refine wpWith_letIn_pure_entails (φ := fun r => ∃ v, r = .val v ∧ ψ v) ?_ (by nofun) ?_
  · exact wpWith_loop_pure_inv Inv hinit fun v hv =>
      (hbody v hv).trans (wpWith_mono fun r => pure_mono (LoopPostVal_imp_LoopPost Inv ψ r))
  · intro v hv
    obtain ⟨v', hv', hψ⟩ := hv
    cases hv'
    exact hcont _ hψ

theorem wp_letIn_loop_inv {P : IProp GF} {x x_acc : Var} {e_body e₂ : Expr} {v₀ : Val} {Φ : Post GF}
    (Inv : Val → Prop) (ψ : Val → Prop) (hinit : Inv v₀)
    (hbody : ∀ v, Inv v →
      ⊢@{IProp GF} wp E prog (e_body.subst x_acc v) (fun r => iprop(⌜LoopPostVal Inv ψ r⌝)))
    (hcont : ∀ v_out, ψ v_out → (P ⊢ wp E prog (e₂.subst x v_out) Φ)) :
    P ⊢ wp E prog (.letIn x (.loop (.val v₀) x_acc e_body) e₂) Φ :=
  wpWith_letIn_loop_inv Inv ψ hinit hbody hcont

-- ProofMode regression check: `imod` on `|={E}=> P` and `|==> R`, plus `iframe` directly on `wp`.
example {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {prog : Prog}
    (E : CoPset) (P R : IProp GF) (v : Val) :
    iprop((|={E}=> P) ∗ (|==> R) ⊢ HLLC_WP[prog] (.val v) @ E {{ r, P ∗ R ∗ ⌜r = .val v⌝ }}) := by
  iintro ⟨HP, HR⟩
  imod HP
  imod HR
  iframe HP HR
  rw [wp_val]
  exact (pure_intro rfl).trans fupd_intro

-- ProofMode regression check: `wpWith` + `wpWith_magic_hoare` + `HLLC_WP[prog; MSpecs]`.
example {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] {prog : Prog}
    (E : CoPset) (P : IProp GF) (Q : RtVal → IProp GF) :
    let spec : HoareMagicSpec GF := HoareMagicSpec.mkSimple (fun _ => P) (fun _ r => Q r)
    let MSpecs := MagicSpecs.single "oracle" spec
    iprop(P ⊢ HLLC_WP[prog; MSpecs] (.magic "oracle" .int []) @ E {{ r, Q r }}) := by
  intro spec MSpecs
  dsimp only [MSpecs, MagicSpecs.single]
  have h : (EctxItem.valExprs [] : List Expr) = [] := rfl
  rw [← h]
  iintro HP
  iapply (wpWith_magic_hoare (tbl := fun op' => if op' == "oracle" then some spec else none)
    (op := "oracle") (retTy := .int) (s := spec) rfl [] () (fun r => Q r))
  isplitl [HP]
  · dsimp only [spec, HoareMagicSpec.mkSimple]; iexact HP
  · iintro %r HQ; imodintro; dsimp only [spec, HoareMagicSpec.mkSimple]; iexact HQ

-- ProofMode regression check: `imod` and `iframe` directly on `wpM` without unfolding `wpM`.
example {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [HasMagicSpecs GF]
    {prog : Prog} (E : CoPset) (P R : IProp GF) (v : Val) :
    iprop((|={E}=> P) ∗ (|==> R) ⊢ wpM E prog (.val v) (fun r => iprop(P ∗ R ∗ ⌜r = .val v⌝))) := by
  iintro ⟨HP, HR⟩
  imod HP
  imod HR
  iframe HP HR
  rw [wpM, wpWith_val]
  exact (pure_intro rfl).trans fupd_intro

end PureLoops

end FixpointDef

end LeanDev.HLLC.Iris
