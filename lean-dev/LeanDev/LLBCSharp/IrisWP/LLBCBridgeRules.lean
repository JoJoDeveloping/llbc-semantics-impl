import LeanDev.LLBCSharp.IrisWP.OwnVal
import LeanDev.LLBCSharp.IrisWP.PureReorgRelFacts

/-!
# `LLBC.Iris` ↔ `OwnVal` / `LLBCSharp` WP Bridge Rules (`LLBCBridgeRules`)

Bridges `LLBCSharp` symbolic / place / operand / rvalue / branching / call-frame
judgments to `LLBC.Iris.WeakestPre` (`TWP` and `WP`) over `OwnValFrac` / `OwnVal`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris

/-! ## Section 1: Pure `LLBCSharp` ↔ `LLBC` / `PL` Translation & `OwnVal` Peek Helpers -/

@[simp] theorem toLLBCLit_ofSymbolicLit (l : LLBCSharp.Lit) :
    ofSymbolicLit l = toLLBCLit l := by
  cases l <;> rfl

@[simp] theorem toLLBCTy_ofSymbolicTy (τ : LLBCSharp.Ty) :
    (ofSymbolicTy τ).sizeof = τ.sizeof := by
  induction τ with
  | bool | int | unit | rawPtr _ | extern _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ => simp [ofSymbolicTy, LLBC.Ty.sizeof, LLBCSharp.Ty.sizeof, ih₀, ih₁]
  | sum τ₀ τ₁ ih₀ ih₁ => simp [ofSymbolicTy, LLBC.Ty.sizeof, LLBCSharp.Ty.sizeof, ih₀, ih₁]
  | ref _ τ _ | refMut _ τ _ => simp [ofSymbolicTy, LLBC.Ty.sizeof, LLBCSharp.Ty.sizeof]

@[simp] theorem compileFieldOffset_ofSymbolic (τ : LLBCSharp.Ty) (f : LLBCSharp.Field) :
    PL.compileFieldOffset (ofSymbolicTy τ) (ofSymbolicField f) =
      match f with
      | .fst => 0
      | .snd => τ.fstSize
      | .left => 1
      | .right => 1 := by
  cases f with
  | fst | left | right => rfl
  | snd =>
    cases τ <;> simp [PL.compileFieldOffset, ofSymbolicField, ofSymbolicTy,
      LLBC.Ty.fstSize, LLBCSharp.Ty.fstSize]

theorem LLBC.CopyVal.copy_self_of_copyVal {v v' : LLBC.Val} (h : LLBC.CopyVal v v') :
    LLBC.CopyVal v' v' := by
  induction h with
  | scalar l => exact .scalar l
  | rawPtr bi off => exact .rawPtr bi off
  | sharedBorrow ℓ => exact .sharedBorrow ℓ
  | ptr ℓ => exact .ptr ℓ
  | sharedLoan _ ih | loc _ ih => exact ih
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁

section BridgeVars

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
variable {s : Stuckness} {E : CoPset}

/-! ## Section 2: Program & Block Registration / Unregistration Frame Helpers -/

theorem llbcInv_unregister_blocks (hsub : ↑llbcN ⊆ E) :
    ∀ (blocks : List PL.BlockId) (vs : List LLBC.Val),
      blocks.length = vs.length →
      (∀ v ∈ vs, v.hasOuterLoan = Bool.false) →
      ⊢@{IProp GF} LLBCInv -∗ ([∗list] p ∈ blocks.zip vs, (p.1 ↦var p.2)) ={E}=∗
        ∃ bvs : List (PL.BlockId × PL.PLVal),
          ⌜bvs.map Prod.fst = blocks⌝ ∗ PL.Iris.ownBlocks bvs ∗
          ([∗list] v ∈ vs, ∃ u_drop, u_drop ↦anon v) := by
  intro blocks
  induction blocks with
  | nil =>
    intro vs hlen _
    cases vs <;> simp at hlen
    simp only [List.zip_nil_left, Algebra.BigOpL.bigOpL_nil]
    iintro _ _; imodintro; iexists []; simp only [List.map_nil, PL.Iris.ownBlocks_nil]
    isplit; · itrivial
    isplit <;> itrivial
  | cons bi bs ih =>
    intro vs hlen hloan
    cases vs with
    | nil => simp at hlen
    | cons v vs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, Algebra.BigOpL.bigOpL_cons]
      iintro #Hinv ⟨Hbi, Hbs⟩
      imod (llbcInv_unregister_block hsub (hloan v List.mem_cons_self)) $$ Hinv Hbi with
        ⟨%vs₀, %u_drop, %hlen₀, _, Hsz, Hsl, Hanon⟩
      imod (ih vs' hlen fun w hw => hloan w (List.mem_cons_of_mem _ hw)) $$ Hinv Hbs with
        ⟨%bvs', %hbvs', Hbvs', Hanons⟩
      imodintro
      iexists ((bi, vs₀) :: bvs')
      simp only [List.map_cons, PL.Iris.ownBlocks_cons, hlen₀]
      isplit; · ipureintro; congr 1
      isplitl [Hsz Hsl Hbvs']; · iframe Hsz Hsl Hbvs'
      · isplitl [Hanon]; · iexists u_drop; iexact Hanon
        · iexact Hanons

/-! ## Section 3: Place Resolution (`ResolvePlace` / `ReadPlace` → `HasHoleAddr` / `HasShrHoleAddr`) -/

theorem resolvePlace_owned_hole_facts {Ω : LLBCSharp.State}
    {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    (hres : LLBCSharp.ResolvePlace Ω k p h) (hk : k ≠ .imm) :
    h.root = .id (.var p.rootVar) ∧ (holeToValHole h).insideSharedValue = Bool.false := by
  refine (@LLBCSharp.ResolvePlace.rec Ω
    (fun k p h _ => k ≠ LLBCSharp.Cap.imm →
      h.root = LLBCSharp.HoleRoot.id (.var p.rootVar) ∧
        (holeToValHole h).insideSharedValue = Bool.false)
    (fun k p h _ => k ≠ LLBCSharp.Cap.imm →
      h.root = LLBCSharp.HoleRoot.id (.var p.rootVar) ∧
        (holeToValHole h).insideSharedValue = Bool.false)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) hres hk
  · intro _ _ _ _ _; exact ⟨rfl, rfl⟩
  · intro _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)
  · intro _ _ _ _ ih; exact ih
  · intro _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)

/-! ### General Place Resolution (`ResolvePlace`, including `derefSharedBorrow` & `sharedLoan`) -/

/-! ## Section 4: CPS Operand, Rvalue, Branch, and Assignment Bridge Rules -/

theorem twp_operand_left_cps {env : PL.Iris.VarEnv} {op : LLBC.Operand} {τ₁ : LLBC.Ty}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimeOperand env op) @ s; E
      [{ w, ∃ v vs₀, ⌜w = .val vs₀ ∧ v.sizeof = (PL.compileOperand op).sizeof⌝ ∗
          HasValConcretizes v vs₀ ∗
          (HasValConcretizes (.left v τ₁) (PL.Cell.false :: (vs₀ ++ (PL.compileOperand op).sumPad τ₁.sizeof)) -∗
            Φ (.val (PL.Cell.false :: (vs₀ ++ (PL.compileOperand op).sumPad τ₁.sizeof)))) }] ⊢
      WP (toRuntimeOperand env (.left op τ₁)) @ s; E [{ Φ }] := by
  iintro Hwp
  rw [toRuntimeOperand_left]
  rw [← show (PL.Iris.EctxItem.splatR [.false]).fillItem
      ((toRuntimeOperand env op).splat (.val (.val ((PL.compileOperand op).sumPad τ₁.sizeof)))) =
    (PL.Iris.Expr.val (.val [.false])).splat
      ((toRuntimeOperand env op).splat (.val (.val ((PL.compileOperand op).sumPad τ₁.sizeof)))) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.splatR [.false]))
  rw [← show (PL.Iris.EctxItem.splatL (.val (.val ((PL.compileOperand op).sumPad τ₁.sizeof)))).fillItem
      (toRuntimeOperand env op) =
    (toRuntimeOperand env op).splat (.val (.val ((PL.compileOperand op).sumPad τ₁.sizeof))) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.splatL (.val (.val ((PL.compileOperand op).sumPad τ₁.sizeof)))))
  iapply twp.wand $$ Hwp
  iintro %w ⟨%v, %vs₀, ⟨%hw, %hsz⟩, #Hvc, Hk⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_splat
  iapply PL.Iris.twp_splat
  rw [show [PL.Cell.false] ++ (vs₀ ++ (PL.compileOperand op).sumPad τ₁.sizeof) =
      PL.Cell.false :: (vs₀ ++ (PL.compileOperand op).sumPad τ₁.sizeof) from rfl]
  iapply Hk
  dsimp only [HasValConcretizes]
  iexists vs₀, ((PL.compileOperand op).sumPad τ₁.sizeof)
  isplit
  · ipureintro; refine ⟨rfl, ?_⟩
    dsimp [PL.Operand.sumPad]; simp [List.length_replicate, hsz]; omega
  · iexact Hvc

theorem twp_operand_right_cps {env : PL.Iris.VarEnv} {op : LLBC.Operand} {τ₀ : LLBC.Ty}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimeOperand env op) @ s; E
      [{ w, ∃ v vs₀, ⌜w = .val vs₀ ∧ v.sizeof = (PL.compileOperand op).sizeof⌝ ∗
          HasValConcretizes v vs₀ ∗
          (HasValConcretizes (.right v τ₀) (PL.Cell.true :: (vs₀ ++ (PL.compileOperand op).sumPad τ₀.sizeof)) -∗
            Φ (.val (PL.Cell.true :: (vs₀ ++ (PL.compileOperand op).sumPad τ₀.sizeof)))) }] ⊢
      WP (toRuntimeOperand env (.right op τ₀)) @ s; E [{ Φ }] := by
  iintro Hwp
  rw [toRuntimeOperand_right]
  rw [← show (PL.Iris.EctxItem.splatR [.true]).fillItem
      ((toRuntimeOperand env op).splat (.val (.val ((PL.compileOperand op).sumPad τ₀.sizeof)))) =
    (PL.Iris.Expr.val (.val [.true])).splat
      ((toRuntimeOperand env op).splat (.val (.val ((PL.compileOperand op).sumPad τ₀.sizeof)))) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.splatR [.true]))
  rw [← show (PL.Iris.EctxItem.splatL (.val (.val ((PL.compileOperand op).sumPad τ₀.sizeof)))).fillItem
      (toRuntimeOperand env op) =
    (toRuntimeOperand env op).splat (.val (.val ((PL.compileOperand op).sumPad τ₀.sizeof))) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.splatL (.val (.val ((PL.compileOperand op).sumPad τ₀.sizeof)))))
  iapply twp.wand $$ Hwp
  iintro %w ⟨%v, %vs₀, ⟨%hw, %hsz⟩, #Hvc, Hk⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_splat
  iapply PL.Iris.twp_splat
  rw [show [PL.Cell.true] ++ (vs₀ ++ (PL.compileOperand op).sumPad τ₀.sizeof) =
      PL.Cell.true :: (vs₀ ++ (PL.compileOperand op).sumPad τ₀.sizeof) from rfl]
  iapply Hk
  dsimp only [HasValConcretizes]
  iexists vs₀, ((PL.compileOperand op).sumPad τ₀.sizeof)
  isplit
  · ipureintro; refine ⟨rfl, ?_⟩
    dsimp [PL.Operand.sumPad]; simp [List.length_replicate, hsz]; omega
  · iexact Hvc

theorem twp_operand_pair_cps {env : PL.Iris.VarEnv} {op₀ op₁ : LLBC.Operand}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimeOperand env op₀) @ s; E
      [{ w₀, ∃ v₀ vs₀, ⌜w₀ = .val vs₀⌝ ∗ HasValConcretizes v₀ vs₀ ∗
          WP (toRuntimeOperand env op₁) @ s; E
            [{ w₁, ∃ v₁ vs₁, ⌜w₁ = .val vs₁⌝ ∗ HasValConcretizes v₁ vs₁ ∗
                (HasValConcretizes (.pair v₀ v₁) (vs₀ ++ vs₁) -∗ Φ (.val (vs₀ ++ vs₁))) }] }] ⊢
      WP (toRuntimeOperand env (.pair op₀ op₁)) @ s; E [{ Φ }] := by
  iintro Hwp
  rw [toRuntimeOperand_pair]
  rw [← show (PL.Iris.EctxItem.splatL (toRuntimeOperand env op₁)).fillItem (toRuntimeOperand env op₀) =
      (toRuntimeOperand env op₀).splat (toRuntimeOperand env op₁) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.splatL (toRuntimeOperand env op₁)))
  iapply twp.wand $$ Hwp
  iintro %w₀ ⟨%v₀, %vs₀, %hw₀, #Hvc₀, Hwp₁⟩; subst hw₀
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.splatR vs₀).fillItem (toRuntimeOperand env op₁) =
      (PL.Iris.Expr.val (.val vs₀)).splat (toRuntimeOperand env op₁) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.splatR vs₀))
  iapply twp.wand $$ Hwp₁
  iintro %w₁ ⟨%v₁, %vs₁, %hw₁, #Hvc₁, Hk⟩; subst hw₁
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_splat
  iapply Hk
  dsimp only [HasValConcretizes]
  iexists vs₀, vs₁
  isplit
  · ipureintro; rfl
  · iframe Hvc₀ Hvc₁

theorem hasValConcretizes_lit_bool_inv {b : Bool} {vs : PL.PLVal} :
    HasValConcretizes (GF := GF) (.lit (.bool b)) vs ⊢ ⌜vs = PL.PLVal.int (if b then 1 else 0)⌝ := by
  dsimp only [HasValConcretizes]; exact BI.entails_refl

theorem twp_rval_unop_cps {env : PL.Iris.VarEnv} {uop : LLBC.UnOp} {o : LLBC.Operand}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimeOperand env o) @ s; E
      [{ w, ∃ n : Int, ⌜w = .val (PL.PLVal.int n)⌝ ∗
          Φ (.val (PL.Iris.evalUnOp (PL.compileUnOp uop) n)) }] ⊢
      WP (toRuntimeRval env (.unop uop o)) @ s; E [{ Φ }] := by
  iintro Hwp
  rw [toRuntimeRval_unop,
    ← show (PL.Iris.EctxItem.unop (PL.compileUnOp uop)).fillItem (toRuntimeOperand env o) =
      .unop (PL.compileUnOp uop) (toRuntimeOperand env o) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.unop (PL.compileUnOp uop)))
  iapply twp.wand $$ Hwp
  iintro %w ⟨%n, %hw, HΦ⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_unop
  iexact HΦ

theorem twp_rval_binop_cps {env : PL.Iris.VarEnv} {bop : LLBC.BinOp} {o₀ o₁ : LLBC.Operand}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimeOperand env o₀) @ s; E
      [{ w₀, ∃ n₀ : Int, ⌜w₀ = .val (PL.PLVal.int n₀)⌝ ∗
          WP (toRuntimeOperand env o₁) @ s; E
            [{ w₁, ∃ n₁ : Int, ⌜w₁ = .val (PL.PLVal.int n₁)⌝ ∗
                Φ (.val (PL.Iris.evalBinOp (PL.compileBinOp bop) n₀ n₁)) }] }] ⊢
      WP (toRuntimeRval env (.binop bop o₀ o₁)) @ s; E [{ Φ }] := by
  iintro Hwp
  rw [toRuntimeRval_binop,
    ← show (PL.Iris.EctxItem.binopL (PL.compileBinOp bop) (toRuntimeOperand env o₁)).fillItem
        (toRuntimeOperand env o₀) =
      .binop (PL.compileBinOp bop) (toRuntimeOperand env o₀) (toRuntimeOperand env o₁) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.binopL (PL.compileBinOp bop) (toRuntimeOperand env o₁)))
  iapply twp.wand $$ Hwp
  iintro %w₀ ⟨%n₀, %hw₀, Hwp₁⟩; subst hw₀
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.binopR (PL.compileBinOp bop) (PL.PLVal.int n₀)).fillItem
        (toRuntimeOperand env o₁) =
      .binop (PL.compileBinOp bop) (.val (.val (PL.PLVal.int n₀))) (toRuntimeOperand env o₁) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.binopR (PL.compileBinOp bop) (PL.PLVal.int n₀)))
  iapply twp.wand $$ Hwp₁
  iintro %w₁ ⟨%n₁, %hw₁, HΦ⟩; subst hw₁
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_binop
  iexact HΦ

theorem twp_place_proj_zero_fupd_cps {env : PL.Iris.VarEnv} {p : LLBC.Place}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimePlace env p) @ s; E
      [{ w, ∃ a, ⌜w = .val [.ptr a]⌝ ∗ |={E}=> Φ (.val [.ptr a]) }] ⊢
      WP ((toRuntimePlace env p).proj 0) @ s; E [{ Φ }] := by
  iintro Hwp
  rw [← show (PL.Iris.EctxItem.proj 0).fillItem (toRuntimePlace env p) =
      (toRuntimePlace env p).proj 0 from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.proj 0))
  iapply twp.wand $$ Hwp
  iintro %w ⟨%a, %hw, HΦ⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply Iris.twp.twp_fupd
  iapply PL.Iris.twp_proj
  rw [PL.Addr.shift_zero]
  iexact HΦ

theorem evalUnOp_neg (n : Int) :
    PL.Iris.evalUnOp (PL.compileUnOp .neg) n = PL.PLVal.int (-n) := rfl

theorem evalUnOp_not (b : Bool) :
    PL.Iris.evalUnOp (PL.compileUnOp .not) (if b then 1 else 0) =
      PL.PLVal.int (if !b then 1 else 0) := by
  cases b <;> rfl

theorem evalBinOp_add (n₀ n₁ : Int) :
    PL.Iris.evalBinOp (PL.compileBinOp .add) n₀ n₁ = PL.PLVal.int (n₀ + n₁) := rfl

theorem evalBinOp_sub (n₀ n₁ : Int) :
    PL.Iris.evalBinOp (PL.compileBinOp .sub) n₀ n₁ = PL.PLVal.int (n₀ - n₁) := rfl

theorem evalBinOp_mul (n₀ n₁ : Int) :
    PL.Iris.evalBinOp (PL.compileBinOp .mul) n₀ n₁ = PL.PLVal.int (n₀ * n₁) := rfl

theorem evalBinOp_le (n₀ n₁ : Int) :
    PL.Iris.evalBinOp (PL.compileBinOp .le) n₀ n₁ =
      PL.PLVal.int (if decide (n₀ ≤ n₁) then 1 else 0) := by
  dsimp only [PL.Iris.evalBinOp, PL.compileBinOp]; split <;> simp_all

theorem evalBinOp_eq (n₀ n₁ : Int) :
    PL.Iris.evalBinOp (PL.compileBinOp .eq) n₀ n₁ =
      PL.PLVal.int (if decide (n₀ = n₁) then 1 else 0) := by
  dsimp only [PL.Iris.evalBinOp, PL.compileBinOp]; split <;> simp_all

theorem twp_rval_op_cps {env : PL.Iris.VarEnv} {o : LLBC.Operand} {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimeOperand env o) @ s; E [{ Φ }] ⊢
      WP (toRuntimeRval env (.op o)) @ s; E [{ Φ }] :=
  twp_rval_op

def CallArgsWP (fnName : FunName) (Φ : PL.Iris.RtVal → IProp GF) :
    List PL.PLVal → List PL.Iris.Expr → IProp GF
  | before, [] => iprop(WP (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs before)) @ s; E {{ Φ }})
  | before, e :: after =>
      iprop(WP e @ s; E {{ w, ∃ v, ⌜w = .val v⌝ ∗ CallArgsWP fnName Φ (before ++ [v]) after }})

theorem wp_call_eval_args (fnName : FunName) (Φ : PL.Iris.RtVal → IProp GF) :
    ∀ (after : List PL.Iris.Expr) (before : List PL.PLVal),
      CallArgsWP (s := s) (E := E) fnName Φ before after ⊢
        WP (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs before ++ after)) @ s; E {{ Φ }} := by
  intro after
  induction after with
  | nil =>
    intro before
    simp only [CallArgsWP, List.append_nil]
    exact BI.entails_refl
  | cons e after ih =>
    intro before
    dsimp only [CallArgsWP]
    iintro H
    rw [← show (PL.Iris.EctxItem.callArg fnName before after).fillItem e =
        PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs before ++ e :: after) from rfl]
    iapply (PL.Iris.wp_bind_fillItem (.callArg fnName before after))
    iapply wp_wand $$ H
    iintro %w ⟨%v, %hw, Hrest⟩; subst hw
    dsimp only [PL.Iris.EctxItem.fillItem]
    have heq : PL.Iris.EctxItem.valExprs before ++ PL.Iris.Expr.val (PL.Iris.RtVal.val v) :: after =
        PL.Iris.EctxItem.valExprs (before ++ [v]) ++ after := by
      simp [PL.Iris.EctxItem.valExprs_append, PL.Iris.EctxItem.valExprs_cons,
        PL.Iris.EctxItem.valExprs_nil]
    rw [heq]
    iapply ih
    iexact Hrest

theorem wp_ite_cps {env : PL.Iris.VarEnv} {cond : LLBC.Operand} {s₀ s₁ : LLBC.Stmt}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (toRuntimeOperand env cond) @ s; E
      {{ w, ∃ n : Int, ⌜w = .val (PL.PLVal.int n)⌝ ∗
          if n ≠ 0 then ▷ WP (toRuntimeStmt env s₀) @ s; E {{ Φ }}
          else ▷ WP (toRuntimeStmt env s₁) @ s; E {{ Φ }} }} ⊢
      WP (toRuntimeStmt env (.ite cond s₀ s₁)) @ s; E {{ Φ }} := by
  iintro Hwp
  rw [toRuntimeStmt_ite,
    ← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₀) (toRuntimeStmt env s₁)).fillItem
        (toRuntimeOperand env cond) =
      (toRuntimeOperand env cond).ite (toRuntimeStmt env s₀) (toRuntimeStmt env s₁) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.ite (toRuntimeStmt env s₀) (toRuntimeStmt env s₁)))
  iapply wp_wand $$ Hwp
  iintro %w ⟨%n, %hw, Hbr⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  by_cases hn : n = 0
  · subst hn
    have hbr_ent : iprop(if (0 : Int) ≠ 0 then ▷ WP (toRuntimeStmt env s₀) @ s; E {{ Φ }}
        else ▷ WP (toRuntimeStmt env s₁) @ s; E {{ Φ }}) ⊢
        ▷ WP (toRuntimeStmt env s₁) @ s; E {{ Φ }} := by simp
    icases hbr_ent $$ Hbr with Hbr'
    iapply PL.Iris.wp_ite_false; iexact Hbr'
  · have hbr_ent : iprop(if n ≠ 0 then ▷ WP (toRuntimeStmt env s₀) @ s; E {{ Φ }}
        else ▷ WP (toRuntimeStmt env s₁) @ s; E {{ Φ }}) ⊢
        ▷ WP (toRuntimeStmt env s₀) @ s; E {{ Φ }} := by simp [hn]
    icases hbr_ent $$ Hbr with Hbr'
    iapply (PL.Iris.wp_ite_true hn); iexact Hbr'

end BridgeVars

end LeanDev.LLBCSharp.IrisWP
