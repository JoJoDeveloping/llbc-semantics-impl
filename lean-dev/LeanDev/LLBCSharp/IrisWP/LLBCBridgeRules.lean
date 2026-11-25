import LeanDev.LLBCSharp.IrisWP.OwnVal
import LeanDev.LLBCSharp.IrisWP.PureReorgRelFacts

/-!
# `LLBC.Iris` ↔ `OwnVal` / `LLBCSharp` WP Bridge Rules (`LLBCBridgeRules`)

Bridges `LLBCSharp` symbolic / place / operand / rvalue / branching / call-frame
judgments to `LLBC.Iris.WeakestPre` (`LTWP γt`, `LWP γt`, `LUpd γt`, `TWP`, and `WP`)
over `OwnValFrac` / `OwnVal`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris

/-! ## Section 1: Pure `LLBCSharp` ↔ `LLBC` / `PL` Translation & `OwnVal` Peek Helpers -/

@[simp] theorem toLLBCLit_ofSymbolicLit (l : LLBCSharp.Lit) :
    ofSymbolicLit l = toLLBCLit l := by
  cases l <;> rfl

theorem ofSymbolicTy_eq_toLLBCTy (τ : LLBCSharp.Ty) :
    ofSymbolicTy τ = toLLBCTy τ := by
  induction τ <;> simp [ofSymbolicTy, toLLBCTy, *]

@[simp] theorem toLLBCTy_ofSymbolicTy (τ : LLBCSharp.Ty) :
    (ofSymbolicTy τ).sizeof = τ.sizeof :=
  ofSymbolicTy_sizeof τ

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

/-- Unregister a list of call-frame blocks `(p.1 ↦var[γt] p.2)` from `LLBCThread γt` (`==∗`),
    packing each value into a fresh anonymous binding `u_drop ↦anon[γt] v`. -/
theorem llbcThread_unregister_blocks_bupd {γt : LLBC.ThreadId} :
    ∀ (blocks : List PL.BlockId) (vs : List LLBC.Val),
      blocks.length = vs.length →
      (∀ v ∈ vs, v.hasOuterLoan = Bool.false) →
      ⊢@{IProp GF} LLBCThread γt -∗ ([∗list] p ∈ blocks.zip vs, (p.1 ↦var[γt] p.2)) ==∗
        LLBCThread γt ∗
        ∃ bvs : List (PL.BlockId × PL.PLVal),
          ⌜bvs.map Prod.fst = blocks⌝ ∗ PL.Iris.ownBlocks bvs ∗
          ([∗list] v ∈ vs, ∃ u_drop, u_drop ↦anon[γt] v) := by
  intro blocks
  induction blocks with
  | nil =>
    intro vs hlen _
    cases vs <;> simp at hlen
    simp only [List.zip_nil_left, Algebra.BigOpL.bigOpL_nil]
    iintro Hth _; imodintro; iframe Hth
    iexists []; simp only [List.map_nil, PL.Iris.ownBlocks_nil]
    isplit; · itrivial
    isplit <;> itrivial
  | cons bi bs ih =>
    intro vs hlen hloan
    cases vs with
    | nil => simp at hlen
    | cons v vs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, Algebra.BigOpL.bigOpL_cons]
      iintro Hth ⟨Hbi, Hbs⟩
      imod (llbcThread_unregister_block_bupd (hloan v List.mem_cons_self)) $$ Hth Hbi with
        ⟨Hth₁, %vs₀, %u_drop, %hlen₀, _, Hsz, Hsl, Hanon⟩
      imod (ih vs' hlen fun w hw => hloan w (List.mem_cons_of_mem _ hw)) $$ Hth₁ Hbs with
        ⟨Hth₂, %bvs', %hbvs', Hbvs', Hanons⟩
      imodintro
      iframe Hth₂
      iexists ((bi, vs₀) :: bvs')
      simp only [List.map_cons, PL.Iris.ownBlocks_cons, hlen₀]
      isplit; · ipureintro; congr 1
      isplitl [Hsz Hsl Hbvs']; · iframe Hsz Hsl Hbvs'
      · isplitl [Hanon]; · iexists u_drop; iexact Hanon
        · iexact Hanons

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) unregistering a list of call-frame
    blocks `(p.1 ↦var[γt] p.2)` into anonymous bindings `u_drop ↦anon[γt] v`. -/
theorem llbcThread_unregister_blocks {γt : LLBC.ThreadId}
    (blocks : List PL.BlockId) (vs : List LLBC.Val)
    (hlen : blocks.length = vs.length)
    (hloan : ∀ v ∈ vs, v.hasOuterLoan = Bool.false) :
    ⊢@{IProp GF} ([∗list] p ∈ blocks.zip vs, (p.1 ↦var[γt] p.2)) -∗
      LUpd γt E iprop(∃ bvs : List (PL.BlockId × PL.PLVal),
        ⌜bvs.map Prod.fst = blocks⌝ ∗ PL.Iris.ownBlocks bvs ∗
        ([∗list] v ∈ vs, ∃ u_drop, u_drop ↦anon[γt] v)) :=
  LUpd_bupd (llbcThread_unregister_blocks_bupd blocks vs hlen hloan)

/-- Unregister a list of call-frame blocks `(p.1 ↦var[γt] p.2)` from `LLBCThread γt` (`==∗`)
    into detached `ownVal γt v vs_v` payloads. -/
theorem llbcThread_unregister_blocks_to_ownVal_bupd {γt : LLBC.ThreadId} :
    ∀ (blocks : List PL.BlockId) (vs : List LLBC.Val),
      blocks.length = vs.length →
      (∀ v ∈ vs, v.hasOuterLoan = Bool.false) →
      ⊢@{IProp GF} LLBCThread γt -∗ ([∗list] p ∈ blocks.zip vs, (p.1 ↦var[γt] p.2)) ==∗
        LLBCThread γt ∗
        ∃ bvs : List (PL.BlockId × PL.PLVal),
          ⌜bvs.map Prod.fst = blocks⌝ ∗ PL.Iris.ownBlocks bvs ∗
          ([∗list] v ∈ vs, ∃ vs_v, ownVal γt v vs_v) := by
  intro blocks
  induction blocks with
  | nil =>
    intro vs hlen _
    cases vs <;> simp at hlen
    simp only [List.zip_nil_left, Algebra.BigOpL.bigOpL_nil]
    iintro Hth _; imodintro; iframe Hth
    iexists []; simp only [List.map_nil, PL.Iris.ownBlocks_nil]
    isplit; · itrivial
    isplit <;> itrivial
  | cons bi bs ih =>
    intro vs hlen hloan
    cases vs with
    | nil => simp at hlen
    | cons v vs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, Algebra.BigOpL.bigOpL_cons]
      iintro Hth ⟨Hbi, Hbs⟩
      imod (llbcThread_unregister_block_to_ownVal_bupd (hloan v List.mem_cons_self)) $$ Hth Hbi with
        ⟨Hth₁, %vs₀, %hlen₀, Hsz, Hsl, Hown⟩
      imod (ih vs' hlen fun w hw => hloan w (List.mem_cons_of_mem _ hw)) $$ Hth₁ Hbs with
        ⟨Hth₂, %bvs', %hbvs', Hbvs', Howns⟩
      imodintro
      iframe Hth₂
      iexists ((bi, vs₀) :: bvs')
      simp only [List.map_cons, PL.Iris.ownBlocks_cons, hlen₀]
      isplit; · ipureintro; congr 1
      isplitl [Hsz Hsl Hbvs']; · iframe Hsz Hsl Hbvs'
      · isplitl [Hown]; · iexists vs₀; iexact Hown
        · iexact Howns

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) unregistering a list of call-frame
    blocks `(p.1 ↦var[γt] p.2)` into detached `ownVal γt v vs_v` payloads. -/
theorem llbcThread_unregister_blocks_to_ownVal {γt : LLBC.ThreadId}
    (blocks : List PL.BlockId) (vs : List LLBC.Val)
    (hlen : blocks.length = vs.length)
    (hloan : ∀ v ∈ vs, v.hasOuterLoan = Bool.false) :
    ⊢@{IProp GF} ([∗list] p ∈ blocks.zip vs, (p.1 ↦var[γt] p.2)) -∗
      LUpd γt E iprop(∃ bvs : List (PL.BlockId × PL.PLVal),
        ⌜bvs.map Prod.fst = blocks⌝ ∗ PL.Iris.ownBlocks bvs ∗
        ([∗list] v ∈ vs, ∃ vs_v, ownVal γt v vs_v)) :=
  LUpd_bupd (llbcThread_unregister_blocks_to_ownVal_bupd blocks vs hlen hloan)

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

/-! ## Section 4: Operand / Rvalue Helper Facts and Call-Argument Evaluation

The compositional operand, rvalue, place-projection and `ite` rules used by the soundness proofs
are the ones from `LLBC.Iris.WeakestPre` (`ltwp_operand_left`, `twp_operand_left`,
`ltwp_rval_unop`, `twp_rval_unop`, `ltwp_place_proj`, `twp_place_proj`,
`ltwp_place_proj_zero`, `twp_place_proj_zero`, `lwp_ite`, `wp_ite`, ...). -/

theorem hasValConcretizes_lit_bool_inv {b : Bool} {vs : PL.PLVal} :
    HasValConcretizes (GF := GF) (.lit (.bool b)) vs ⊢ ⌜vs = PL.PLVal.int (if b then 1 else 0)⌝ := by
  dsimp only [HasValConcretizes]; exact BI.entails_refl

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

def CallArgsLWP (γt : LLBC.ThreadId) (fnName : FunName) (Φ : PL.Iris.RtVal → IProp GF) :
    List PL.PLVal → List PL.Iris.Expr → IProp GF
  | before, [] =>
      iprop(LWP γt (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs before)) s E Φ)
  | before, e :: after =>
      iprop(LWP γt e s E (fun w =>
        iprop(∃ v, ⌜w = .val v⌝ ∗ CallArgsLWP γt fnName Φ (before ++ [v]) after)))

theorem lwp_call_eval_args {γt : LLBC.ThreadId} (fnName : FunName) (Φ : PL.Iris.RtVal → IProp GF) :
    ∀ (after : List PL.Iris.Expr) (before : List PL.PLVal),
      CallArgsLWP (s := s) (E := E) γt fnName Φ before after ⊢
        LWP γt (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs before ++ after)) s E Φ := by
  intro after
  induction after with
  | nil =>
    intro before
    simp only [CallArgsLWP, List.append_nil]
    exact BI.entails_refl
  | cons e after ih =>
    intro before
    dsimp only [CallArgsLWP]
    iintro H
    rw [← show (PL.Iris.EctxItem.callArg fnName before after).fillItem e =
        PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs before ++ e :: after) from rfl]
    iapply (lwp_bind_fillItem (.callArg fnName before after))
    iapply lwp_wand $$ H
    iintro %w ⟨%v, %hw, Hrest⟩; subst hw
    dsimp only [PL.Iris.EctxItem.fillItem]
    have heq : PL.Iris.EctxItem.valExprs before ++ PL.Iris.Expr.val (PL.Iris.RtVal.val v) :: after =
        PL.Iris.EctxItem.valExprs (before ++ [v]) ++ after := by
      simp [PL.Iris.EctxItem.valExprs_append, PL.Iris.EctxItem.valExprs_cons,
        PL.Iris.EctxItem.valExprs_nil]
    rw [heq]
    iapply ih
    iexact Hrest

def CallArgsLTWP (γt : LLBC.ThreadId) (fnName : FunName) (Φ : PL.Iris.RtVal → IProp GF) :
    List PL.PLVal → List PL.Iris.Expr → IProp GF
  | before, [] =>
      iprop(LTWP γt (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs before)) s E Φ)
  | before, e :: after =>
      iprop(LTWP γt e s E (fun w =>
        iprop(∃ v, ⌜w = .val v⌝ ∗ CallArgsLTWP γt fnName Φ (before ++ [v]) after)))

theorem ltwp_call_eval_args {γt : LLBC.ThreadId} (fnName : FunName) (Φ : PL.Iris.RtVal → IProp GF) :
    ∀ (after : List PL.Iris.Expr) (before : List PL.PLVal),
      CallArgsLTWP (s := s) (E := E) γt fnName Φ before after ⊢
        LTWP γt (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs before ++ after)) s E Φ := by
  intro after
  induction after with
  | nil =>
    intro before
    simp only [CallArgsLTWP, List.append_nil]
    exact BI.entails_refl
  | cons e after ih =>
    intro before
    dsimp only [CallArgsLTWP]
    iintro H
    rw [← show (PL.Iris.EctxItem.callArg fnName before after).fillItem e =
        PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs before ++ e :: after) from rfl]
    iapply (ltwp_bind_fillItem (.callArg fnName before after))
    iapply ltwp_wand $$ H
    iintro %w ⟨%v, %hw, Hrest⟩; subst hw
    dsimp only [PL.Iris.EctxItem.fillItem]
    have heq : PL.Iris.EctxItem.valExprs before ++ PL.Iris.Expr.val (PL.Iris.RtVal.val v) :: after =
        PL.Iris.EctxItem.valExprs (before ++ [v]) ++ after := by
      simp [PL.Iris.EctxItem.valExprs_append, PL.Iris.EctxItem.valExprs_cons,
        PL.Iris.EctxItem.valExprs_nil]
    rw [heq]
    iapply ih
    iexact Hrest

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

end BridgeVars

end LeanDev.LLBCSharp.IrisWP
