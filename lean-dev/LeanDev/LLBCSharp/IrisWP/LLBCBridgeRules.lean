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

/-! ## Section 5: `Val.symB`, `SymCtx`, `SymTyMatches*`, and `ValMatchesLLBC*` Helpers -/

theorem valContainsSymB_of_lookup {σ : LLBCSharp.SymId} :
    ∀ {vh : LLBCSharp.ValHole} {v w : LLBCSharp.Val},
      v.lookup vh = some w → valContainsSymB σ w = Bool.true → valContainsSymB σ v = Bool.true
  | .here, _, _, hlook, hsym => by
    simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hsym
  | .step vh δ, v, w, hlook, hsym => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlook
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hlook; cases hlook
      | some u =>
        rw [hm] at hlook; cases u <;> try cases hlook
        all_goals
          apply valContainsSymB_of_lookup hm
          first
          | exact hsym
          | (change (_ || _) = Bool.true; simp [hsym])

theorem SymTyMatchesOwn.sum_cases {τ₀ τ₁ : LLBCSharp.Ty} {lv : LLBC.Val} {dv : DataVal}
    (h : SymTyMatchesOwn (.sum τ₀ τ₁) lv dv) :
    (∃ v₀ τ₁_llbc dv₀, lv = .left v₀ τ₁_llbc ∧ dv = .inl dv₀ ∧
      SymTyMatchesOwn τ₀ v₀ dv₀ ∧ τ₁_llbc.sizeof = τ₁.sizeof) ∨
    (∃ v₁ τ₀_llbc dv₁, lv = .right v₁ τ₀_llbc ∧ dv = .inr dv₁ ∧
      SymTyMatchesOwn τ₁ v₁ dv₁ ∧ τ₀_llbc.sizeof = τ₀.sizeof) := by
  cases h with
  | left h₀ hsz₁ => exact Or.inl ⟨_, _, _, rfl, rfl, h₀, hsz₁⟩
  | right h₁ hsz₀ => exact Or.inr ⟨_, _, _, rfl, rfl, h₁, hsz₀⟩

theorem SymTyMatchesShr.sum_cases {τ₀ τ₁ : LLBCSharp.Ty} {lv : LLBC.Val} {dv : DataVal}
    (h : SymTyMatchesShr (.sum τ₀ τ₁) lv dv) :
    (∃ u₀ τ₁_llbc dv₀, lv = .left u₀ τ₁_llbc ∧ dv = .inl dv₀ ∧
      SymTyMatchesShr τ₀ u₀ dv₀ ∧ τ₁_llbc.sizeof = τ₁.sizeof) ∨
    (∃ u₁ τ₀_llbc dv₁, lv = .right u₁ τ₀_llbc ∧ dv = .inr dv₁ ∧
      SymTyMatchesShr τ₁ u₁ dv₁ ∧ τ₀_llbc.sizeof = τ₀.sizeof) := by
  cases h with
  | left h₀ hsz₁ => exact Or.inl ⟨_, _, _, rfl, rfl, h₀, hsz₁⟩
  | right h₁ hsz₀ => exact Or.inr ⟨_, _, _, rfl, rfl, h₁, hsz₀⟩

theorem ValMatchesLLBCShr.symB_inv {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty} {u_pl : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hm : ValMatchesLLBCShr L S ρ (.symB σ τ) u_pl hv S_sym) :
    ∃ shrOrig,
      ρ.lookup? (.sym σ) = some hv ∧
      S_sym σ = some (.shared u_pl shrOrig) ∧
      SymTyMatchesShr τ u_pl hv ∧
      SymShrTokMatch shrOrig (symShrLeaves τ u_pl hv) ∧
      u_pl.sizeof = τ.sizeof :=
  hm

theorem ValMatchesLLBCOwn.symB_inv {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty} {u_pl : LLBC.Val} {hv : DataVal} {S_sym : SymCtx}
    (hm : ValMatchesLLBCOwn L S ρ (.symB σ τ) u_pl hv S_sym) :
    ∃ shrOrig,
      ρ.lookup? (.sym σ) = some hv ∧
      S_sym σ = some (.owned u_pl shrOrig) ∧
      SymTyMatchesOwn τ u_pl hv ∧
      SymShrTokMatch shrOrig (symShrLeaves τ u_pl hv) ∧
      u_pl.sizeof = τ.sizeof :=
  hm

theorem ValMatchesLLBCShr.stripLoans_sym {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {u : LLBCSharp.Val} {u_pl : LLBC.Val} {hu : DataVal} {σ : LLBCSharp.SymId}
    {τ : LLBCSharp.Ty} {S_sym : SymCtx}
    (hm : ValMatchesLLBCShr L S ρ u u_pl hu S_sym) (hstrip : u.stripLoans = .sym σ τ) :
    ρ.lookup? (.sym σ) = some hu ∧ ShrPlainValTy τ u_pl hu ∧ u_pl.sizeof = τ.sizeof := by
  induction u generalizing u_pl with
  | sym σ' τ' =>
    simp only [LLBCSharp.Val.stripLoans, LLBCSharp.Val.sym.injEq] at hstrip
    rcases hstrip with ⟨rfl, rfl⟩; exact hm
  | loanShr _ w ih =>
    simp only [LLBCSharp.Val.stripLoans] at hstrip; exact ih hm.2 hstrip
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _
  | pair _ _ | left _ _ | right _ _ | borrowMut _ _ | symB _ _ =>
    simp [LLBCSharp.Val.stripLoans] at hstrip

theorem ValMatchesLLBCOwn.stripLoans_sym {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {u : LLBCSharp.Val} {u_pl : LLBC.Val} {hu : DataVal} {σ : LLBCSharp.SymId}
    {τ : LLBCSharp.Ty} {S_sym : SymCtx}
    (hm : ValMatchesLLBCOwn L S ρ u u_pl hu S_sym) (hstrip : u.stripLoans = .sym σ τ) :
    ρ.lookup? (.sym σ) = some hu := by
  induction u generalizing u_pl with
  | sym σ' τ' =>
    simp only [LLBCSharp.Val.stripLoans, LLBCSharp.Val.sym.injEq] at hstrip
    rcases hstrip with ⟨rfl, rfl⟩; exact hm.1
  | loanShr _ w _ =>
    simp only [LLBCSharp.Val.stripLoans] at hstrip
    exact (ValMatchesLLBCShr.stripLoans_sym hm.2 hstrip).1
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _
  | pair _ _ | left _ _ | right _ _ | borrowMut _ _ | symB _ _ =>
    simp [LLBCSharp.Val.stripLoans] at hstrip

theorem ValMatchesLLBCShr.stripLoans_symB {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {u : LLBCSharp.Val} {u_pl : LLBC.Val} {hu : DataVal} {σ : LLBCSharp.SymId}
    {τ : LLBCSharp.Ty} {S_sym : SymCtx}
    (hm : ValMatchesLLBCShr L S ρ u u_pl hu S_sym) (hstrip : u.stripLoans = .symB σ τ) :
    ∃ shrOrig,
      ρ.lookup? (.sym σ) = some hu ∧
      S_sym σ = some (.shared u_pl shrOrig) ∧
      SymTyMatchesShr τ u_pl hu ∧
      SymShrTokMatch shrOrig (symShrLeaves τ u_pl hu) ∧
      u_pl.sizeof = τ.sizeof := by
  induction u generalizing u_pl with
  | symB σ' τ' =>
    simp only [LLBCSharp.Val.stripLoans, LLBCSharp.Val.symB.injEq] at hstrip
    rcases hstrip with ⟨rfl, rfl⟩; exact hm
  | loanShr _ w ih =>
    simp only [LLBCSharp.Val.stripLoans] at hstrip; exact ih hm.2 hstrip
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _
  | pair _ _ | left _ _ | right _ _ | borrowMut _ _ | sym _ _ =>
    simp [LLBCSharp.Val.stripLoans] at hstrip

theorem ValMatchesLLBCOwn.stripLoans_symB {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {u : LLBCSharp.Val} {u_pl : LLBC.Val} {hu : DataVal} {σ : LLBCSharp.SymId}
    {τ : LLBCSharp.Ty} {S_sym : SymCtx}
    (hm : ValMatchesLLBCOwn L S ρ u u_pl hu S_sym) (hstrip : u.stripLoans = .symB σ τ) :
    ρ.lookup? (.sym σ) = some hu ∧
      ∃ shrOrig,
        (S_sym σ = some (.owned u_pl shrOrig) ∧ SymTyMatchesOwn τ u_pl hu ∧
          SymShrTokMatch shrOrig (symShrLeaves τ u_pl hu) ∧ u_pl.sizeof = τ.sizeof) ∨
        (S_sym σ = some (.shared u_pl shrOrig) ∧ SymTyMatchesShr τ u_pl hu ∧
          SymShrTokMatch shrOrig (symShrLeaves τ u_pl hu) ∧ u_pl.sizeof = τ.sizeof) := by
  induction u generalizing u_pl with
  | symB σ' τ' =>
    simp only [LLBCSharp.Val.stripLoans, LLBCSharp.Val.symB.injEq] at hstrip
    rcases hstrip with ⟨rfl, rfl⟩
    rcases hm with ⟨shr, hlook, hs, hmatch, htok, hsz⟩
    exact ⟨hlook, shr, Or.inl ⟨hs, hmatch, htok, hsz⟩⟩
  | loanShr _ w _ =>
    simp only [LLBCSharp.Val.stripLoans] at hstrip
    rcases ValMatchesLLBCShr.stripLoans_symB hm.2 hstrip with ⟨shr, hlook, hs, hmatch, htok, hsz⟩
    exact ⟨hlook, shr, Or.inr ⟨hs, hmatch, htok, hsz⟩⟩
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _
  | pair _ _ | left _ _ | right _ _ | borrowMut _ _ | sym _ _ =>
    simp [LLBCSharp.Val.stripLoans] at hstrip

theorem OwnValLoanFrac.symB_inv {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty}
    {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx} :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan (.symB σ τ) v_llbc hv S_sym ⊢
      ∃ shrOrig,
        ⌜ρ.lookup? (.sym σ) = some hv ∧
          S_sym σ = some (.owned v_llbc shrOrig) ∧
          SymTyMatchesOwn τ v_llbc hv ∧
          SymShrTokMatch shrOrig (symShrLeaves τ v_llbc hv) ∧
          v_llbc.sizeof = τ.sizeof ∧
          f_bor = FracMap.empty ∧
          f_loan = FracMap.empty⌝ := by
  dsimp only [OwnValLoanFrac]; exact .rfl

theorem OwnValFrac.symB_inv {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f : FracMap} {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty}
    {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx} :
    OwnValFrac (GF := GF) γt L S ρ f (.symB σ τ) v_llbc hv S_sym ⊢
      ∃ shrOrig,
        ⌜ρ.lookup? (.sym σ) = some hv ∧
          S_sym σ = some (.owned v_llbc shrOrig) ∧
          SymTyMatchesOwn τ v_llbc hv ∧
          SymShrTokMatch shrOrig (symShrLeaves τ v_llbc hv) ∧
          v_llbc.sizeof = τ.sizeof ∧
          f = FracMap.empty⌝ := by
  unfold OwnValFrac
  iintro ⟨%_, H⟩
  icases OwnValLoanFrac.symB_inv $$ H with ⟨%shrOrig, %hp⟩
  iexists shrOrig; ipureintro
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩

theorem OwnShrPayload.symB_inv {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty}
    {v_llbc : LLBC.Val} {hv : DataVal} {S_sym : SymCtx} :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a f_bor f_loan (.symB σ τ) v_llbc hv S_sym ⊢
      ∃ shrOrig,
        ⌜ρ.lookup? (.sym σ) = some hv ∧
          S_sym σ = some (.shared v_llbc shrOrig) ∧
          SymTyMatchesShr τ v_llbc hv ∧
          SymShrTokMatch shrOrig (symShrLeaves τ v_llbc hv) ∧
          v_llbc.sizeof = τ.sizeof ∧
          f_bor = FracMap.empty ∧
          f_loan = FracMap.empty⌝ ∗
        shrValCellsN γt q_amb.val a v_llbc := by
  dsimp only [OwnShrPayload]; exact .rfl

/-! ## Section 6: Keyed Shared/Reserved Borrow & `.symB` Hole Creation Rules -/

/-- Cofinite keyed `LUpd` creating a fresh detached shared loan `.loanShr ℓ_fresh v` (`ℓ_fresh ∉ L`)
    at `(loc, vh)` via `shareValCells_keyed`, yielding `ShareKeysMatch adtEnv v u_shr`. -/
theorem reorg_create_shr_loan_cofinite_keyed (L : List LLBC.Loan) {γt : LLBC.ThreadId}
    {loc : RtLoc} {v_loc v : LLBC.Val} {vh : LLBC.ValHole} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some v)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBC.Iris.HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc[γt] v_loc) -∗
      LLBC.Iris.LUpd γt E iprop(∃ ℓ_fresh u_shr v_loc',
        ⌜ℓ_fresh ∉ L ∧
          ShareKeysMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v u_shr ∧
          v_loc.update vh (.loanShr ℓ_fresh v) = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc') ∗
        (ℓ_fresh ↦addr a) ∗
        (ℓ_fresh ↦shr[γt] u_shr)) := by
  unfold LLBC.Iris.LUpd
  iintro #Hha Hpt Hth
  have Hstep :
      ∀ (hll_loc : v_loc.isLLBC = Bool.true),
        ⊢@{IProp GF} LLBC.Iris.locCells γt loc v_loc -∗ LLBC.Iris.HasHoleAddr loc v_loc vh a ={E}=∗
          ∃ v_loc', ⌜v_loc'.isLLBC = Bool.true⌝ ∗ LLBC.Iris.locCells γt loc v_loc' ∗
            (∃ ℓ_fresh u_shr,
              ⌜ℓ_fresh ∉ L ∧
                ShareKeysMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v u_shr ∧
                v_loc.update vh (.loanShr ℓ_fresh v) = some v_loc'⌝ ∗
              (ℓ_fresh ↦addr a) ∗
              (ℓ_fresh ↦shr[γt] u_shr)) := by
    intro hll_loc
    have hisLLBC_v : v.isLLBC = Bool.true := LLBC.Val.lookup_isLLBC hll_loc hlook
    iintro Hc #Hha
    ieval (unfold LLBC.Iris.locCells) at Hc
    icases Hc with ⟨Hsz, Hv_root⟩
    icases LLBC.Iris.ownValCellsOpt_lookup_addr_acc vh hlook hnotShr $$ Hha Hv_root with ⟨Hv, Hclose_v⟩
    imod (LLBC.Iris.loanAddrTok_alloc_cofinite L a) with ⟨%ℓ_fresh, %hnotL, #Htok⟩
    imod (shareValCells_keyed (E := E) hisLLBC_v) $$ Hv with ⟨%u_shr, %hk, Hshr⟩
    obtain ⟨v_loc', hupd, _⟩ := LLBC.Val.update_lookup_self v_loc vh hlook (.loanShr ℓ_fresh v)
    have hsz_loc' : v_loc'.sizeof = v_loc.sizeof := LLBC.Val.update_sizeof_eq hlook hupd rfl
    have hisLLBC_loc' : v_loc'.isLLBC = Bool.true :=
      LLBC.Val.update_isLLBC (w := .loanShr ℓ_fresh v) hll_loc hisLLBC_v hupd
    imodintro
    iexists v_loc'
    isplit; · ipureintro; exact hisLLBC_loc'
    isplitl [Hsz Hclose_v]
    · unfold LLBC.Iris.locCells
      rw [hsz_loc']
      iframe Hsz
      iapply Hclose_v $$ %(.loanShr ℓ_fresh v) %v_loc' []
      · ipureintro; exact ⟨rfl, hupd⟩
      · dsimp only [LLBC.Iris.ownValCells]; iexact Htok
    · iexists ℓ_fresh, u_shr
      isplit; · ipureintro; exact ⟨hnotL, hk, hupd⟩
      iframe Htok
      unfold LLBC.Iris.shrLoanTok
      iexists a; iframe Htok Hshr
  imod (LLBC.Iris.llbcThread_update_loc_fupd Hstep) $$ Hth Hpt Hha with
    ⟨Hth', %v_loc', Hpt', %ℓ_fresh, %u_shr, %hp, #Htok, Hshr⟩
  imodintro
  iframe Hth'
  iexists ℓ_fresh, u_shr, v_loc'
  iframe Hpt' Htok Hshr
  ipureintro; exact hp

/-- Keyed `LUpd` creating a fresh detached shared loan `.loanShr ℓ_fresh v` at `(loc, vh)`. -/
theorem reorg_create_shr_loan_keyed {γt : LLBC.ThreadId}
    {loc : RtLoc} {v_loc v : LLBC.Val} {vh : LLBC.ValHole} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some v)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBC.Iris.HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc[γt] v_loc) -∗
      LLBC.Iris.LUpd γt E iprop(∃ ℓ_fresh u_shr v_loc',
        ⌜ShareKeysMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v u_shr ∧
          v_loc.update vh (.loanShr ℓ_fresh v) = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc') ∗
        (ℓ_fresh ↦addr a) ∗
        (ℓ_fresh ↦shr[γt] u_shr)) := by
  unfold LLBC.Iris.LUpd
  iintro #Hha Hpt Hth
  ihave Hlup := (reorg_create_shr_loan_cofinite_keyed (E := E) [] hlook hnotShr) $$ Hha Hpt
  ieval (unfold LLBC.Iris.LUpd) at Hlup
  imod Hlup $$ Hth with ⟨Hth', %ℓ_fresh, %u_shr, %v_loc', ⟨-, %hk, %hupd⟩, Hrest⟩
  imodintro
  iframe Hth'
  iexists ℓ_fresh, u_shr, v_loc'
  iframe Hrest
  ipureintro; exact ⟨hk, hupd⟩

/-- Keyed `LUpd` creating a fresh shared or reserved borrow at `(loc, vh)`, yielding
    `ShareKeysMatch adtEnv u u_shr` for Stage 1a `.symB` wrapping. -/
theorem llbcThread_sharedReservedBorrow_keyed {γt : LLBC.ThreadId} (isRes : Bool)
    {loc : RtLoc} {v_loc u : LLBC.Val} {vh : LLBC.ValHole} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBC.Iris.HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc[γt] v_loc) -∗
      LLBC.Iris.LUpd γt E iprop(∃ ℓ u_anon u_shr v_loc',
        ⌜ShareKeysMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) u u_shr ∧
          v_loc.update vh (.loanShr ℓ u) = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc') ∗
        (ℓ ↦shr[γt] u_shr) ∗
        (u_anon ↦anon[γt] (LLBC.Iris.borrowShrResVal isRes ℓ)) ∗
        (ℓ ↦addr a) ∗
        LLBC.Iris.HasValConcretizes (LLBC.Iris.borrowShrResVal isRes ℓ) [.ptr a]) := by
  iintro #Hha Hloc_pt
  imod (reorg_create_shr_loan_keyed hlook hnotShr) $$ Hha Hloc_pt with
    ⟨%ℓ, %u_shr, %v_loc', ⟨%hk, %hupd⟩, Hloc_pt', #Htok, Hshr⟩
  imod (LLBC.Iris.llbcThread_alloc_borrowShrRes isRes) $$ Htok with ⟨%u_anon, Hanon_pt, #Hvc⟩
  iapply LLBC.Iris.LUpd_intro
  iexists ℓ, u_anon, u_shr, v_loc'
  iframe Hloc_pt' Hshr Hanon_pt Htok Hvc
  ipureintro; exact ⟨hk, hupd⟩

/-- Stage 1a `.symB`-linear top-level `.loanShr` creation at hole `vh`:
    wraps `u` at `vh` inside `.loanShr ℓ_new u`, updating `S_sym` via `ShareSymRel`
    for all owned `.symB` nodes inside `u` while preserving all sibling `.symB` nodes of `v`. -/
theorem valSymBLinear_of_lookup :
    ∀ {vh : LLBCSharp.ValHole} {v u : LLBCSharp.Val},
      valSymBLinear v = Bool.true → v.lookup vh = some u → valSymBLinear u = Bool.true
  | .here, _, _, hlin, hlook => by
    simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hlin
  | .step vh δ, v, u, hlin, hlook => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlook
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hlook; cases hlook
      | some w =>
        rw [hm] at hlook
        have hw := valSymBLinear_of_lookup hlin hm
        cases w <;> simp at hlook
        all_goals
          subst hlook
          first
          | exact (valSymBLinear_pair hw).1
          | exact (valSymBLinear_pair hw).2.1
          | exact hw

/-- `.symB`-linear hole focusing outside shared values (`vh.insideSharedValue = Bool.false`),
    allowing the replacement value `w` to transition `S_sym → S_sym'` on `.symB` nodes
    inside `u` while keeping sibling `.symB` nodes in `v` unchanged. -/
theorem OwnValLoanFrac.lookup_update_acc_symB {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {f_bor f_loan : FracMap}
    {v u : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {vh : LLBCSharp.ValHole} {S_sym : SymCtx}
    (hlin : valSymBLinear v = Bool.true)
    (hlook : v.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      ∃ u_llbc hu fb_u fb_ctx fl_u fl_ctx,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧
          dataValLookup? hv vh = some hu ∧
          f_bor = FracMap.add fb_u fb_ctx ∧
          f_loan = FracMap.add fl_u fl_ctx ∧
          (∀ ℓ, (fl_ctx ℓ).isSome = Bool.true → u.countLoanShr ℓ < v.countLoanShr ℓ)⌝ ∗
        OwnValLoanFrac γt L S ρ fb_u fl_u u u_llbc hu S_sym ∗
        (∀ (L' : LLBCSharp.Loan → LLBC.Loan) (S' : ShrCtx) (ρ' : DataEnv) (S_sym' : SymCtx)
           w w_llbc hw fb_w fl_w v',
          ⌜v.update vh w = some v' ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) ∧
            (∀ ℓ, v.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) ∧
            (∀ σ, v.containsSym σ = Bool.true → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ)) ∧
            (∀ σ, valContainsSymB σ v = Bool.true → valContainsSymB σ u = Bool.false →
              S_sym' σ = S_sym σ)⌝ -∗
          OwnValLoanFrac γt L' S' ρ' fb_w fl_w w w_llbc hw S_sym' -∗
          ∃ v_llbc' hv',
            ⌜v_llbc.update (toLLBCValHole vh) w_llbc = some v_llbc' ∧
              dataValUpdate? hv vh hw = some hv'⌝ ∗
            OwnValLoanFrac γt L' S' ρ' (FracMap.add fb_w fb_ctx) (FracMap.add fl_w fl_ctx) v' v_llbc' hv' S_sym') := by
  induction vh generalizing u with
  | here =>
    simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlook; subst hlook
    iintro Hv
    iexists v_llbc, hv, f_bor, FracMap.empty, f_loan, FracMap.empty
    isplitl []
    · ipureintro; refine ⟨rfl, rfl, by simp, by simp, fun ℓ hs => by simp at hs⟩
    isplitl [Hv]; · iexact Hv
    · iintro %L' %S' %ρ' %S_sym' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, _⟩ Hw
      simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; subst hupd
      iexists w_llbc, hw
      isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
      rw [FracMap.add_empty, FracMap.add_empty]; iexact Hw
  | step vh δ ih =>
    cases δ <;> simp only [LLBCSharp.ValHole.insideSharedValue, Bool.or_eq_false_iff] at hnotShr
    · -- `.fst`
      have hns₀ : vh.insideSharedValue = Bool.false := hnotShr.2
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i u₀ v₁ hpair; cases hlook
      have hlin_p := valSymBLinear_of_lookup hlin hpair
      have hdisj := (valSymBLinear_pair hlin_p).2.2
      iintro Hv
      icases ih hpair hns₀ $$ Hv with
        ⟨%p_llbc, %hp, %fb_p, %fb_ctx₀, %fl_p, %fl_ctx₀,
         ⟨%hplook, %hhlook, %hfbp, %hflp, %hcnt₀⟩, Hp, Hclose₀⟩
      dsimp only [OwnValLoanFrac]
      icases Hp with ⟨%u₀_llbc, %v₁_llbc, %hu₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp_pair, Hu₀, Hv₁⟩
      rcases hp_pair with ⟨rfl, rfl, rfl, rfl⟩
      icases OwnValLoanFrac.frac_loan_isSome_iff $$ Hv₁ with %hfl₁_dom
      iexists u₀_llbc, hu₀, fb₀, (FracMap.add fb₁ fb_ctx₀), fl₀, (FracMap.add fl₁ fl_ctx₀)
      isplitl []
      · ipureintro
        refine ⟨by simp [LLBC.Val.lookup, toLLBCValStep, hplook],
          by simp [dataValLookup?, hhlook],
          by rw [hfbp, FracMap.add_assoc],
          by rw [hflp, FracMap.add_assoc], ?_⟩
        intro ℓ hs
        rw [FracMap.isSome_add, Bool.or_eq_true] at hs
        have hle_p := val_lookup_countLoanShr_le (ℓ := ℓ) hpair
        simp only [LLBCSharp.Val.countLoanShr] at hle_p
        rcases hs with hs₁ | hs₀
        · rw [hfl₁_dom ℓ] at hs₁
          have hp₁ := val_countLoanShr_pos_iff.mp hs₁; omega
        · have hlt := hcnt₀ ℓ hs₀
          simp only [LLBCSharp.Val.countLoanShr] at hlt; omega
      isplitl [Hu₀]; · iexact Hu₀
      · iintro %L' %S' %ρ' %S_sym' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hsym, %hsymC⟩ Hw
        simp only [LLBCSharp.Val.update, hpair] at hupd
        have hL₁ : ∀ ℓ, v₁.containsLoan ℓ = Bool.true → L ℓ = L' ℓ := fun ℓ hc =>
          (hL ℓ (val_lookup_containsLoan hpair (by simp [LLBCSharp.Val.containsLoan, hc]))).symm
        have hS₁ : ∀ ℓ, v₁.containsLoan ℓ = Bool.true → S ℓ = S' ℓ := fun ℓ hc =>
          (hS ℓ (val_lookup_containsLoan hpair (by simp [LLBCSharp.Val.containsLoan, hc]))).symm
        have hsym₁ : ∀ σ, v₁.containsSym σ = Bool.true → ρ.lookup? (.sym σ) = ρ'.lookup? (.sym σ) :=
          fun σ hc => (hsym σ (val_lookup_containsSym hpair (by simp [LLBCSharp.Val.containsSym, hc]))).symm
        have hsymC₁ : ∀ σ, valContainsSymB σ v₁ = Bool.true → S_sym σ = S_sym' σ := fun σ hc => by
          have hf₀ : valContainsSymB σ u = Bool.false := by
            cases h₀ : valContainsSymB σ u
            · rfl
            · exact absurd hc (by simp [hdisj σ h₀])
          exact (hsymC σ (valContainsSymB_of_lookup hpair (by simp [valContainsSymB, hc])) hf₀).symm
        have hsymC_p : ∀ σ, valContainsSymB σ v = Bool.true →
            valContainsSymB σ (.pair u v₁) = Bool.false → S_sym' σ = S_sym σ := fun σ hv_c hp_c => by
          simp only [valContainsSymB, Bool.or_eq_false_iff] at hp_c
          exact hsymC σ hv_c hp_c.1
        ihave Hv₁' := (OwnValLoanFrac.congr_LS hL₁ hS₁ hsym₁).trans
          (OwnValLoanFrac.congr_symCtx_of_symB hsymC₁).mp $$ Hv₁
        icases Hclose₀ $$ %L' %S' %ρ' %S_sym' %(.pair w v₁) %(.pair w_llbc v₁_llbc) %(.pair hw hv₁)
            %(FracMap.add fb_w fb₁) %(FracMap.add fl_w fl₁) %v' [] [Hw Hv₁'] with
          ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
        · ipureintro; exact ⟨hupd, hL, hS, hsym, hsymC_p⟩
        · dsimp only [OwnValLoanFrac]
          iexists w_llbc, v₁_llbc, hw, hv₁, fb_w, fb₁, fl_w, fl₁
          iframe Hw Hv₁'; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
        · iexists v_llbc', hv'
          isplitl []
          · ipureintro; exact ⟨by simp [LLBC.Val.update, toLLBCValStep, hplook, hv_upd'],
              by simp [dataValUpdate?, hhlook, hh_upd']⟩
          rw [← FracMap.add_assoc, ← FracMap.add_assoc]; iexact Hv'
    · -- `.snd`
      have hns₀ : vh.insideSharedValue = Bool.false := hnotShr.2
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ u₁ hpair; cases hlook
      have hlin_p := valSymBLinear_of_lookup hlin hpair
      have hdisj := (valSymBLinear_pair hlin_p).2.2
      iintro Hv
      icases ih hpair hns₀ $$ Hv with
        ⟨%p_llbc, %hp, %fb_p, %fb_ctx₀, %fl_p, %fl_ctx₀,
         ⟨%hplook, %hhlook, %hfbp, %hflp, %hcnt₀⟩, Hp, Hclose₀⟩
      dsimp only [OwnValLoanFrac]
      icases Hp with ⟨%v₀_llbc, %u₁_llbc, %hv₀, %hu₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp_pair, Hv₀, Hu₁⟩
      rcases hp_pair with ⟨rfl, rfl, rfl, rfl⟩
      icases OwnValLoanFrac.frac_loan_isSome_iff $$ Hv₀ with %hfl₀_dom
      iexists u₁_llbc, hu₁, fb₁, (FracMap.add fb₀ fb_ctx₀), fl₁, (FracMap.add fl₀ fl_ctx₀)
      isplitl []
      · ipureintro
        refine ⟨by simp [LLBC.Val.lookup, toLLBCValStep, hplook],
          by simp [dataValLookup?, hhlook],
          by rw [hfbp, FracMap.add_comm fb₀ fb₁, FracMap.add_assoc],
          by rw [hflp, FracMap.add_comm fl₀ fl₁, FracMap.add_assoc], ?_⟩
        intro ℓ hs
        rw [FracMap.isSome_add, Bool.or_eq_true] at hs
        have hle_p := val_lookup_countLoanShr_le (ℓ := ℓ) hpair
        simp only [LLBCSharp.Val.countLoanShr] at hle_p
        rcases hs with hs₁ | hs₀
        · rw [hfl₀_dom ℓ] at hs₁
          have hp₀ := val_countLoanShr_pos_iff.mp hs₁; omega
        · have hlt := hcnt₀ ℓ hs₀
          simp only [LLBCSharp.Val.countLoanShr] at hlt; omega
      isplitl [Hu₁]; · iexact Hu₁
      · iintro %L' %S' %ρ' %S_sym' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hsym, %hsymC⟩ Hw
        simp only [LLBCSharp.Val.update, hpair] at hupd
        have hL₀ : ∀ ℓ, v₀.containsLoan ℓ = Bool.true → L ℓ = L' ℓ := fun ℓ hc =>
          (hL ℓ (val_lookup_containsLoan hpair (by simp [LLBCSharp.Val.containsLoan, hc]))).symm
        have hS₀ : ∀ ℓ, v₀.containsLoan ℓ = Bool.true → S ℓ = S' ℓ := fun ℓ hc =>
          (hS ℓ (val_lookup_containsLoan hpair (by simp [LLBCSharp.Val.containsLoan, hc]))).symm
        have hsym₀ : ∀ σ, v₀.containsSym σ = Bool.true → ρ.lookup? (.sym σ) = ρ'.lookup? (.sym σ) :=
          fun σ hc => (hsym σ (val_lookup_containsSym hpair (by simp [LLBCSharp.Val.containsSym, hc]))).symm
        have hsymC₀ : ∀ σ, valContainsSymB σ v₀ = Bool.true → S_sym σ = S_sym' σ := fun σ hc =>
          (hsymC σ (valContainsSymB_of_lookup hpair (by simp [valContainsSymB, hc])) (hdisj σ hc)).symm
        have hsymC_p : ∀ σ, valContainsSymB σ v = Bool.true →
            valContainsSymB σ (.pair v₀ u) = Bool.false → S_sym' σ = S_sym σ := fun σ hv_c hp_c => by
          simp only [valContainsSymB, Bool.or_eq_false_iff] at hp_c
          exact hsymC σ hv_c hp_c.2
        ihave Hv₀' := (OwnValLoanFrac.congr_LS hL₀ hS₀ hsym₀).trans
          (OwnValLoanFrac.congr_symCtx_of_symB hsymC₀).mp $$ Hv₀
        icases Hclose₀ $$ %L' %S' %ρ' %S_sym' %(.pair v₀ w) %(.pair v₀_llbc w_llbc) %(.pair hv₀ hw)
            %(FracMap.add fb₀ fb_w) %(FracMap.add fl₀ fl_w) %v' [] [Hv₀' Hw] with
          ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
        · ipureintro; exact ⟨hupd, hL, hS, hsym, hsymC_p⟩
        · dsimp only [OwnValLoanFrac]
          iexists v₀_llbc, w_llbc, hv₀, hw, fb₀, fb_w, fl₀, fl_w
          iframe Hv₀' Hw; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
        · iexists v_llbc', hv'
          isplitl []
          · ipureintro; exact ⟨by simp [LLBC.Val.update, toLLBCValStep, hplook, hv_upd'],
              by simp [dataValUpdate?, hhlook, hh_upd']⟩
          rw [← FracMap.add_assoc, FracMap.add_comm fb_w fb₀,
              ← FracMap.add_assoc, FracMap.add_comm fl_w fl₀]
          iexact Hv'
    · -- `.left`
      have hns₀ : vh.insideSharedValue = Bool.false := hnotShr.2
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i u₀ τ₁ hleft; cases hlook
      iintro Hv
      icases ih hleft hns₀ $$ Hv with
        ⟨%p_llbc, %hp, %fb_p, %fb_ctx₀, %fl_p, %fl_ctx₀,
         ⟨%hplook, %hhlook, %hfbp, %hflp, %hcnt₀⟩, Hp, Hclose₀⟩
      dsimp only [OwnValLoanFrac]
      icases Hp with ⟨%u_llbc, %τ₁', %hu, %hp_sum, Hu⟩
      rcases hp_sum with ⟨rfl, hsz, rfl⟩
      iexists u_llbc, hu, fb_p, fb_ctx₀, fl_p, fl_ctx₀
      isplitl []
      · ipureintro
        exact ⟨by simp [LLBC.Val.lookup, toLLBCValStep, hplook],
          by simp [dataValLookup?, hhlook], hfbp, hflp, hcnt₀⟩
      isplitl [Hu]; · iexact Hu
      · iintro %L' %S' %ρ' %S_sym' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hsym, %hsymC⟩ Hw
        simp only [LLBCSharp.Val.update, hleft] at hupd
        icases Hclose₀ $$ %L' %S' %ρ' %S_sym' %(.left w τ₁) %(.left w_llbc τ₁') %(.inl hw)
            %fb_w %fl_w %v' [] [Hw] with ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
        · ipureintro; exact ⟨hupd, hL, hS, hsym, hsymC⟩
        · dsimp only [OwnValLoanFrac]; iexists w_llbc, τ₁', hw; iframe Hw; ipureintro; exact ⟨rfl, hsz, rfl⟩
        · iexists v_llbc', hv'
          isplitl []; · ipureintro; exact ⟨by simp [LLBC.Val.update, toLLBCValStep, hplook, hv_upd'],
              by simp [dataValUpdate?, hhlook, hh_upd']⟩
          iexact Hv'
    · -- `.right`
      have hns₀ : vh.insideSharedValue = Bool.false := hnotShr.2
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i u₀ τ₀ hright; cases hlook
      iintro Hv
      icases ih hright hns₀ $$ Hv with
        ⟨%p_llbc, %hp, %fb_p, %fb_ctx₀, %fl_p, %fl_ctx₀,
         ⟨%hplook, %hhlook, %hfbp, %hflp, %hcnt₀⟩, Hp, Hclose₀⟩
      dsimp only [OwnValLoanFrac]
      icases Hp with ⟨%u_llbc, %τ₀', %hu, %hp_sum, Hu⟩
      rcases hp_sum with ⟨rfl, hsz, rfl⟩
      iexists u_llbc, hu, fb_p, fb_ctx₀, fl_p, fl_ctx₀
      isplitl []
      · ipureintro
        exact ⟨by simp [LLBC.Val.lookup, toLLBCValStep, hplook],
          by simp [dataValLookup?, hhlook], hfbp, hflp, hcnt₀⟩
      isplitl [Hu]; · iexact Hu
      · iintro %L' %S' %ρ' %S_sym' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hsym, %hsymC⟩ Hw
        simp only [LLBCSharp.Val.update, hright] at hupd
        icases Hclose₀ $$ %L' %S' %ρ' %S_sym' %(.right w τ₀) %(.right w_llbc τ₀') %(.inr hw)
            %fb_w %fl_w %v' [] [Hw] with ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
        · ipureintro; exact ⟨hupd, hL, hS, hsym, hsymC⟩
        · dsimp only [OwnValLoanFrac]; iexists w_llbc, τ₀', hw; iframe Hw; ipureintro; exact ⟨rfl, hsz, rfl⟩
        · iexists v_llbc', hv'
          isplitl []; · ipureintro; exact ⟨by simp [LLBC.Val.update, toLLBCValStep, hplook, hv_upd'],
              by simp [dataValUpdate?, hhlook, hh_upd']⟩
          iexact Hv'
    · -- `.borrowMut`
      have hns₀ : vh.insideSharedValue = Bool.false := hnotShr.2
      simp only [LLBCSharp.Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ u₀ hbm; cases hlook
      iintro Hv
      icases ih hbm hns₀ $$ Hv with
        ⟨%p_llbc, %hp, %fb_p, %fb_ctx₀, %fl_p, %fl_ctx₀,
         ⟨%hplook, %hhlook, %hfbp, %hflp, %hcnt₀⟩, Hp, Hclose₀⟩
      dsimp only [OwnValLoanFrac]
      icases Hp with ⟨%u_llbc, %heq_p, Hu⟩; subst heq_p
      iexists u_llbc, hp, fb_p, fb_ctx₀, fl_p, fl_ctx₀
      isplitl []
      · ipureintro
        exact ⟨by simp [LLBC.Val.lookup, toLLBCValStep, hplook],
          by simp [dataValLookup?, hhlook], hfbp, hflp, hcnt₀⟩
      isplitl [Hu]; · iexact Hu
      · iintro %L' %S' %ρ' %S_sym' %w %w_llbc %hw %fb_w %fl_w %v' ⟨%hupd, %hL, %hS, %hsym, %hsymC⟩ Hw
        simp only [LLBCSharp.Val.update, hbm] at hupd
        have hLℓ : L' ℓ = L ℓ := hL ℓ (val_lookup_containsLoan hbm (by simp [LLBCSharp.Val.containsLoan]))
        icases Hclose₀ $$ %L' %S' %ρ' %S_sym' %(.borrowMut ℓ w) %(.borrowMut (L ℓ) w_llbc) %hw
            %fb_w %fl_w %v' [] [Hw] with ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
        · ipureintro; exact ⟨hupd, hL, hS, hsym, hsymC⟩
        · dsimp only [OwnValLoanFrac]; iexists w_llbc; iframe Hw; ipureintro; rw [hLℓ]
        · iexists v_llbc', hv'
          isplitl []; · ipureintro; exact ⟨by simp [LLBC.Val.update, toLLBCValStep, hplook, hv_upd'],
              by simp [dataValUpdate?, hh_upd']⟩
          iexact Hv'
    · simp [LLBCSharp.ValStep.isShared] at hnotShr

/-- Stage 1a `.symB`-linear top-level `.loanShr` creation at hole `vh`:
    wraps `u` at `vh` inside `.loanShr ℓ_new u`, updating `S_sym` via `ShareSymRel`
    for all owned `.symB` nodes inside `u` while preserving all sibling `.symB` nodes of `v`. -/
theorem OwnValLoanFrac.create_top_loanShr_at_hole_sym {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v u v' : LLBCSharp.Val}
    {v_llbc u_own u_shr v_llbc' : LLBC.Val} {hv : DataVal}
    {vh : LLBCSharp.ValHole} {ℓ_new : LLBCSharp.Loan} {ℓ_pl : LLBC.Loan} {a : PL.Addr}
    {S_sym : SymCtx}
    (hlin : valSymBLinear v = Bool.true)
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh (.loanShr ℓ_new u) = some v')
    (hnotShr : vh.insideSharedValue = Bool.false)
    (hllbc_look : v_llbc.lookup (toLLBCValHole vh) = some u_own)
    (hllbc_upd : v_llbc.update (toLLBCValHole vh) (.loanShr ℓ_pl u_shr) = some v_llbc')
    (hnot_loan : v.containsLoan ℓ_new = Bool.false)
    (hk : ShareKeysMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) u_own u_shr) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (ℓ_pl ↦shr[γt]{1} u_shr) -∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv S_sym -∗
      ∃ (δ : Qp) (hu : DataVal) (S_sym' : SymCtx),
        ⌜dataValLookup? hv vh = some hu ∧
          ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) u S_sym S_sym'⌝ ∗
        (ℓ_pl ↦shr[γt]{δ} u_shr.stripShrLoans) ∗
        OwnValLoanFrac γt (fun ℓ' => if ℓ' == ℓ_new then ℓ_pl else L ℓ')
          (S.put ℓ_new (some (u_shr.stripShrLoans, hu))) ρ
          f_bor (FracMap.add (FracMap.single ℓ_new (ShrFrac.const δ)) f_loan) v' v_llbc' hv S_sym' := by
  let L' := fun ℓ' => if ℓ' == ℓ_new then ℓ_pl else L ℓ'
  iintro #Haddr Hshr1 Hv
  icases (OwnValLoanFrac.lookup_update_acc_symB hlin hlook hnotShr) $$ Hv with
    ⟨%u_own', %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx,
     ⟨%hvl', %hhl, %hfb, %hfl, _⟩, Hu, Hclose⟩
  rw [hllbc_look] at hvl'; cases hvl'
  have hnot_u : u.containsLoan ℓ_new = Bool.false := by
    cases hu_c : u.containsLoan ℓ_new with
    | false => rfl
    | true => rw [val_lookup_containsLoan hlook hu_c] at hnot_loan; cases hnot_loan
  have hlin_u := valSymBLinear_of_lookup hlin hlook
  icases (OwnValLoanFrac.wrap_loanShr_sym hlin_u hnot_u hk) $$ Haddr Hshr1 Hu with
    ⟨%δ, %S_sym', %hrel, Hcarved, Hwrapped⟩
  have hL : ∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ := fun ℓ hc => by
    have hne : ℓ ≠ ℓ_new := fun heq => by subst heq; rw [hnot_loan] at hc; cases hc
    simp [L', hne]
  have hS : ∀ ℓ, v.containsLoan ℓ = Bool.true →
      (S.put ℓ_new (some (u_shr.stripShrLoans, hu))) ℓ = S ℓ := fun ℓ hc => by
    have hne : ℓ ≠ ℓ_new := fun heq => by subst heq; rw [hnot_loan] at hc; cases hc
    exact ShrCtx.put_ne S _ hne
  have hsymC : ∀ σ, valContainsSymB σ v = Bool.true → valContainsSymB σ u = Bool.false →
      S_sym' σ = S_sym σ := fun σ _ hfu =>
    hrel.2 σ (valContainsOwnedSymB_false_of_symB_false hfu)
  icases Hclose $$ %L' %(S.put ℓ_new (some (u_shr.stripShrLoans, hu))) %ρ %S_sym'
      %(.loanShr ℓ_new u) %(.loanShr (L' ℓ_new) u_shr) %hu
      %fb_u %(FracMap.add (FracMap.single ℓ_new (ShrFrac.const δ)) fl_u) %v' [] [Hwrapped] with
    ⟨%v_llbc'', %hv'', ⟨%hv_upd'', %hh_upd''⟩, Hv''⟩
  · ipureintro; exact ⟨hupd, hL, hS, fun _ _ => rfl, hsymC⟩
  · have hL_self : L' ℓ_new = ℓ_pl := by simp [L']
    rw [hL_self]; iexact Hwrapped
  have hL_self : L' ℓ_new = ℓ_pl := by simp [L']
  rw [hL_self, hllbc_upd] at hv_upd''; cases hv_upd''
  have hh_self : dataValUpdate? hv vh hu = some hv := dataValUpdate?_self hv vh hhl
  rw [hh_self] at hh_upd''; cases hh_upd''
  iexists δ, hu, S_sym'
  isplitl []; · ipureintro; exact ⟨hhl, hrel⟩
  iframe Hcarved
  rw [← hfb, FracMap.add_assoc, ← hfl]
  iexact Hv''

private theorem ownValLoanFrac_lookup_peek {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {fb fl : FracMap} {v u : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {vh : LLBCSharp.ValHole} {S_sym : SymCtx}
    (hlook : v.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false) :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym ⊢
      ∃ u_llbc hu fb_u fl_u,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧ dataValLookup? hv vh = some hu⌝ ∗
        OwnValLoanFrac γt L S ρ fb_u fl_u u u_llbc hu S_sym ∗
        (OwnValLoanFrac γt L S ρ fb_u fl_u u u_llbc hu S_sym -∗
          OwnValLoanFrac γt L S ρ fb fl v v_llbc hv S_sym) := by
  iintro Hv
  icases OwnValLoanFrac.lookup_update_acc hlook hnotShr $$ Hv with
    ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hlu, %hlh, %hfb, %hfl, _⟩, Hu, Hclose⟩
  iexists u_llbc, hu, fb_u, fl_u
  isplit; · ipureintro; exact ⟨hlu, hlh⟩
  iframe Hu
  iintro Hu'
  icases Hclose $$ %L %S %ρ %u %u_llbc %hu %fb_u %fl_u %v [] Hu' with
    ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
  · ipureintro; exact ⟨LLBCSharp.Val.update_self_of_lookup hlook, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rw [LLBC.Val.update_self_of_lookup hlu] at hv_upd'; cases hv_upd'
  rw [dataValUpdate?_self hv vh hlh] at hh_upd'; cases hh_upd'
  rw [← hfb, ← hfl]; iexact Hv'

/-- Full `LUpd` creating a fresh top-level shared/reserved borrow at an owned hole `(loc, vh)`
    (covering `.symB` and `.symB`-linear values): updates `loc ↦llbc[γt] v_loc` to
    `loc ↦llbc[γt] v_loc''`, transitions `OwnValLoanFrac` via `ShareSymRel`, and produces
    the minted shared loan fraction and anonymous borrow location. -/
theorem llbcThread_sharedReservedBorrow_hole_sym {γt : LLBC.ThreadId} (isRes : Bool)
    {loc : RtLoc} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v u v' : LLBCSharp.Val} {v_loc : LLBC.Val} {hv : DataVal}
    {vh : LLBCSharp.ValHole} {ℓ_new : LLBCSharp.Loan} {a : PL.Addr} {S_sym : SymCtx}
    (hlin : valSymBLinear v = Bool.true)
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh (.loanShr ℓ_new u) = some v')
    (hnotShr : vh.insideSharedValue = Bool.false)
    (hnot_loan : v.containsLoan ℓ_new = Bool.false) :
    ⊢@{IProp GF} LLBC.Iris.HasHoleAddr loc v_loc (toLLBCValHole vh) a -∗
      (loc ↦llbc[γt] v_loc) -∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_loc hv S_sym -∗
      LLBC.Iris.LUpd γt E iprop(∃ ℓ_pl u_anon u_own u_shr v_loc'' δ hu S_sym',
        ⌜v_loc.lookup (toLLBCValHole vh) = some u_own ∧
          v_loc.update (toLLBCValHole vh) (.loanShr ℓ_pl u_shr) = some v_loc'' ∧
          ShareKeysMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) u_own u_shr ∧
          dataValLookup? hv vh = some hu ∧
          ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) u S_sym S_sym'⌝ ∗
        (loc ↦llbc[γt] v_loc'') ∗
        (u_anon ↦anon[γt] (LLBC.Iris.borrowShrResVal isRes ℓ_pl)) ∗
        (ℓ_pl ↦addr a) ∗
        LLBC.Iris.HasValConcretizes (LLBC.Iris.borrowShrResVal isRes ℓ_pl) [.ptr a] ∗
        (ℓ_pl ↦shr[γt]{δ} u_shr.stripShrLoans) ∗
        OwnValLoanFrac γt (fun ℓ' => if ℓ' == ℓ_new then ℓ_pl else L ℓ')
          (S.put ℓ_new (some (u_shr.stripShrLoans, hu))) ρ
          f_bor (FracMap.add (FracMap.single ℓ_new (ShrFrac.const δ)) f_loan)
          v' v_loc'' hv S_sym') := by
  have hns_llbc : (toLLBCValHole vh).insideSharedValue = Bool.false := by
    rw [toLLBCValHole_insideSharedValue]; exact hnotShr
  iintro #Hha Hpt Hv
  icases (ownValLoanFrac_lookup_peek hlook hnotShr) $$ Hv with
    ⟨%u_own, %hu_lk, %_, %_, ⟨%hlu, _⟩, Hu, Hrestore⟩
  ihave %hu_isLLBC := OwnValLoanFrac.isLLBC $$ Hu
  ihave Hv := Hrestore $$ Hu
  imod (llbcThread_sharedReservedBorrow_keyed isRes hlu hns_llbc) $$ Hha Hpt with
    ⟨%ℓ_pl, %u_anon, %u_shr, %v_loc', ⟨%hk, %hllbc_upd⟩, Hpt', Hshr1, Hanon, #Haddr_pl, #Hvc⟩
  obtain ⟨v_loc'', hllbc_upd'', _⟩ :=
    LLBC.Val.update_lookup_self v_loc (toLLBCValHole vh) hlu (.loanShr ℓ_pl u_shr)
  have hllbc_upd' : v_loc'.update (toLLBCValHole vh) (.loanShr ℓ_pl u_shr) = some v_loc'' :=
    (LLBC.Val.update_idem hllbc_upd _).trans hllbc_upd''
  have hshare := hk.to_shareRel
  imod (LLBC.Iris.ghost_update_inside_loanShr (LLBC.Val.lookup_of_update hllbc_upd) hllbc_upd'
    ((shareRel_isLLBC_eq hshare).trans hu_isLLBC) hshare.sizeof_eq) $$ Hpt' with Hpt''
  icases (OwnValLoanFrac.create_top_loanShr_at_hole_sym hlin hlook hupd hnotShr hlu hllbc_upd'' hnot_loan hk) $$
    Haddr_pl Hshr1 Hv with ⟨%δ, %hu, %S_sym', ⟨%hhl, %hrel⟩, Hshr_δ, Hv'⟩
  iapply LLBC.Iris.LUpd_intro
  iexists ℓ_pl, u_anon, u_own, u_shr, v_loc'', δ, hu, S_sym'
  isplitl []; · ipureintro; exact ⟨hlu, hllbc_upd'', hk, hhl, hrel⟩
  iframe Hpt'' Hanon Haddr_pl Hvc Hshr_δ Hv'

/-! ## Section 7: `.symB` `move`, `mutBorrow`, `matchSum` Tag Read, and `assign` Hole Rules -/

/-- Move-operand load at an owned hole `(loc, vh)` over `OwnValLoanFrac ... S_sym`,
    supporting `.symB` and values containing `.symB`. -/
theorem ltwp_operand_move_at_hole {γt : LLBC.ThreadId}
    {loc : RtLoc} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v u v' : LLBCSharp.Val} {v_loc : LLBC.Val} {hv : DataVal}
    {vh : LLBCSharp.ValHole} {τ : LLBCSharp.Ty} {a : PL.Addr} {S_sym : SymCtx}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh (.bot τ) = some v')
    (hnotShr : vh.insideSharedValue = Bool.false)
    (houter : u.hasOuterLoan = Bool.false)
    (hnoShr : valHasNoLoanShr u = Bool.true)
    (hsz : u.sizeof = τ.sizeof) :
    LLBC.Iris.HasHoleAddr loc v_loc (toLLBCValHole vh) a -∗
    (loc ↦llbc[γt] v_loc) -∗
    OwnValLoanFrac γt L S ρ f_bor f_loan v v_loc hv S_sym -∗
    (∀ vs u_anon u_llbc v_loc' hu fb_u fb_ctx fl_ctx,
      ⌜vs.length = τ.sizeof ∧
        u_llbc.sizeof = τ.sizeof ∧
        v_loc.lookup (toLLBCValHole vh) = some u_llbc ∧
        v_loc.update (toLLBCValHole vh) (.bot (toLLBCTy τ)) = some v_loc' ∧
        dataValLookup? hv vh = some hu ∧
        f_bor = FracMap.add fb_u fb_ctx ∧
        f_loan = fl_ctx⌝ -∗
      (loc ↦llbc[γt] v_loc') -∗
      (u_anon ↦anon[γt] u_llbc) -∗
      LLBC.Iris.HasValConcretizes u_llbc vs -∗
      OwnValFrac γt L S ρ fb_u u u_llbc hu S_sym -∗
      OwnValLoanFrac γt L S ρ fb_ctx fl_ctx v' v_loc' hv S_sym -∗
      Φ (.val vs)) -∗
    LLBC.Iris.LTWP γt (PL.Iris.Expr.load (.val (.val [.ptr a])) (toLLBCTy τ).sizeof) s E Φ := by
  have hns_llbc : (toLLBCValHole vh).insideSharedValue = Bool.false := by
    rw [toLLBCValHole_insideSharedValue]; exact hnotShr
  iintro #Hha Hpt Hv HΦ
  icases (OwnValLoanFrac.lookup_update_acc hlook hnotShr) $$ Hv with
    ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hlu, %hhl, %hfb, %hfl, _⟩, Hu, Hrestore⟩
  ihave %hu_out := OwnValLoanFrac.hasOuterLoan_false houter $$ Hu
  ihave %hu_sz := OwnValLoanFrac.sizeof_eq $$ Hu
  ihave %hfl_u := OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hnoShr $$ Hu
  subst hfl_u; rw [FracMap.empty_add] at hfl
  have hu_sz_ty : u_llbc.sizeof = (toLLBCTy τ).sizeof := by
    rw [hu_sz, hsz, sizeof_toLLBCTy]
  obtain ⟨v_loc', hupd_llbc, _⟩ :=
    LLBC.Val.update_lookup_self v_loc (toLLBCValHole vh) hlu (.bot (toLLBCTy τ))
  iapply (LLBC.Iris.ltwp_operand_move_load (loc := loc) (Φ := Φ)
    hlu hu_out hupd_llbc hu_sz_ty hns_llbc) $$ Hha Hpt
  iintro %vs %u_anon %hlen Hpt' Ha Hconc
  ihave Hbot : OwnValLoanFrac (GF := GF) γt L S ρ FracMap.empty FracMap.empty
      (.bot τ) (.bot (toLLBCTy τ)) hu S_sym $$ []
  · iapply OwnValLoanFrac.of_bot
  icases Hrestore $$ %L %S %ρ %(.bot τ) %(.bot (toLLBCTy τ)) %hu
      %FracMap.empty %FracMap.empty %v' [] Hbot with
    ⟨%v_loc2, %hv2, ⟨%hupd_llbc2, %hupd_hv2⟩, Hv'⟩
  · ipureintro; exact ⟨hupd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rw [hupd_llbc] at hupd_llbc2; cases hupd_llbc2
  rw [dataValUpdate?_self hv vh hhl] at hupd_hv2; cases hupd_hv2
  rw [FracMap.empty_add, FracMap.empty_add]
  iapply HΦ $$ %vs %u_anon %u_llbc %v_loc' %hu %fb_u %fb_ctx %fl_ctx [] Hpt' Ha Hconc [Hu] Hv'
  · ipureintro
    refine ⟨hlen.trans (sizeof_toLLBCTy τ), hu_sz.trans hsz, hlu, hupd_llbc, hhl, hfb, hfl⟩
  · unfold OwnValFrac; iexists FracMap.empty; iexact Hu

/-- Mutable borrow `LUpd` at an owned hole `(loc, vh)` over `OwnValLoanFrac ... S_sym`,
    supporting `.symB` and values containing `.symB`. -/
theorem ltwp_rval_mutBorrow_at_hole {γt : LLBC.ThreadId}
    {loc : RtLoc} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v u v' : LLBCSharp.Val} {v_loc : LLBC.Val} {hv : DataVal}
    {vh : LLBCSharp.ValHole} {ℓ : LLBCSharp.Loan} {τ : LLBCSharp.Ty} {a : PL.Addr}
    {S_sym : SymCtx}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh (.loanMut ℓ τ) = some v')
    (hnotShr : vh.insideSharedValue = Bool.false)
    (hnoShr : valHasNoLoanShr u = Bool.true)
    (hsz : u.sizeof = τ.sizeof)
    (hnot_loan : v.containsLoan ℓ = Bool.false) :
    ⊢@{IProp GF} LLBC.Iris.HasHoleAddr loc v_loc (toLLBCValHole vh) a -∗
      (loc ↦llbc[γt] v_loc) -∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_loc hv S_sym -∗
      LLBC.Iris.LUpd γt E iprop(∃ ℓ_pl u_anon u_llbc v_loc' hu fb_u fb_ctx fl_ctx,
        ⌜u_llbc.sizeof = τ.sizeof ∧
          v_loc.lookup (toLLBCValHole vh) = some u_llbc ∧
          v_loc.update (toLLBCValHole vh) (.loanMut ℓ_pl (toLLBCTy τ)) = some v_loc' ∧
          dataValLookup? hv vh = some hu ∧
          f_bor = FracMap.add fb_u fb_ctx ∧
          f_loan = fl_ctx⌝ ∗
        (loc ↦llbc[γt] v_loc') ∗
        (u_anon ↦anon[γt] (.borrowMut ℓ_pl u_llbc)) ∗
        (ℓ_pl ↦addr a) ∗
        LLBC.Iris.HasValConcretizes (.borrowMut ℓ_pl u_llbc) [.ptr a] ∗
        OwnValFrac γt (fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ') S ρ fb_u
          (.borrowMut ℓ u) (.borrowMut ℓ_pl u_llbc) hu S_sym ∗
        OwnValLoanFrac γt (fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ') S ρ fb_ctx fl_ctx
          v' v_loc' hv S_sym) := by
  have hns_llbc : (toLLBCValHole vh).insideSharedValue = Bool.false := by
    rw [toLLBCValHole_insideSharedValue]; exact hnotShr
  iintro #Hha Hpt Hv
  icases (OwnValLoanFrac.lookup_update_acc hlook hnotShr) $$ Hv with
    ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hlu, %hhl, %hfb, %hfl, _⟩, Hu, Hrestore⟩
  ihave %hfl_u := OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hnoShr $$ Hu
  subst hfl_u; rw [FracMap.empty_add] at hfl
  ihave %hu_sz := OwnValLoanFrac.sizeof_eq $$ Hu
  have hu_sz_ty : u_llbc.sizeof = (toLLBCTy τ).sizeof := by
    rw [hu_sz, hsz, sizeof_toLLBCTy]
  imod (LLBC.Iris.llbcThread_mutBorrow hlu hu_sz_ty hns_llbc) $$ Hha Hpt with
    ⟨%ℓ_pl, %u_anon, %v_loc', %hupd_llbc, Hpt', Ha, #Haddr, #Hvc⟩
  let L' : LLBCSharp.Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
  have hL'_root : ∀ ℓ', v.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ' := fun ℓ' hc => by
    have hne : ℓ' ≠ ℓ := fun h => by subst h; rw [hnot_loan] at hc; cases hc
    simp [L', hne]
  have hL'_u : ∀ ℓ', u.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ' := fun ℓ' hc =>
    hL'_root ℓ' (val_lookup_containsLoan hlook hc)
  ihave Hu' := OwnValLoanFrac.congr_loanMap (fun ℓ' hc => (hL'_u ℓ' hc).symm) $$ Hu
  ihave Hloan : OwnValLoanFrac (GF := GF) γt L' S ρ FracMap.empty FracMap.empty
      (.loanMut ℓ τ) (.loanMut ℓ_pl (toLLBCTy τ)) hu S_sym $$ []
  · dsimp only [OwnValLoanFrac]; iexists (toLLBCTy τ)
    ipureintro; exact ⟨by simp [L'], sizeof_toLLBCTy τ, rfl, rfl⟩
  icases Hrestore $$ %L' %S %ρ %(.loanMut ℓ τ) %(.loanMut ℓ_pl (toLLBCTy τ)) %hu
      %FracMap.empty %FracMap.empty %v' [] Hloan with
    ⟨%v_loc2, %hv2, ⟨%hupd_llbc2, %hupd_hv2⟩, Hv'⟩
  · ipureintro; exact ⟨hupd, hL'_root, fun _ _ => rfl, fun _ _ => rfl⟩
  rw [hupd_llbc] at hupd_llbc2; cases hupd_llbc2
  rw [dataValUpdate?_self hv vh hhl] at hupd_hv2; cases hupd_hv2
  rw [FracMap.empty_add, FracMap.empty_add]
  ihave Hvf_bm : OwnValFrac γt L' S ρ fb_u (.borrowMut ℓ u) (.borrowMut ℓ_pl u_llbc) hu S_sym $$ [Hu']
  · unfold OwnValFrac; iexists FracMap.empty; dsimp only [OwnValLoanFrac]
    iexists u_llbc; isplit; · ipureintro; simp [L']
    · iexact Hu'
  iapply LLBC.Iris.LUpd_intro
  iexists ℓ_pl, u_anon, u_llbc, v_loc', hu, fb_u, fb_ctx, fl_ctx
  isplitl []; · ipureintro; exact ⟨hu_sz.trans hsz, hlu, hupd_llbc, hhl, hfb, hfl⟩
  iframe Hpt' Ha Haddr Hvc Hvf_bm Hv'

/-- Left sum-tag load at an owned hole `(loc, vh)` holding `lv` matching
    `SymTyMatchesOwn (.sum τ₀ τ₁) lv (.inl dv₀)`. -/
theorem ltwp_sum_tag_symB_left {γt : LLBC.ThreadId} {loc : RtLoc} {dq : DFrac}
    {v_loc lv : LLBC.Val} {vh : LLBC.ValHole} {τ₀ τ₁ : LLBCSharp.Ty}
    {dv₀ : DataVal} {a : PL.Addr}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hlook : v_loc.lookup vh = some lv)
    (hmatch : SymTyMatchesOwn (.sum τ₀ τ₁) lv (.inl dv₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBC.Iris.HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc[γt]{dq} v_loc) -∗
    (∀ v₀ τ₁_llbc,
      ⌜lv = .left v₀ τ₁_llbc ∧ SymTyMatchesOwn τ₀ v₀ dv₀ ∧ τ₁_llbc.sizeof = τ₁.sizeof⌝ -∗
      (loc ↦llbc[γt]{dq} v_loc) -∗ Φ (.val [.false])) -∗
    LLBC.Iris.LTWP γt (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) s E Φ := by
  cases hmatch with | left hm₀ hsz₁ =>
  rename_i v₀ τ₁_llbc
  iintro #Hha Hpt HΦ
  iapply (LLBC.Iris.ltwp_sum_tag_left hlook hnotShr) $$ Hha Hpt
  iintro Hpt'
  iapply HΦ $$ %v₀ %τ₁_llbc [] Hpt'
  ipureintro; exact ⟨rfl, hm₀, hsz₁⟩

/-- Right sum-tag load at an owned hole `(loc, vh)` holding `lv` matching
    `SymTyMatchesOwn (.sum τ₀ τ₁) lv (.inr dv₁)`. -/
theorem ltwp_sum_tag_symB_right {γt : LLBC.ThreadId} {loc : RtLoc} {dq : DFrac}
    {v_loc lv : LLBC.Val} {vh : LLBC.ValHole} {τ₀ τ₁ : LLBCSharp.Ty}
    {dv₁ : DataVal} {a : PL.Addr}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hlook : v_loc.lookup vh = some lv)
    (hmatch : SymTyMatchesOwn (.sum τ₀ τ₁) lv (.inr dv₁))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBC.Iris.HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc[γt]{dq} v_loc) -∗
    (∀ v₁ τ₀_llbc,
      ⌜lv = .right v₁ τ₀_llbc ∧ SymTyMatchesOwn τ₁ v₁ dv₁ ∧ τ₀_llbc.sizeof = τ₀.sizeof⌝ -∗
      (loc ↦llbc[γt]{dq} v_loc) -∗ Φ (.val [.true])) -∗
    LLBC.Iris.LTWP γt (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) s E Φ := by
  cases hmatch with | right hm₁ hsz₀ =>
  rename_i v₁ τ₀_llbc
  iintro #Hha Hpt HΦ
  iapply (LLBC.Iris.ltwp_sum_tag_right hlook hnotShr) $$ Hha Hpt
  iintro Hpt'
  iapply HΦ $$ %v₁ %τ₀_llbc [] Hpt'
  ipureintro; exact ⟨rfl, hm₁, hsz₀⟩

/-- Sum-tag load dispatch on `SymTyMatchesOwn (.sum τ₀ τ₁) lv dv` at an owned hole `(loc, vh)`. -/
theorem ltwp_sum_tag_symB {γt : LLBC.ThreadId} {loc : RtLoc} {dq : DFrac}
    {v_loc lv : LLBC.Val} {vh : LLBC.ValHole} {τ₀ τ₁ : LLBCSharp.Ty}
    {dv : DataVal} {a : PL.Addr}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hlook : v_loc.lookup vh = some lv)
    (hmatch : SymTyMatchesOwn (.sum τ₀ τ₁) lv dv)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    LLBC.Iris.HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc[γt]{dq} v_loc) -∗
    ((∀ v₀ τ₁_llbc dv₀,
        ⌜lv = .left v₀ τ₁_llbc ∧ dv = .inl dv₀ ∧
          SymTyMatchesOwn τ₀ v₀ dv₀ ∧ τ₁_llbc.sizeof = τ₁.sizeof⌝ -∗
        (loc ↦llbc[γt]{dq} v_loc) -∗ Φ (.val [.false])) ∧
     (∀ v₁ τ₀_llbc dv₁,
        ⌜lv = .right v₁ τ₀_llbc ∧ dv = .inr dv₁ ∧
          SymTyMatchesOwn τ₁ v₁ dv₁ ∧ τ₀_llbc.sizeof = τ₀.sizeof⌝ -∗
        (loc ↦llbc[γt]{dq} v_loc) -∗ Φ (.val [.true]))) -∗
    LLBC.Iris.LTWP γt (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) s E Φ := by
  iintro #Hha Hpt Hbr
  rcases hmatch.sum_cases with
    ⟨v₀, τ₁_llbc, dv₀, rfl, rfl, hm₀, hsz₁⟩ |
    ⟨v₁, τ₀_llbc, dv₁, rfl, rfl, hm₁, hsz₀⟩
  · iapply (LLBC.Iris.ltwp_sum_tag_left hlook hnotShr) $$ Hha Hpt
    iintro Hpt'
    icases Hbr with ⟨Hleft, -⟩
    iapply Hleft $$ %v₀ %τ₁_llbc %dv₀ [] Hpt'
    ipureintro; exact ⟨rfl, rfl, hm₀, hsz₁⟩
  · iapply (LLBC.Iris.ltwp_sum_tag_right hlook hnotShr) $$ Hha Hpt
    iintro Hpt'
    icases Hbr with ⟨-, Hright⟩
    iapply Hright $$ %v₁ %τ₀_llbc %dv₁ [] Hpt'
    ipureintro; exact ⟨rfl, rfl, hm₁, hsz₀⟩

/-- Sum-tag load dispatch on `SymTyMatchesShr (.sum τ₀ τ₁) lv dv` inside `ℓ ↦shr[γt]{q} u_pl`. -/
theorem ltwp_shr_sum_tag_symB {γt : LLBC.ThreadId} {q : Qp} {ℓ : LLBC.Loan}
    {a_root a : PL.Addr} {u_pl lv : LLBC.Val} {vh : LLBC.ValHole}
    {τ₀ τ₁ : LLBCSharp.Ty} {dv : DataVal} {Φ : PL.Iris.RtVal → IProp GF}
    (hlook : u_pl.lookup vh = some lv)
    (hmatch : SymTyMatchesShr (.sum τ₀ τ₁) lv dv)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ ↦addr a_root) -∗
    LLBC.Iris.HasShrHoleAddr a_root u_pl vh a -∗
    (ℓ ↦shr[γt]{q} u_pl) -∗
    ((∀ u₀ τ₁_llbc dv₀,
        ⌜lv = .left u₀ τ₁_llbc ∧ dv = .inl dv₀ ∧
          SymTyMatchesShr τ₀ u₀ dv₀ ∧ τ₁_llbc.sizeof = τ₁.sizeof⌝ -∗
        (ℓ ↦shr[γt]{q} u_pl) -∗ Φ (.val [.false])) ∧
     (∀ u₁ τ₀_llbc dv₁,
        ⌜lv = .right u₁ τ₀_llbc ∧ dv = .inr dv₁ ∧
          SymTyMatchesShr τ₁ u₁ dv₁ ∧ τ₀_llbc.sizeof = τ₀.sizeof⌝ -∗
        (ℓ ↦shr[γt]{q} u_pl) -∗ Φ (.val [.true]))) -∗
    LLBC.Iris.LTWP γt (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) s E Φ := by
  iintro #Htok #Hha Hshr Hbr
  rcases hmatch.sum_cases with
    ⟨u₀, τ₁_llbc, dv₀, rfl, rfl, hm₀, hsz₁⟩ |
    ⟨u₁, τ₀_llbc, dv₁, rfl, rfl, hm₁, hsz₀⟩
  · iapply (LLBC.Iris.ltwp_shr_sum_tag_left hlook hnotShr) $$ Htok Hha Hshr
    iintro Hshr'
    icases Hbr with ⟨Hleft, -⟩
    iapply Hleft $$ %u₀ %τ₁_llbc %dv₀ [] Hshr'
    ipureintro; exact ⟨rfl, rfl, hm₀, hsz₁⟩
  · iapply (LLBC.Iris.ltwp_shr_sum_tag_right hlook hnotShr) $$ Htok Hha Hshr
    iintro Hshr'
    icases Hbr with ⟨-, Hright⟩
    iapply Hright $$ %u₁ %τ₀_llbc %dv₁ [] Hshr'
    ipureintro; exact ⟨rfl, rfl, hm₁, hsz₀⟩

/-- Assign store step at an owned hole `(loc, vh)` over `OwnValLoanFrac ... S_sym`,
    supporting `.symB` in both the overwritten value `v_p` and the new value `v_new`. -/
theorem ltwp_assign_at_hole {γt : LLBC.ThreadId} {loc : RtLoc} {u_src : LLBC.Unnamed}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_new f_bor f_loan : FracMap}
    {v_root v_p v_new w_root : LLBCSharp.Val} {v_loc v_llbc_new : LLBC.Val}
    {hv_root hv_new : DataVal} {vh : LLBCSharp.ValHole} {a : PL.Addr} {vs_new : PL.PLVal}
    {S_sym : SymCtx} {Φ : PL.Iris.RtVal → IProp GF}
    (hlook : v_root.lookup vh = some v_p)
    (hupd : v_root.update vh v_new = some w_root)
    (hnotShr : vh.insideSharedValue = Bool.false)
    (hpow : v_p.canOverwriteInAssign = Bool.true)
    (hnoShr : valHasNoLoanShr v_new = Bool.true)
    (hsz : v_new.sizeof = v_p.sizeof) :
    LLBC.Iris.HasHoleAddr loc v_loc (toLLBCValHole vh) a -∗
    LLBC.Iris.HasValConcretizes v_llbc_new vs_new -∗
    (loc ↦llbc[γt] v_loc) -∗
    (u_src ↦anon[γt] v_llbc_new) -∗
    OwnValFrac γt L S ρ f_new v_new v_llbc_new hv_new S_sym -∗
    OwnValLoanFrac γt L S ρ f_bor f_loan v_root v_loc hv_root S_sym -∗
    (∀ v_loc' hv_upd v_old hu_old f_old f_ctx fl_old fl_ctx,
      ⌜v_loc.lookup (toLLBCValHole vh) = some v_old ∧
        v_loc.update (toLLBCValHole vh) v_llbc_new = some v_loc' ∧
        dataValLookup? hv_root vh = some hu_old ∧
        dataValUpdate? hv_root vh hv_new = some hv_upd ∧
        f_bor = FracMap.add f_old f_ctx ∧
        f_loan = FracMap.add fl_old fl_ctx⌝ -∗
      (loc ↦llbc[γt] v_loc') -∗
      (u_src ↦anon[γt] v_old) -∗
      OwnValLoanFrac γt L S ρ (FracMap.add f_new f_ctx) fl_ctx w_root v_loc' hv_upd S_sym -∗
      OwnValLoanFrac γt L S ρ f_old fl_old v_p v_old hu_old S_sym -∗
      Φ .unit) -∗
    LLBC.Iris.LTWP γt (PL.Iris.Expr.store (.val (.val [.ptr a])) (.val (.val vs_new))) s E Φ := by
  have hns_llbc : (toLLBCValHole vh).insideSharedValue = Bool.false := by
    rw [toLLBCValHole_insideSharedValue]; exact hnotShr
  have hv_p_outer : v_p.hasOuterLoan = Bool.false := by
    cases h_ow : v_p.hasOuterLoan with
    | false => rfl
    | true => simp [LLBCSharp.Val.canOverwriteInAssign, h_ow] at hpow
  iintro #Hha #Hvc_new Hpt Hanon Hvf_new Hv HΦ
  irevert Hvf_new; unfold OwnValFrac; iintro ⟨%fl_new, Hvf_new⟩
  ihave %hfl_new := OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hnoShr $$ Hvf_new
  subst hfl_new
  icases (OwnValLoanFrac.lookup_update_acc hlook hnotShr) $$ Hv with
    ⟨%v_old, %hu_old, %f_old, %f_ctx, %fl_old, %fl_ctx, ⟨%hllbc_lk, %hhu_lk, %hfrac_eq, %hlfrac_eq, _⟩, Hold, Hrestore⟩
  ihave %houter_old := OwnValLoanFrac.hasOuterLoan_false hv_p_outer $$ Hold
  ihave %hsz_old := OwnValLoanFrac.sizeof_eq $$ Hold
  ihave %hsz_new := OwnValLoanFrac.sizeof_eq $$ Hvf_new
  have hsz_eq : v_llbc_new.sizeof = v_old.sizeof := by rw [hsz_new, hsz_old, hsz]
  icases Hrestore $$ %L %S %ρ %v_new %v_llbc_new %hv_new %f_new %FracMap.empty %w_root [] Hvf_new with
    ⟨%v_loc', %hv_upd, ⟨%hllbc_upd, %hhu_upd⟩, Hw_root⟩
  · ipureintro; exact ⟨hupd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rw [FracMap.empty_add]
  iapply (LLBC.Iris.ltwp_assign_from_anon_store hllbc_lk houter_old hllbc_upd hsz_eq hns_llbc) $$
    Hha Hvc_new Hpt Hanon
  iintro Hpt' Hanon'
  iapply HΦ $$ %v_loc' %hv_upd %v_old %hu_old %f_old %f_ctx %fl_old %fl_ctx [] Hpt' Hanon' Hw_root Hold
  ipureintro; exact ⟨hllbc_lk, hllbc_upd, hhu_lk, hhu_upd, hfrac_eq, hlfrac_eq⟩

end BridgeVars

end LeanDev.LLBCSharp.IrisWP
