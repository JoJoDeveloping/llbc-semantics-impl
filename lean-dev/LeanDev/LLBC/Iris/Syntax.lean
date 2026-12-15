/-
  Runtime Expression Translation (`toRuntimePlace`, `toRuntimeOperand`, `toRuntimeRval`,
  `toRuntimeStmt`), Runtime Location Domain (`RtLoc`), Runtime State (`RtStateLLBC`),
  Holes (`ValHole`, `RtHole`), and Shared/Reserved Borrow Counting for `LLBC.Iris`.
-/
import LeanDev.PL.Compilation
import LeanDev.PL.Iris.Syntax
import LeanDev.LLBC.HoleLemmas

namespace LeanDev.LLBC.Iris

/-! ## Section 1: Translation Layer from `LLBC` Syntax to `PL.Iris.Expr` -/

/-- Translate an `LLBC.Place` to a runtime `PL.Iris.Expr` under variable environment `env`. -/
def toRuntimePlace (env : PL.Iris.VarEnv) (p : LLBC.Place) : PL.Iris.Expr :=
  PL.Iris.toRuntimePlace env (PL.compilePlace p)

/-- Translate an `LLBC.Operand` to a runtime `PL.Iris.Expr` under variable environment `env`. -/
def toRuntimeOperand (env : PL.Iris.VarEnv) (op : LLBC.Operand) : PL.Iris.Expr :=
  PL.Iris.toRuntimeOperand env (PL.compileOperand op)

/-- Translate an `LLBC.Rval` to a runtime `PL.Iris.Expr` under variable environment `env`. -/
def toRuntimeRval (env : PL.Iris.VarEnv) (rv : LLBC.Rval) : PL.Iris.Expr :=
  PL.Iris.toRuntimeRval env (PL.compileRval rv)

/-- Translate an `LLBC.Stmt` to a runtime `PL.Iris.Expr` under variable environment `env`. -/
def toRuntimeStmt (env : PL.Iris.VarEnv) (s : LLBC.Stmt) : PL.Iris.Expr :=
  PL.Iris.toRuntimeStmt env (PL.compileStmt s)

/-! ### `@[simp]` Unfolding Lemmas for `toRuntimePlace` -/

@[simp] theorem toRuntimePlace_var (env : PL.Iris.VarEnv) (x : Var) (τ : Ty) :
    toRuntimePlace env (.var x τ) =
      match env x with
      | some bi => .val (.val [.ptr ⟨bi, 0⟩])
      | none => .stuck := rfl

@[simp] theorem toRuntimePlace_proj (env : PL.Iris.VarEnv) (p : Place) (f : Field) :
    toRuntimePlace env (.proj p f) =
      .proj (toRuntimePlace env p) (PL.compileFieldOffset p.ty f) := rfl

@[simp] theorem toRuntimePlace_deref (env : PL.Iris.VarEnv) (p : Place) :
    toRuntimePlace env (.deref p) = .load (toRuntimePlace env p) 1 := rfl

/-! ### `@[simp]` Unfolding Lemmas for `toRuntimeOperand` -/

@[simp] theorem toRuntimeOperand_move (env : PL.Iris.VarEnv) (p : Place) :
    toRuntimeOperand env (.move p) = .load (toRuntimePlace env p) p.ty.sizeof := rfl

@[simp] theorem toRuntimeOperand_copy (env : PL.Iris.VarEnv) (p : Place) :
    toRuntimeOperand env (.copy p) = .load (toRuntimePlace env p) p.ty.sizeof := rfl

@[simp] theorem toRuntimeOperand_lit (env : PL.Iris.VarEnv) (l : Lit) :
    toRuntimeOperand env (.lit l) = .val (.val [.lit (PL.compileLit l)]) := rfl

@[simp] theorem toRuntimeOperand_left (env : PL.Iris.VarEnv) (op : Operand) (τ₁ : Ty) :
    toRuntimeOperand env (.left op τ₁) =
      .splat (.val (.val [.false]))
        (.splat (toRuntimeOperand env op) (.val (.val ((PL.compileOperand op).sumPad τ₁.sizeof)))) := rfl

@[simp] theorem toRuntimeOperand_right (env : PL.Iris.VarEnv) (op : Operand) (τ₀ : Ty) :
    toRuntimeOperand env (.right op τ₀) =
      .splat (.val (.val [.true]))
        (.splat (toRuntimeOperand env op) (.val (.val ((PL.compileOperand op).sumPad τ₀.sizeof)))) := rfl

@[simp] theorem toRuntimeOperand_pair (env : PL.Iris.VarEnv) (op₀ op₁ : Operand) :
    toRuntimeOperand env (.pair op₀ op₁) =
      .splat (toRuntimeOperand env op₀) (toRuntimeOperand env op₁) := rfl

/-! ### `@[simp]` Unfolding Lemmas for `toRuntimeRval` -/

@[simp] theorem toRuntimeRval_op (env : PL.Iris.VarEnv) (o : Operand) :
    toRuntimeRval env (.op o) = toRuntimeOperand env o := rfl

@[simp] theorem toRuntimeRval_unop (env : PL.Iris.VarEnv) (uop : UnOp) (o : Operand) :
    toRuntimeRval env (.unop uop o) =
      .unop (PL.compileUnOp uop) (toRuntimeOperand env o) := rfl

@[simp] theorem toRuntimeRval_binop (env : PL.Iris.VarEnv) (bop : BinOp) (o₀ o₁ : Operand) :
    toRuntimeRval env (.binop bop o₀ o₁) =
      .binop (PL.compileBinOp bop) (toRuntimeOperand env o₀) (toRuntimeOperand env o₁) := rfl

@[simp] theorem toRuntimeRval_mutBorrow (env : PL.Iris.VarEnv) (p : Place) :
    toRuntimeRval env (.mutBorrow p) = .proj (toRuntimePlace env p) 0 := rfl

@[simp] theorem toRuntimeRval_sharedBorrow (env : PL.Iris.VarEnv) (p : Place) :
    toRuntimeRval env (.sharedBorrow p) = .proj (toRuntimePlace env p) 0 := rfl

@[simp] theorem toRuntimeRval_reservedBorrow (env : PL.Iris.VarEnv) (p : Place) :
    toRuntimeRval env (.reservedBorrow p) = .proj (toRuntimePlace env p) 0 := rfl

@[simp] theorem toRuntimeRval_rawPtr (env : PL.Iris.VarEnv) (p : Place) :
    toRuntimeRval env (.rawPtr p) = .proj (toRuntimePlace env p) 0 := rfl

/-! ### `@[simp]` Unfolding Lemmas for `toRuntimeStmt` -/

@[simp] theorem toRuntimeStmt_skip (env : PL.Iris.VarEnv) :
    toRuntimeStmt env .skip = .val .unit := rfl

@[simp] theorem toRuntimeStmt_seq (env : PL.Iris.VarEnv) (s₀ s₁ : Stmt) :
    toRuntimeStmt env (.seq s₀ s₁) = .seq (toRuntimeStmt env s₀) (toRuntimeStmt env s₁) := rfl

@[simp] theorem toRuntimeStmt_assign (env : PL.Iris.VarEnv) (p : Place) (rv : Rval) :
    toRuntimeStmt env (.assign p rv) = .store (toRuntimePlace env p) (toRuntimeRval env rv) := rfl

@[simp] theorem toRuntimeStmt_ite (env : PL.Iris.VarEnv) (cond : Operand) (s₀ s₁ : Stmt) :
    toRuntimeStmt env (.ite cond s₀ s₁) =
      .ite (toRuntimeOperand env cond) (toRuntimeStmt env s₀) (toRuntimeStmt env s₁) := rfl

@[simp] theorem toRuntimeStmt_matchSum (env : PL.Iris.VarEnv) (p : Place) (s₀ s₁ : Stmt) :
    toRuntimeStmt env (.matchSum p s₀ s₁) =
      .ite (.load (toRuntimePlace env p) 1) (toRuntimeStmt env s₁) (toRuntimeStmt env s₀) := rfl

@[simp] theorem toRuntimeStmt_output (env : PL.Iris.VarEnv) (p : Place) :
    toRuntimeStmt env (.output p) = .output (toRuntimePlace env p) := rfl

@[simp] theorem toRuntimeStmt_ret (env : PL.Iris.VarEnv) :
    toRuntimeStmt env .ret = .val (.eff .ret) := rfl

@[simp] theorem toRuntimeStmt_panic (env : PL.Iris.VarEnv) :
    toRuntimeStmt env .panic = .val (.eff .panic) := rfl

@[simp] theorem toRuntimeStmt_abort (env : PL.Iris.VarEnv) :
    toRuntimeStmt env .abort = .val (.eff .abort) := rfl

@[simp] theorem toRuntimeStmt_loop (env : PL.Iris.VarEnv) (s : Stmt) :
    toRuntimeStmt env (.loop s) = .loop (toRuntimeStmt env s) (toRuntimeStmt env s) := rfl

@[simp] theorem toRuntimeStmt_brk (env : PL.Iris.VarEnv) (i : Nat) :
    toRuntimeStmt env (.brk i) = .val (.eff (.brk i)) := rfl

@[simp] theorem toRuntimeStmt_cont (env : PL.Iris.VarEnv) (i : Nat) :
    toRuntimeStmt env (.cont i) = .val (.eff (.cont i)) := rfl

@[simp] theorem toRuntimeStmt_call (env : PL.Iris.VarEnv) (dest : Place) (fnName : FunName)
    (args : List Operand) :
    toRuntimeStmt env (.call dest fnName args) =
      .store (toRuntimePlace env dest) (.call fnName (args.map (toRuntimeOperand env))) := by
  simp [toRuntimeStmt, PL.compileStmt, PL.Iris.toRuntimeStmt, List.map_map, Function.comp_def,
    toRuntimeOperand, toRuntimePlace]

theorem toRuntimeStmt_call_onUnwind (env : PL.Iris.VarEnv) (dest : Place) (fnName : FunName)
    (args : List Operand) (onUnwind : Stmt) :
    toRuntimeStmt env (.call dest fnName args onUnwind) =
      let e_call : PL.Iris.Expr :=
        .store (toRuntimePlace env dest) (.call fnName (args.map (toRuntimeOperand env)))
      match onUnwind with
      | .panic => e_call
      | _ => .onUnwind e_call (toRuntimeStmt env onUnwind) := by
  cases onUnwind <;>
    simp [toRuntimeStmt, PL.compileStmt, PL.Iris.toRuntimeStmt, List.map_map, Function.comp_def,
      toRuntimeOperand, toRuntimePlace]

/-! ## Section 2: Runtime Location Domain (`RtLoc`) and Runtime State (`RtStateLLBC`) -/

/-- Root location domain in `LLBC.Iris`:
    either a physical memory block `bi : PL.BlockId` (allocated for a local variable)
    or a ghost anonymous binding `u : LLBC.Unnamed` (no physical memory address). -/
inductive RtLoc where
  | block (bi : PL.BlockId)
  | anon  (u : LLBC.Unnamed)
  deriving DecidableEq, Repr, Inhabited, Ord

instance : Std.TransOrd RtLoc where
  eq_swap {a b} := by
    cases a <;> cases b <;> simp [compare, instOrdRtLoc.ord]
    · exact Nat.instTransOrd.eq_swap
    · exact Nat.instTransOrd.eq_swap
  isLE_trans {a b c} hab hbc := by
    cases a <;> cases b <;> cases c <;> simp [compare, instOrdRtLoc.ord] at *
    · exact Nat.instTransOrd.isLE_trans hab hbc
    · exact Nat.instTransOrd.isLE_trans hab hbc

instance : Std.LawfulEqOrd RtLoc where
  compare_self {a} := by
    cases a <;> simp [compare, instOrdRtLoc.ord]
    · exact Nat.instLawfulEqOrd.compare_self
    · exact Nat.instLawfulEqOrd.compare_self
  eq_of_compare {a b} h := by
    cases a <;> cases b <;> simp [compare, instOrdRtLoc.ord] at *
    · exact Nat.instLawfulEqOrd.eq_of_compare h
    · exact Nat.instLawfulEqOrd.eq_of_compare h

namespace RtLoc

/-- Optional physical root address of an `RtLoc`:
    `some ⟨bi, 0⟩` for `.block bi`, and `none` for `.anon u`. -/
def toAddr? : RtLoc → Option PL.Addr
  | .block bi => some ⟨bi, 0⟩
  | .anon _ => none

@[simp] theorem toAddr?_block (bi : PL.BlockId) : (RtLoc.block bi).toAddr? = some ⟨bi, 0⟩ := rfl
@[simp] theorem toAddr?_anon (u : LLBC.Unnamed) : (RtLoc.anon u).toAddr? = none := rfl

end RtLoc

/-- Finite map container from `RtLoc` to values `V` (`LawfulFiniteMap` via `Iris.Std.HeapInstances`). -/
abbrev RtStateF := fun V => Std.ExtTreeMap RtLoc V compare

/-- High-level runtime `LLBC` state (`Ω : RtLoc ⇀_fin LLBC.Val`). -/
abbrev RtStateLLBC := RtStateF LLBC.Val

/-- Look up location `loc` in `Ω : RtStateLLBC`. -/
def RtStateLLBC.get? (Ω : RtStateLLBC) (loc : RtLoc) : Option Val :=
  Iris.Std.PartialMap.get? (M := RtStateF) Ω loc

instance : CoeFun RtStateLLBC (fun _ => RtLoc → Option Val) where
  coe := RtStateLLBC.get?

namespace RtStateLLBC

/-- Pointwise extensionality of `RtStateLLBC`. -/
@[ext]
theorem ext {Ω₁ Ω₂ : RtStateLLBC} (h : ∀ loc, Ω₁ loc = Ω₂ loc) : Ω₁ = Ω₂ :=
  (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := RtStateF)).mp h

/-- Empty runtime `LLBC` state. -/
def empty : RtStateLLBC := Iris.Std.PartialMap.empty (M := RtStateF)

/-- Update binding `Ω[loc ↦ w]`. -/
def set (Ω : RtStateLLBC) (loc : RtLoc) (w : Val) : RtStateLLBC :=
  Iris.Std.PartialMap.insert (M := RtStateF) Ω loc w

/-- Remove binding `Ω \ {loc}`. -/
def erase (Ω : RtStateLLBC) (loc : RtLoc) : RtStateLLBC :=
  Iris.Std.PartialMap.delete (M := RtStateF) Ω loc

@[simp]
theorem get?_empty (loc : RtLoc) :
    RtStateLLBC.get? (Iris.Std.PartialMap.empty (M := RtStateF) (V := Val)) loc = none :=
  Iris.Std.LawfulPartialMap.get?_empty (M := RtStateF) loc

@[simp]
theorem empty_apply (loc : RtLoc) : RtStateLLBC.empty loc = none :=
  get?_empty loc

@[simp]
theorem get?_insert (Ω : RtStateLLBC) (loc loc' : RtLoc) (w : Val) :
    RtStateLLBC.get? (Iris.Std.PartialMap.insert (M := RtStateF) Ω loc w) loc' =
      if loc' == loc then some w else Ω loc' := by
  change Iris.Std.PartialMap.get? (M := RtStateF)
    (Iris.Std.PartialMap.insert (M := RtStateF) Ω loc w) loc' = _
  rw [Iris.Std.LawfulPartialMap.get?_insert (M := RtStateF)]
  by_cases h : loc = loc' <;> simp [h, Ne.symm, RtStateLLBC.get?]

@[simp]
theorem set_apply (Ω : RtStateLLBC) (loc loc' : RtLoc) (w : Val) :
    (Ω.set loc w) loc' = if loc' == loc then some w else Ω loc' :=
  get?_insert Ω loc loc' w

theorem set_ne (Ω : RtStateLLBC) {loc loc' : RtLoc} (w : Val) (hne : loc' ≠ loc) :
    (Ω.set loc w) loc' = Ω loc' := by
  simp [hne]

@[simp]
theorem get?_delete (Ω : RtStateLLBC) (loc loc' : RtLoc) :
    RtStateLLBC.get? (Iris.Std.PartialMap.delete (M := RtStateF) Ω loc) loc' =
      if loc' == loc then none else Ω loc' := by
  change Iris.Std.PartialMap.get? (M := RtStateF)
    (Iris.Std.PartialMap.delete (M := RtStateF) Ω loc) loc' = _
  rw [Iris.Std.LawfulPartialMap.get?_delete (M := RtStateF)]
  by_cases h : loc = loc' <;> simp [h, Ne.symm, RtStateLLBC.get?]

@[simp]
theorem erase_apply (Ω : RtStateLLBC) (loc loc' : RtLoc) :
    (Ω.erase loc) loc' = if loc' == loc then none else Ω loc' :=
  get?_delete Ω loc loc'

@[simp]
theorem erase_self (Ω : RtStateLLBC) (loc : RtLoc) : (Ω.erase loc) loc = none := by
  simp

theorem erase_ne (Ω : RtStateLLBC) {loc loc' : RtLoc} (hne : loc' ≠ loc) :
    (Ω.erase loc) loc' = Ω loc' := by
  simp [hne]

end RtStateLLBC

end LeanDev.LLBC.Iris

/-! ## Section 3: `ValHole` Disjointness, `Val.isLLBC` Lemmas, and `RtHole` -/

namespace LeanDev.LLBC.ValHole

/-- Whether `vh₁` is a prefix of `vh₂` (`vh₂` is inside or equal to `vh₁`). -/
def IsPrefixOf (vh₁ : ValHole) : ValHole → Prop
  | .here => vh₁ = .here
  | .step vh₂ δ => vh₁ = .step vh₂ δ ∨ IsPrefixOf vh₁ vh₂

/-- Two `ValHole`s are disjoint if neither is a prefix of the other. -/
def Disjoint (vh₁ vh₂ : ValHole) : Prop :=
  ¬ vh₁.IsPrefixOf vh₂ ∧ ¬ vh₂.IsPrefixOf vh₁

theorem hole_append_inj (h : Hole) {vh₁ vh₂ : ValHole}
    (heq : h.append vh₁ = h.append vh₂) : vh₁ = vh₂ := by
  induction vh₁ generalizing vh₂ with
  | here =>
    cases vh₂ with
    | here => rfl
    | step vh₂ δ =>
      have hdep := congrArg Hole.depth heq
      simp [Hole.depth] at hdep; omega
  | step vh₁ δ₁ ih =>
    cases vh₂ with
    | here =>
      have hdep := congrArg Hole.depth heq
      simp [Hole.depth] at hdep; omega
    | step vh₂ δ₂ =>
      simp only [Hole.append, Hole.step.injEq] at heq
      rw [ih heq.1, heq.2]

theorem hole_id_append_isPrefixOf_iff (id : Ident) (vh₁ vh₂ : ValHole) :
    ((Hole.id id).append vh₁).IsPrefixOf ((Hole.id id).append vh₂) ↔ vh₁.IsPrefixOf vh₂ := by
  induction vh₂ with
  | here =>
    simp only [Hole.append, Hole.IsPrefixOf, IsPrefixOf]
    exact ⟨fun h => hole_append_inj (.id id) h, fun h => by rw [h]; rfl⟩
  | step vh₂ δ ih =>
    simp only [Hole.append, Hole.IsPrefixOf, IsPrefixOf, ← ih]
    refine ⟨?_, ?_⟩
    · rintro (heq | hp)
      · exact Or.inl (hole_append_inj (.id id) heq)
      · exact Or.inr hp
    · rintro (rfl | hp)
      · exact Or.inl rfl
      · exact Or.inr hp

theorem hole_id_append_disjoint_iff (id : Ident) (vh₁ vh₂ : ValHole) :
    ((Hole.id id).append vh₁).Disjoint ((Hole.id id).append vh₂) ↔ vh₁.Disjoint vh₂ := by
  simp [Hole.Disjoint, Disjoint, hole_id_append_isPrefixOf_iff]

theorem disjoint_cases {vh₁ vh₂ : ValHole} (hdisj : vh₁.Disjoint vh₂) :
    ∃ (vh₀ : ValHole) (δ₁ δ₂ : ValStep) (vh₁' vh₂' : ValHole), δ₁ ≠ δ₂ ∧
      vh₁ = (vh₀.step δ₁).append vh₁' ∧ vh₂ = (vh₀.step δ₂).append vh₂' := by
  have hdisj_h : ((Hole.id (.unnamed 0)).append vh₁).Disjoint ((Hole.id (.unnamed 0)).append vh₂) :=
    (hole_id_append_disjoint_iff (.unnamed 0) vh₁ vh₂).mpr hdisj
  rcases Hole.disjoint_cases hdisj_h with hbase | ⟨h₀, δ₁, δ₂, vh₁', vh₂', hne, h₁_eq, h₂_eq⟩
  · simp [Hole.base_append] at hbase
  · obtain ⟨vh₀, h₀_eq⟩ := Hole.exists_id_append h₀
    have hbase : h₀.base = .unnamed 0 := by
      have := congrArg Hole.base h₁_eq
      simpa [Hole.base_append, Hole.base] using this.symm
    rw [hbase] at h₀_eq
    rw [h₀_eq] at h₁_eq h₂_eq
    have h₁_eq' : (Hole.id (.unnamed 0)).append vh₁ =
        (Hole.id (.unnamed 0)).append ((vh₀.step δ₁).append vh₁') := by
      simpa only [← Hole.append_step, Hole.append_assoc] using h₁_eq
    have h₂_eq' : (Hole.id (.unnamed 0)).append vh₂ =
        (Hole.id (.unnamed 0)).append ((vh₀.step δ₂).append vh₂') := by
      simpa only [← Hole.append_step, Hole.append_assoc] using h₂_eq
    exact ⟨vh₀, δ₁, δ₂, vh₁', vh₂', hne,
      hole_append_inj (.id (.unnamed 0)) h₁_eq',
      hole_append_inj (.id (.unnamed 0)) h₂_eq'⟩

end LeanDev.LLBC.ValHole

namespace LeanDev.LLBC.Val

/-- Updating a value at `vh₁` does not affect `lookup vh₂` when `vh₁.Disjoint vh₂`. -/
theorem lookup_of_update_disjoint {v v₁ w₁ : Val} {vh₁ vh₂ : ValHole}
    (hdisj : vh₁.Disjoint vh₂) (hupd : v.update vh₁ w₁ = some v₁) :
    v₁.lookup vh₂ = v.lookup vh₂ := by
  obtain ⟨vh₀, δ₁, δ₂, vh₁', vh₂', hne, rfl, rfl⟩ := ValHole.disjoint_cases hdisj
  obtain ⟨u₁, hlook₁⟩ := lookup_step_isSome_of_update_append hupd
  obtain ⟨u₁', _, hupd_step⟩ := update_append_inv hlook₁ vh₁' hupd
  have hstep₂ := lookup_step_of_update_step_ne hne hupd_step
  cases hlook₂ : v.lookup (vh₀.step δ₂) with
  | some u₂ =>
    have hlook₂' : v₁.lookup (vh₀.step δ₂) = some u₂ := by rw [hstep₂, hlook₂]
    rw [lookup_append v₁ hlook₂' vh₂', lookup_append v hlook₂ vh₂']
  | none =>
    have hlook₂' : v₁.lookup (vh₀.step δ₂) = none := by rw [hstep₂, hlook₂]
    rw [lookup_append_none hlook₂' vh₂', lookup_append_none hlook₂ vh₂']

/-- Updates at disjoint `ValHole`s `vh₁` and `vh₂` commute. -/
theorem update_comm_of_disjoint {v v₁ v₂ w₁ w₂ : Val} {vh₁ vh₂ : ValHole}
    (hdisj : vh₁.Disjoint vh₂)
    (hupd₁ : v.update vh₁ w₁ = some v₁)
    (hupd₂ : v.update vh₂ w₂ = some v₂) :
    ∃ v₁₂, v₁.update vh₂ w₂ = some v₁₂ ∧ v₂.update vh₁ w₁ = some v₁₂ := by
  obtain ⟨vh₀, δ₁, δ₂, vh₁', vh₂', hne, rfl, rfl⟩ := ValHole.disjoint_cases hdisj
  obtain ⟨u₁, hlook₁⟩ := lookup_step_isSome_of_update_append hupd₁
  obtain ⟨u₂, hlook₂⟩ := lookup_step_isSome_of_update_append hupd₂
  obtain ⟨u₁', hval₁, hupd_step₁⟩ := update_append_inv hlook₁ vh₁' hupd₁
  obtain ⟨u₂', hval₂, hupd_step₂⟩ := update_append_inv hlook₂ vh₂' hupd₂
  obtain ⟨v₁₂, hcomm₁, hcomm₂⟩ := update_step_comm_of_ne hne hupd_step₁ hupd_step₂
  have hlook₁_in_v₂ : v₂.lookup (vh₀.step δ₁) = some u₁ := by
    rw [lookup_step_of_update_step_ne (Ne.symm hne) hupd_step₂, hlook₁]
  have hlook₂_in_v₁ : v₁.lookup (vh₀.step δ₂) = some u₂ := by
    rw [lookup_step_of_update_step_ne hne hupd_step₁, hlook₂]
  exact ⟨v₁₂, by rw [update_append hlook₂_in_v₁ vh₂' hval₂, hcomm₁],
    by rw [update_append hlook₁_in_v₂ vh₁' hval₁, hcomm₂]⟩

theorem lookup_isLLBC {v u : Val} (hv : v.isLLBC = Bool.true)
    {vh : ValHole} (hlook : v.lookup vh = some u) :
    u.isLLBC = Bool.true := by
  induction vh generalizing u with
  | here => simp [lookup] at hlook; subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals cases hlook; have hp := ih ‹_›; simp_all [isLLBC]

theorem update_isLLBC {v v' w : Val} (hv : v.isLLBC = Bool.true)
    {vh : ValHole} (hw : w.isLLBC = Bool.true) (hupd : v.update vh w = some v') :
    v'.isLLBC = Bool.true := by
  induction vh generalizing w v' with
  | here => simp [update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd <;> split at hupd <;> try contradiction
    all_goals
      rename_i hmatch
      have hp := lookup_isLLBC hv hmatch
      simp only [isLLBC, Bool.and_eq_true] at hp
      first | contradiction | exact ih (by simp [isLLBC, hw, hp]) hupd

end LeanDev.LLBC.Val

namespace LeanDev.LLBC.Iris

namespace RtHole

end RtHole

namespace RtStateLLBC

end RtStateLLBC

/-! ## Section 4: Counting Shared / Reserved Borrows (`countBorrowShrRes`) -/

namespace RtStateLLBC

end RtStateLLBC

end LeanDev.LLBC.Iris
