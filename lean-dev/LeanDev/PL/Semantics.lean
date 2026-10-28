/-
  Operational Semantics and Determinism of the Pointer Language (`PL`)
  with Flat-Array Memory Blocks
  (Section 3.3–3.4 and Appendix B, Figures 27–30 of arXiv:2404.02680).
-/
import LeanDev.PL.Syntax

namespace LeanDev.PL

/-! ## Address Resolution and Place Reading (Figures 27–28 of arXiv:2404.02680) -/

/-- Address resolution judgment `⊢ &Ω(p) ⇒ addr` (Figure 27 of arXiv:2404.02680). -/
inductive ResolveAddr (Ω : State) : Place → Addr → Prop where
  /-- `PL-ReadAddr-Var`: `Ω.env x = bi` implies `⊢ &Ω(x : τ) ⇒ (bi, 0)`. -/
  | base {x : Var} {τ : Ty} {bi : BlockId}
      (henv : Ω.getEnv? x = some bi) :
      ResolveAddr Ω (.var x τ) ⟨bi, 0⟩

  /-- `PL-ReadAddress-Proj`: `⊢ &Ω(p) ⇒ (bi, n)`
      implies `⊢ &Ω((p + off) : τ) ⇒ (bi, n + off)`. -/
  | proj {p : Place} {off : Offset} {τ : Ty} {addr : Addr}
      (hp : ResolveAddr Ω p addr) :
      ResolveAddr Ω (.proj p off τ) (addr.shift off)

  /-- `PL-ReadAddress-Deref`: `⊢ &Ω(p) ⇒ (bi, n)` and `Ω((bi, n) : 1) = [ptr addr']`
      implies `⊢ &Ω(*p) ⇒ addr'`. -/
  | deref {p : Place} {addr addr' : Addr}
      (hp : ResolveAddr Ω p addr)
      (hread : Ω.readSlice addr 1 = some [.ptr addr']) :
      ResolveAddr Ω (.deref p) addr'

/-- Computable address resolution `Ω.resolveAddr? p`. -/
def State.resolveAddr? (Ω : State) : Place → Option Addr
  | .var x _ => (Ω.getEnv? x).map (fun bi => ⟨bi, 0⟩)
  | .deref p =>
    match Ω.resolveAddr? p with
    | some addr =>
      match Ω.readSlice addr 1 with
      | some [.ptr addr'] => some addr'
      | _ => none
    | none => none
  | .proj p off _ => (Ω.resolveAddr? p).map (fun addr => addr.shift off)

theorem ResolveAddr.iff_resolveAddr? {Ω : State} {p : Place} {addr : Addr} :
    ResolveAddr Ω p addr ↔ Ω.resolveAddr? p = some addr := by
  constructor
  · intro h
    induction h with
    | base henv => simp [State.resolveAddr?, henv]
    | proj _ ih => simp [State.resolveAddr?, ih]
    | deref _ hread ih => simp [State.resolveAddr?, ih, hread]
  · induction p generalizing addr with
    | var x τ =>
      intro h
      simp only [State.resolveAddr?, Option.map_eq_some_iff] at h
      obtain ⟨bi, henv, rfl⟩ := h
      exact .base henv
    | deref p ih =>
      intro h
      simp only [State.resolveAddr?] at h
      split at h <;> try contradiction
      rename_i addr₀ hres₀
      split at h <;> try contradiction
      rename_i addr' hread
      cases h
      exact .deref (ih hres₀) hread
    | proj p off τ ih =>
      intro h
      simp only [State.resolveAddr?, Option.map_eq_some_iff] at h
      obtain ⟨addr₀, hres₀, rfl⟩ := h
      exact .proj (ih hres₀)

/-- Address resolution in `PL` is deterministic. -/
theorem ResolveAddr.deterministic {Ω : State} {p : Place} {addr₁ addr₂ : Addr}
    (h₁ : ResolveAddr Ω p addr₁) (h₂ : ResolveAddr Ω p addr₂) :
    addr₁ = addr₂ := by
  rw [ResolveAddr.iff_resolveAddr?] at h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

/-- Address resolution is preserved under `PL` state refinement `Ω₁ ≤ Ω₂`. -/
theorem ResolveAddr.of_le {Ω₁ Ω₂ : State} {p : Place} {addr : Addr}
    (hle : Ω₁.le Ω₂) (hres : ResolveAddr Ω₂ p addr) :
    ResolveAddr Ω₁ p addr := by
  induction hres with
  | base henv =>
    exact .base ((hle.env_eq _).trans henv)
  | proj _ ih =>
    exact .proj ih
  | deref _ hread ih =>
    obtain ⟨v₁, hread₁, hv⟩ := State.le_readSlice hle hread
    have hv_eq : v₁ = [.ptr _] :=
      PLVal.le_singleton_of_ne_bot hv (by nofun)
    subst hv_eq
    exact .deref ih hread₁

/-- Place read judgment `⊢ Ω(p : τ) ⇒ v⃗` (`PL-Read`, Figure 27 of arXiv:2404.02680):
    resolves `p` to `addr = (bi, n)` and reads `sizeof(p.ty)` cells starting at `addr`. -/
inductive ReadPlace (Ω : State) (p : Place) (v : PLVal) : Prop where
  | mk {addr : Addr}
      (hres : ResolveAddr Ω p addr)
      (hread : Ω.readSlice addr p.ty.sizeof = some v) :
      ReadPlace Ω p v

/-- Computable place read `Ω.readPlace? p`. -/
def State.readPlace? (Ω : State) (p : Place) : Option PLVal :=
  (Ω.resolveAddr? p).bind (fun addr => Ω.readSlice addr p.ty.sizeof)

theorem ReadPlace.iff_readPlace? {Ω : State} {p : Place} {v : PLVal} :
    ReadPlace Ω p v ↔ Ω.readPlace? p = some v := by
  constructor
  · rintro ⟨hres, hread⟩
    rw [ResolveAddr.iff_resolveAddr?] at hres
    simp [State.readPlace?, hres, hread]
  · intro h
    simp only [State.readPlace?, Option.bind_eq_some_iff] at h
    obtain ⟨addr, hres, hread⟩ := h
    exact ⟨ResolveAddr.iff_resolveAddr?.mpr hres, hread⟩

/-- Reading a place in `PL` is deterministic. -/
theorem ReadPlace.deterministic {Ω : State} {p : Place} {v₁ v₂ : PLVal}
    (h₁ : ReadPlace Ω p v₁) (h₂ : ReadPlace Ω p v₂) :
    v₁ = v₂ := by
  rw [ReadPlace.iff_readPlace?] at h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

theorem ReadPlace.length_eq {Ω : State} {p : Place} {v : PLVal}
    (h : ReadPlace Ω p v) : v.length = p.ty.sizeof := by
  rcases h with ⟨hres, hread⟩
  simp only [State.readSlice] at hread
  cases hmem : Ω.getMem? _ with
  | none =>
    rw [hmem] at hread
    cases hread
  | some cells =>
    rw [hmem] at hread
    exact PLVal.getSlice_length hread

theorem ReadPlace.of_le {Ω₁ Ω₂ : State} {p : Place} {v₂ : PLVal}
    (hle : Ω₁.le Ω₂) (hread : ReadPlace Ω₂ p v₂) :
    ∃ v₁, ReadPlace Ω₁ p v₁ ∧ PLVal.le v₁ v₂ := by
  rcases hread with ⟨hres₂, hsl₂⟩
  obtain ⟨v₁, hsl₁, hv⟩ := State.le_readSlice hle hsl₂
  exact ⟨v₁, ⟨ResolveAddr.of_le hle hres₂, hsl₁⟩, hv⟩

/-! ## Operand and Rvalue Evaluation (Figure 29 of arXiv:2404.02680) -/

/-- Pad a sum branch payload `v` with trailing `.bot` cells to reach `max v.length otherSize`. -/
def sumPad (v : PLVal) (otherSize : Nat) : PLVal :=
  List.replicate (max v.length otherSize - v.length) .bot

@[simp]
theorem sumPad_length (v : PLVal) (otherSize : Nat) :
    (sumPad v otherSize).length = max v.length otherSize - v.length := by
  simp [sumPad]

/-- Operand evaluation `Ω ⊢ op ⇓ (v⃗, Ω')` in `PL` (Figure 29 of arXiv:2404.02680).
    Unlike `LLBC` and `HLPL`, `PL-E-Move` leaves `Ω` unchanged instead of overwriting with `⊥`. -/
inductive EvalOp : State → Operand → PLVal → State → Prop where
  /-- `PL-E-Move`: read the slice of `sizeof(p.ty)` cells at `p`, leaving `Ω` unchanged. -/
  | move {Ω : State} {p : Place} {v : PLVal}
      (hread : ReadPlace Ω p v) :
      EvalOp Ω (.move p) v Ω

  /-- `PL-E-Copy`: read the slice of `sizeof(p.ty)` cells at `p`, leaving `Ω` unchanged. -/
  | copy {Ω : State} {p : Place} {v : PLVal}
      (hread : ReadPlace Ω p v) :
      EvalOp Ω (.copy p) v Ω

  /-- `E-Const`: literal constant operand evaluates to a single-cell literal `[.lit l]`. -/
  | const {Ω : State} (l : Lit) :
      EvalOp Ω (.lit l) [.lit l] Ω

  /-- `PL-E-Constructor-Left`: `Left op : τ₀ + τ₁` prepends tag `false` (`0`) and pads with `.bot`. -/
  | sumLeft {Ω Ω' : State} {op : Operand} {τ₁ : Ty} {v : PLVal}
      (heval : EvalOp Ω op v Ω') :
      EvalOp Ω (.left op τ₁) (.tag Bool.false :: (v ++ sumPad v τ₁.sizeof)) Ω'

  /-- `PL-E-Constructor-Right`: `Right op : τ₀ + τ₁` prepends tag `true` (`1`) and pads with `.bot`. -/
  | sumRight {Ω Ω' : State} {op : Operand} {τ₀ : Ty} {v : PLVal}
      (heval : EvalOp Ω op v Ω') :
      EvalOp Ω (.right op τ₀) (.tag Bool.true :: (v ++ sumPad v τ₀.sizeof)) Ω'

  /-- `PL-E-Constructor-Pair`: `(op₀, op₁)` concatenates cell arrays `v₀ ++ v₁`. -/
  | pair {Ω₀ Ω₁ Ω₂ : State} {op₀ op₁ : Operand} {v₀ v₁ : PLVal}
      (heval₀ : EvalOp Ω₀ op₀ v₀ Ω₁)
      (heval₁ : EvalOp Ω₁ op₁ v₁ Ω₂) :
      EvalOp Ω₀ (.pair op₀ op₁) (v₀ ++ v₁) Ω₂

/-- Operand evaluation in `PL` never modifies the state `Ω`. -/
theorem EvalOp.state_eq {Ω Ω' : State} {op : Operand} {v : PLVal}
    (h : EvalOp Ω op v Ω') : Ω' = Ω := by
  induction h with
  | move _ | copy _ | const _ => rfl
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ ih₀ ih₁ => exact ih₁.trans ih₀

/-- Operand evaluation in `PL` is deterministic. -/
theorem EvalOp.deterministic {Ω Ω₁ Ω₂ : State} {op : Operand} {v₁ v₂ : PLVal}
    (h₁ : EvalOp Ω op v₁ Ω₁) (h₂ : EvalOp Ω op v₂ Ω₂) :
    v₁ = v₂ ∧ Ω₁ = Ω₂ := by
  induction h₁ generalizing v₂ Ω₂ with
  | move hread₁ =>
    cases h₂ with
    | move hread₂ => exact ⟨ReadPlace.deterministic hread₁ hread₂, rfl⟩
  | copy hread₁ =>
    cases h₂ with
    | copy hread₂ => exact ⟨ReadPlace.deterministic hread₁ hread₂, rfl⟩
  | const _ =>
    cases h₂
    exact ⟨rfl, rfl⟩
  | sumLeft _ ih =>
    cases h₂ with
    | sumLeft h₂' =>
      obtain ⟨rfl, rfl⟩ := ih h₂'
      exact ⟨rfl, rfl⟩
  | sumRight _ ih =>
    cases h₂ with
    | sumRight h₂' =>
      obtain ⟨rfl, rfl⟩ := ih h₂'
      exact ⟨rfl, rfl⟩
  | pair _ _ ih₀ ih₁ =>
    cases h₂ with
    | pair h₂₀ h₂₁ =>
      obtain ⟨rfl, rfl⟩ := ih₀ h₂₀
      obtain ⟨rfl, rfl⟩ := ih₁ h₂₁
      exact ⟨rfl, rfl⟩

/-- Rvalue evaluation `Ω ⊢ rv ⇓ (v⃗, Ω')` in `PL` (Figure 29 of arXiv:2404.02680).
    In `PL-E-Pointer`, `&raw p` (`.rawPtr p`) resolves `p` to `addr` and returns `[.ptr addr]`
    without modifying the target memory cell in `Ω`. -/
inductive EvalRval : State → Rval → PLVal → State → Prop where
  /-- Coercion from operand evaluation. -/
  | op {Ω Ω' : State} {o : Operand} {v : PLVal}
      (heval : EvalOp Ω o v Ω') :
      EvalRval Ω (.op o) v Ω'

  /-- `PL-E-Pointer`: `&raw p` (`.rawPtr p`) evaluates to `[.ptr addr]` where `⊢ &Ω(p) ⇒ addr`. -/
  | pointer {Ω : State} {p : Place} {addr : Addr}
      (hres : ResolveAddr Ω p addr) :
      EvalRval Ω (.rawPtr p) [.ptr addr] Ω

  /-- `E-UnOp-Neg`: `-op`. -/
  | unOpNeg {Ω Ω' : State} {o : Operand} {n : Int}
      (heval : EvalOp Ω o (.int n) Ω') :
      EvalRval Ω (.unop .neg o) (.int (-n)) Ω'

  /-- `E-UnOp-Not`: `¬op`. -/
  | unOpNot {Ω Ω' : State} {o : Operand} {b : Bool}
      (heval : EvalOp Ω o [.lit (.bool b)] Ω') :
      EvalRval Ω (.unop .not o) [.lit (.bool (!b))] Ω'

  /-- `E-BinOp-Arith` (`+`): `op₀ + op₁`. -/
  | binOpAdd {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOp Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOp Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRval Ω₀ (.binop .add o₀ o₁) (.int (n₀ + n₁)) Ω₂

  /-- `E-BinOp-Arith` (`-`): `op₀ - op₁`. -/
  | binOpSub {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOp Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOp Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRval Ω₀ (.binop .sub o₀ o₁) (.int (n₀ - n₁)) Ω₂

  /-- `E-BinOp-Arith` (`×`): `op₀ × op₁`. -/
  | binOpMul {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOp Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOp Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRval Ω₀ (.binop .mul o₀ o₁) (.int (n₀ * n₁)) Ω₂

  /-- `E-BinOp-Cmp` (`≤`): `op₀ ≤ op₁`. -/
  | binOpLe {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOp Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOp Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRval Ω₀ (.binop .le o₀ o₁) [.lit (.bool (decide (n₀ ≤ n₁)))] Ω₂

  /-- `E-BinOp-Cmp` (`=`): `op₀ = op₁`. -/
  | binOpEq {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOp Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOp Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRval Ω₀ (.binop .eq o₀ o₁) [.lit (.bool (decide (n₀ = n₁)))] Ω₂

/-- Rvalue evaluation in `PL` never modifies the state `Ω`. -/
theorem EvalRval.state_eq {Ω Ω' : State} {rv : Rval} {v : PLVal}
    (h : EvalRval Ω rv v Ω') : Ω' = Ω := by
  cases h with
  | op heval | unOpNeg heval | unOpNot heval => exact heval.state_eq
  | pointer _ => rfl
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    exact h₁.state_eq.trans h₀.state_eq

/-- Rvalue evaluation in `PL` is deterministic. -/
theorem EvalRval.deterministic {Ω Ω₁ Ω₂ : State} {rv : Rval} {v₁ v₂ : PLVal}
    (h₁ : EvalRval Ω rv v₁ Ω₁) (h₂ : EvalRval Ω rv v₂ Ω₂) :
    v₁ = v₂ ∧ Ω₁ = Ω₂ := by
  cases h₁ with
  | op heval₁ =>
    cases h₂ with
    | op heval₂ => exact EvalOp.deterministic heval₁ heval₂
  | pointer hres₁ =>
    cases h₂ with
    | pointer hres₂ =>
      rw [ResolveAddr.deterministic hres₁ hres₂]
      exact ⟨rfl, rfl⟩
  | unOpNeg heval₁ =>
    cases h₂ with
    | unOpNeg heval₂ =>
      obtain ⟨hval, rfl⟩ := EvalOp.deterministic heval₁ heval₂
      cases hval
      exact ⟨rfl, rfl⟩
  | unOpNot heval₁ =>
    cases h₂ with
    | unOpNot heval₂ =>
      obtain ⟨hval, rfl⟩ := EvalOp.deterministic heval₁ heval₂
      cases hval
      exact ⟨rfl, rfl⟩
  | binOpAdd h₁₀ h₁₁ =>
    cases h₂ with
    | binOpAdd h₂₀ h₂₁ =>
      obtain ⟨hval₀, rfl⟩ := EvalOp.deterministic h₁₀ h₂₀
      obtain ⟨hval₁, rfl⟩ := EvalOp.deterministic h₁₁ h₂₁
      cases hval₀; cases hval₁
      exact ⟨rfl, rfl⟩
  | binOpSub h₁₀ h₁₁ =>
    cases h₂ with
    | binOpSub h₂₀ h₂₁ =>
      obtain ⟨hval₀, rfl⟩ := EvalOp.deterministic h₁₀ h₂₀
      obtain ⟨hval₁, rfl⟩ := EvalOp.deterministic h₁₁ h₂₁
      cases hval₀; cases hval₁
      exact ⟨rfl, rfl⟩
  | binOpMul h₁₀ h₁₁ =>
    cases h₂ with
    | binOpMul h₂₀ h₂₁ =>
      obtain ⟨hval₀, rfl⟩ := EvalOp.deterministic h₁₀ h₂₀
      obtain ⟨hval₁, rfl⟩ := EvalOp.deterministic h₁₁ h₂₁
      cases hval₀; cases hval₁
      exact ⟨rfl, rfl⟩
  | binOpLe h₁₀ h₁₁ =>
    cases h₂ with
    | binOpLe h₂₀ h₂₁ =>
      obtain ⟨hval₀, rfl⟩ := EvalOp.deterministic h₁₀ h₂₀
      obtain ⟨hval₁, rfl⟩ := EvalOp.deterministic h₁₁ h₂₁
      cases hval₀; cases hval₁
      exact ⟨rfl, rfl⟩
  | binOpEq h₁₀ h₁₁ =>
    cases h₂ with
    | binOpEq h₂₀ h₂₁ =>
      obtain ⟨hval₀, rfl⟩ := EvalOp.deterministic h₁₀ h₂₀
      obtain ⟨hval₁, rfl⟩ := EvalOp.deterministic h₁₁ h₂₁
      cases hval₀; cases hval₁
      exact ⟨rfl, rfl⟩

/-! ## Step-Indexed Statement Evaluation in `PL` (Figure 30 of arXiv:2404.02680) -/

/-- Sum branch selection in `PL` (`PL-E-Match-Left` / `PL-E-Match-Right`, Figure 30):
    inspects the leading tag cell (`.tag false` for `Left`, `.tag true` for `Right`). -/
def MatchBranch (v : PLVal) (s₀ s₁ s : Stmt) : Prop :=
  (∃ v', v = .tag Bool.false :: v' ∧ s = s₀) ∨
  (∃ v', v = .tag Bool.true :: v' ∧ s = s₁)

theorem MatchBranch.deterministic {v : PLVal} {s₀ s₁ sa sb : Stmt}
    (ha : MatchBranch v s₀ s₁ sa) (hb : MatchBranch v s₀ s₁ sb) :
    sa = sb := by
  rcases ha with ⟨va, rfl, rfl⟩ | ⟨va, rfl, rfl⟩ <;>
  rcases hb with ⟨vb, heq, rfl⟩ | ⟨vb, heq, rfl⟩ <;>
  cases heq <;> rfl

/-- Allocate fresh blocks of size `τ.sizeof` initialized to `.bot` for callee frame variables (`PL-E-PushStack`). -/
inductive InitVars : State → List (Var × Ty) → State → Prop where
  | nil (Ω : State) :
      InitVars Ω [] Ω
  | cons {Ω Ω' : State} {x : Var} {τ : Ty} {xs : List (Var × Ty)}
      (hfresh : Ω.getEnv? x = none)
      (hrest : InitVars (Ω.allocVar x (List.replicate τ.sizeof .bot)) xs Ω') :
      InitVars Ω ((x, τ) :: xs) Ω'

theorem InitVars.deterministic {Ω Ω₁ Ω₂ : State} {xs : List (Var × Ty)}
    (h₁ : InitVars Ω xs Ω₁) (h₂ : InitVars Ω xs Ω₂) :
    Ω₁ = Ω₂ := by
  induction h₁ generalizing Ω₂ with
  | nil => cases h₂; rfl
  | cons _ _ ih =>
    cases h₂ with
    | cons _ hrest₂ => exact ih hrest₂

/-- Evaluate call arguments left-to-right and allocate fresh parameter blocks (`PL-E-Call` / `PL-E-PushStack`). -/
inductive PassArgs : State → List (Var × Ty) → List Operand → State → Prop where
  | nil (Ω : State) :
      PassArgs Ω [] [] Ω
  | cons {Ω₀ Ω₁ Ω₂ : State} {x : Var} {τ : Ty} {xs : List (Var × Ty)} {op : Operand} {ops : List Operand} {v : PLVal}
      (hop : EvalOp Ω₀ op v Ω₁)
      (hfresh : Ω₁.getEnv? x = none)
      (hrest : PassArgs (Ω₁.allocVar x v) xs ops Ω₂) :
      PassArgs Ω₀ ((x, τ) :: xs) (op :: ops) Ω₂

theorem PassArgs.deterministic {Ω Ω₁ Ω₂ : State} {xs : List (Var × Ty)} {ops : List Operand}
    (h₁ : PassArgs Ω xs ops Ω₁) (h₂ : PassArgs Ω xs ops Ω₂) :
    Ω₁ = Ω₂ := by
  induction h₁ generalizing Ω₂ with
  | nil => cases h₂; rfl
  | cons hop₁ _ _ ih =>
    cases h₂ with
    | cons hop₂ _ hrest₂ =>
      obtain ⟨rfl, rfl⟩ := EvalOp.deterministic hop₁ hop₂
      exact ih hrest₂

/-- Drop callee local and parameter variables by removing them from `env` and deallocating
    their blocks from `mem` (`PL-E-PopStack`, Figure 30). -/
inductive DropVars : State → List (Var × Ty) → State → Prop where
  | nil (Ω : State) :
      DropVars Ω [] Ω
  | cons {Ω₀ Ω₁ : State} {x : Var} {τ : Ty} {xs : List (Var × Ty)} {bi : BlockId} {v_p : PLVal}
      (henv : Ω₀.getEnv? x = some bi)
      (hmem : Ω₀.getMem? bi = some v_p)
      (hrest : DropVars (Ω₀.deallocVar x bi) xs Ω₁) :
      DropVars Ω₀ ((x, τ) :: xs) Ω₁

theorem DropVars.deterministic {Ω Ω₁ Ω₂ : State} {xs : List (Var × Ty)}
    (h₁ : DropVars Ω xs Ω₁) (h₂ : DropVars Ω xs Ω₂) :
    Ω₁ = Ω₂ := by
  induction h₁ generalizing Ω₂ with
  | nil => cases h₂; rfl
  | cons henv₁ _ _ ih =>
    cases h₂ with
    | cons henv₂ _ hrest₂ =>
      have hbi := Option.some.inj (henv₁.symm.trans henv₂)
      subst hbi
      exact ih hrest₂

/-- Read return value `v_ret` from `(retVar : retTy)`, deallocate `retVar` and its block `bi_ret`,
    and write `v_ret` to `dest` (`PL-E-PopStack` + `PL-E-Call`, Figure 30). -/
inductive PopReturn : State → Var → Ty → Place → State → Prop where
  | mk {Ω₀ Ω₁ Ω₂ : State} {retVar : Var} {retTy : Ty} {dest : Place} {bi_ret : BlockId} {addr : Addr} {v_ret : PLVal}
      (hmove : EvalOp Ω₀ (.move (.var retVar retTy)) v_ret Ω₁)
      (henv : Ω₁.getEnv? retVar = some bi_ret)
      (hres : ResolveAddr (Ω₁.deallocVar retVar bi_ret) dest addr)
      (hwrite : (Ω₁.deallocVar retVar bi_ret).writeSlice addr v_ret = some Ω₂) :
      PopReturn Ω₀ retVar retTy dest Ω₂

theorem PopReturn.deterministic {Ω Ω₁ Ω₂ : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (h₁ : PopReturn Ω retVar retTy dest Ω₁) (h₂ : PopReturn Ω retVar retTy dest Ω₂) :
    Ω₁ = Ω₂ := by
  rcases h₁ with ⟨hmove₁, henv₁, hres₁, hwrite₁⟩
  rcases h₂ with ⟨hmove₂, henv₂, hres₂, hwrite₂⟩
  obtain ⟨rfl, rfl⟩ := EvalOp.deterministic hmove₁ hmove₂
  have hbi := Option.some.inj (henv₁.symm.trans henv₂)
  subst hbi
  have haddr := ResolveAddr.deterministic hres₁ hres₂
  subst haddr
  exact Option.some.inj (hwrite₁.symm.trans hwrite₂)

/-- Result of step-indexed `PL` evaluation: either a terminating `(r, Ω')` or divergence `∞` (`.div`). -/
inductive StepResult where
  | done (r : Outcome) (Ω : State)
  | div
  deriving Inhabited

/-- Step-indexed statement evaluation `prog, Ω ⊢_pl s ⇝^n res` in `PL`
    (Section 3.4 and Figure 30 of arXiv:2404.02680).
    Note that `PL` has **no** `E-Step-Reorg` rule, making it completely deterministic. -/
inductive StepEvalStmt (prog : Prog) : Nat → State → Stmt → StepResult → Prop where
  /-- `E-Step-Zero`: out of fuel produces `∞` (`.div`). -/
  | zero (Ω : State) (s : Stmt) :
      StepEvalStmt prog 0 Ω s .div

  /-- `E-Step-Skip`: empty statement `∅`. -/
  | skip (n : Nat) (Ω : State) :
      StepEvalStmt prog (n + 1) Ω .skip (.done .unit Ω)

  /-- `E-Step-Seq-Unit`: `s₀; s₁` when `s₀` finishes with `((), Ω₁)`. -/
  | seqUnit {n : Nat} {Ω₀ Ω₁ : State} {s₀ s₁ : Stmt} {res : StepResult}
      (heval₀ : StepEvalStmt prog (n + 1) Ω₀ s₀ (.done .unit Ω₁))
      (heval₁ : StepEvalStmt prog (n + 1) Ω₁ s₁ res) :
      StepEvalStmt prog (n + 1) Ω₀ (.seq s₀ s₁) res

  /-- `E-Step-Seq-Propagate`: `s₀; s₁` when `s₀` produces non-unit outcome `r`. -/
  | seqPropagate {n : Nat} {Ω Ω' : State} {s₀ s₁ : Stmt} {r : Outcome}
      (hr : r ≠ .unit)
      (heval₀ : StepEvalStmt prog (n + 1) Ω s₀ (.done r Ω')) :
      StepEvalStmt prog (n + 1) Ω (.seq s₀ s₁) (.done r Ω')

  /-- `E-Step-Seq-Div`: `s₀; s₁` when `s₀` diverges (`∞`). -/
  | seqDiv {n : Nat} {Ω : State} {s₀ s₁ : Stmt}
      (heval₀ : StepEvalStmt prog (n + 1) Ω s₀ .div) :
      StepEvalStmt prog (n + 1) Ω (.seq s₀ s₁) .div

  /-- `PL-E-IfThenElse-T`. -/
  | ifTrue {n : Nat} {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {res : StepResult}
      (hcond : EvalOp Ω op .true Ω')
      (heval : StepEvalStmt prog (n + 1) Ω' s₀ res) :
      StepEvalStmt prog (n + 1) Ω (.ite op s₀ s₁) res

  /-- `PL-E-IfThenElse-F`. -/
  | ifFalse {n : Nat} {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {res : StepResult}
      (hcond : EvalOp Ω op .false Ω')
      (heval : StepEvalStmt prog (n + 1) Ω' s₁ res) :
      StepEvalStmt prog (n + 1) Ω (.ite op s₀ s₁) res

  /-- `PL-E-Match-Left` / `PL-E-Match-Right`. -/
  | matchSum {n : Nat} {Ω : State} {p : Place} {s₀ s₁ s : Stmt} {v : PLVal} {res : StepResult}
      (hread : ReadPlace Ω p v)
      (hbranch : MatchBranch v s₀ s₁ s)
      (heval : StepEvalStmt prog (n + 1) Ω s res) :
      StepEvalStmt prog (n + 1) Ω (.matchSum p s₀ s₁) res

  /-- `E-Step-Output`. -/
  | output {n : Nat} {Ω : State} {p : Place} {v : PLVal}
      (hread : ReadPlace Ω p v) :
      StepEvalStmt prog (n + 1) Ω (.output p) (.done .unit Ω)

  /-- `PL-E-Assign`: evaluate `rv` to `(v⃗, Ω')`, resolve `p` to `addr`, and write `v⃗` at `addr`. -/
  | assign {n : Nat} {Ω Ω' Ω'' : State} {p : Place} {rv : Rval} {addr : Addr} {v : PLVal}
      (hrv : EvalRval Ω rv v Ω')
      (hres : ResolveAddr Ω' p addr)
      (hwrite : Ω'.writeSlice addr v = some Ω'') :
      StepEvalStmt prog (n + 1) Ω (.assign p rv) (.done .unit Ω'')

  /-- `PL-E-Return`. -/
  | ret (n : Nat) (Ω : State) :
      StepEvalStmt prog (n + 1) Ω .ret (.done .ret Ω)

  /-- `PL-E-Panic`. -/
  | panic (n : Nat) (Ω : State) :
      StepEvalStmt prog (n + 1) Ω .panic (.done .panic Ω)

  /-- `PL-E-Break`. -/
  | brk (n : Nat) (Ω : State) (i : Nat) :
      StepEvalStmt prog (n + 1) Ω (.brk i) (.done (.brk i) Ω)

  /-- `PL-E-Continue`. -/
  | cont (n : Nat) (Ω : State) (i : Nat) :
      StepEvalStmt prog (n + 1) Ω (.cont i) (.done (.cont i) Ω)

  /-- `PL-E-Loop-Break-Inner`. -/
  | loopBreakInner {n : Nat} {Ω Ω' : State} {s : Stmt}
      (heval : StepEvalStmt prog (n + 1) Ω s (.done (.brk 0) Ω')) :
      StepEvalStmt prog (n + 1) Ω (.loop s) (.done .unit Ω')

  /-- `PL-E-Loop-Break-Outer`. -/
  | loopBreakOuter {n : Nat} {Ω Ω' : State} {s : Stmt} {i : Nat}
      (heval : StepEvalStmt prog (n + 1) Ω s (.done (.brk (i + 1)) Ω')) :
      StepEvalStmt prog (n + 1) Ω (.loop s) (.done (.brk i) Ω')

  /-- `PL-E-Loop-Continue-Inner`: decrements step index from `n + 1` to `n` on loop re-entry. -/
  | loopContinueInner {n : Nat} {Ω Ω' : State} {s : Stmt} {res : StepResult}
      (heval₁ : StepEvalStmt prog (n + 1) Ω s (.done (.cont 0) Ω'))
      (heval₂ : StepEvalStmt prog n Ω' (.loop s) res) :
      StepEvalStmt prog (n + 1) Ω (.loop s) res

  /-- `PL-E-Loop-Continue-Outer`. -/
  | loopContinueOuter {n : Nat} {Ω Ω' : State} {s : Stmt} {i : Nat}
      (heval : StepEvalStmt prog (n + 1) Ω s (.done (.cont (i + 1)) Ω')) :
      StepEvalStmt prog (n + 1) Ω (.loop s) (.done (.cont i) Ω')

  /-- `PL-E-Loop-Panic`. -/
  | loopPanic {n : Nat} {Ω Ω' : State} {s : Stmt}
      (heval : StepEvalStmt prog (n + 1) Ω s (.done .panic Ω')) :
      StepEvalStmt prog (n + 1) Ω (.loop s) (.done .panic Ω')

  /-- `PL-E-Loop-Return`. -/
  | loopReturn {n : Nat} {Ω Ω' : State} {s : Stmt}
      (heval : StepEvalStmt prog (n + 1) Ω s (.done .ret Ω')) :
      StepEvalStmt prog (n + 1) Ω (.loop s) (.done .ret Ω')

  /-- `E-Step-Loop-Div`: loop body diverges. -/
  | loopDiv {n : Nat} {Ω : State} {s : Stmt}
      (heval : StepEvalStmt prog (n + 1) Ω s .div) :
      StepEvalStmt prog (n + 1) Ω (.loop s) .div

  /-- `PL-E-Call` (return case): look up `fd` in `prog`, α-rename `fd`'s variables by `Ω₀.freshVarShift`,
      evaluate arguments, push frame (`InitVars`), evaluate callee body at step index `n`,
      drop frame locals/params (`DropVars`), and pop return value to `dest` (`PopReturn`). -/
  | callRet {n : Nat} {Ω₀ Ω₁ Ω₂ Ω₃ Ω₄ Ω₅ : State}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      (hfd : prog.findFun? fnName = some fd)
      (hargs : PassArgs Ω₀ (fd.shiftVars Ω₀.freshVarShift).params args Ω₁)
      (hinit : InitVars Ω₁ (((fd.shiftVars Ω₀.freshVarShift).retVar, (fd.shiftVars Ω₀.freshVarShift).retTy) ::
        (fd.shiftVars Ω₀.freshVarShift).locals) Ω₂)
      (hbody : StepEvalStmt prog n Ω₂ (fd.shiftVars Ω₀.freshVarShift).body (.done .ret Ω₃))
      (hdrop : DropVars Ω₃ ((fd.shiftVars Ω₀.freshVarShift).params ++ (fd.shiftVars Ω₀.freshVarShift).locals) Ω₄)
      (hpop : PopReturn Ω₄ (fd.shiftVars Ω₀.freshVarShift).retVar (fd.shiftVars Ω₀.freshVarShift).retTy dest Ω₅) :
      StepEvalStmt prog (n + 1) Ω₀ (.call dest fnName args) (.done .unit Ω₅)

  /-- `PL-E-Call` (panic case): callee body (with variables α-renamed by `Ω₀.freshVarShift`) panics at step index `n`. -/
  | callPanic {n : Nat} {Ω₀ Ω₁ Ω₂ Ω₃ : State}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      (hfd : prog.findFun? fnName = some fd)
      (hargs : PassArgs Ω₀ (fd.shiftVars Ω₀.freshVarShift).params args Ω₁)
      (hinit : InitVars Ω₁ (((fd.shiftVars Ω₀.freshVarShift).retVar, (fd.shiftVars Ω₀.freshVarShift).retTy) ::
        (fd.shiftVars Ω₀.freshVarShift).locals) Ω₂)
      (hbody : StepEvalStmt prog n Ω₂ (fd.shiftVars Ω₀.freshVarShift).body (.done .panic Ω₃)) :
      StepEvalStmt prog (n + 1) Ω₀ (.call dest fnName args) (.done .panic Ω₃)

  /-- `PL-E-Call` (divergence case): callee body (with variables α-renamed by `Ω₀.freshVarShift`) runs out of fuel at step index `n`. -/
  | callDiv {n : Nat} {Ω₀ Ω₁ Ω₂ : State}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      (hfd : prog.findFun? fnName = some fd)
      (hargs : PassArgs Ω₀ (fd.shiftVars Ω₀.freshVarShift).params args Ω₁)
      (hinit : InitVars Ω₁ (((fd.shiftVars Ω₀.freshVarShift).retVar, (fd.shiftVars Ω₀.freshVarShift).retTy) ::
        (fd.shiftVars Ω₀.freshVarShift).locals) Ω₂)
      (hbody : StepEvalStmt prog n Ω₂ (fd.shiftVars Ω₀.freshVarShift).body .div) :
      StepEvalStmt prog (n + 1) Ω₀ (.call dest fnName args) .div

/-- A statement diverges from `Ω` in `PL` under `prog` (`prog, Ω ⊢_pl s ⇝ ∞`)
    if it runs out of fuel for every step index `n`. -/
def Diverges (prog : Prog) (Ω : State) (s : Stmt) : Prop :=
  ∀ n, StepEvalStmt prog n Ω s .div

/-- Terminating step-indexed evaluations in `PL` are monotone in the step index `n`. -/
theorem StepEvalStmt.mono_done {prog : Prog} {n : Nat} {Ω Ω' : State} {s : Stmt} {r : Outcome}
    (h : StepEvalStmt prog n Ω s (.done r Ω')) {k : Nat} (hle : n ≤ k) :
    StepEvalStmt prog k Ω s (.done r Ω') := by
  generalize hres : StepResult.done r Ω' = res at h
  induction h generalizing k r Ω' with
  | zero => cases hres
  | skip _ Ω₀ =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .skip k' Ω₀
  | seqUnit heval₀ heval₁ ih₀ ih₁ =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .seqUnit (ih₀ (by omega) rfl) (ih₁ (by omega) hres)
  | seqPropagate hr heval₀ ih₀ =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .seqPropagate hr (ih₀ (by omega) rfl)
  | seqDiv => cases hres
  | ifTrue hcond heval ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .ifTrue hcond (ih (by omega) hres)
  | ifFalse hcond heval ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .ifFalse hcond (ih (by omega) hres)
  | matchSum hread hbranch heval ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .matchSum hread hbranch (ih (by omega) hres)
  | output hread =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .output hread
  | assign hrv hres' hwrite =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .assign hrv hres' hwrite
  | ret _ Ω₀ =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .ret k' Ω₀
  | panic _ Ω₀ =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .panic k' Ω₀
  | brk _ Ω₀ i =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .brk k' Ω₀ i
  | cont _ Ω₀ i =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .cont k' Ω₀ i
  | loopBreakInner heval ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopBreakInner (ih (by omega) rfl)
  | loopBreakOuter heval ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopBreakOuter (ih (by omega) rfl)
  | loopContinueInner heval₁ heval₂ ih₁ ih₂ =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopContinueInner (ih₁ (by omega) rfl) (ih₂ (by omega) hres)
  | loopContinueOuter heval ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopContinueOuter (ih (by omega) rfl)
  | loopPanic heval ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopPanic (ih (by omega) rfl)
  | loopReturn heval ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopReturn (ih (by omega) rfl)
  | loopDiv => cases hres
  | callRet hfd hargs hinit hbody hdrop hpop ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .callRet hfd hargs hinit (ih (by omega) rfl) hdrop hpop
  | callPanic hfd hargs hinit hbody ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .callPanic hfd hargs hinit (ih (by omega) rfl)
  | callDiv => cases hres

/-- **Determinism of `PL` statement evaluation**:
    For any step index `n`, initial `PL` state `Ω`, and statement `s`,
    if `prog, Ω ⊢_pl s ⇝^n res₁` and `prog, Ω ⊢_pl s ⇝^n res₂`, then `res₁ = res₂`. -/
theorem StepEvalStmt.deterministic {prog : Prog} {n : Nat} {Ω : State} {s : Stmt} {res₁ res₂ : StepResult}
    (h₁ : StepEvalStmt prog n Ω s res₁) (h₂ : StepEvalStmt prog n Ω s res₂) :
    res₁ = res₂ := by
  induction h₁ generalizing res₂ with
  | zero =>
    cases h₂
    rfl
  | skip =>
    cases h₂
    rfl
  | seqUnit heval₀ heval₁ ih₀ ih₁ =>
    cases h₂ with
    | seqUnit h₂₀ h₂₁ =>
      have heq := ih₀ h₂₀
      cases heq
      exact ih₁ h₂₁
    | seqPropagate hr h₂₀ =>
      have heq := ih₀ h₂₀
      cases heq
      exact False.elim (hr rfl)
    | seqDiv h₂₀ =>
      have heq := ih₀ h₂₀
      cases heq
  | seqPropagate hr heval₀ ih₀ =>
    cases h₂ with
    | seqUnit h₂₀ _ =>
      have heq := ih₀ h₂₀
      cases heq
      exact False.elim (hr rfl)
    | seqPropagate _ h₂₀ =>
      exact ih₀ h₂₀
    | seqDiv h₂₀ =>
      have heq := ih₀ h₂₀
      cases heq
  | seqDiv heval₀ ih₀ =>
    cases h₂ with
    | seqUnit h₂₀ _ =>
      have heq := ih₀ h₂₀
      cases heq
    | seqPropagate _ h₂₀ =>
      have heq := ih₀ h₂₀
      cases heq
    | seqDiv _ => rfl
  | ifTrue hcond₁ _ ih =>
    cases h₂ with
    | ifTrue hcond₂ h₂' =>
      obtain ⟨_, rfl⟩ := EvalOp.deterministic hcond₁ hcond₂
      exact ih h₂'
    | ifFalse hcond₂ _ =>
      obtain ⟨hval, _⟩ := EvalOp.deterministic hcond₁ hcond₂
      cases hval
  | ifFalse hcond₁ _ ih =>
    cases h₂ with
    | ifTrue hcond₂ _ =>
      obtain ⟨hval, _⟩ := EvalOp.deterministic hcond₁ hcond₂
      cases hval
    | ifFalse hcond₂ h₂' =>
      obtain ⟨_, rfl⟩ := EvalOp.deterministic hcond₁ hcond₂
      exact ih h₂'
  | matchSum hread₁ hbranch₁ _ ih =>
    cases h₂ with
    | matchSum hread₂ hbranch₂ h₂' =>
      have hv := ReadPlace.deterministic hread₁ hread₂
      subst hv
      have hs := MatchBranch.deterministic hbranch₁ hbranch₂
      subst hs
      exact ih h₂'
  | output _ =>
    cases h₂
    rfl
  | assign hrv₁ hres₁ hwrite₁ =>
    cases h₂ with
    | assign hrv₂ hres₂ hwrite₂ =>
      obtain ⟨rfl, rfl⟩ := EvalRval.deterministic hrv₁ hrv₂
      have haddr := ResolveAddr.deterministic hres₁ hres₂
      subst haddr
      have hw := Option.some.inj (hwrite₁.symm.trans hwrite₂)
      subst hw
      rfl
  | ret =>
    cases h₂
    rfl
  | panic =>
    cases h₂
    rfl
  | brk =>
    cases h₂
    rfl
  | cont =>
    cases h₂
    rfl
  | loopBreakInner _ ih =>
    cases h₂ with
    | loopBreakInner h₂' =>
      have heq := ih h₂'
      cases heq
      rfl
    | loopBreakOuter h₂' | loopContinueInner h₂' _ | loopContinueOuter h₂'
    | loopPanic h₂' | loopReturn h₂' | loopDiv h₂' =>
      have heq := ih h₂'
      cases heq
  | loopBreakOuter _ ih =>
    cases h₂ with
    | loopBreakOuter h₂' =>
      have heq := ih h₂'
      cases heq
      rfl
    | loopBreakInner h₂' | loopContinueInner h₂' _ | loopContinueOuter h₂'
    | loopPanic h₂' | loopReturn h₂' | loopDiv h₂' =>
      have heq := ih h₂'
      cases heq
  | loopContinueInner _ _ ih₁ ih₂ =>
    cases h₂ with
    | loopContinueInner h₂₁ h₂₂ =>
      have heq := ih₁ h₂₁
      cases heq
      exact ih₂ h₂₂
    | loopBreakInner h₂' | loopBreakOuter h₂' | loopContinueOuter h₂'
    | loopPanic h₂' | loopReturn h₂' | loopDiv h₂' =>
      have heq := ih₁ h₂'
      cases heq
  | loopContinueOuter _ ih =>
    cases h₂ with
    | loopContinueOuter h₂' =>
      have heq := ih h₂'
      cases heq
      rfl
    | loopBreakInner h₂' | loopBreakOuter h₂' | loopContinueInner h₂' _
    | loopPanic h₂' | loopReturn h₂' | loopDiv h₂' =>
      have heq := ih h₂'
      cases heq
  | loopPanic _ ih =>
    cases h₂ with
    | loopPanic h₂' =>
      exact ih h₂'
    | loopBreakInner h₂' | loopBreakOuter h₂' | loopContinueInner h₂' _
    | loopContinueOuter h₂' | loopReturn h₂' | loopDiv h₂' =>
      have heq := ih h₂'
      cases heq
  | loopReturn _ ih =>
    cases h₂ with
    | loopReturn h₂' =>
      exact ih h₂'
    | loopBreakInner h₂' | loopBreakOuter h₂' | loopContinueInner h₂' _
    | loopContinueOuter h₂' | loopPanic h₂' | loopDiv h₂' =>
      have heq := ih h₂'
      cases heq
  | loopDiv _ ih =>
    cases h₂ with
    | loopDiv _ => rfl
    | loopBreakInner h₂' | loopBreakOuter h₂' | loopContinueInner h₂' _
    | loopContinueOuter h₂' | loopPanic h₂' | loopReturn h₂' =>
      have heq := ih h₂'
      cases heq
  | callRet hfd₁ hargs₁ hinit₁ _ hdrop₁ hpop₁ ih =>
    cases h₂ with
    | callRet hfd₂ hargs₂ hinit₂ hbody₂ hdrop₂ hpop₂ =>
      have hfd := Option.some.inj (hfd₁.symm.trans hfd₂)
      subst hfd
      have hΩ₁ := PassArgs.deterministic hargs₁ hargs₂
      subst hΩ₁
      have hΩ₂ := InitVars.deterministic hinit₁ hinit₂
      subst hΩ₂
      have heq := ih hbody₂
      cases heq
      have hΩ₄ := DropVars.deterministic hdrop₁ hdrop₂
      subst hΩ₄
      have hΩ₅ := PopReturn.deterministic hpop₁ hpop₂
      subst hΩ₅
      rfl
    | callPanic hfd₂ hargs₂ hinit₂ hbody₂ | callDiv hfd₂ hargs₂ hinit₂ hbody₂ =>
      have hfd := Option.some.inj (hfd₁.symm.trans hfd₂)
      subst hfd
      have hΩ₁ := PassArgs.deterministic hargs₁ hargs₂
      subst hΩ₁
      have hΩ₂ := InitVars.deterministic hinit₁ hinit₂
      subst hΩ₂
      have heq := ih hbody₂
      cases heq
  | callPanic hfd₁ hargs₁ hinit₁ _ ih =>
    cases h₂ with
    | callPanic hfd₂ hargs₂ hinit₂ hbody₂ =>
      have hfd := Option.some.inj (hfd₁.symm.trans hfd₂)
      subst hfd
      have hΩ₁ := PassArgs.deterministic hargs₁ hargs₂
      subst hΩ₁
      have hΩ₂ := InitVars.deterministic hinit₁ hinit₂
      subst hΩ₂
      exact ih hbody₂
    | callRet hfd₂ hargs₂ hinit₂ hbody₂ _ _ | callDiv hfd₂ hargs₂ hinit₂ hbody₂ =>
      have hfd := Option.some.inj (hfd₁.symm.trans hfd₂)
      subst hfd
      have hΩ₁ := PassArgs.deterministic hargs₁ hargs₂
      subst hΩ₁
      have hΩ₂ := InitVars.deterministic hinit₁ hinit₂
      subst hΩ₂
      have heq := ih hbody₂
      cases heq
  | callDiv hfd₁ hargs₁ hinit₁ _ ih =>
    cases h₂ with
    | callDiv _ _ _ _ => rfl
    | callRet hfd₂ hargs₂ hinit₂ hbody₂ _ _ | callPanic hfd₂ hargs₂ hinit₂ hbody₂ =>
      have hfd := Option.some.inj (hfd₁.symm.trans hfd₂)
      subst hfd
      have hΩ₁ := PassArgs.deterministic hargs₁ hargs₂
      subst hΩ₁
      have hΩ₂ := InitVars.deterministic hinit₁ hinit₂
      subst hΩ₂
      have heq := ih hbody₂
      cases heq

end LeanDev.PL
