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
  /-- `PL-ReadAddr-Var`: `Ω.env x = bi` implies `⊢ &Ω(x) ⇒ (bi, 0)`. -/
  | base {x : Var} {bi : BlockId}
      (henv : Ω.getEnv? x = some bi) :
      ResolveAddr Ω (.var x) ⟨bi, 0⟩

  /-- `PL-ReadAddress-Proj`: `⊢ &Ω(p) ⇒ (bi, n)`
      implies `⊢ &Ω(p + off) ⇒ (bi, n + off)`. -/
  | proj {p : Place} {off : Offset} {addr : Addr}
      (hp : ResolveAddr Ω p addr) :
      ResolveAddr Ω (.proj p off) (addr.shift off)

  /-- `PL-ReadAddress-Deref`: `⊢ &Ω(p) ⇒ (bi, n)` and `Ω((bi, n) : 1) = [ptr addr']`
      implies `⊢ &Ω(*p) ⇒ addr'`. -/
  | deref {p : Place} {addr addr' : Addr}
      (hp : ResolveAddr Ω p addr)
      (hread : Ω.readSlice addr 1 = some [.ptr addr']) :
      ResolveAddr Ω (.deref p) addr'

/-- Computable address resolution `Ω.resolveAddr? p`. -/
def State.resolveAddr? (Ω : State) : Place → Option Addr
  | .var x => (Ω.getEnv? x).map (fun bi => ⟨bi, 0⟩)
  | .deref p =>
    match Ω.resolveAddr? p with
    | some addr =>
      match Ω.readSlice addr 1 with
      | some [.ptr addr'] => some addr'
      | _ => none
    | none => none
  | .proj p off => (Ω.resolveAddr? p).map (fun addr => addr.shift off)

theorem ResolveAddr.iff_resolveAddr? {Ω : State} {p : Place} {addr : Addr} :
    ResolveAddr Ω p addr ↔ Ω.resolveAddr? p = some addr := by
  constructor
  · intro h; induction h <;> simp_all [State.resolveAddr?]
  · induction p generalizing addr with
    | var x =>
      simp only [State.resolveAddr?, Option.map_eq_some_iff]
      rintro ⟨bi, henv, rfl⟩; exact .base henv
    | deref p ih =>
      intro h; simp only [State.resolveAddr?] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      cases h; exact .deref (ih ‹_›) ‹_›
    | proj p off ih =>
      simp only [State.resolveAddr?, Option.map_eq_some_iff]
      rintro ⟨addr₀, hres₀, rfl⟩; exact .proj (ih hres₀)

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
  | base henv => exact .base ((hle.env_eq _).trans henv)
  | proj _ ih => exact .proj ih
  | deref _ hread ih =>
    obtain ⟨v₁, hread₁, hv⟩ := State.le_readSlice hle hread
    rw [PLVal.le_singleton_of_ne_bot hv (by nofun)] at hread₁
    exact .deref ih hread₁

/-- Place read judgment `⊢ Ω(p : sz) ⇒ v⃗` (`PL-Read`, Figure 27 of arXiv:2404.02680):
    resolves `p` to `addr = (bi, n)` and reads `sz` cells starting at `addr`. -/
inductive ReadPlace (Ω : State) (p : Place) (sz : Nat) (v : PLVal) : Prop where
  | mk {addr : Addr}
      (hres : ResolveAddr Ω p addr)
      (hread : Ω.readSlice addr sz = some v) :
      ReadPlace Ω p sz v

/-- Computable place read `Ω.readPlace? p sz`. -/
def State.readPlace? (Ω : State) (p : Place) (sz : Nat) : Option PLVal :=
  (Ω.resolveAddr? p).bind (fun addr => Ω.readSlice addr sz)

theorem ReadPlace.iff_readPlace? {Ω : State} {p : Place} {sz : Nat} {v : PLVal} :
    ReadPlace Ω p sz v ↔ Ω.readPlace? p sz = some v := by
  simp only [State.readPlace?, Option.bind_eq_some_iff, ← ResolveAddr.iff_resolveAddr?]
  exact ⟨fun ⟨hres, hread⟩ => ⟨_, hres, hread⟩, fun ⟨_, hres, hread⟩ => ⟨hres, hread⟩⟩

/-- Reading a place in `PL` is deterministic. -/
theorem ReadPlace.deterministic {Ω : State} {p : Place} {sz : Nat} {v₁ v₂ : PLVal}
    (h₁ : ReadPlace Ω p sz v₁) (h₂ : ReadPlace Ω p sz v₂) :
    v₁ = v₂ := by
  rw [ReadPlace.iff_readPlace?] at h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

theorem ReadPlace.length_eq {Ω : State} {p : Place} {sz : Nat} {v : PLVal}
    (h : ReadPlace Ω p sz v) : v.length = sz := by
  rcases h with ⟨_, hread⟩
  simp only [State.readSlice] at hread
  cases hmem : Ω.getMem? _ <;> rw [hmem] at hread
  · cases hread
  · exact PLVal.getSlice_length hread

theorem ReadPlace.of_le {Ω₁ Ω₂ : State} {p : Place} {sz : Nat} {v₂ : PLVal}
    (hle : Ω₁.le Ω₂) (hread : ReadPlace Ω₂ p sz v₂) :
    ∃ v₁, ReadPlace Ω₁ p sz v₁ ∧ PLVal.le v₁ v₂ := by
  rcases hread with ⟨hres₂, hsl₂⟩
  obtain ⟨v₁, hsl₁, hv⟩ := State.le_readSlice hle hsl₂
  exact ⟨v₁, ⟨ResolveAddr.of_le hle hres₂, hsl₁⟩, hv⟩

theorem ReadPlace.head_one {Ω : State} {p : Place} {sz : Nat} {c : Cell} {rest : PLVal}
    (h : ReadPlace Ω p sz (c :: rest)) :
    ReadPlace Ω p 1 [c] := by
  rcases h with ⟨hres, hread⟩
  refine ⟨hres, ?_⟩
  simp only [State.readSlice] at hread ⊢
  cases hmem : Ω.getMem? _ <;> rw [hmem] at hread
  · cases hread
  · exact PLVal.getSlice_one_of_cons hread

/-! ## Operand and Rvalue Evaluation (Figure 29 of arXiv:2404.02680) -/

/-- Pad a sum branch payload `v` with trailing `.bot` cells to reach `max v.length otherSize`. -/
def sumPad (v : PLVal) (otherSize : Nat) : PLVal :=
  List.replicate (max v.length otherSize - v.length) .bot

@[simp]
theorem sumPad_length (v : PLVal) (otherSize : Nat) :
    (sumPad v otherSize).length = max v.length otherSize - v.length := by
  simp [sumPad]

/-- Operand evaluation `Ω ⊢ op ⇓ (v⃗, Ω')` in `PL` (Figure 29 of arXiv:2404.02680).
    Unlike `LLBC` and `HLPL`, operand reads leave `Ω` unchanged instead of overwriting with `⊥`. -/
inductive EvalOp : State → Operand → PLVal → State → Prop where
  /-- `PL-E-Copy`: read the slice of `sz` cells at `p`, leaving `Ω` unchanged. -/
  | copy {Ω : State} {p : Place} {sz : Nat} {v : PLVal}
      (hread : ReadPlace Ω p sz v) :
      EvalOp Ω (.copy p sz) v Ω

  /-- `E-Const`: literal constant operand evaluates to a single-cell literal `[.lit l]`. -/
  | const {Ω : State} (l : Lit) :
      EvalOp Ω (.lit l) [.lit l] Ω

  /-- `PL-E-Constructor-Left`: `Left op` prepends tag `false` (`0`) and pads with `.bot` to match `sz₁`. -/
  | sumLeft {Ω Ω' : State} {op : Operand} {sz₁ : Nat} {v : PLVal}
      (heval : EvalOp Ω op v Ω') :
      EvalOp Ω (.left op sz₁) (.false :: (v ++ sumPad v sz₁)) Ω'

  /-- `PL-E-Constructor-Right`: `Right op` prepends tag `true` (`1`) and pads with `.bot` to match `sz₀`. -/
  | sumRight {Ω Ω' : State} {op : Operand} {sz₀ : Nat} {v : PLVal}
      (heval : EvalOp Ω op v Ω') :
      EvalOp Ω (.right op sz₀) (.true :: (v ++ sumPad v sz₀)) Ω'

  /-- `PL-E-Constructor-Pair`: `(op₀, op₁)` concatenates cell arrays `v₀ ++ v₁`. -/
  | pair {Ω₀ Ω₁ Ω₂ : State} {op₀ op₁ : Operand} {v₀ v₁ : PLVal}
      (heval₀ : EvalOp Ω₀ op₀ v₀ Ω₁)
      (heval₁ : EvalOp Ω₁ op₁ v₁ Ω₂) :
      EvalOp Ω₀ (.pair op₀ op₁) (v₀ ++ v₁) Ω₂

/-- Operand evaluation in `PL` never modifies the state `Ω`. -/
theorem EvalOp.state_eq {Ω Ω' : State} {op : Operand} {v : PLVal}
    (h : EvalOp Ω op v Ω') : Ω' = Ω := by
  induction h with
  | copy _ | const _ => rfl
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ ih₀ ih₁ => exact ih₁.trans ih₀

/-- Operand evaluation in `PL` is deterministic. -/
theorem EvalOp.deterministic {Ω Ω₁ Ω₂ : State} {op : Operand} {v₁ v₂ : PLVal}
    (h₁ : EvalOp Ω op v₁ Ω₁) (h₂ : EvalOp Ω op v₂ Ω₂) :
    v₁ = v₂ ∧ Ω₁ = Ω₂ := by
  induction h₁ generalizing v₂ Ω₂ with
  | copy h₁ =>
    cases h₂; exact ⟨ReadPlace.deterministic h₁ ‹_›, rfl⟩
  | const _ => cases h₂; exact ⟨rfl, rfl⟩
  | sumLeft _ ih | sumRight _ ih =>
    cases h₂; obtain ⟨rfl, rfl⟩ := ih ‹_›; exact ⟨rfl, rfl⟩
  | pair _ _ ih₀ ih₁ =>
    cases h₂
    rename_i h₂₀ h₂₁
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

  /-- `E-UnOp-Not`: `¬op` with C-like truthiness (`0 ↦ 1`, `n ≠ 0 ↦ 0`). -/
  | unOpNot {Ω Ω' : State} {o : Operand} {n : Int}
      (heval : EvalOp Ω o (.int n) Ω') :
      EvalRval Ω (.unop .not o) (.int (if n = 0 then 1 else 0)) Ω'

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

  /-- `E-BinOp-Cmp` (`≤`): `op₀ ≤ op₁` (`1` if `n₀ ≤ n₁`, `0` otherwise). -/
  | binOpLe {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOp Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOp Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRval Ω₀ (.binop .le o₀ o₁) (.int (if n₀ ≤ n₁ then 1 else 0)) Ω₂

  /-- `E-BinOp-Cmp` (`=`): `op₀ = op₁` (`1` if `n₀ = n₁`, `0` otherwise). -/
  | binOpEq {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOp Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOp Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRval Ω₀ (.binop .eq o₀ o₁) (.int (if n₀ = n₁ then 1 else 0)) Ω₂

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
  | op heval₁ => cases h₂; exact EvalOp.deterministic heval₁ ‹_›
  | pointer hres₁ =>
    cases h₂; rw [ResolveAddr.deterministic hres₁ ‹_›]; exact ⟨rfl, rfl⟩
  | unOpNeg h₁ | unOpNot h₁ =>
    cases h₂
    obtain ⟨hval, rfl⟩ := EvalOp.deterministic h₁ ‹_›
    cases hval; exact ⟨rfl, rfl⟩
  | binOpAdd h₁₀ h₁₁ | binOpSub h₁₀ h₁₁ | binOpMul h₁₀ h₁₁ | binOpLe h₁₀ h₁₁ | binOpEq h₁₀ h₁₁ =>
    cases h₂
    rename_i h₂₀ h₂₁
    obtain ⟨hval₀, rfl⟩ := EvalOp.deterministic h₁₀ h₂₀
    obtain ⟨hval₁, rfl⟩ := EvalOp.deterministic h₁₁ h₂₁
    cases hval₀; cases hval₁; exact ⟨rfl, rfl⟩

/-! ## Step-Indexed Statement Evaluation in `PL` (Figure 30 of arXiv:2404.02680) -/


/-- Allocate fresh blocks of size `sz` initialized to `.bot` for callee frame variables (`PL-E-PushStack`). -/
inductive InitVars : State → List (Var × Nat) → State → Prop where
  | nil (Ω : State) :
      InitVars Ω [] Ω
  | cons {Ω Ω' : State} {x : Var} {sz : Nat} {xs : List (Var × Nat)}
      (hfresh : Ω.getEnv? x = none)
      (hrest : InitVars (Ω.allocVar x (List.replicate sz .bot)) xs Ω') :
      InitVars Ω ((x, sz) :: xs) Ω'

theorem InitVars.deterministic {Ω Ω₁ Ω₂ : State} {xs : List (Var × Nat)}
    (h₁ : InitVars Ω xs Ω₁) (h₂ : InitVars Ω xs Ω₂) :
    Ω₁ = Ω₂ := by
  induction h₁ generalizing Ω₂ <;> cases h₂
  case nil.nil => rfl
  case cons.cons ih _ hrest₂ => exact ih hrest₂

/-- Evaluate call arguments left-to-right and allocate fresh parameter blocks (`PL-E-Call` / `PL-E-PushStack`). -/
inductive PassArgs : State → List Var → List Operand → State → Prop where
  | nil (Ω : State) :
      PassArgs Ω [] [] Ω
  | cons {Ω₀ Ω₁ Ω₂ : State} {x : Var} {xs : List Var} {op : Operand} {ops : List Operand} {v : PLVal}
      (hop : EvalOp Ω₀ op v Ω₁)
      (hfresh : Ω₁.getEnv? x = none)
      (hrest : PassArgs (Ω₁.allocVar x v) xs ops Ω₂) :
      PassArgs Ω₀ (x :: xs) (op :: ops) Ω₂

theorem PassArgs.deterministic {Ω Ω₁ Ω₂ : State} {xs : List Var} {ops : List Operand}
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
inductive DropVars : State → List Var → State → Prop where
  | nil (Ω : State) :
      DropVars Ω [] Ω
  | cons {Ω₀ Ω₁ : State} {x : Var} {xs : List Var} {bi : BlockId} {v_p : PLVal}
      (henv : Ω₀.getEnv? x = some bi)
      (hmem : Ω₀.getMem? bi = some v_p)
      (hrest : DropVars (Ω₀.deallocVar x bi) xs Ω₁) :
      DropVars Ω₀ (x :: xs) Ω₁

theorem DropVars.deterministic {Ω Ω₁ Ω₂ : State} {xs : List Var}
    (h₁ : DropVars Ω xs Ω₁) (h₂ : DropVars Ω xs Ω₂) :
    Ω₁ = Ω₂ := by
  induction h₁ generalizing Ω₂ with
  | nil => cases h₂; rfl
  | cons henv₁ _ _ ih =>
    cases h₂ with
    | cons henv₂ _ hrest₂ =>
      cases Option.some.inj (henv₁.symm.trans henv₂)
      exact ih hrest₂

/-- Read return value `v_ret` from `retVar` with size `retSz`, deallocate `retVar` and its block `bi_ret`,
    and write `v_ret` to `dest` (`PL-E-PopStack` + `PL-E-Call`, Figure 30). -/
inductive PopReturn : State → Var → Nat → Place → State → Prop where
  | mk {Ω₀ Ω₁ Ω₂ : State} {retVar : Var} {retSz : Nat} {dest : Place} {bi_ret : BlockId} {addr : Addr} {v_ret : PLVal}
      (hcopy : EvalOp Ω₀ (.copy (.var retVar) retSz) v_ret Ω₁)
      (henv : Ω₁.getEnv? retVar = some bi_ret)
      (hres : ResolveAddr (Ω₁.deallocVar retVar bi_ret) dest addr)
      (hwrite : (Ω₁.deallocVar retVar bi_ret).writeSlice addr v_ret = some Ω₂) :
      PopReturn Ω₀ retVar retSz dest Ω₂

theorem PopReturn.deterministic {Ω Ω₁ Ω₂ : State} {retVar : Var} {retSz : Nat} {dest : Place}
    (h₁ : PopReturn Ω retVar retSz dest Ω₁) (h₂ : PopReturn Ω retVar retSz dest Ω₂) :
    Ω₁ = Ω₂ := by
  rcases h₁ with ⟨hcopy₁, henv₁, hres₁, hwrite₁⟩
  rcases h₂ with ⟨hcopy₂, henv₂, hres₂, hwrite₂⟩
  obtain ⟨rfl, rfl⟩ := EvalOp.deterministic hcopy₁ hcopy₂
  cases Option.some.inj (henv₁.symm.trans henv₂)
  cases ResolveAddr.deterministic hres₁ hres₂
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

  /-- `PL-E-IfThenElse-T`: `if op then s₀ else s₁` takes `s₀` when `op` evaluates to non-zero integer `v ≠ 0`. -/
  | ifTrue {n : Nat} {Ω Ω' : State} {op : Operand} {v : Int} {s₀ s₁ : Stmt} {res : StepResult}
      (hcond : EvalOp Ω op (.int v) Ω')
      (htrue : v ≠ 0)
      (heval : StepEvalStmt prog (n + 1) Ω' s₀ res) :
      StepEvalStmt prog (n + 1) Ω (.ite op s₀ s₁) res

  /-- `PL-E-IfThenElse-F`: `if op then s₀ else s₁` takes `s₁` when `op` evaluates to `0`. -/
  | ifFalse {n : Nat} {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {res : StepResult}
      (hcond : EvalOp Ω op (.int 0) Ω')
      (heval : StepEvalStmt prog (n + 1) Ω' s₁ res) :
      StepEvalStmt prog (n + 1) Ω (.ite op s₀ s₁) res

  /-- `E-Step-Output`. -/
  | output {n : Nat} {Ω : State} {p : Place} {sz : Nat} {v : PLVal}
      (hread : ReadPlace Ω p sz v) :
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
      (hinit : InitVars Ω₁ (((fd.shiftVars Ω₀.freshVarShift).retVar, (fd.shiftVars Ω₀.freshVarShift).retSz) ::
        (fd.shiftVars Ω₀.freshVarShift).locals) Ω₂)
      (hbody : StepEvalStmt prog n Ω₂ (fd.shiftVars Ω₀.freshVarShift).body (.done .ret Ω₃))
      (hdrop : DropVars Ω₃ ((fd.shiftVars Ω₀.freshVarShift).params ++ (fd.shiftVars Ω₀.freshVarShift).locals.map Prod.fst) Ω₄)
      (hpop : PopReturn Ω₄ (fd.shiftVars Ω₀.freshVarShift).retVar (fd.shiftVars Ω₀.freshVarShift).retSz dest Ω₅) :
      StepEvalStmt prog (n + 1) Ω₀ (.call dest fnName args) (.done .unit Ω₅)

  /-- `PL-E-Call` (panic case): callee body (with variables α-renamed by `Ω₀.freshVarShift`) panics at step index `n`. -/
  | callPanic {n : Nat} {Ω₀ Ω₁ Ω₂ Ω₃ : State}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      (hfd : prog.findFun? fnName = some fd)
      (hargs : PassArgs Ω₀ (fd.shiftVars Ω₀.freshVarShift).params args Ω₁)
      (hinit : InitVars Ω₁ (((fd.shiftVars Ω₀.freshVarShift).retVar, (fd.shiftVars Ω₀.freshVarShift).retSz) ::
        (fd.shiftVars Ω₀.freshVarShift).locals) Ω₂)
      (hbody : StepEvalStmt prog n Ω₂ (fd.shiftVars Ω₀.freshVarShift).body (.done .panic Ω₃)) :
      StepEvalStmt prog (n + 1) Ω₀ (.call dest fnName args) (.done .panic Ω₃)

  /-- `PL-E-Call` (divergence case): callee body (with variables α-renamed by `Ω₀.freshVarShift`) runs out of fuel at step index `n`. -/
  | callDiv {n : Nat} {Ω₀ Ω₁ Ω₂ : State}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      (hfd : prog.findFun? fnName = some fd)
      (hargs : PassArgs Ω₀ (fd.shiftVars Ω₀.freshVarShift).params args Ω₁)
      (hinit : InitVars Ω₁ (((fd.shiftVars Ω₀.freshVarShift).retVar, (fd.shiftVars Ω₀.freshVarShift).retSz) ::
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
  induction h generalizing k r Ω' <;>
    (try cases hres) <;>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  case skip => exact .skip k' _
  case seqUnit =>
    rename_i ih₀ _ ih₁; exact .seqUnit (ih₀ (by omega) rfl) (ih₁ (by omega) rfl)
  case seqPropagate hr _ ih₀ => exact .seqPropagate hr (ih₀ (by omega) rfl)
  case ifTrue hcond htrue _ ih => exact .ifTrue hcond (htrue := htrue) (ih (by omega) rfl)
  case ifFalse hcond _ ih => exact .ifFalse hcond (ih (by omega) rfl)
  case output hread => exact .output hread
  case assign hrv hres' hwrite => exact .assign hrv hres' hwrite
  case ret => exact .ret k' _
  case panic => exact .panic k' _
  case brk _ i => exact .brk k' _ i
  case cont _ i => exact .cont k' _ i
  case loopBreakInner _ ih => exact .loopBreakInner (ih (by omega) rfl)
  case loopBreakOuter _ ih => exact .loopBreakOuter (ih (by omega) rfl)
  case loopContinueInner =>
    rename_i ih₁ _ ih₂; exact .loopContinueInner (ih₁ (by omega) rfl) (ih₂ (by omega) rfl)
  case loopContinueOuter _ ih => exact .loopContinueOuter (ih (by omega) rfl)
  case loopPanic _ ih => exact .loopPanic (ih (by omega) rfl)
  case loopReturn _ ih => exact .loopReturn (ih (by omega) rfl)
  case callRet hfd hargs hinit _ hdrop hpop ih =>
    exact .callRet hfd hargs hinit (ih (by omega) rfl) hdrop hpop
  case callPanic hfd hargs hinit _ ih =>
    exact .callPanic hfd hargs hinit (ih (by omega) rfl)

/-- Non-diverging step-indexed evaluations in `PL` (all results `res ≠ .div`, covering
    outcomes `.unit`, `.ret`, `.panic`, `.brk i`, and `.cont i`) are upwards monotone in `n`. -/
theorem StepEvalStmt.mono_of_ne_div {prog : Prog} {n : Nat} {Ω : State} {s : Stmt} {res : StepResult}
    (h : StepEvalStmt prog n Ω s res) (hne : res ≠ .div) {k : Nat} (hle : n ≤ k) :
    StepEvalStmt prog k Ω s res := by
  cases res with
  | div => exact False.elim (hne rfl)
  | done r Ω' => exact h.mono_done hle

private theorem call_frame_det {prog : Prog} {Ω₀ Ω₁ Ω₂ Ω₁' Ω₂' : State}
    {fnName : FunName} {args : List Operand} {fd fd' : FunDecl}
    (hfd₁ : prog.findFun? fnName = some fd)
    (hfd₂ : prog.findFun? fnName = some fd')
    (hargs₁ : PassArgs Ω₀ (fd.shiftVars Ω₀.freshVarShift).params args Ω₁)
    (hargs₂ : PassArgs Ω₀ (fd'.shiftVars Ω₀.freshVarShift).params args Ω₁')
    (hinit₁ : InitVars Ω₁ (((fd.shiftVars Ω₀.freshVarShift).retVar, (fd.shiftVars Ω₀.freshVarShift).retSz) ::
      (fd.shiftVars Ω₀.freshVarShift).locals) Ω₂)
    (hinit₂ : InitVars Ω₁' (((fd'.shiftVars Ω₀.freshVarShift).retVar, (fd'.shiftVars Ω₀.freshVarShift).retSz) ::
      (fd'.shiftVars Ω₀.freshVarShift).locals) Ω₂') :
    fd = fd' ∧ Ω₁ = Ω₁' ∧ Ω₂ = Ω₂' := by
  cases Option.some.inj (hfd₁.symm.trans hfd₂)
  cases PassArgs.deterministic hargs₁ hargs₂
  cases InitVars.deterministic hinit₁ hinit₂
  exact ⟨rfl, rfl, rfl⟩

/-- **Determinism of `PL` statement evaluation**:
    For any step index `n`, initial `PL` state `Ω`, and statement `s`,
    if `prog, Ω ⊢_pl s ⇝^n res₁` and `prog, Ω ⊢_pl s ⇝^n res₂`, then `res₁ = res₂`. -/
theorem StepEvalStmt.deterministic {prog : Prog} {n : Nat} {Ω : State} {s : Stmt} {res₁ res₂ : StepResult}
    (h₁ : StepEvalStmt prog n Ω s res₁) (h₂ : StepEvalStmt prog n Ω s res₂) :
    res₁ = res₂ := by
  induction h₁ generalizing res₂ with
  | zero | skip | output _ | ret | panic | brk | cont =>
    cases h₂; rfl
  | seqUnit _ _ ih₀ ih₁ =>
    cases h₂ with
    | seqUnit h₂₀ h₂₁ => cases ih₀ h₂₀; exact ih₁ h₂₁
    | seqPropagate hr h₂₀ => cases ih₀ h₂₀; exact False.elim (hr rfl)
    | seqDiv h₂₀ => cases ih₀ h₂₀
  | seqPropagate hr _ ih₀ =>
    cases h₂ with
    | seqUnit h₂₀ _ => cases ih₀ h₂₀; exact False.elim (hr rfl)
    | seqPropagate _ h₂₀ => exact ih₀ h₂₀
    | seqDiv h₂₀ => cases ih₀ h₂₀
  | seqDiv _ ih₀ =>
    cases h₂ with
    | seqDiv _ => rfl
    | seqUnit h₂₀ _ | seqPropagate _ h₂₀ => cases ih₀ h₂₀
  | ifTrue hcond₁ htrue₁ _ ih =>
    cases h₂ with
    | ifTrue hcond₂ _ h₂' =>
      obtain ⟨_, rfl⟩ := EvalOp.deterministic hcond₁ hcond₂
      exact ih h₂'
    | ifFalse hcond₂ _ =>
      obtain ⟨hval, _⟩ := EvalOp.deterministic hcond₁ hcond₂
      cases hval; exact False.elim (htrue₁ rfl)
  | ifFalse hcond₁ _ ih =>
    cases h₂ with
    | ifTrue hcond₂ htrue₂ _ =>
      obtain ⟨hval, _⟩ := EvalOp.deterministic hcond₁ hcond₂
      cases hval; exact False.elim (htrue₂ rfl)
    | ifFalse hcond₂ h₂' =>
      obtain ⟨_, rfl⟩ := EvalOp.deterministic hcond₁ hcond₂
      exact ih h₂'
  | assign hrv₁ hres₁ hwrite₁ =>
    cases h₂ with
    | assign hrv₂ hres₂ hwrite₂ =>
      obtain ⟨rfl, rfl⟩ := EvalRval.deterministic hrv₁ hrv₂
      cases ResolveAddr.deterministic hres₁ hres₂
      cases Option.some.inj (hwrite₁.symm.trans hwrite₂)
      rfl
  | loopContinueInner _ _ ih₁ ih₂ =>
    cases h₂ with
    | loopContinueInner h₂₁ h₂₂ => cases ih₁ h₂₁; exact ih₂ h₂₂
    | loopBreakInner h₂' | loopBreakOuter h₂' | loopContinueOuter h₂'
    | loopPanic h₂' | loopReturn h₂' | loopDiv h₂' => cases ih₁ h₂'
  | loopBreakInner _ ih | loopBreakOuter _ ih | loopContinueOuter _ ih
  | loopPanic _ ih | loopReturn _ ih | loopDiv _ ih =>
    cases h₂ with
    | loopBreakInner h₂' | loopBreakOuter h₂' | loopContinueInner h₂' _
    | loopContinueOuter h₂' | loopPanic h₂' | loopReturn h₂' | loopDiv h₂' =>
      cases ih h₂' <;> rfl
  | callRet hfd₁ hargs₁ hinit₁ _ hdrop₁ hpop₁ ih =>
    cases h₂ with
    | callRet hfd₂ hargs₂ hinit₂ hbody₂ hdrop₂ hpop₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := call_frame_det hfd₁ hfd₂ hargs₁ hargs₂ hinit₁ hinit₂
      cases ih hbody₂
      cases DropVars.deterministic hdrop₁ hdrop₂
      cases PopReturn.deterministic hpop₁ hpop₂
      rfl
    | callPanic hfd₂ hargs₂ hinit₂ hbody₂ | callDiv hfd₂ hargs₂ hinit₂ hbody₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := call_frame_det hfd₁ hfd₂ hargs₁ hargs₂ hinit₁ hinit₂
      cases ih hbody₂
  | callPanic hfd₁ hargs₁ hinit₁ _ ih | callDiv hfd₁ hargs₁ hinit₁ _ ih =>
    cases h₂ with
    | callRet hfd₂ hargs₂ hinit₂ hbody₂ _ _ | callPanic hfd₂ hargs₂ hinit₂ hbody₂
    | callDiv hfd₂ hargs₂ hinit₂ hbody₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := call_frame_det hfd₁ hfd₂ hargs₁ hargs₂ hinit₁ hinit₂
      cases ih hbody₂ <;> rfl

end LeanDev.PL
