/-
  Port of the example programs from `src/main.rs` and ergonomics DSL from `src/llbc/ergonomics.rs`
  to Lean (`LeanDev.LLBC`), including formal step-indexed operational evaluation and reorganization proofs.
-/
import LeanDev.LLBC
import LeanDev.Simulations
import LeanDev.PL

namespace LeanDev.LLBC

/-! ## Computable Helpers for Finite States and Shared Loans -/

/-- Computable check whether loan `ℓ` appears anywhere in finite state `Ω`. -/
def State.containsLoanB (Ω : State) (ℓ : Loan) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω).any (fun kv => kv.2.containsLoan ℓ)

theorem State.freshLoan_of_containsLoanB_false {Ω : State} {ℓ : Loan}
    (h : State.containsLoanB Ω ℓ = Bool.false) : Ω.FreshLoan ℓ := by
  rintro ⟨id, v, hget, hcon⟩
  have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω :=
    (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω) (k := id) (v := v)).mpr hget
  have hany : State.containsLoanB Ω ℓ = Bool.true :=
    List.any_eq_true.mpr ⟨(id, v), hmem, hcon⟩
  rw [h] at hany
  contradiction

/-- Computable check whether `borrow^{s,r} ℓ` appears anywhere in finite state `Ω`. -/
def State.containsBorrowShrResB (Ω : State) (ℓ : Loan) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω).any (fun kv => kv.2.containsBorrowShrRes ℓ)

theorem State.not_containsBorrowShrRes_of_false {Ω : State} {ℓ : Loan}
    (h : State.containsBorrowShrResB Ω ℓ = Bool.false) : ¬ Ω.containsBorrowShrRes ℓ := by
  rintro ⟨id, v, hget, hcon⟩
  have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω :=
    (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω) (k := id) (v := v)).mpr hget
  have hany : State.containsBorrowShrResB Ω ℓ = Bool.true :=
    List.any_eq_true.mpr ⟨(id, v), hmem, hcon⟩
  rw [h] at hany
  contradiction

/-- Computable check whether state `Ω` is pure LLBC (`isLLBC`). -/
def State.isLLBCB (Ω : State) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω).all (fun kv => kv.2.isLLBC)

theorem State.isLLBC_of_isLLBCB_true {Ω : State} (h : State.isLLBCB Ω = Bool.true) : Ω.isLLBC := by
  intro id v hget
  have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω :=
    (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω) (k := id) (v := v)).mpr hget
  exact List.all_eq_true.mp h (id, v) hmem

/-- Computable check whether state `Ω` is pure HLPL (`isHLPL`). -/
def State.isHLPLB (Ω : State) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω).all (fun kv => kv.2.isHLPL)

theorem State.isHLPL_of_isHLPLB_true {Ω : State} (h : State.isHLPLB Ω = Bool.true) : Ω.isHLPL := by
  intro id v hget
  have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω :=
    (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω) (k := id) (v := v)).mpr hget
  exact List.all_eq_true.mp h (id, v) hmem

theorem SharedLoanStep.reuse (Ω : State) (ℓ : Loan) (v'' : Val) :
    SharedLoanStep Ω (.loanShr ℓ v'') (.loanShr ℓ v'') ℓ :=
  Or.inl ⟨v'', rfl, rfl⟩

theorem SharedLoanStep.fresh {Ω : State} {v : Val} {ℓ : Loan}
    (hnot : v.isLoanShr = Bool.false)
    (hfresh : State.containsLoanB Ω ℓ = Bool.false) :
    SharedLoanStep Ω v (.loanShr ℓ v) ℓ := by
  refine Or.inr ⟨fun ℓ₀ v'' heq => ?_, State.freshLoan_of_containsLoanB_false hfresh, rfl⟩
  subst heq
  simp [Val.isLoanShr] at hnot

/-! ## Pretty-Printing (`ToString`) Matching Rust's `Display` -/

instance : ToString Ident where
  toString
    | .var x => x
    | .unnamed i => s!"_{i}"

def Val.toStr : Val → String
  | .lit (.unit) => "()"
  | .lit (.bool Bool.true) => "true"
  | .lit (.bool Bool.false) => "false"
  | .lit (.int n) => toString n
  | .left v _ => s!"Left({v.toStr})"
  | .right v _ => s!"Right({v.toStr})"
  | .pair v₀ v₁ => s!"({v₀.toStr}, {v₁.toStr})"
  | .bot _ => "⊥"
  | .loanMut ℓ _ => s!"loan^m ℓ{ℓ}"
  | .borrowMut ℓ v => s!"borrow^m ℓ{ℓ} ({v.toStr})"
  | .loanShr ℓ v => s!"loan^s ℓ{ℓ} ({v.toStr})"
  | .borrowShr ℓ => s!"borrow^s ℓ{ℓ}"
  | .borrowRes ℓ => s!"borrow^r ℓ{ℓ}"
  | .loc ℓ v => s!"loc ℓ{ℓ} ({v.toStr})"
  | .ptr ℓ => s!"ptr ℓ{ℓ}"

instance : ToString Val where
  toString := Val.toStr

def State.toStr (Ω : State) : String :=
  let entries := (Iris.Std.FiniteMap.toList (M := StateF) Ω).filterMap fun (id, v) =>
    match id, v with
    | .unnamed _, .bot _ => none
    | _, _ => some s!"  {id} ↦ {v}\n"
  "State:\n" ++ String.join entries ++ "Stack: []"

instance : ToString State where
  toString := State.toStr

def Field.toStr : Field → String
  | .fst => "fst"
  | .snd => "snd"
  | .left => "left"
  | .right => "right"

instance : ToString Field where
  toString := Field.toStr

def Place.toStr : Place → String
  | .var x _ => x
  | .deref p => s!"*{p.toStr}"
  | .proj (.deref p) f => s!"(*{p.toStr}).{f}"
  | .proj p f => s!"{p.toStr}.{f}"

instance : ToString Place where
  toString := Place.toStr

def Lit.toStr : Lit → String
  | .bool Bool.true => "true"
  | .bool Bool.false => "false"
  | .int n => toString n
  | .unit => "()"

instance : ToString Lit where
  toString := Lit.toStr

def Operand.toStr : Operand → String
  | .move p => s!"move {p}"
  | .copy p => s!"copy {p}"
  | .lit l => toString l
  | .left op _ => s!"Left({op.toStr})"
  | .right op _ => s!"Right({op.toStr})"
  | .pair op₀ op₁ => s!"({op₀.toStr}, {op₁.toStr})"

instance : ToString Operand where
  toString := Operand.toStr

instance : ToString UnOp where
  toString
    | .neg => "-"
    | .not => "¬"

instance : ToString BinOp where
  toString
    | .add => "+"
    | .sub => "-"
    | .mul => "×"
    | .le => "≤"
    | .eq => "="

def Rval.toStr : Rval → String
  | .op o => toString o
  | .unop uop o => s!"{uop}{o}"
  | .binop bop o₀ o₁ => s!"{o₀} {bop} {o₁}"
  | .mutBorrow p => s!"&mut {p}"
  | .sharedBorrow p => s!"&{p}"
  | .reservedBorrow p => s!"&reserved {p}"
  | .rawPtr p => s!"&raw {p}"

instance : ToString Rval where
  toString := Rval.toStr

def Stmt.toStr (indent : String := "") : Stmt → String
  | .skip => s!"{indent}skip"
  | .seq .skip s₁ => s₁.toStr indent
  | .seq s₀ .skip => s₀.toStr indent
  | .seq s₀ s₁ => s!"{s₀.toStr indent};\n{s₁.toStr indent}"
  | .assign p rv => s!"{indent}{p} := {rv}"
  | .ite cond s₀ s₁ => s!"{indent}if {cond} then\n{s₀.toStr (indent ++ "  ")}\n{indent}else\n{s₁.toStr (indent ++ "  ")}"
  | .matchSum p s₀ s₁ => s!"{indent}match {p} with\n{indent}| Left =>\n{s₀.toStr (indent ++ "  ")}\n{indent}| Right =>\n{s₁.toStr (indent ++ "  ")}"
  | .output p => s!"{indent}output {p}"
  | .ret => s!"{indent}return"
  | .panic => s!"{indent}panic"
  | .loop s => s!"{indent}loop \{\n{s.toStr (indent ++ "  ")}\n{indent}}"
  | .brk i => s!"{indent}break {i}"
  | .cont i => s!"{indent}continue {i}"
  | .call dest fnName args => s!"{indent}{dest} := {fnName}({String.intercalate ", " (args.map toString)})"

instance : ToString Stmt where
  toString s := s.toStr ""

end LeanDev.LLBC

namespace LeanDev.PL

def Place.toStr : Place → String
  | .var x _ => x
  | .deref p => s!"*{p.toStr}"
  | .proj p off _ => s!"({p.toStr} + {off})"

instance : ToString Place where
  toString := Place.toStr

def Lit.toStr : Lit → String
  | .bool Bool.true => "true"
  | .bool Bool.false => "false"
  | .int n => toString n
  | .unit => "()"

instance : ToString Lit where
  toString := Lit.toStr

def Operand.toStr : Operand → String
  | .move p => s!"move {p}"
  | .copy p => s!"copy {p}"
  | .lit l => toString l
  | .left op _ => s!"Left({op.toStr})"
  | .right op _ => s!"Right({op.toStr})"
  | .pair op₀ op₁ => s!"({op₀.toStr}, {op₁.toStr})"

instance : ToString Operand where
  toString := Operand.toStr

instance : ToString UnOp where
  toString
    | .neg => "-"
    | .not => "¬"

instance : ToString BinOp where
  toString
    | .add => "+"
    | .sub => "-"
    | .mul => "×"
    | .le => "≤"
    | .eq => "="

def Rval.toStr : Rval → String
  | .op o => toString o
  | .unop uop o => s!"{uop}{o}"
  | .binop bop o₀ o₁ => s!"{o₀} {bop} {o₁}"
  | .rawPtr p => s!"&raw {p}"

instance : ToString Rval where
  toString := Rval.toStr

def Stmt.toStr (indent : String := "") : Stmt → String
  | .skip => s!"{indent}skip"
  | .seq .skip s₁ => s₁.toStr indent
  | .seq s₀ .skip => s₀.toStr indent
  | .seq s₀ s₁ => s!"{s₀.toStr indent};\n{s₁.toStr indent}"
  | .assign p rv => s!"{indent}{p} := {rv}"
  | .ite cond s₀ s₁ => s!"{indent}if {cond} then\n{s₀.toStr (indent ++ "  ")}\n{indent}else\n{s₁.toStr (indent ++ "  ")}"
  | .matchSum p s₀ s₁ => s!"{indent}match {p} with\n{indent}| Left =>\n{s₀.toStr (indent ++ "  ")}\n{indent}| Right =>\n{s₁.toStr (indent ++ "  ")}"
  | .output p => s!"{indent}output {p}"
  | .ret => s!"{indent}return"
  | .panic => s!"{indent}panic"
  | .loop s => s!"{indent}loop \{\n{s.toStr (indent ++ "  ")}\n{indent}}"
  | .brk i => s!"{indent}break {i}"
  | .cont i => s!"{indent}continue {i}"
  | .call dest fnName args => s!"{indent}{dest} := {fnName}({String.intercalate ", " (args.map toString)})"

instance : ToString Stmt where
  toString s := s.toStr ""

def Addr.toStr (a : Addr) : String := s!"({a.blockId}, {a.offset})"

instance : ToString Addr where
  toString := Addr.toStr

def Ty.toStr : Ty → String
  | .bool => "bool"
  | .int => "int"
  | .unit => "()"
  | .pair τ₀ τ₁ => s!"({τ₀.toStr} × {τ₁.toStr})"
  | .sum τ₀ τ₁ => s!"({τ₀.toStr} + {τ₁.toStr})"
  | .ptr τ => s!"*const {τ.toStr}"

instance : ToString Ty where
  toString := Ty.toStr

def Cell.toStr : Cell → String
  | .lit l => toString l
  | .tag Bool.false => "tag(Left)"
  | .tag Bool.true => "tag(Right)"
  | .ptr a => s!"ptr{a}"
  | .bot => "⊥"

instance : ToString Cell where
  toString := Cell.toStr

def State.toStr (Ω : State) : String :=
  let envEntries := (Iris.Std.FiniteMap.toList (M := EnvF) Ω.env).map fun (x, bi) =>
    s!"  {x} ↦ b{bi}\n"
  let memEntries := (Iris.Std.FiniteMap.toList (M := MemF) Ω.mem).map fun (bi, cells) =>
    s!"  b{bi} ↦ [{String.intercalate ", " (cells.map toString)}]\n"
  "Env:\n" ++ String.join envEntries ++ "Mem:\n" ++ String.join memEntries

instance : ToString State where
  toString := State.toStr

def Outcome.toStr : Outcome → String
  | .unit => "()"
  | .ret => "return"
  | .panic => "panic"
  | .brk i => s!"break {i}"
  | .cont i => s!"continue {i}"

instance : ToString Outcome where
  toString := Outcome.toStr

def FunDecl.toStr (d : FunDecl) : String :=
  let paramsStr := String.intercalate ", " (d.params.map fun (x, τ) => s!"{x} : {τ}")
  let localsStr := String.intercalate ", " (d.locals.map fun (x, τ) => s!"{x} : {τ}")
  s!"fn {d.name}({paramsStr}) locals({localsStr}) ({d.retVar} : {d.retTy}) \{\n{d.body.toStr "  "}\n}"

instance : ToString FunDecl where
  toString := FunDecl.toStr

end LeanDev.PL

namespace LeanDev.LLBC

/-! ## Ergonomics Module (Matching `src/llbc/ergonomics.rs`) -/

abbrev Place.field (pl : Place) (f : Field) : Place := .proj pl f
abbrev Place.assign_to (pl : Place) (rv : Rval) : Stmt := .assign pl rv
abbrev Place.moved (pl : Place) : Operand := .move pl
abbrev Place.copied (pl : Place) : Operand := .copy pl

/-- A variable identifier paired with its static `Ty`, coercing both to `Var` (for `Ident.var`)
    and to `Place` (`Place.var x.name x.ty`). -/
structure TypedVar where
  name : Var
  ty : Ty := .int
  deriving DecidableEq, Repr, Inhabited

namespace Ergonomics

inductive BorrowMode where
  | shr
  | twoPhase
  | mut
  deriving DecidableEq, Repr, Inhabited

abbrev Shr : BorrowMode := .shr
abbrev TwoPhase : BorrowMode := .twoPhase
abbrev Mut : BorrowMode := .mut

abbrev Fst : Field := .fst
abbrev Snd : Field := .snd
abbrev Left : Field := .left
abbrev Right : Field := .right

instance : Coe TypedVar Var where
  coe := TypedVar.name

instance : Coe TypedVar Place where
  coe x := Place.var x.name x.ty

instance : Coe Var Place where
  coe x := Place.var x .int

instance : Coe Operand Rval where
  coe := Rval.op

end Ergonomics

abbrev Place.borrowed (pl : Place) : Ergonomics.BorrowMode → Rval
  | .shr => .sharedBorrow pl
  | .twoPhase => .reservedBorrow pl
  | .mut => .mutBorrow pl

namespace TypedVar

abbrev toPlace (x : TypedVar) : Place := .var x.name x.ty
abbrev deref (x : TypedVar) : Place := .deref x.toPlace
abbrev field (x : TypedVar) (f : Field) : Place := .proj x.toPlace f
abbrev assign_to (x : TypedVar) (rv : Rval) : Stmt := .assign x.toPlace rv
abbrev moved (x : TypedVar) : Operand := .move x.toPlace
abbrev copied (x : TypedVar) : Operand := .copy x.toPlace
abbrev borrowed (x : TypedVar) (bm : Ergonomics.BorrowMode) : Rval := Place.borrowed x.toPlace bm

end TypedVar

end LeanDev.LLBC

namespace String
open LeanDev.LLBC

abbrev deref (x : Var) (τ : Ty := .int) : Place := .deref (.var x τ)
abbrev field (x : Var) (f : Field) (τ : Ty := .int) : Place := .proj (.var x τ) f
abbrev assign_to (x : Var) (rv : Rval) (τ : Ty := .int) : Stmt := .assign (.var x τ) rv
abbrev moved (x : Var) (τ : Ty := .int) : Operand := .move (.var x τ)
abbrev copied (x : Var) (τ : Ty := .int) : Operand := .copy (.var x τ)
abbrev borrowed (x : Var) (bm : Ergonomics.BorrowMode) (τ : Ty := .int) : Rval := Place.borrowed (.var x τ) bm

end String

namespace LeanDev.LLBC.Ergonomics

abbrev Var.of (s : String) (τ : Ty := .int) : TypedVar := ⟨s, τ⟩

abbrev seq (ss : List Stmt) : Stmt :=
  ss.foldl .seq .skip

abbrev skip : Stmt := .skip
abbrev ret : Stmt := .ret
abbrev panic : Stmt := .panic
abbrev break_n (i : Nat) : Stmt := .brk i
abbrev continue_n (i : Nat) : Stmt := .cont i
abbrev ifthen (cond : Operand) (then_ alt : Stmt) : Stmt := .ite cond then_ alt
abbrev matchon (cond : Place) (inl inr : Stmt) : Stmt := .matchSum cond inl inr
abbrev print (pl : Place) : Stmt := .output pl
abbrev looping (s : Stmt) : Stmt := .loop s

abbrev b (v : Bool) : Operand := .lit (.bool v)
abbrev i (n : Int) : Operand := .int n
abbrev u : Operand := .unit
abbrev l (o : Operand) (τ₁ : Ty := .unit) : Operand := .left o τ₁
abbrev r (o : Operand) (τ₀ : Ty := .unit) : Operand := .right o τ₀
abbrev p (o₁ o₂ : Operand) : Operand := .pair o₁ o₂

abbrev minus (me : Operand) : Rval := .unop .neg me
abbrev not (me : Operand) : Rval := .unop .not me

abbrev Operand.add (o₁ o₂ : Operand) : Rval := .binop .add o₁ o₂
abbrev Operand.sub (o₁ o₂ : Operand) : Rval := .binop .sub o₁ o₂
abbrev Operand.mul (o₁ o₂ : Operand) : Rval := .binop .mul o₁ o₂
abbrev Operand.eq (o₁ o₂ : Operand) : Rval := .binop .eq o₁ o₂
abbrev Operand.le (o₁ o₂ : Operand) : Rval := .binop .le o₁ o₂

end LeanDev.LLBC.Ergonomics

namespace LeanDev.LLBC
open Ergonomics

/-! ## Example 1: `example1` from `src/main.rs`
```rust
fn example1() {
    let X = Var::of("x");
    let PX = Var::of("px");
    state.env.insert(EnvVar::Var(X), Rec::new(Value::Bottom));
    state.env.insert(EnvVar::Var(PX), Rec::new(Value::Bottom));

    let mut stmt = seq([
        X.assign_to(i(0)),
        PX.assign_to(X.borrowed(BorrowMode::Mut)),
        PX.assign_to(PX.deref().borrowed(BorrowMode::Mut)),
        PX.deref().assign_to(i(42)),
        Statement::Reorg(Rec::new(Reorg::EndMut(OmegaHole { base: EnvVar::Var(PX), vh: vec![] }))),
        Statement::Reorg(Rec::new(Reorg::EndMut(OmegaHole { base: EnvVar::Var(X), vh: vec![] }))),
        print(X),
    ]);
}
```
-/
namespace Example1

def X : TypedVar := Var.of "x" .int
def PX : TypedVar := Var.of "px" (.refMut 0 .int)

def initState : State :=
  (State.empty.set (.var X) (.bot X.ty)).set (.var PX) (.bot PX.ty)

def s1 : State := (initState.set (.var X) (.int 0)).set (.unnamed 1) (.bot X.ty)
def s2 : State := ((s1.set (.var X) (.loanMut 0 X.ty)).set (.var PX) (.borrowMut 0 (.int 0))).set (.unnamed 2) (.bot PX.ty)
def s3 : State := (s2.set (.var PX) (.borrowMut 1 (.int 0))).set (.unnamed 3) (.borrowMut 0 (.loanMut 1 .int))
def s4 : State := (s3.set (.var PX) (.borrowMut 1 (.int 42))).set (.unnamed 4) (.int 0)
def s4_reorg1 : State := (s4.set (.var PX) .bot).set (.unnamed 3) (.borrowMut 0 (.int 42))
def finalState : State := (s4_reorg1.set (.unnamed 3) .bot).set (.var X) (.int 42)

def stmt : Stmt := seq [
  X.assign_to (i 0),
  PX.assign_to (X.borrowed Mut),
  PX.assign_to (PX.deref.borrowed Mut),
  PX.deref.assign_to (i 42),
  print X
]

theorem step1 : StepEvalStmt .llbc [] 1 initState (X.assign_to (i 0)) (.done .unit s1) :=
  .assign (.op (.const (.int 0))) (.base rfl) rfl rfl rfl rfl

theorem step2 : StepEvalStmt .llbc [] 1 s1 (PX.assign_to (X.borrowed Mut)) (.done .unit s2) :=
  .assign (.mutBorrow rfl (.base rfl) rfl rfl (State.freshLoan_of_containsLoanB_false rfl) rfl)
    (.base rfl) rfl rfl rfl rfl

theorem step3 : StepEvalStmt .llbc [] 1 s2 (PX.assign_to (PX.deref.borrowed Mut)) (.done .unit s3) :=
  .assign
    (.mutBorrow rfl (.derefMutBorrow (Or.inl rfl) (Or.inr rfl) (.sub (.base rfl)) rfl)
      rfl rfl (State.freshLoan_of_containsLoanB_false rfl) rfl)
    (.base rfl) rfl rfl rfl rfl

theorem step4 : StepEvalStmt .llbc [] 1 s3 (PX.deref.assign_to (i 42)) (.done .unit s4) :=
  .assign (.op (.const (.int 42)))
    (.derefMutBorrow (Or.inl rfl) (Or.inr rfl) (.sub (.base rfl)) rfl)
    rfl rfl rfl rfl

/-- Reorganizations:
    1. `EndMut` on `PX` (loan 1): transfers 42 back to `_3`, leaves `PX ↦ ⊥`.
    2. `EndMut` on `X` (loan 0): transfers 42 back to `X`, leaves `_3 ↦ ⊥`. -/
theorem reorgs : Reorg .llbc s4 finalState :=
  .seq
    (.endMutBorrow (h_loan := .step (.id (.unnamed 3)) .borrowMut) (h_borrow := .id (.var PX))
      (Or.inl rfl) rfl rfl rfl rfl rfl rfl)
    (.endMutBorrow (h_loan := .id (.var X)) (h_borrow := .id (.unnamed 3))
      (Or.inl rfl) rfl rfl rfl rfl rfl rfl)

theorem step5 : StepEvalStmt .llbc [] 1 s4 (print X) (.done .unit finalState) :=
  .reorg reorgs (.output (.mk (.base rfl) rfl) (.scalar (.int 42)))

theorem eval : StepEvalStmt .llbc [] 1 initState stmt (.done .unit finalState) :=
  .seqUnit (.seqUnit (.seqUnit (.seqUnit (.seqUnit (.skip 0 initState) step1) step2) step3) step4) step5

theorem eval_hlpl :
    ∃ Ω'_hlpl,
      Ω'_hlpl.isHLPL ∧ finalState.isLLBC ∧
      StepEvalStmt .hlpl (compileToHLPLProg []) 1 initState (compileToHLPLStmt stmt) (.done .unit Ω'_hlpl) ∧
      StateRel Ω'_hlpl finalState :=
  forward_simulation_llbc_to_hlpl
    (State.isHLPL_of_isHLPLB_true rfl)
    (State.isLLBC_of_isLLBCB_true rfl)
    (.refl initState)
    eval

end Example1

def example1 : IO Unit := do
  IO.println s!"Program:\n{Example1.stmt}\n"
  IO.println s!"Compiled:\n{PL.compileLLBCToPLStmt Example1.stmt}\n"
  IO.println s!"Before:\n{Example1.initState}"
  IO.println s!"After: Ok\n{Example1.finalState}\n"

#eval example1

/-! ## Example 2: `example_nested_bor_1` from `src/main.rs`
```rust
fn example_nested_bor_1() {
    let X = Var::of("x");
    let PX = Var::of("px");
    state.env.insert(EnvVar::Var(X), Rec::new(Value::Bottom));
    state.env.insert(EnvVar::Var(PX), Rec::new(Value::Bottom));

    let stmt = seq([
        X.assign_to(i(0)),
        PX.assign_to(X.borrowed(Shr)),
        PX.assign_to(PX.deref().borrowed(Shr)),
        Statement::Reorg(Rec::new(Reorg::EndSharedBorrowAt(OmegaHole { base: EnvVar::Var(PX), vh: vec![] }))),
        Statement::Reorg(Rec::new(Reorg::EndSharedBorrowAt(OmegaHole { base: EnvVar::Unnamed(3), vh: vec![] }))),
        Statement::Reorg(Rec::new(Reorg::EndSharedLoan(OmegaHole { base: EnvVar::Var(X), vh: vec![] }))),
        print(X)
    ]);
}
```
-/
namespace ExampleNestedBor1

def X : TypedVar := Var.of "x" .int
def PX : TypedVar := Var.of "px" (.ref 0 .int)

def initState : State :=
  (State.empty.set (.var X) (.bot X.ty)).set (.var PX) (.bot PX.ty)

def s1 : State := (initState.set (.var X) (.int 0)).set (.unnamed 1) (.bot X.ty)
def s2 : State := ((s1.set (.var X) (.loanShr 0 (.int 0))).set (.var PX) (.borrowShr 0)).set (.unnamed 2) (.bot PX.ty)
def s3 : State := (s2.set (.var PX) (.borrowShr 0)).set (.unnamed 3) (.borrowShr 0)
def s3_r1 : State := s3.set (.var PX) .bot
def s3_r2 : State := s3_r1.set (.unnamed 3) .bot
def finalState : State := s3_r2.set (.var X) (.int 0)

def stmt : Stmt := seq [
  X.assign_to (i 0),
  PX.assign_to (X.borrowed Shr),
  PX.assign_to (PX.deref.borrowed Shr),
  print X
]

theorem step1 : StepEvalStmt .llbc [] 1 initState (X.assign_to (i 0)) (.done .unit s1) :=
  .assign (.op (.const (.int 0))) (.base rfl) rfl rfl rfl rfl

theorem step2 : StepEvalStmt .llbc [] 1 s1 (PX.assign_to (X.borrowed Shr)) (.done .unit s2) :=
  .assign (.sharedBorrow rfl (.base rfl) rfl rfl (SharedLoanStep.fresh rfl rfl) rfl)
    (.base rfl) rfl rfl rfl rfl

theorem step3 : StepEvalStmt .llbc [] 1 s2 (PX.assign_to (PX.deref.borrowed Shr)) (.done .unit s3) :=
  .assign
    (.sharedBorrow rfl
      (.derefSharedBorrow (h_loan := .id (.var X)) (Or.inl rfl) (.sub (.base rfl)) rfl rfl)
      rfl rfl (SharedLoanStep.reuse s2 0 (.int 0)) rfl)
    (.base rfl) rfl rfl rfl rfl

/-- Reorganizations:
    1. `EndSharedBorrowAt` on `PX` (loan 0).
    2. `EndSharedBorrowAt` on `_3` (loan 0).
    3. `EndSharedLoan` on `X` (loan 0): dissolves the loan once all borrows have ended. -/
theorem reorgs : Reorg .llbc s3 finalState :=
  .seq
    (.endSharedReservedBorrow (h := .id (.var PX)) (h_loan := .id (.var X))
      (Or.inl rfl) rfl (Or.inl rfl) rfl rfl rfl)
    (.seq
      (.endSharedReservedBorrow (h := .id (.unnamed 3)) (h_loan := .id (.var X))
        (Or.inl rfl) rfl (Or.inl rfl) rfl rfl rfl)
      (.endSharedLoan (h := .id (.var X))
        (Or.inl rfl) rfl (State.not_containsBorrowShrRes_of_false rfl) (by intro h; cases h) rfl))

theorem step4 : StepEvalStmt .llbc [] 1 s3 (print X) (.done .unit finalState) :=
  .reorg reorgs (.output (.mk (.base rfl) rfl) (.scalar (.int 0)))

theorem eval : StepEvalStmt .llbc [] 1 initState stmt (.done .unit finalState) :=
  .seqUnit (.seqUnit (.seqUnit (.seqUnit (.skip 0 initState) step1) step2) step3) step4

theorem eval_hlpl :
    ∃ Ω'_hlpl,
      Ω'_hlpl.isHLPL ∧ finalState.isLLBC ∧
      StepEvalStmt .hlpl (compileToHLPLProg []) 1 initState (compileToHLPLStmt stmt) (.done .unit Ω'_hlpl) ∧
      StateRel Ω'_hlpl finalState :=
  forward_simulation_llbc_to_hlpl
    (State.isHLPL_of_isHLPLB_true rfl)
    (State.isLLBC_of_isLLBCB_true rfl)
    (.refl initState)
    eval

end ExampleNestedBor1

def example_nested_bor_1 : IO Unit := do
  IO.println s!"Program:\n{ExampleNestedBor1.stmt}\n"
  IO.println s!"Compiled:\n{PL.compileLLBCToPLStmt ExampleNestedBor1.stmt}\n"
  IO.println s!"Before:\n{ExampleNestedBor1.initState}"
  IO.println s!"After: Ok\n{ExampleNestedBor1.finalState}\n"

#eval example_nested_bor_1

/-! ## Example 3: `example_nested_bor_2` from `src/main.rs`
```rust
fn example_nested_bor_2() {
    let X = Var::of("x");
    let PX = Var::of("px");
    let PY = Var::of("py");
    state.env.insert(EnvVar::Var(X), Rec::new(Value::Bottom));
    state.env.insert(EnvVar::Var(PX), Rec::new(Value::Bottom));
    state.env.insert(EnvVar::Var(PY), Rec::new(Value::Bottom));

    let stmt = seq([
        X.assign_to(p(i(0), i(1))),
        PX.assign_to(X.borrowed(Shr)),
        PY.assign_to(PX.deref().field(Fst).borrowed(Shr)),
        Statement::Reorg(Rec::new(Reorg::EndSharedBorrowAt(OmegaHole { base: EnvVar::Var(PX), vh: vec![] }))),
        Statement::Reorg(Rec::new(Reorg::EndSharedBorrowAt(OmegaHole { base: EnvVar::Var(PY), vh: vec![] }))),
        Statement::Reorg(Rec::new(Reorg::EndSharedLoan(OmegaHole { base: EnvVar::Var(X), vh: vec![ValueHole::LoanShr, ValueHole::First] }))),
        Statement::Reorg(Rec::new(Reorg::EndSharedLoan(OmegaHole { base: EnvVar::Var(X), vh: vec![] }))),
        print(X)
    ]);
}
```
-/
namespace ExampleNestedBor2

def X : TypedVar := Var.of "x" (.pair .int .int)
def PX : TypedVar := Var.of "px" (.ref 0 (.pair .int .int))
def PY : TypedVar := Var.of "py" (.ref 0 .int)

def initState : State :=
  ((State.empty.set (.var X) (.bot X.ty)).set (.var PX) (.bot PX.ty)).set (.var PY) (.bot PY.ty)

def s1 : State := (initState.set (.var X) (.pair (.int 0) (.int 1))).set (.unnamed 1) (.bot X.ty)
def s2 : State := ((s1.set (.var X) (.loanShr 0 (.pair (.int 0) (.int 1)))).set (.var PX) (.borrowShr 0)).set (.unnamed 2) (.bot PX.ty)
def s3 : State := ((s2.set (.var X) (.loanShr 0 (.pair (.loanShr 1 (.int 0)) (.int 1)))).set (.var PY) (.borrowShr 1)).set (.unnamed 3) (.bot PY.ty)
def s3_r1 : State := s3.set (.var PX) .bot
def s3_r2 : State := s3_r1.set (.var PY) .bot
def s3_r3 : State := s3_r2.set (.var X) (.loanShr 0 (.pair (.int 0) (.int 1)))
def finalState : State := s3_r3.set (.var X) (.pair (.int 0) (.int 1))

def stmt : Stmt := seq [
  X.assign_to (p (i 0) (i 1)),
  PX.assign_to (X.borrowed Shr),
  PY.assign_to ((PX.deref.field Fst).borrowed Shr),
  print X
]

theorem step1 : StepEvalStmt .llbc [] 1 initState (X.assign_to (p (i 0) (i 1))) (.done .unit s1) :=
  .assign (.op (.pair (.const (.int 0)) (.const (.int 1)))) (.base rfl) rfl rfl rfl rfl

theorem step2 : StepEvalStmt .llbc [] 1 s1 (PX.assign_to (X.borrowed Shr)) (.done .unit s2) :=
  .assign (.sharedBorrow rfl (.base rfl) rfl rfl (SharedLoanStep.fresh rfl rfl) rfl)
    (.base rfl) rfl rfl rfl rfl

theorem step3 : StepEvalStmt .llbc [] 1 s2 (PY.assign_to ((PX.deref.field Fst).borrowed Shr)) (.done .unit s3) :=
  .assign
    (.sharedBorrow rfl
      (.projPairFst
        (.sharedLoan (Or.inl rfl)
          (.sub (.derefSharedBorrow (h_loan := .id (.var X)) (Or.inl rfl) (.sub (.base rfl)) rfl rfl))
          rfl)
        rfl)
      rfl rfl (SharedLoanStep.fresh rfl rfl) rfl)
    (.base rfl) rfl rfl rfl rfl

/-- Reorganizations:
    1. `EndSharedBorrowAt` on `PX` (loan 0).
    2. `EndSharedBorrowAt` on `PY` (loan 1).
    3. `EndSharedLoan` on `X.loanShr.fst` (loan 1).
    4. `EndSharedLoan` on `X` (loan 0). -/
theorem reorgs : Reorg .llbc s3 finalState :=
  .seq
    (.endSharedReservedBorrow (h := .id (.var PX)) (h_loan := .id (.var X))
      (Or.inl rfl) rfl (Or.inl rfl) rfl rfl rfl)
    (.seq
      (.endSharedReservedBorrow (h := .id (.var PY))
        (h_loan := .step (.step (.id (.var X)) .loanShr) .fst)
        (Or.inl rfl) rfl (Or.inl rfl) rfl rfl rfl)
      (.seq
        (.endSharedLoan (h := .step (.step (.id (.var X)) .loanShr) .fst)
          (Or.inl rfl) rfl (State.not_containsBorrowShrRes_of_false rfl) (by intro h; cases h) rfl)
        (.endSharedLoan (h := .id (.var X))
          (Or.inl rfl) rfl (State.not_containsBorrowShrRes_of_false rfl) (by intro h; cases h) rfl)))

theorem step4 : StepEvalStmt .llbc [] 1 s3 (print X) (.done .unit finalState) :=
  .reorg reorgs (.output (.mk (.base rfl) rfl) (.pair (.scalar (.int 0)) (.scalar (.int 1))))

theorem eval : StepEvalStmt .llbc [] 1 initState stmt (.done .unit finalState) :=
  .seqUnit (.seqUnit (.seqUnit (.seqUnit (.skip 0 initState) step1) step2) step3) step4

theorem eval_hlpl :
    ∃ Ω'_hlpl,
      Ω'_hlpl.isHLPL ∧ finalState.isLLBC ∧
      StepEvalStmt .hlpl (compileToHLPLProg []) 1 initState (compileToHLPLStmt stmt) (.done .unit Ω'_hlpl) ∧
      StateRel Ω'_hlpl finalState :=
  forward_simulation_llbc_to_hlpl
    (State.isHLPL_of_isHLPLB_true rfl)
    (State.isLLBC_of_isLLBCB_true rfl)
    (.refl initState)
    eval

end ExampleNestedBor2

def example_nested_bor_2 : IO Unit := do
  IO.println s!"Program:\n{ExampleNestedBor2.stmt}\n"
  IO.println s!"Compiled:\n{PL.compileLLBCToPLStmt ExampleNestedBor2.stmt}\n"
  IO.println s!"Before:\n{ExampleNestedBor2.initState}"
  IO.println s!"After: Ok\n{ExampleNestedBor2.finalState}\n"

#eval example_nested_bor_2

/-! ## Example 4: `example_self_ref_bor` from `src/main.rs`
```rust
fn example_self_ref_bor() {
    let Y: Var = Var::of("y");
    let YR: Var = Var::of("yr");
    let X: Var = Var::of("x");
    let XR = Var::of("xr");
    let X11R = Var::of("x11r");
    state.env.insert(EnvVar::Var(Y), Rec::new(Value::Bottom));
    state.env.insert(EnvVar::Var(YR), Rec::new(Value::Bottom));
    state.env.insert(EnvVar::Var(X), Rec::new(Value::Bottom));
    state.env.insert(EnvVar::Var(XR), Rec::new(Value::Bottom));
    state.env.insert(EnvVar::Var(X11R), Rec::new(Value::Bottom));

    let stmt = seq([
        // y = (0,0)
        Y.assign_to(p(i(0), i(0))),
        // yr = &y
        YR.assign_to(Y.borrowed(Shr)),
        // x = ((1,2),yr); // aka x = ((1,2),&y)
        X.assign_to(p(p(i(1), i(2)), YR.copied())),
        // x.1 = &x.0
        X.field(Snd).assign_to(X.field(Fst).borrowed(Shr)),
        // xr = &x
        XR.assign_to(X.borrowed(Shr)),
        // x11r = & (*(*xr).1).0
        X11R.assign_to(XR.deref().field(Snd).deref().field(Fst).borrowed(Shr)),
        // print *x11r (prints 1)
        print(X11R.deref())
    ]);
}
```
-/
namespace ExampleSelfRefBor

def Y : TypedVar := Var.of "y" (.pair .int .int)
def YR : TypedVar := Var.of "yr" (.ref 0 (.pair .int .int))
def X : TypedVar := Var.of "x" (.pair (.pair .int .int) (.ref 0 (.pair .int .int)))
def XR : TypedVar := Var.of "xr" (.ref 0 (.pair (.pair .int .int) (.ref 0 (.pair .int .int))))
def X11R : TypedVar := Var.of "x11r" (.ref 0 .int)

def initState : State :=
  ((((State.empty.set (.var Y) (.bot Y.ty)).set (.var YR) (.bot YR.ty)).set (.var X) (.bot X.ty)).set (.var XR) (.bot XR.ty)).set (.var X11R) (.bot X11R.ty)

def s1 : State := (initState.set (.var Y) (.pair (.int 0) (.int 0))).set (.unnamed 1) (.bot Y.ty)
def s2 : State := ((s1.set (.var Y) (.loanShr 5 (.pair (.int 0) (.int 0)))).set (.var YR) (.borrowShr 5)).set (.unnamed 2) (.bot YR.ty)
def s3 : State := (s2.set (.var X) (.pair (.pair (.int 1) (.int 2)) (.borrowShr 5))).set (.unnamed 3) (.bot X.ty)
def s4 : State := (s3.set (.var X) (.pair (.loanShr 6 (.pair (.int 1) (.int 2))) (.borrowShr 6))).set (.unnamed 4) (.borrowShr 5)
def s5 : State := ((s4.set (.var X) (.loanShr 7 (.pair (.loanShr 6 (.pair (.int 1) (.int 2))) (.borrowShr 6)))).set (.var XR) (.borrowShr 7)).set (.unnamed 5) (.bot XR.ty)
def finalState : State :=
  ((s5.set (.var X) (.loanShr 7 (.pair (.loanShr 6 (.pair (.loanShr 8 (.int 1)) (.int 2))) (.borrowShr 6)))).set (.var X11R) (.borrowShr 8)).set (.unnamed 6) (.bot X11R.ty)

def stmt : Stmt := seq [
  Y.assign_to (p (i 0) (i 0)),
  YR.assign_to (Y.borrowed Shr),
  X.assign_to (p (p (i 1) (i 2)) YR.copied),
  (X.field Snd).assign_to ((X.field Fst).borrowed Shr),
  XR.assign_to (X.borrowed Shr),
  X11R.assign_to ((((XR.deref.field Snd).deref).field Fst).borrowed Shr),
  print X11R.deref
]

theorem step1 : StepEvalStmt .llbc [] 1 initState (Y.assign_to (p (i 0) (i 0))) (.done .unit s1) :=
  .assign (.op (.pair (.const (.int 0)) (.const (.int 0)))) (.base rfl) rfl rfl rfl rfl

theorem step2 : StepEvalStmt .llbc [] 1 s1 (YR.assign_to (Y.borrowed Shr)) (.done .unit s2) :=
  .assign (.sharedBorrow rfl (.base rfl) rfl rfl (SharedLoanStep.fresh rfl rfl) rfl)
    (.base rfl) rfl rfl rfl rfl

theorem step3 : StepEvalStmt .llbc [] 1 s2 (X.assign_to (p (p (i 1) (i 2)) YR.copied)) (.done .unit s3) :=
  .assign
    (.op (.pair (.pair (.const (.int 1)) (.const (.int 2))) (.copy (.mk (.base rfl) rfl) (.sharedBorrow 5))))
    (.base rfl) rfl rfl rfl rfl

theorem step4 : StepEvalStmt .llbc [] 1 s3 ((X.field Snd).assign_to ((X.field Fst).borrowed Shr)) (.done .unit s4) :=
  .assign (Ω' := s3.set (.var X) (.pair (.loanShr 6 (.pair (.int 1) (.int 2))) (.borrowShr 5)))
    (.sharedBorrow rfl (.projPairFst (.sub (.base rfl)) rfl) rfl rfl (SharedLoanStep.fresh rfl rfl) rfl)
    (.projPairSnd (.sub (.base rfl)) rfl) rfl rfl rfl rfl

theorem step5 : StepEvalStmt .llbc [] 1 s4 (XR.assign_to (X.borrowed Shr)) (.done .unit s5) :=
  .assign (.sharedBorrow rfl (.base rfl) rfl rfl (SharedLoanStep.fresh rfl rfl) rfl)
    (.base rfl) rfl rfl rfl rfl

theorem step6 : StepEvalStmt .llbc [] 1 s5
    (X11R.assign_to ((((XR.deref.field Snd).deref).field Fst).borrowed Shr))
    (.done .unit finalState) :=
  .assign
    (.sharedBorrow rfl
      (.projPairFst
        (.sharedLoan (Or.inl rfl)
          (.sub
            (.derefSharedBorrow (h_loan := .step (.step (.id (.var X)) .loanShr) .fst) (Or.inl rfl)
              (.sub
                (.projPairSnd
                  (.sharedLoan (Or.inl rfl)
                    (.sub (.derefSharedBorrow (h_loan := .id (.var X)) (Or.inl rfl) (.sub (.base rfl)) rfl rfl))
                    rfl)
                  rfl))
              rfl rfl))
          rfl)
        rfl)
      rfl rfl (SharedLoanStep.fresh rfl rfl) rfl)
    (.base rfl) rfl rfl rfl rfl

theorem step7 : StepEvalStmt .llbc [] 1 finalState (print X11R.deref) (.done .unit finalState) :=
  .output
    (.mk
      (.derefSharedBorrow
        (h_loan := .step (.step (.step (.step (.id (.var X)) .loanShr) .fst) .loanShr) .fst)
        (Or.inl rfl) (.sub (.base rfl)) rfl rfl)
      rfl)
    (.sharedLoan (.scalar (.int 1)))

theorem eval : StepEvalStmt .llbc [] 1 initState stmt (.done .unit finalState) :=
  .seqUnit (.seqUnit (.seqUnit (.seqUnit (.seqUnit (.seqUnit (.seqUnit
    (.skip 0 initState) step1) step2) step3) step4) step5) step6) step7

theorem eval_hlpl :
    ∃ Ω'_hlpl,
      Ω'_hlpl.isHLPL ∧ finalState.isLLBC ∧
      StepEvalStmt .hlpl (compileToHLPLProg []) 1 initState (compileToHLPLStmt stmt) (.done .unit Ω'_hlpl) ∧
      StateRel Ω'_hlpl finalState :=
  forward_simulation_llbc_to_hlpl
    (State.isHLPL_of_isHLPLB_true rfl)
    (State.isLLBC_of_isLLBCB_true rfl)
    (.refl initState)
    eval

end ExampleSelfRefBor

def example_self_ref_bor : IO Unit := do
  IO.println s!"Program:\n{ExampleSelfRefBor.stmt}\n"
  IO.println s!"Compiled:\n{PL.compileLLBCToPLStmt ExampleSelfRefBor.stmt}\n"
  IO.println s!"Before:\n{ExampleSelfRefBor.initState}"
  IO.println s!"After: Ok\n{ExampleSelfRefBor.finalState}\n"

#eval example_self_ref_bor

end LeanDev.LLBC
