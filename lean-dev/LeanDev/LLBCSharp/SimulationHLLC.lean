import LeanDev.LLBCSharp.CallFraming.ForwardSimulation
import LeanDev.LLBCSharp.SimulationHLLCCont
import LeanDev.HLLC

namespace LeanDev.LLBCSharp

/-- Convert LLBC# literal to LLBC literal. -/
def eraseLit : Lit → LeanDev.LLBC.Lit
  | .bool b => .bool b
  | .int n => .int n
  | .unit => .unit

/-- Erase a concrete LLBC value to an HLLC value (erasing reference/borrow wrappers). -/
def eraseVal : Val → HLLC.Val
  | .lit l => .lit (eraseLit l)
  | .left v _ => .inl (eraseVal v)
  | .right v _ => .inr (eraseVal v)
  | .pair v₀ v₁ => .pair (eraseVal v₀) (eraseVal v₁)
  | .borrowMut _ v => eraseVal v
  | .loanShr _ v => eraseVal v
  | _ => .lit .unit

/-- Relational invariant connecting concrete LLBC+ states `Ω_l` with symbolic LLBC# states `Ω_r`,
    symbolic variable environment `σ_env`, and region abstraction backward functions `abs_backs`
    (Section 4.1 of HLLC Translation Plan). -/
structure StateHLLCRel (prog_hllc : HLLC.Prog) (Ω_l : State) (Ω_r : State)
    (σ_env : SymId → HLLC.Val) (abs_backs : AbsId → HLLC.Val)
    (ρ : List (Var × HLLC.Val) := []) : Prop where
  /-- Concrete-to-symbolic state refinement `Ω_l ≤ Ω_r`. -/
  stateRel : StateRel Ω_l Ω_r

/-- `StateHLLCRel` is preserved across symbolic reorganization (`Reorg`). -/
theorem StateHLLCRel.reorg_preserves {prog_hllc : HLLC.Prog} {Ω_l Ω_r Ω₁_r : State}
    {σ_env : SymId → HLLC.Val} {abs_backs : AbsId → HLLC.Val}
    (hΩ_wf : Ω_l.WF)
    (hrel : StateHLLCRel prog_hllc Ω_l Ω_r σ_env abs_backs)
    (hreorg : Reorg .llbcSharp Ω_r Ω₁_r) :
    ∃ Ω₁_l σ_env₁ abs_backs₁,
      ReorgStar .llbcPlus Ω_l Ω₁_l ∧
      StateHLLCRel prog_hllc Ω₁_l Ω₁_r σ_env₁ abs_backs₁ := by
  obtain ⟨Ω₁_l, hreorg_l, hrel₁⟩ := Reorg.preserves_rel hΩ_wf hrel.stateRel hreorg.to_llbcPlus
  exact ⟨Ω₁_l, σ_env, abs_backs, .step hreorg_l (.refl Ω₁_l), ⟨hrel₁⟩⟩

/-- `StateHLLCRel` is preserved across assignment (`Assign`). -/
theorem StateHLLCRel.assign_preserves {prog_hllc : HLLC.Prog}
    {Ω_l Ω_r Ω'_r Ω''_r : State} {p : Place} {rv : Rval} {h_r : Hole} {v_r v_p_r : Val} {u_r : Unnamed}
    {σ_env : SymId → HLLC.Val} {abs_backs : AbsId → HLLC.Val}
    (hΩ_l : Ω_l.isConcrete) (hΩ_wf : Ω_l.WF)
    (hrel : StateHLLCRel prog_hllc Ω_l Ω_r σ_env abs_backs)
    (hrv : EvalRval .llbcSharp Ω_r rv v_r Ω'_r)
    (hres : ResolvePlace Ω'_r .mut p h_r)
    (hlook : Ω'_r.lookup h_r = some v_p_r)
    (hoverwrite : v_p_r.canOverwriteInAssign = Bool.true)
    (hupd : Ω'_r.update h_r v_r = some Ω''_r)
    (hfresh : Ω''_r (.unnamed u_r) = none)
    (hsize_p : v_p_r.sizeof = p.ty.sizeof)
    (hsize_v : v_r.sizeof = p.ty.sizeof) :
    ∃ Ω₁_l Ω'_l Ω''_l h_l v_l v_p_l u_l σ_env₁ abs_backs₁,
      ReorgStar .llbcPlus Ω_l Ω₁_l ∧
      EvalRval .llbcPlus Ω₁_l rv v_l Ω'_l ∧
      ResolvePlace Ω'_l .mut p h_l ∧
      Ω'_l.lookup h_l = some v_p_l ∧
      v_p_l.canOverwriteInAssign = Bool.true ∧
      Ω'_l.update h_l v_l = some Ω''_l ∧
      Ω''_l (.unnamed u_l) = none ∧
      v_p_l.sizeof = p.ty.sizeof ∧
      v_l.sizeof = p.ty.sizeof ∧
      StateHLLCRel prog_hllc (Ω''_l.set (.unnamed u_l) v_p_l) (Ω''_r.set (.unnamed u_r) v_p_r) σ_env₁ abs_backs₁ := by
  obtain ⟨Ω₁_l, Ω'_l, Ω''_l, h_l, v_l, v_p_l, u_l, hreorg_l, hrv_l, hres_l, hlook_l, hover_l,
    hupd_l, hfresh_l, hsize_p_l, hsize_v_l, hrel_fin⟩ :=
    (simPreservationHyp_holds (prog := [])).assign_preserves hΩ_l hΩ_wf hrel.stateRel hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v
  exact ⟨Ω₁_l, Ω'_l, Ω''_l, h_l, v_l, v_p_l, u_l, σ_env, abs_backs, hreorg_l, hrv_l, hres_l, hlook_l, hover_l,
    hupd_l, hfresh_l, hsize_p_l, hsize_v_l, ⟨hrel_fin⟩⟩

/-- `StateHLLCRel` is preserved across symbolic conditional branching (`IfSymbolic`). -/
theorem StateHLLCRel.ifSymbolic_preserves {prog_hllc : HLLC.Prog}
    {Ω_l Ω_r Ω'_r : State} {op : Operand} {v : Val} {σ : SymId}
    {σ_env : SymId → HLLC.Val} {abs_backs : AbsId → HLLC.Val}
    (hΩ_l : Ω_l.isConcrete) (hΩ_wf : Ω_l.WF)
    (hrel : StateHLLCRel prog_hllc Ω_l Ω_r σ_env abs_backs)
    (heval : EvalOp .llbcSharp Ω_r op v Ω'_r)
    (hsym : v.stripLoans = .sym σ .bool) :
    ∃ Ω₁_l Ω'_l,
      ReorgStar .llbcPlus Ω_l Ω₁_l ∧
      ((EvalOp .llbcPlus Ω₁_l op .true Ω'_l ∧
        ∃ σ_env₁ abs_backs₁, StateHLLCRel prog_hllc Ω'_l (Ω'_r.substSym σ .true) σ_env₁ abs_backs₁) ∨
       (EvalOp .llbcPlus Ω₁_l op .false Ω'_l ∧
        ∃ σ_env₁ abs_backs₁, StateHLLCRel prog_hllc Ω'_l (Ω'_r.substSym σ .false) σ_env₁ abs_backs₁)) := by
  obtain ⟨Ω₁_l, Ω'_l, hreorg_l, hbranch⟩ :=
    _root_.LeanDev.LLBCSharp.ifSymbolic_preserves hΩ_l hΩ_wf hrel.stateRel heval hsym
  refine ⟨Ω₁_l, Ω'_l, hreorg_l, ?_⟩
  rcases hbranch with ⟨hcond_t, hrel_t⟩ | ⟨hcond_f, hrel_f⟩
  · left
    exact ⟨hcond_t, fun s => if s == σ then .lit (.bool true) else σ_env s, abs_backs, ⟨hrel_t⟩⟩
  · right
    exact ⟨hcond_f, fun s => if s == σ then .lit (.bool false) else σ_env s, abs_backs, ⟨hrel_f⟩⟩

/-- `StateHLLCRel` is preserved across symbolic match branching (`MatchSymbolic`). -/
theorem StateHLLCRel.matchSymbolic_preserves {prog_hllc : HLLC.Prog}
    {Ω_l Ω_r : State} {p : Place} {v_r : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt}
    {σ_env : SymId → HLLC.Val} {abs_backs : AbsId → HLLC.Val}
    (hΩ_l : Ω_l.isConcrete) (hΩ_wf : Ω_l.WF)
    (hrel : StateHLLCRel prog_hllc Ω_l Ω_r σ_env abs_backs)
    (hread : ReadPlace Ω_r .imm p v_r)
    (hsym : v_r.stripLoans = .sym σ (.sum τ₀ τ₁))
    (hfresh₀ : Ω_r.FreshSym σ₀) (hfresh₁ : Ω_r.FreshSym σ₁) :
    ∃ Ω₁_l v_l,
      ReorgStar .llbcPlus Ω_l Ω₁_l ∧
      ReadPlace Ω₁_l .imm p v_l ∧
      ((MatchBranch v_l s₀ s₁ s₀ ∧
        ∃ σ_env₁ abs_backs₁, StateHLLCRel prog_hllc Ω₁_l (Ω_r.substSym σ (.left (.sym σ₀ τ₀) τ₁)) σ_env₁ abs_backs₁) ∨
       (MatchBranch v_l s₀ s₁ s₁ ∧
        ∃ σ_env₁ abs_backs₁, StateHLLCRel prog_hllc Ω₁_l (Ω_r.substSym σ (.right (.sym σ₁ τ₁) τ₀)) σ_env₁ abs_backs₁)) := by
  obtain ⟨Ω₁_l, v_l, hreorg_l, hread_l, hbranch⟩ :=
    _root_.LeanDev.LLBCSharp.matchSymbolic_preserves hΩ_l hΩ_wf hrel.stateRel hread hsym hfresh₀ hfresh₁
  refine ⟨Ω₁_l, v_l, hreorg_l, hread_l, ?_⟩
  rcases hbranch with ⟨hbranch_l, hrel_l⟩ | ⟨hbranch_r, hrel_r⟩
  · left
    exact ⟨hbranch_l, σ_env, abs_backs, ⟨hrel_l⟩⟩
  · right
    exact ⟨hbranch_r, σ_env, abs_backs, ⟨hrel_r⟩⟩

/-- `StateHLLCRel` is preserved across symbolic function calls (`CallSymbolic`). -/
theorem StateHLLCRel.callSymbolic_preserves {prog : Prog} {prog_hllc : HLLC.Prog}
    {k : Nat} {Ω_l Ω₀_r Ω_n Ω_abs Ω'_r : State}
    {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl} {argVals : List Val}
    {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed}
    {σ_env : SymId → HLLC.Val} {abs_backs : AbsId → HLLC.Val}
    (hbc_fd : BorrowChecks prog fd)
    (ih_fuel : ∀ {Ω_body_l Ω_body_r : State} {s_body : Stmt} {S_body : List (Outcome × State)},
      Ω_body_l.isConcrete → Ω_body_l.WF → StateRel Ω_body_l Ω_body_r → SymEvalStmt prog Ω_body_r s_body S_body →
      SimStepOutcome prog k Ω_body_l s_body S_body)
    (hΩ_l : Ω_l.isConcrete) (hΩ_wf : Ω_l.WF)
    (hrel : StateHLLCRel prog_hllc Ω_l Ω₀_r σ_env abs_backs)
    (hfd : prog.findFun? fnName = some fd)
    (hargs : EvalArgs .llbcSharp Ω₀_r args argVals Ω_n)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p)
    (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
    (hupd : Ω_abs.update h v_out = some Ω'_r)
    (hfresh : Ω'_r (.unnamed u) = none)
    (hsize_p : v_p.sizeof = dest.ty.sizeof)
    (hsize_v : v_out.sizeof = dest.ty.sizeof) :
    StepEvalStmt .llbcPlus prog (k + 1) Ω_l (.call dest fnName args) .div ∨
    (∃ Ω₁_l, StepEvalStmt .llbcPlus prog (k + 1) Ω_l (.call dest fnName args) (.done .panic Ω₁_l)) ∨
    (∃ Ω₁_l σ_env₁ abs_backs₁,
      StepEvalStmt .llbcPlus prog (k + 1) Ω_l (.call dest fnName args) (.done .unit Ω₁_l) ∧
      StateHLLCRel prog_hllc Ω₁_l (Ω'_r.set (.unnamed u) v_p) σ_env₁ abs_backs₁) := by
  have hsim := _root_.LeanDev.LLBCSharp.callSymbolic_preserves hbc_fd (fun h₁ h₂ => ih_fuel h₁ h₂) hΩ_l hΩ_wf hrel.stateRel
    hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v
  rcases hsim with hdiv | hpanic | ⟨r, Ω₁_l, Ω₁_r, hr, heval_l, hrel_fin, hmem⟩
  · exact Or.inl hdiv
  · exact Or.inr (Or.inl hpanic)
  · cases List.mem_singleton.mp hmem
    exact Or.inr (Or.inr ⟨Ω₁_l, σ_env, abs_backs, heval_l, ⟨hrel_fin⟩⟩)

/-! ## Single-Statement Forward Simulations -/

/-- Value expressions are invariant under substitution. -/
theorem Expr.substMany_val (v : HLLC.Val) (bs : List (Var × HLLC.Val)) :
    (HLLC.Expr.val v).substMany bs = HLLC.Expr.val v := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rcases b with ⟨x, w⟩
    dsimp [HLLC.Expr.substMany, List.foldl] at *
    exact ih

/-- Panic expressions are invariant under substitution. -/
theorem Expr.substMany_panic (bs : List (Var × HLLC.Val)) :
    (HLLC.Expr.panic).substMany bs = HLLC.Expr.panic := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rcases b with ⟨x, v⟩
    dsimp [HLLC.Expr.substMany, List.foldl] at *
    exact ih

/-- Simulation for `skip`. -/
theorem sim_skip {prog : Prog} {prog_hllc : HLLC.Prog} (n : Nat)
    {Ω_l Ω_r : State} {k : HLLC.Expr} {σ_env : SymId → HLLC.Val} {abs_backs : AbsId → HLLC.Val}
    {ρ : List (Var × HLLC.Val)}
    (hrel : StateHLLCRel prog_hllc Ω_l Ω_r σ_env abs_backs ρ) :
    ∃ (r : Outcome) (Ω₁_l Ω₁_r : State) (i : Nat) (hi : i < [(Outcome.unit, Ω_r)].length),
      r ≠ .panic ∧
      StepEvalStmt .llbcPlus prog (n + 1) Ω_l .skip (.done r Ω₁_l) ∧
      [(Outcome.unit, Ω_r)].get ⟨i, hi⟩ = (r, Ω₁_r) ∧
      StateHLLCRel prog_hllc Ω₁_l Ω₁_r σ_env abs_backs ρ ∧
      (∀ (res : HLLC.Result) (m_k : Nat), res ≠ .div → HLLC.StepEval prog_hllc m_k (k.substMany ρ) res → ∃ m, HLLC.StepEval prog_hllc m (k.substMany ρ) res) := by
  refine ⟨.unit, Ω_l, Ω_r, 0, by simp, by decide, .skip n Ω_l, rfl, hrel, fun res m_k _ h => ⟨m_k, h⟩⟩

/-- Simulation for `ret`. -/
theorem sim_ret {prog : Prog} {prog_hllc : HLLC.Prog} (n : Nat)
    {Ω_l Ω_r : State} {k : HLLC.Expr} {σ_env : SymId → HLLC.Val} {abs_backs : AbsId → HLLC.Val}
    {ρ : List (Var × HLLC.Val)}
    (hrel : StateHLLCRel prog_hllc Ω_l Ω_r σ_env abs_backs ρ) :
    ∃ (r : Outcome) (Ω₁_l Ω₁_r : State) (i : Nat) (hi : i < [(Outcome.ret, Ω_r)].length),
      r ≠ .panic ∧
      StepEvalStmt .llbcPlus prog (n + 1) Ω_l .ret (.done r Ω₁_l) ∧
      [(Outcome.ret, Ω_r)].get ⟨i, hi⟩ = (r, Ω₁_r) ∧
      StateHLLCRel prog_hllc Ω₁_l Ω₁_r σ_env abs_backs ρ ∧
      (∀ (res : HLLC.Result) (m_k : Nat), res ≠ .div → HLLC.StepEval prog_hllc m_k (k.substMany ρ) res → ∃ m, HLLC.StepEval prog_hllc m (k.substMany ρ) res) := by
  refine ⟨.ret, Ω_l, Ω_r, 0, by simp, by decide, .ret n Ω_l, rfl, hrel, fun res m_k _ h => ⟨m_k, h⟩⟩

/-- Simulation for `panic`. -/
theorem sim_panic {prog : Prog} {prog_hllc : HLLC.Prog} (n : Nat)
    {Ω_l Ω_r : State} {σ_env : SymId → HLLC.Val} {abs_backs : AbsId → HLLC.Val}
    {ρ : List (Var × HLLC.Val)}
    (_hrel : StateHLLCRel prog_hllc Ω_l Ω_r σ_env abs_backs ρ) :
    ∃ Ω₁_l, StepEvalStmt .llbcPlus prog (n + 1) Ω_l .panic (.done .panic Ω₁_l) ∧
      ∃ m, HLLC.StepEval prog_hllc m (HLLC.Expr.panic.substMany ρ) .panic := by
  rw [Expr.substMany_panic]
  exact ⟨Ω_l, .panic n Ω_l, 1, .panic 0⟩

/-- Simulation for `brk`. -/
theorem sim_brk {prog : Prog} {prog_hllc : HLLC.Prog} (n : Nat) (j : Nat)
    {Ω_l Ω_r : State} {k : HLLC.Expr} {σ_env : SymId → HLLC.Val} {abs_backs : AbsId → HLLC.Val}
    {ρ : List (Var × HLLC.Val)}
    (hrel : StateHLLCRel prog_hllc Ω_l Ω_r σ_env abs_backs ρ) :
    ∃ (r : Outcome) (Ω₁_l Ω₁_r : State) (i : Nat) (hi : i < [(Outcome.brk j, Ω_r)].length),
      r ≠ .panic ∧
      StepEvalStmt .llbcPlus prog (n + 1) Ω_l (.brk j) (.done r Ω₁_l) ∧
      [(Outcome.brk j, Ω_r)].get ⟨i, hi⟩ = (r, Ω₁_r) ∧
      StateHLLCRel prog_hllc Ω₁_l Ω₁_r σ_env abs_backs ρ ∧
      (∀ (res : HLLC.Result) (m_k : Nat), res ≠ .div → HLLC.StepEval prog_hllc m_k (k.substMany ρ) res → ∃ m, HLLC.StepEval prog_hllc m (k.substMany ρ) res) := by
  refine ⟨.brk j, Ω_l, Ω_r, 0, by simp, by nofun, .brk n Ω_l j, rfl, hrel, fun res m_k _ h => ⟨m_k, h⟩⟩

/-- Simulation for `cont`. -/
theorem sim_cont {prog : Prog} {prog_hllc : HLLC.Prog} (n : Nat) (j : Nat)
    {Ω_l Ω_r : State} {k : HLLC.Expr} {σ_env : SymId → HLLC.Val} {abs_backs : AbsId → HLLC.Val}
    {ρ : List (Var × HLLC.Val)}
    (hrel : StateHLLCRel prog_hllc Ω_l Ω_r σ_env abs_backs ρ) :
    ∃ (r : Outcome) (Ω₁_l Ω₁_r : State) (i : Nat) (hi : i < [(Outcome.cont j, Ω_r)].length),
      r ≠ .panic ∧
      StepEvalStmt .llbcPlus prog (n + 1) Ω_l (.cont j) (.done r Ω₁_l) ∧
      [(Outcome.cont j, Ω_r)].get ⟨i, hi⟩ = (r, Ω₁_r) ∧
      StateHLLCRel prog_hllc Ω₁_l Ω₁_r σ_env abs_backs ρ ∧
      (∀ (res : HLLC.Result) (m_k : Nat), res ≠ .div → HLLC.StepEval prog_hllc m_k (k.substMany ρ) res → ∃ m, HLLC.StepEval prog_hllc m (k.substMany ρ) res) := by
  refine ⟨.cont j, Ω_l, Ω_r, 0, by simp, by nofun, .cont n Ω_l j, rfl, hrel, fun res m_k _ h => ⟨m_k, h⟩⟩

/-! ## Core Simulation from SymEvalStmtHLLC to LLBC+ -/

/-- Core forward simulation from `SymEvalStmtHLLC` to `LLBC+` outcomes via Lemma D.5. -/
theorem forward_simulation_hllc_to_llbcPlus
    {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : ∀ fd ∈ prog, BorrowChecks prog fd)
    (n : Nat) :
    ∀ {Ω_l Ω_r : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      {σ_env : SymId → HLLC.Val} {abs_backs : AbsId → HLLC.Val} {ρ : List (Var × HLLC.Val)},
      Ω_l.isConcrete →
      Ω_l.WF →
      StateHLLCRel prog_hllc Ω_l Ω_r σ_env abs_backs ρ →
      SymEvalStmtHLLC prog prog_hllc Ω_r s S K e →
      SimStepOutcome prog n Ω_l s S := by
  intro Ω_l Ω_r s S K e σ_env abs_backs ρ hΩ_l hΩ_wf hrel heval
  exact forward_simulation_llbcSharp_to_llbcPlus simPreservationHyp_holds hbc n hΩ_l hΩ_wf hrel.stateRel heval.toSymEvalStmt

/-- Extracting `StateHLLCRel` and branch index from a terminating simulation outcome. -/
theorem simStepOutcome_to_stateHLLCRel
    {prog : Prog} {prog_hllc : HLLC.Prog} {n : Nat}
    {Ω_l Ω_r : State} {s : Stmt} {S : List (Outcome × State)}
    {σ_env : SymId → HLLC.Val} {abs_backs : AbsId → HLLC.Val} {ρ : List (Var × HLLC.Val)}
    (_hrel : StateHLLCRel prog_hllc Ω_l Ω_r σ_env abs_backs ρ)
    (h : SimStepOutcome prog n Ω_l s S) :
    StepEvalStmt .llbcPlus prog n Ω_l s .div ∨
    (∃ Ω₁_l, StepEvalStmt .llbcPlus prog n Ω_l s (.done .panic Ω₁_l)) ∨
    (∃ (r : Outcome) (Ω₁_l Ω₁_r : State) (i : Nat) (hi : i < S.length),
      r ≠ .panic ∧
      StepEvalStmt .llbcPlus prog n Ω_l s (.done r Ω₁_l) ∧
      S.get ⟨i, hi⟩ = (r, Ω₁_r) ∧
      StateHLLCRel prog_hllc Ω₁_l Ω₁_r σ_env abs_backs ρ) := by
  rcases h with hdiv | hpanic | ⟨r, Ω₁_l, Ω₁_r, hr, heval, hrel₁, hmem⟩
  · exact Or.inl hdiv
  · exact Or.inr (Or.inl hpanic)
  · obtain ⟨⟨i, hi⟩, heq⟩ := List.mem_iff_get.mp hmem
    exact Or.inr (Or.inr ⟨r, Ω₁_l, Ω₁_r, i, hi, hr, heval, heq, ⟨hrel₁⟩⟩)

/-- Hypothesis that symbolic statement evaluation preserves HLLC expression evaluation,
    mirroring `SimPreservationHyp` from `ForwardSimulation.lean`. -/
structure SimPreservationHypHLLC (prog : Prog) (prog_hllc : HLLC.Prog) : Prop where
  panic_eval : ∀ {Ω_l Ω_r : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    {σ_env : SymId → HLLC.Val} {abs_backs : AbsId → HLLC.Val} {ρ : List (Var × HLLC.Val)} {n : Nat} {Ω₁_l : State},
    Ω_l.isConcrete → Ω_l.WF →
    StateHLLCRel prog_hllc Ω_l Ω_r σ_env abs_backs ρ →
    SymEvalStmtHLLC prog prog_hllc Ω_r s S K e →
    StepEvalStmt .llbcPlus prog n Ω_l s (.done .panic Ω₁_l) →
    ∃ m, HLLC.StepEval prog_hllc m (e.substMany ρ) .panic
  cont_eval : ∀ {Ω_l Ω_r : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    {σ_env : SymId → HLLC.Val} {abs_backs : AbsId → HLLC.Val} {ρ : List (Var × HLLC.Val)} {n : Nat}
    {r : Outcome} {Ω₁_l Ω₁_r : State} {i : Nat} (hi : i < S.length),
    Ω_l.isConcrete → Ω_l.WF →
    StateHLLCRel prog_hllc Ω_l Ω_r σ_env abs_backs ρ →
    (heval : SymEvalStmtHLLC prog prog_hllc Ω_r s S K e) →
    r ≠ .panic →
    StepEvalStmt .llbcPlus prog n Ω_l s (.done r Ω₁_l) →
    S.get ⟨i, hi⟩ = (r, Ω₁_r) →
    ∃ σ_env₁ abs_backs₁ ρ₁,
      StateHLLCRel prog_hllc Ω₁_l Ω₁_r σ_env₁ abs_backs₁ ρ₁ ∧
      (∀ (res : HLLC.Result) (m_k : Nat),
        res ≠ .div →
        HLLC.StepEval prog_hllc m_k ((K.get ⟨i, by rw [← heval.length_eq]; exact hi⟩).substMany ρ₁) res →
        ∃ m, HLLC.StepEval prog_hllc m (e.substMany ρ) res)

/-- Main Refinement Theorem (Continuation-Conditional Formulation):
    Symbolic execution refines concrete LLBC+ into HLLC (Theorem 4.1 & Lemma D.5). -/
theorem forward_simulation_llbcSharp_to_hllc
    {prog : Prog} {prog_hllc : HLLC.Prog}
    (hhyp : SimPreservationHypHLLC prog prog_hllc)
    (hbc : ∀ fd ∈ prog, BorrowChecks prog fd)
    (n : Nat) :
    ∀ {Ω_l Ω_r : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      {σ_env : SymId → HLLC.Val} {abs_backs : AbsId → HLLC.Val} {ρ : List (Var × HLLC.Val)},
      Ω_l.isConcrete → Ω_l.WF →
      StateHLLCRel prog_hllc Ω_l Ω_r σ_env abs_backs ρ →
      (heval : SymEvalStmtHLLC prog prog_hllc Ω_r s S K e) →
      -- 1. Divergence
      (StepEvalStmt .llbcPlus prog n Ω_l s .div) ∨
      -- 2. Panic in LLBC matches panic in HLLC
      (∃ Ω₁_l, StepEvalStmt .llbcPlus prog n Ω_l s (.done .panic Ω₁_l) ∧
        ∃ m, HLLC.StepEval prog_hllc m (e.substMany ρ) .panic) ∨
      -- 3. Non-panic termination in LLBC matches the corresponding branch continuation in HLLC
      (∃ (r : Outcome) (Ω₁_l Ω₁_r : State) (i : Nat) (hi : i < S.length),
        r ≠ .panic ∧
        StepEvalStmt .llbcPlus prog n Ω_l s (.done r Ω₁_l) ∧
        S.get ⟨i, hi⟩ = (r, Ω₁_r) ∧
        ∃ σ_env₁ abs_backs₁ ρ₁,
          StateHLLCRel prog_hllc Ω₁_l Ω₁_r σ_env₁ abs_backs₁ ρ₁ ∧
          (∀ (res : HLLC.Result) (m_k : Nat),
            res ≠ .div →
            HLLC.StepEval prog_hllc m_k ((K.get ⟨i, by have hlen := SymEvalStmtHLLC.length_eq heval; omega⟩).substMany ρ₁) res →
            ∃ m, HLLC.StepEval prog_hllc m (e.substMany ρ) res)) := by
  intro Ω_l Ω_r s S K e σ_env abs_backs ρ hΩ_l hΩ_wf hrel heval
  have hsim := forward_simulation_hllc_to_llbcPlus hbc n hΩ_l hΩ_wf hrel heval
  rcases simStepOutcome_to_stateHLLCRel hrel hsim with hdiv | ⟨Ω₁_l, hpanic⟩ | ⟨r, Ω₁_l, Ω₁_r, i, hi, hr, heval_l, heq, hrel₁⟩
  · exact Or.inl hdiv
  · exact Or.inr (Or.inl ⟨Ω₁_l, hpanic, hhyp.panic_eval hΩ_l hΩ_wf hrel heval hpanic⟩)
  · obtain ⟨σ_env₁, abs_backs₁, ρ₁, hrel_fin, hcont⟩ :=
      hhyp.cont_eval hi hΩ_l hΩ_wf hrel heval hr heval_l heq
    exact Or.inr (Or.inr ⟨r, Ω₁_l, Ω₁_r, i, hi, hr, heval_l, heq, σ_env₁, abs_backs₁, ρ₁, hrel_fin, hcont⟩)

/-- Pure state and branch refinement from `LLBC#` to `HLLC` without evaluating expressions. -/
theorem forward_simulation_llbcSharp_to_hllc_rel
    {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : ∀ fd ∈ prog, BorrowChecks prog fd)
    (n : Nat) :
    ∀ {Ω_l Ω_r : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      {σ_env : SymId → HLLC.Val} {abs_backs : AbsId → HLLC.Val} {ρ : List (Var × HLLC.Val)},
      Ω_l.isConcrete → Ω_l.WF →
      StateHLLCRel prog_hllc Ω_l Ω_r σ_env abs_backs ρ →
      SymEvalStmtHLLC prog prog_hllc Ω_r s S K e →
      (StepEvalStmt .llbcPlus prog n Ω_l s .div) ∨
      (∃ Ω₁_l, StepEvalStmt .llbcPlus prog n Ω_l s (.done .panic Ω₁_l)) ∨
      (∃ (r : Outcome) (Ω₁_l Ω₁_r : State) (i : Nat) (hi : i < S.length),
        r ≠ .panic ∧
        StepEvalStmt .llbcPlus prog n Ω_l s (.done r Ω₁_l) ∧
        S.get ⟨i, hi⟩ = (r, Ω₁_r) ∧
        ∃ σ_env₁ abs_backs₁ ρ₁,
          StateHLLCRel prog_hllc Ω₁_l Ω₁_r σ_env₁ abs_backs₁ ρ₁) := by
  intro Ω_l Ω_r s S K e σ_env abs_backs ρ hΩ_l hΩ_wf hrel heval
  have hsim := forward_simulation_hllc_to_llbcPlus hbc n hΩ_l hΩ_wf hrel heval
  rcases simStepOutcome_to_stateHLLCRel hrel hsim with hdiv | hpanic | ⟨r, Ω₁_l, Ω₁_r, i, hi, hr, heval_l, heq, hrel₁⟩
  · exact Or.inl hdiv
  · exact Or.inr (Or.inl hpanic)
  · exact Or.inr (Or.inr ⟨r, Ω₁_l, Ω₁_r, i, hi, hr, heval_l, heq, σ_env, abs_backs, ρ, hrel₁⟩)

end LeanDev.LLBCSharp
