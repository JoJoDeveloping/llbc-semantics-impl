import LeanDev.LLBCSharp.HLLC.Basic.Semantics
import LeanDev.LLBCSharp.CallFraming.ForwardSimulation
import LeanDev.HLLC

namespace LeanDev.LLBCSharp

-- mutual

-- /-- Statement evaluation preserves continuation length: `|S| = |K|`. -/
-- theorem SymEvalStmtHLLC.length_eq {prog : Prog} {prog_hllc : HLLC.Prog} {Ω : State} {s : Stmt}
--     {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
--     (h : SymEvalStmtHLLC prog prog_hllc Ω s S K e) :
--     S.length = K.length := sorry

-- /-- Sequential continuation evaluation preserves lengths: `|S₀| = |K_cont|` and `|S| = |K|`. -/
-- theorem SymEvalContHLLC.length_eq {prog : Prog} {prog_hllc : HLLC.Prog}
--     {S₀ : List (Outcome × State)} {s₁ : Stmt} {S : List (Outcome × State)}
--     {K K_cont : List HLLC.Expr}
--     (h : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K_cont) :
--     S₀.length = K_cont.length ∧ S.length = K.length := sorry

-- /-- Loop continuation evaluation preserves lengths: `|S_exit| = |K_exit|` and `|S| = |K|`. -/
-- theorem SymEvalLoopContHLLC.length_eq {prog : Prog} {prog_hllc : HLLC.Prog}
--     {S_exit : List (Outcome × State)} {body : Stmt} {S : List (Outcome × State)}
--     {K K_exit : List HLLC.Expr}
--     (h : SymEvalLoopContHLLC prog prog_hllc S_exit body S K K_exit) :
--     S_exit.length = K_exit.length ∧ S.length = K.length := sorry

-- end

-- /-- Full branch index case analysis for `SymEvalContHLLC`:
--     every branch `i < S₀.length` in `S₀` with continuation in `K_cont`
--     either expands via `s₁` (if unit) into branches of `S` matching `K`,
--     or passes through to `S` with matching continuation in `K`. -/
-- theorem SymEvalContHLLC.index_cases {prog : Prog} {prog_hllc : HLLC.Prog}
--     {S₀ : List (Outcome × State)} {s₁ : Stmt} {S : List (Outcome × State)}
--     {K K_cont : List HLLC.Expr}
--     (hcont : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K_cont)
--     (i : Nat) (hi : i < S₀.length) (hi_k : i < K_cont.length) :
--     let r₀ := (S₀.get ⟨i, hi⟩).1
--     let Ω₀ := (S₀.get ⟨i, hi⟩).2
--     let k_i := K_cont.get ⟨i, hi_k⟩
--     (r₀ = .unit ∧ ∃ (S₁ : List (Outcome × State)) (K₁ : List HLLC.Expr),
--       SymEvalStmtHLLC prog prog_hllc Ω₀ s₁ S₁ K₁ k_i ∧
--       ∀ (j : Nat) (hj : j < S₁.length) (hj_k : j < K₁.length),
--         ∃ (j' : Nat) (hj' : j' < S.length) (hj'_k : j' < K.length),
--           S.get ⟨j', hj'⟩ = S₁.get ⟨j, hj⟩ ∧
--           K.get ⟨j', hj'_k⟩ = K₁.get ⟨j, hj_k⟩) ∨
--     (r₀ ≠ .unit ∧ ∃ (j' : Nat) (hj' : j' < S.length) (hj'_k : j' < K.length),
--       S.get ⟨j', hj'⟩ = (r₀, Ω₀) ∧
--       K.get ⟨j', hj'_k⟩ = k_i) := sorry

-- /-- Branch index cases for `SymEvalLoopContHLLC` (HLLC index-tracking analogue of `SymEvalLoopCont.mem_cases`):
--     every exit branch `i < S_exit.length` with continuation in `K_exit`
--     is transformed according to the loop continuation rules, preserving or wrapping the continuation. -/
-- theorem SymEvalLoopContHLLC.index_cases {prog : Prog} {prog_hllc : HLLC.Prog}
--     {S_exit : List (Outcome × State)} {body : Stmt} {S : List (Outcome × State)}
--     {K K_exit : List HLLC.Expr}
--     (hcont : SymEvalLoopContHLLC prog prog_hllc S_exit body S K K_exit)
--     (i : Nat) (hi : i < S_exit.length) (hi_k : i < K_exit.length) :
--     let r₀ := (S_exit.get ⟨i, hi⟩).1
--     let Ω₁_r := (S_exit.get ⟨i, hi⟩).2
--     let k_exit := K_exit.get ⟨i, hi_k⟩
--     (r₀ = .brk 0 ∧ ∃ (j : Nat) (hj : j < S.length) (hj_k : j < K.length),
--       S.get ⟨j, hj⟩ = (.unit, Ω₁_r) ∧ K.get ⟨j, hj_k⟩ = k_exit) ∨
--     (∃ n, r₀ = .brk (n + 1) ∧ ∃ (j : Nat) (hj : j < S.length) (hj_k : j < K.length),
--       S.get ⟨j, hj⟩ = (.brk n, Ω₁_r) ∧ K.get ⟨j, hj_k⟩ = k_exit) ∨
--     (r₀ = .cont 0 ∧ ∃ (S_loop : List (Outcome × State)) (K_loop : List HLLC.Expr) (e_loop : HLLC.Expr),
--       SymEvalStmtHLLC prog prog_hllc Ω₁_r (.loop body) S_loop K_loop e_loop ∧
--       k_exit = e_loop ∧
--       ∀ (l : Nat) (hl : l < S_loop.length) (hl_k : l < K_loop.length),
--         ∃ (j : Nat) (hj : j < S.length) (hj_k : j < K.length),
--           S.get ⟨j, hj⟩ = S_loop.get ⟨l, hl⟩ ∧ K.get ⟨j, hj_k⟩ = K_loop.get ⟨l, hl_k⟩) ∨
--     (∃ n, r₀ = .cont (n + 1) ∧ ∃ (j : Nat) (hj : j < S.length) (hj_k : j < K.length),
--       S.get ⟨j, hj⟩ = (.cont n, Ω₁_r) ∧ K.get ⟨j, hj_k⟩ = k_exit) ∨
--     (r₀ = .panic ∧ ∃ (j : Nat) (hj : j < S.length) (hj_k : j < K.length),
--       S.get ⟨j, hj⟩ = (.panic, Ω₁_r) ∧ K.get ⟨j, hj_k⟩ = k_exit) ∨
--     (r₀ = .ret ∧ ∃ (j : Nat) (hj : j < S.length) (hj_k : j < K.length),
--       S.get ⟨j, hj⟩ = (.ret, Ω₁_r) ∧ K.get ⟨j, hj_k⟩ = k_exit) := sorry

/-- Value counterpart to `sumInj`. -/
def valInj (j : Nat) (m : Nat) (v : HLLC.Val) : HLLC.Val :=
  if m ≤ 1 then v
  else match j with
  | 0 => .inl v
  | j' + 1 => .inr (valInj j' (m - 1) v)

-- /-- Step evaluation of `sumInj` on a value yields `valInj`. -/
-- theorem sumInj_val_eval (prog : HLLC.Prog) (n : Nat) (j m : Nat) (v : HLLC.Val) :
--     HLLC.StepEval prog (n + 1) (sumInj j m (.val v)) (.val (valInj j m v)) := sorry

end LeanDev.LLBCSharp
