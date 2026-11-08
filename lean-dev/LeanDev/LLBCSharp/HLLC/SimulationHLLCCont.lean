import LeanDev.LLBCSharp.Basic.Semantics
import LeanDev.HLLC.Syntax
import LeanDev.HLLC.Semantics
import LeanDev.HLLC.Typing
import LeanDev.HLLC.Determinism

namespace LeanDev.LLBCSharp

/-- Full branch index case analysis for `SymEvalContHLLC`:
    every branch `i < S₀.length` in `S₀` with continuation in `K_cont`
    either expands via `s₁` (if unit) into branches of `S` matching `K`,
    or passes through to `S` with matching continuation in `K`. -/
theorem SymEvalContHLLC.index_cases {prog : Prog} {prog_hllc : HLLC.Prog}
    {S₀ : List (Outcome × State)} {s₁ : Stmt} {S : List (Outcome × State)}
    {K K_cont : List HLLC.Expr}
    (hcont : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K_cont)
    (i : Nat) (hi : i < S₀.length) (hi_k : i < K_cont.length) :
    let r₀ := (S₀.get ⟨i, hi⟩).1
    let Ω₀ := (S₀.get ⟨i, hi⟩).2
    let k_i := K_cont.get ⟨i, hi_k⟩
    (r₀ = .unit ∧ ∃ (S₁ : List (Outcome × State)) (K₁ : List HLLC.Expr),
      SymEvalStmtHLLC prog prog_hllc Ω₀ s₁ S₁ K₁ k_i ∧
      ∀ (j : Nat) (hj : j < S₁.length) (hj_k : j < K₁.length),
        ∃ (j' : Nat) (hj' : j' < S.length) (hj'_k : j' < K.length),
          S.get ⟨j', hj'⟩ = S₁.get ⟨j, hj⟩ ∧
          K.get ⟨j', hj'_k⟩ = K₁.get ⟨j, hj_k⟩) ∨
    (r₀ ≠ .unit ∧ ∃ (j' : Nat) (hj' : j' < S.length) (hj'_k : j' < K.length),
      S.get ⟨j', hj'⟩ = (r₀, Ω₀) ∧
      K.get ⟨j', hj'_k⟩ = k_i) := by
  induction i generalizing S₀ S K K_cont with
  | zero =>
    cases hcont with
    | nil _ => contradiction
    | @consUnit Ω rest S₁ S_rest _ K₁ K_rest K₀_rest k_unit heval₁ hrest =>
      left
      refine ⟨rfl, S₁, K₁, heval₁, ?_⟩
      intro j hj hj_k
      refine ⟨j, by simp; omega, by simp; omega, ?_, ?_⟩
      · simp [List.getElem_append_left hj]
      · simp [List.getElem_append_left hj_k]
    | consNonUnit hr _ =>
      right
      exact ⟨hr, 0, by simp, by simp, rfl, rfl⟩
  | succ i' ih =>
    cases hcont with
    | nil _ => contradiction
    | @consUnit Ω rest S₁ S_rest _ K₁ K_rest K₀_rest k_unit heval₁ hrest =>
      have hlen₁ := heval₁.length_eq
      rcases ih hrest (by simp at hi; omega) (by simp at hi_k; omega) with
        ⟨hr, S₁', K₁', heval₁', hsub⟩ | ⟨hr, j', hj', hj'_k, hS, hK⟩
      · left
        refine ⟨hr, S₁', K₁', heval₁', ?_⟩
        intro j hj hj_k
        obtain ⟨j', hj', hj'_k, hS, hK⟩ := hsub j hj hj_k
        refine ⟨S₁.length + j', by simp; omega, by simp; omega, ?_, ?_⟩
        · simp [List.getElem_append_right (Nat.le_add_right S₁.length j')]
          exact hS
        · simp [hlen₁, List.getElem_append_right (Nat.le_add_right K₁.length j')]
          exact hK
      · right
        refine ⟨hr, S₁.length + j', by simp; omega, by simp; omega, ?_, ?_⟩
        · simp [List.getElem_append_right (Nat.le_add_right S₁.length j')]
          exact hS
        · simp [hlen₁, List.getElem_append_right (Nat.le_add_right K₁.length j')]
          exact hK
    | @consNonUnit r Ω rest S_rest _ K_rest K₀_rest k hr hrest =>
      rcases ih hrest (by simp at hi; omega) (by simp at hi_k; omega) with
        ⟨hr', S₁', K₁', heval₁', hsub⟩ | ⟨hr', j', hj', hj'_k, hS, hK⟩
      · left
        refine ⟨hr', S₁', K₁', heval₁', ?_⟩
        intro j hj hj_k
        obtain ⟨j', hj', hj'_k, hS, hK⟩ := hsub j hj hj_k
        exact ⟨j' + 1, by simp; omega, by simp; omega, hS, hK⟩
      · right
        exact ⟨hr', j' + 1, by simp; omega, by simp; omega, hS, hK⟩

/-- Branch index cases for `SymEvalLoopContHLLC` (HLLC index-tracking analogue of `SymEvalLoopCont.mem_cases`):
    every exit branch `i < S_exit.length` with continuation in `K_exit`
    is transformed according to the loop continuation rules, preserving or wrapping the continuation. -/
theorem SymEvalLoopContHLLC.index_cases {prog : Prog} {prog_hllc : HLLC.Prog}
    {S_exit : List (Outcome × State)} {body : Stmt} {S : List (Outcome × State)}
    {K K_exit : List HLLC.Expr}
    (hcont : SymEvalLoopContHLLC prog prog_hllc S_exit body S K K_exit)
    (i : Nat) (hi : i < S_exit.length) (hi_k : i < K_exit.length) :
    let r₀ := (S_exit.get ⟨i, hi⟩).1
    let Ω₁_r := (S_exit.get ⟨i, hi⟩).2
    let k_exit := K_exit.get ⟨i, hi_k⟩
    (r₀ = .brk 0 ∧ ∃ (j : Nat) (hj : j < S.length) (hj_k : j < K.length),
      S.get ⟨j, hj⟩ = (.unit, Ω₁_r) ∧ K.get ⟨j, hj_k⟩ = k_exit) ∨
    (∃ n, r₀ = .brk (n + 1) ∧ ∃ (j : Nat) (hj : j < S.length) (hj_k : j < K.length),
      S.get ⟨j, hj⟩ = (.brk n, Ω₁_r) ∧ K.get ⟨j, hj_k⟩ = k_exit) ∨
    (r₀ = .cont 0 ∧ ∃ (S_loop : List (Outcome × State)) (K_loop : List HLLC.Expr) (e_loop : HLLC.Expr),
      SymEvalStmtHLLC prog prog_hllc Ω₁_r (.loop body) S_loop K_loop e_loop ∧
      k_exit = e_loop ∧
      ∀ (l : Nat) (hl : l < S_loop.length) (hl_k : l < K_loop.length),
        ∃ (j : Nat) (hj : j < S.length) (hj_k : j < K.length),
          S.get ⟨j, hj⟩ = S_loop.get ⟨l, hl⟩ ∧ K.get ⟨j, hj_k⟩ = K_loop.get ⟨l, hl_k⟩) ∨
    (∃ n, r₀ = .cont (n + 1) ∧ ∃ (j : Nat) (hj : j < S.length) (hj_k : j < K.length),
      S.get ⟨j, hj⟩ = (.cont n, Ω₁_r) ∧ K.get ⟨j, hj_k⟩ = k_exit) ∨
    (r₀ = .panic ∧ ∃ (j : Nat) (hj : j < S.length) (hj_k : j < K.length),
      S.get ⟨j, hj⟩ = (.panic, Ω₁_r) ∧ K.get ⟨j, hj_k⟩ = k_exit) ∨
    (r₀ = .ret ∧ ∃ (j : Nat) (hj : j < S.length) (hj_k : j < K.length),
      S.get ⟨j, hj⟩ = (.ret, Ω₁_r) ∧ K.get ⟨j, hj_k⟩ = k_exit) := by
  induction i generalizing S_exit S K K_exit with
  | zero =>
    cases hcont with
    | nil _ => contradiction
    | consBreakInner _ =>
      exact Or.inl ⟨rfl, 0, by simp, by simp, rfl, rfl⟩
    | @consBreakOuter n₀ _ _ _ _ _ _ _ _ =>
      exact Or.inr (Or.inl ⟨n₀, rfl, 0, by simp, by simp, rfl, rfl⟩)
    | @consContinueInner Ω rest S_loop S_rest _ K_loop K_rest K_exit_rest e_loop hloop _ =>
      refine Or.inr (Or.inr (Or.inl ⟨rfl, S_loop, K_loop, e_loop, hloop, rfl, ?_⟩))
      intro l hl hl_k
      refine ⟨l, by simp; omega, by simp; omega, ?_, ?_⟩
      · simp [List.getElem_append_left hl]
      · simp [List.getElem_append_left hl_k]
    | @consContinueOuter n₀ _ _ _ _ _ _ _ _ =>
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n₀, rfl, 0, by simp, by simp, rfl, rfl⟩)))
    | consPanic _ =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 0, by simp, by simp, rfl, rfl⟩))))
    | consReturn _ =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, 0, by simp, by simp, rfl, rfl⟩))))
  | succ i' ih =>
    cases hcont with
    | nil _ => contradiction
    | consBreakInner hrest =>
      rcases ih hrest (by simp at hi; omega) (by simp at hi_k; omega) with
        ⟨hr, j, hj, hj_k, hS, hK⟩ |
        ⟨n, hr, j, hj, hj_k, hS, hK⟩ |
        ⟨hr, S_loop, K_loop, e_loop, hloop, hk, hsub⟩ |
        ⟨n, hr, j, hj, hj_k, hS, hK⟩ |
        ⟨hr, j, hj, hj_k, hS, hK⟩ |
        ⟨hr, j, hj, hj_k, hS, hK⟩
      · exact Or.inl ⟨hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩
      · exact Or.inr (Or.inl ⟨n, hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩)
      · refine Or.inr (Or.inr (Or.inl ⟨hr, S_loop, K_loop, e_loop, hloop, hk, ?_⟩))
        intro l hl hl_k
        obtain ⟨j, hj, hj_k, hS, hK⟩ := hsub l hl hl_k
        exact ⟨j + 1, by simp; omega, by simp; omega, hS, hK⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩))))
    | consBreakOuter hrest =>
      rcases ih hrest (by simp at hi; omega) (by simp at hi_k; omega) with
        ⟨hr, j, hj, hj_k, hS, hK⟩ |
        ⟨n, hr, j, hj, hj_k, hS, hK⟩ |
        ⟨hr, S_loop, K_loop, e_loop, hloop, hk, hsub⟩ |
        ⟨n, hr, j, hj, hj_k, hS, hK⟩ |
        ⟨hr, j, hj, hj_k, hS, hK⟩ |
        ⟨hr, j, hj, hj_k, hS, hK⟩
      · exact Or.inl ⟨hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩
      · exact Or.inr (Or.inl ⟨n, hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩)
      · refine Or.inr (Or.inr (Or.inl ⟨hr, S_loop, K_loop, e_loop, hloop, hk, ?_⟩))
        intro l hl hl_k
        obtain ⟨j, hj, hj_k, hS, hK⟩ := hsub l hl hl_k
        exact ⟨j + 1, by simp; omega, by simp; omega, hS, hK⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩))))
    | @consContinueInner Ω rest S_loop S_rest _ K_loop K_rest K_exit_rest e_loop hloop hrest =>
      have hlen_loop := hloop.length_eq
      rcases ih hrest (by simp at hi; omega) (by simp at hi_k; omega) with
        ⟨hr, j, hj, hj_k, hS, hK⟩ |
        ⟨n, hr, j, hj, hj_k, hS, hK⟩ |
        ⟨hr, S_loop', K_loop', e_loop', hloop', hk, hsub⟩ |
        ⟨n, hr, j, hj, hj_k, hS, hK⟩ |
        ⟨hr, j, hj, hj_k, hS, hK⟩ |
        ⟨hr, j, hj, hj_k, hS, hK⟩
      · refine Or.inl ⟨hr, S_loop.length + j, by simp; omega, by simp; omega, ?_, ?_⟩
        · simp [List.getElem_append_right (Nat.le_add_right S_loop.length j)]; exact hS
        · simp [hlen_loop, List.getElem_append_right (Nat.le_add_right K_loop.length j)]; exact hK
      · refine Or.inr (Or.inl ⟨n, hr, S_loop.length + j, by simp; omega, by simp; omega, ?_, ?_⟩)
        · simp [List.getElem_append_right (Nat.le_add_right S_loop.length j)]; exact hS
        · simp [hlen_loop, List.getElem_append_right (Nat.le_add_right K_loop.length j)]; exact hK
      · refine Or.inr (Or.inr (Or.inl ⟨hr, S_loop', K_loop', e_loop', hloop', hk, ?_⟩))
        intro l hl hl_k
        obtain ⟨j, hj, hj_k, hS, hK⟩ := hsub l hl hl_k
        refine ⟨S_loop.length + j, by simp; omega, by simp; omega, ?_, ?_⟩
        · simp [List.getElem_append_right (Nat.le_add_right S_loop.length j)]; exact hS
        · simp [hlen_loop, List.getElem_append_right (Nat.le_add_right K_loop.length j)]; exact hK
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hr, S_loop.length + j, by simp; omega, by simp; omega, ?_, ?_⟩)))
        · simp [List.getElem_append_right (Nat.le_add_right S_loop.length j)]; exact hS
        · simp [hlen_loop, List.getElem_append_right (Nat.le_add_right K_loop.length j)]; exact hK
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, S_loop.length + j, by simp; omega, by simp; omega, ?_, ?_⟩))))
        · simp [List.getElem_append_right (Nat.le_add_right S_loop.length j)]; exact hS
        · simp [hlen_loop, List.getElem_append_right (Nat.le_add_right K_loop.length j)]; exact hK
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr, S_loop.length + j, by simp; omega, by simp; omega, ?_, ?_⟩))))
        · simp [List.getElem_append_right (Nat.le_add_right S_loop.length j)]; exact hS
        · simp [hlen_loop, List.getElem_append_right (Nat.le_add_right K_loop.length j)]; exact hK
    | consContinueOuter hrest =>
      rcases ih hrest (by simp at hi; omega) (by simp at hi_k; omega) with
        ⟨hr, j, hj, hj_k, hS, hK⟩ |
        ⟨n, hr, j, hj, hj_k, hS, hK⟩ |
        ⟨hr, S_loop, K_loop, e_loop, hloop, hk, hsub⟩ |
        ⟨n, hr, j, hj, hj_k, hS, hK⟩ |
        ⟨hr, j, hj, hj_k, hS, hK⟩ |
        ⟨hr, j, hj, hj_k, hS, hK⟩
      · exact Or.inl ⟨hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩
      · exact Or.inr (Or.inl ⟨n, hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩)
      · refine Or.inr (Or.inr (Or.inl ⟨hr, S_loop, K_loop, e_loop, hloop, hk, ?_⟩))
        intro l hl hl_k
        obtain ⟨j, hj, hj_k, hS, hK⟩ := hsub l hl hl_k
        exact ⟨j + 1, by simp; omega, by simp; omega, hS, hK⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩))))
    | consPanic hrest =>
      rcases ih hrest (by simp at hi; omega) (by simp at hi_k; omega) with
        ⟨hr, j, hj, hj_k, hS, hK⟩ |
        ⟨n, hr, j, hj, hj_k, hS, hK⟩ |
        ⟨hr, S_loop, K_loop, e_loop, hloop, hk, hsub⟩ |
        ⟨n, hr, j, hj, hj_k, hS, hK⟩ |
        ⟨hr, j, hj, hj_k, hS, hK⟩ |
        ⟨hr, j, hj, hj_k, hS, hK⟩
      · exact Or.inl ⟨hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩
      · exact Or.inr (Or.inl ⟨n, hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩)
      · refine Or.inr (Or.inr (Or.inl ⟨hr, S_loop, K_loop, e_loop, hloop, hk, ?_⟩))
        intro l hl hl_k
        obtain ⟨j, hj, hj_k, hS, hK⟩ := hsub l hl hl_k
        exact ⟨j + 1, by simp; omega, by simp; omega, hS, hK⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩))))
    | consReturn hrest =>
      rcases ih hrest (by simp at hi; omega) (by simp at hi_k; omega) with
        ⟨hr, j, hj, hj_k, hS, hK⟩ |
        ⟨n, hr, j, hj, hj_k, hS, hK⟩ |
        ⟨hr, S_loop, K_loop, e_loop, hloop, hk, hsub⟩ |
        ⟨n, hr, j, hj, hj_k, hS, hK⟩ |
        ⟨hr, j, hj, hj_k, hS, hK⟩ |
        ⟨hr, j, hj, hj_k, hS, hK⟩
      · exact Or.inl ⟨hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩
      · exact Or.inr (Or.inl ⟨n, hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩)
      · refine Or.inr (Or.inr (Or.inl ⟨hr, S_loop, K_loop, e_loop, hloop, hk, ?_⟩))
        intro l hl hl_k
        obtain ⟨j, hj, hj_k, hS, hK⟩ := hsub l hl hl_k
        exact ⟨j + 1, by simp; omega, by simp; omega, hS, hK⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr, j + 1, by simp; omega, by simp; omega, hS, hK⟩))))

/-- Value counterpart to `sumInj`. -/
def valInj (j : Nat) (m : Nat) (v : HLLC.Val) : HLLC.Val :=
  if m ≤ 1 then v
  else match j with
  | 0 => .inl v
  | j' + 1 => .inr (valInj j' (m - 1) v)

/-- Step evaluation of `sumInj` on a value yields `valInj`. -/
theorem sumInj_val_eval (prog : HLLC.Prog) (n : Nat) (j m : Nat) (v : HLLC.Val) :
    HLLC.StepEval prog (n + 1) (sumInj j m (.val v)) (.val (valInj j m v)) := by
  induction j generalizing m with
  | zero =>
    simp only [sumInj, valInj]
    split
    · exact .val n v
    · exact .inlVal (.val n v)
  | succ j' ih =>
    simp only [sumInj, valInj]
    split
    · exact .val n v
    · exact .inrVal (ih (m - 1))

end LeanDev.LLBCSharp
