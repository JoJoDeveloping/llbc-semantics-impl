import LeanDev.LLBCSharp.Basic.Semantics
import LeanDev.LLBCSharp.CallFraming.ForwardSimulation
import LeanDev.HLLC

namespace LeanDev.LLBCSharp

/-! ## 1. Length Equalities for HLLC Continuation Judgments -/

mutual

/-- Statement evaluation preserves continuation length: `|S| = |K|`. -/
theorem SymEvalStmtHLLC.length_eq {prog : Prog} {prog_hllc : HLLC.Prog} {Ω : State} {s : Stmt}
    {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (h : SymEvalStmtHLLC prog prog_hllc Ω s S K e) :
    S.length = K.length := match h with
  | .reorg _ heval => SymEvalStmtHLLC.length_eq heval
  | .reorgEndMut _ heval => SymEvalStmtHLLC.length_eq heval
  | .reorgEndAbs _ heval => SymEvalStmtHLLC.length_eq heval
  | .skip _ _ => rfl
  | .seq _ hcont => (SymEvalContHLLC.length_eq hcont).2
  | .ifTrue _ heval => SymEvalStmtHLLC.length_eq heval
  | .ifFalse _ heval => SymEvalStmtHLLC.length_eq heval
  | .ifSymbolic _ _ heval₀ heval₁ => by
      simp only [List.length_append]
      rw [SymEvalStmtHLLC.length_eq heval₀, SymEvalStmtHLLC.length_eq heval₁]
  | .matchSum _ _ heval => SymEvalStmtHLLC.length_eq heval
  | .matchSymbolic _ _ _ _ heval₀ heval₁ => by
      simp only [List.length_append]
      rw [SymEvalStmtHLLC.length_eq heval₀, SymEvalStmtHLLC.length_eq heval₁]
  | .output _ _ => rfl
  | .assign _ _ _ _ _ _ _ _ => rfl
  | .assignRet _ _ _ _ _ _ _ _ => rfl
  | .ret _ _ => rfl
  | .panic _ _ => rfl
  | .brk _ _ _ => rfl
  | .cont _ _ _ => rfl
  | .loop _ hcont => (SymEvalLoopContHLLC.length_eq hcont).2
  | .callSymbolic _ _ _ _ _ _ _ _ _ _ _ => rfl
  | .join heval _ _ hlen => by
      rw [hlen]
      exact SymEvalStmtHLLC.length_eq heval
  | .loopFixpoint _ _ _ _ hcont => (SymEvalLoopContHLLC.length_eq hcont).2

/-- Sequential continuation evaluation preserves lengths: `|S₀| = |K_cont|` and `|S| = |K|`. -/
theorem SymEvalContHLLC.length_eq {prog : Prog} {prog_hllc : HLLC.Prog}
    {S₀ : List (Outcome × State)} {s₁ : Stmt} {S : List (Outcome × State)}
    {K K_cont : List HLLC.Expr}
    (h : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K_cont) :
    S₀.length = K_cont.length ∧ S.length = K.length := match h with
  | .nil _ => ⟨rfl, rfl⟩
  | .consUnit heval₁ hrest => by
      have ih := SymEvalContHLLC.length_eq hrest
      have h₁ := SymEvalStmtHLLC.length_eq heval₁
      simp only [List.length_cons, List.length_append]
      exact ⟨by rw [ih.1], by rw [h₁, ih.2]⟩
  | .consNonUnit _ hrest => by
      have ih := SymEvalContHLLC.length_eq hrest
      simp only [List.length_cons]
      exact ⟨by rw [ih.1], by rw [ih.2]⟩

/-- Loop continuation evaluation preserves lengths: `|S_exit| = |K_exit|` and `|S| = |K|`. -/
theorem SymEvalLoopContHLLC.length_eq {prog : Prog} {prog_hllc : HLLC.Prog}
    {S_exit : List (Outcome × State)} {body : Stmt} {S : List (Outcome × State)}
    {K K_exit : List HLLC.Expr}
    (h : SymEvalLoopContHLLC prog prog_hllc S_exit body S K K_exit) :
    S_exit.length = K_exit.length ∧ S.length = K.length := match h with
  | .nil _ => ⟨rfl, rfl⟩
  | .consBreakInner hrest => by
      have ih := SymEvalLoopContHLLC.length_eq hrest
      simp only [List.length_cons]
      exact ⟨by rw [ih.1], by rw [ih.2]⟩
  | .consBreakOuter hrest => by
      have ih := SymEvalLoopContHLLC.length_eq hrest
      simp only [List.length_cons]
      exact ⟨by rw [ih.1], by rw [ih.2]⟩
  | .consContinueInner hloop hrest => by
      have ih := SymEvalLoopContHLLC.length_eq hrest
      have h₁ := SymEvalStmtHLLC.length_eq hloop
      simp only [List.length_cons, List.length_append]
      exact ⟨by rw [ih.1], by rw [h₁, ih.2]⟩
  | .consContinueOuter hrest => by
      have ih := SymEvalLoopContHLLC.length_eq hrest
      simp only [List.length_cons]
      exact ⟨by rw [ih.1], by rw [ih.2]⟩
  | .consPanic hrest => by
      have ih := SymEvalLoopContHLLC.length_eq hrest
      simp only [List.length_cons]
      exact ⟨by rw [ih.1], by rw [ih.2]⟩
  | .consReturn hrest => by
      have ih := SymEvalLoopContHLLC.length_eq hrest
      simp only [List.length_cons]
      exact ⟨by rw [ih.1], by rw [ih.2]⟩

end

/-! ## 2. List Indexing Helpers for Append and Cons -/

theorem list_get_append_left {α : Type _} (xs ys : List α) (i : Nat) (hi : i < xs.length)
    (h : i < (xs ++ ys).length) :
    (xs ++ ys).get ⟨i, h⟩ = xs.get ⟨i, hi⟩ := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      exact ih i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ h)

theorem list_get_cons_succ {α : Type _} (x : α) (xs : List α) (i : Nat)
    (h : i + 1 < (x :: xs).length) :
    (x :: xs).get ⟨i + 1, h⟩ = xs.get ⟨i, Nat.lt_of_succ_lt_succ h⟩ := rfl

theorem list_get_append_right_add {α : Type _} (xs ys : List α) (j : Nat) (hj : j < ys.length)
    (h : j + xs.length < (xs ++ ys).length) :
    (xs ++ ys).get ⟨j + xs.length, h⟩ = ys.get ⟨j, hj⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih (Nat.lt_of_succ_lt_succ h)

/-! ## 3. Branch Index Correspondence for `SymEvalContHLLC` -/

/-- In `.consUnit`, branch 0 of `S₀` expands via `s₁` into branches `S₁`:
    every branch `j < S₁.length` maps to branch `j` of `S₁ ++ S_rest` with matching continuation. -/
theorem SymEvalContHLLC.index_consUnit_head {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {rest S₁ S_rest : List (Outcome × State)} {s₁ : Stmt}
    {K₁ K_rest K₀_rest : List HLLC.Expr} {k_unit : HLLC.Expr}
    (heval₁ : SymEvalStmtHLLC prog prog_hllc Ω s₁ S₁ K₁ k_unit)
    (_hrest : SymEvalContHLLC prog prog_hllc rest s₁ S_rest K_rest K₀_rest) :
    ∀ (j : Nat) (hj : j < S₁.length),
      ∃ (j' : Nat) (hj' : j' < (S₁ ++ S_rest).length)
        (hj'_k : j' < (K₁ ++ K_rest).length) (hj_k : j < K₁.length),
        (S₁ ++ S_rest).get ⟨j', hj'⟩ = S₁.get ⟨j, hj⟩ ∧
        (K₁ ++ K_rest).get ⟨j', hj'_k⟩ = K₁.get ⟨j, hj_k⟩ := by
  intro j hj
  have hlen_s₁ := SymEvalStmtHLLC.length_eq heval₁
  have hj_k : j < K₁.length := by omega
  have hj' : j < (S₁ ++ S_rest).length := by simp [List.length_append]; omega
  have hj'_k : j < (K₁ ++ K_rest).length := by simp [List.length_append]; omega
  refine ⟨j, hj', hj'_k, hj_k, ?_, ?_⟩
  · exact list_get_append_left S₁ S_rest j hj hj'
  · exact list_get_append_left K₁ K_rest j hj_k hj'_k

/-- In `.consUnit`, branches from `rest` are shifted by `S₁.length` into `S₁ ++ S_rest`. -/
theorem SymEvalContHLLC.index_consUnit_tail {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {rest S₁ S_rest : List (Outcome × State)} {s₁ : Stmt}
    {K₁ K_rest K₀_rest : List HLLC.Expr} {k_unit : HLLC.Expr}
    (heval₁ : SymEvalStmtHLLC prog prog_hllc Ω s₁ S₁ K₁ k_unit)
    (_hrest : SymEvalContHLLC prog prog_hllc rest s₁ S_rest K_rest K₀_rest)
    (j_rest : Nat) (hj_rest : j_rest < S_rest.length) (hj_k_rest : j_rest < K_rest.length) :
    ∃ (j' : Nat) (hj' : j' < (S₁ ++ S_rest).length)
      (hj'_k : j' < (K₁ ++ K_rest).length),
      (S₁ ++ S_rest).get ⟨j', hj'⟩ = S_rest.get ⟨j_rest, hj_rest⟩ ∧
      (K₁ ++ K_rest).get ⟨j', hj'_k⟩ = K_rest.get ⟨j_rest, hj_k_rest⟩ := by
  have hlen_s₁ := SymEvalStmtHLLC.length_eq heval₁
  have hj' : j_rest + S₁.length < (S₁ ++ S_rest).length := by
    simp [List.length_append]; omega
  have hj'_k : j_rest + S₁.length < (K₁ ++ K_rest).length := by
    rw [hlen_s₁]; simp [List.length_append]; omega
  refine ⟨j_rest + S₁.length, hj', hj'_k, ?_, ?_⟩
  · exact list_get_append_right_add S₁ S_rest j_rest hj_rest hj'
  · have h_k_lt : j_rest + K₁.length < (K₁ ++ K_rest).length := by rw [List.length_append]; omega
    have h_idx : (⟨j_rest + S₁.length, hj'_k⟩ : Fin (K₁ ++ K_rest).length) = ⟨j_rest + K₁.length, h_k_lt⟩ := by
      apply Fin.ext
      dsimp
      omega
    rw [h_idx]
    exact list_get_append_right_add K₁ K_rest j_rest hj_k_rest h_k_lt

/-- In `.consNonUnit`, branch 0 has non-unit outcome `r` and is preserved at index 0 of `(r, Ω) :: S_rest`. -/
theorem SymEvalContHLLC.index_consNonUnit_head {prog : Prog} {prog_hllc : HLLC.Prog}
    {r : Outcome} {Ω : State} {rest S_rest : List (Outcome × State)} {s₁ : Stmt}
    {K_rest K₀_rest : List HLLC.Expr} {k : HLLC.Expr}
    (_hr : r ≠ .unit)
    (_hrest : SymEvalContHLLC prog prog_hllc rest s₁ S_rest K_rest K₀_rest) :
    ∃ (j' : Nat) (hj' : j' < ((r, Ω) :: S_rest).length)
      (hj'_k : j' < (k :: K_rest).length),
      ((r, Ω) :: S_rest).get ⟨j', hj'⟩ = (r, Ω) ∧
      (k :: K_rest).get ⟨j', hj'_k⟩ = k := by
  refine ⟨0, by simp, by simp, rfl, rfl⟩

/-- In `.consNonUnit`, branches from `rest` are shifted by 1 into `(r, Ω) :: S_rest`. -/
theorem SymEvalContHLLC.index_consNonUnit_tail {prog : Prog} {prog_hllc : HLLC.Prog}
    {r : Outcome} {Ω : State} {rest S_rest : List (Outcome × State)} {s₁ : Stmt}
    {K_rest K₀_rest : List HLLC.Expr} {k : HLLC.Expr}
    (_hr : r ≠ .unit)
    (_hrest : SymEvalContHLLC prog prog_hllc rest s₁ S_rest K_rest K₀_rest)
    (j_rest : Nat) (hj_rest : j_rest < S_rest.length) (hj_k_rest : j_rest < K_rest.length) :
    ∃ (j' : Nat) (hj' : j' < ((r, Ω) :: S_rest).length)
      (hj'_k : j' < (k :: K_rest).length),
      ((r, Ω) :: S_rest).get ⟨j', hj'⟩ = S_rest.get ⟨j_rest, hj_rest⟩ ∧
      (k :: K_rest).get ⟨j', hj'_k⟩ = K_rest.get ⟨j_rest, hj_k_rest⟩ := by
  have hj' : j_rest + 1 < ((r, Ω) :: S_rest).length := by simp; omega
  have hj'_k : j_rest + 1 < (k :: K_rest).length := by simp; omega
  refine ⟨j_rest + 1, hj', hj'_k, ?_, ?_⟩
  · exact list_get_cons_succ (r, Ω) S_rest j_rest hj'
  · exact list_get_cons_succ k K_rest j_rest hj'_k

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
  induction S₀ generalizing s₁ S K K_cont i with
  | nil => nomatch hi
  | cons hd tl ih =>
    cases hcont with
    | consUnit heval₁ hrest =>
      cases i with
      | zero =>
        left
        refine ⟨rfl, _, _, heval₁, fun j hj _hj_k => ?_⟩
        obtain ⟨j', hj', hj'_k, _, hS, hK⟩ := SymEvalContHLLC.index_consUnit_head heval₁ hrest j hj
        exact ⟨j', hj', hj'_k, hS, hK⟩
      | succ i' =>
        have hi' := Nat.lt_of_succ_lt_succ hi
        have hi'_k := Nat.lt_of_succ_lt_succ hi_k
        have ih_rec := ih hrest i' hi' hi'_k
        rcases ih_rec with ⟨hunit, S_sub, K_sub, heval_sub, hbranches⟩ | ⟨hnonunit, j_rest, hj_rest, hj_k_rest, hS_rest, hK_rest⟩
        · left
          refine ⟨hunit, S_sub, K_sub, heval_sub, fun j hj hj_k => ?_⟩
          obtain ⟨j_rest, hj_rest, hj_k_rest, hS_sub, hK_sub⟩ := hbranches j hj hj_k
          obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalContHLLC.index_consUnit_tail heval₁ hrest j_rest hj_rest hj_k_rest
          exact ⟨j', hj', hj'_k, hS'.trans hS_sub, hK'.trans hK_sub⟩
        · right
          obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalContHLLC.index_consUnit_tail heval₁ hrest j_rest hj_rest hj_k_rest
          exact ⟨hnonunit, j', hj', hj'_k, hS'.trans hS_rest, hK'.trans hK_rest⟩
    | consNonUnit hr hrest =>
      cases i with
      | zero =>
        right
        obtain ⟨j', hj', hj'_k, hS, hK⟩ := SymEvalContHLLC.index_consNonUnit_head hr hrest
        exact ⟨hr, j', hj', hj'_k, hS, hK⟩
      | succ i' =>
        have hi' := Nat.lt_of_succ_lt_succ hi
        have hi'_k := Nat.lt_of_succ_lt_succ hi_k
        have ih_rec := ih hrest i' hi' hi'_k
        rcases ih_rec with ⟨hunit, S_sub, K_sub, heval_sub, hbranches⟩ | ⟨hnonunit, j_rest, hj_rest, hj_k_rest, hS_rest, hK_rest⟩
        · left
          refine ⟨hunit, S_sub, K_sub, heval_sub, fun j hj hj_k => ?_⟩
          obtain ⟨j_rest, hj_rest, hj_k_rest, hS_sub, hK_sub⟩ := hbranches j hj hj_k
          obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalContHLLC.index_consNonUnit_tail hr hrest j_rest hj_rest hj_k_rest
          exact ⟨j', hj', hj'_k, hS'.trans hS_sub, hK'.trans hK_sub⟩
        · right
          obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalContHLLC.index_consNonUnit_tail hr hrest j_rest hj_rest hj_k_rest
          exact ⟨hnonunit, j', hj', hj'_k, hS'.trans hS_rest, hK'.trans hK_rest⟩

/-! ## 4. Branch Index Correspondence for `SymEvalLoopContHLLC` -/

/-- In `.consContinueInner`, branch 0 expands via loop body `hloop` into branches `S_loop`. -/
theorem SymEvalLoopContHLLC.index_continueInner_head {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {rest S_loop S_rest : List (Outcome × State)} {s : Stmt}
    {K_loop K_rest K_exit_rest : List HLLC.Expr} {e_loop : HLLC.Expr}
    (hloop : SymEvalStmtHLLC prog prog_hllc Ω (.loop s) S_loop K_loop e_loop)
    (_hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
    ∀ (l : Nat) (hl : l < S_loop.length),
      ∃ (j' : Nat) (hj' : j' < (S_loop ++ S_rest).length)
        (hj'_k : j' < (K_loop ++ K_rest).length) (hl_k : l < K_loop.length),
        (S_loop ++ S_rest).get ⟨j', hj'⟩ = S_loop.get ⟨l, hl⟩ ∧
        (K_loop ++ K_rest).get ⟨j', hj'_k⟩ = K_loop.get ⟨l, hl_k⟩ := by
  intro l hl
  have hlen := SymEvalStmtHLLC.length_eq hloop
  have hl_k : l < K_loop.length := by omega
  have hj' : l < (S_loop ++ S_rest).length := by simp [List.length_append]; omega
  have hj'_k : l < (K_loop ++ K_rest).length := by simp [List.length_append]; omega
  refine ⟨l, hj', hj'_k, hl_k, ?_, ?_⟩
  · exact list_get_append_left S_loop S_rest l hl hj'
  · exact list_get_append_left K_loop K_rest l hl_k hj'_k

/-- In `.consContinueInner`, tail branches from `rest` are shifted by `S_loop.length`. -/
theorem SymEvalLoopContHLLC.index_continueInner_tail {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {rest S_loop S_rest : List (Outcome × State)} {s : Stmt}
    {K_loop K_rest K_exit_rest : List HLLC.Expr} {e_loop : HLLC.Expr}
    (hloop : SymEvalStmtHLLC prog prog_hllc Ω (.loop s) S_loop K_loop e_loop)
    (_hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest)
    (j_rest : Nat) (hj_rest : j_rest < S_rest.length) (hj_k_rest : j_rest < K_rest.length) :
    ∃ (j' : Nat) (hj' : j' < (S_loop ++ S_rest).length)
      (hj'_k : j' < (K_loop ++ K_rest).length),
      (S_loop ++ S_rest).get ⟨j', hj'⟩ = S_rest.get ⟨j_rest, hj_rest⟩ ∧
      (K_loop ++ K_rest).get ⟨j', hj'_k⟩ = K_rest.get ⟨j_rest, hj_k_rest⟩ := by
  have hlen := SymEvalStmtHLLC.length_eq hloop
  have hj' : j_rest + S_loop.length < (S_loop ++ S_rest).length := by
    simp [List.length_append]; omega
  have hj'_k : j_rest + S_loop.length < (K_loop ++ K_rest).length := by
    rw [hlen]; simp [List.length_append]; omega
  refine ⟨j_rest + S_loop.length, hj', hj'_k, ?_, ?_⟩
  · exact list_get_append_right_add S_loop S_rest j_rest hj_rest hj'
  · have h_k_lt : j_rest + K_loop.length < (K_loop ++ K_rest).length := by rw [List.length_append]; omega
    have h_idx : (⟨j_rest + S_loop.length, hj'_k⟩ : Fin (K_loop ++ K_rest).length) = ⟨j_rest + K_loop.length, h_k_lt⟩ := by
      apply Fin.ext
      dsimp
      omega
    rw [h_idx]
    exact list_get_append_right_add K_loop K_rest j_rest hj_k_rest h_k_lt

/-- Tail shifting for single-element cons constructors in `SymEvalLoopContHLLC`. -/
theorem SymEvalLoopContHLLC.index_cons_tail {α β : Type _} (x : α) (xs : List α) (y : β) (ys : List β)
    (j_rest : Nat) (hj_rest : j_rest < xs.length) (hj_k_rest : j_rest < ys.length) :
    ∃ (j' : Nat) (hj' : j' < (x :: xs).length)
      (hj'_k : j' < (y :: ys).length),
      (x :: xs).get ⟨j', hj'⟩ = xs.get ⟨j_rest, hj_rest⟩ ∧
      (y :: ys).get ⟨j', hj'_k⟩ = ys.get ⟨j_rest, hj_k_rest⟩ := by
  have hj' : j_rest + 1 < (x :: xs).length := by simp; omega
  have hj'_k : j_rest + 1 < (y :: ys).length := by simp; omega
  refine ⟨j_rest + 1, hj', hj'_k, ?_, ?_⟩
  · exact list_get_cons_succ x xs j_rest hj'
  · exact list_get_cons_succ y ys j_rest hj'_k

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
  induction S_exit generalizing body S K K_exit i with
  | nil => nomatch hi
  | cons hd tl ih =>
    cases hcont with
    | consBreakInner hrest =>
      cases i with
      | zero =>
        left
        exact ⟨rfl, 0, by simp, by simp, rfl, rfl⟩
      | succ i' =>
        have hi' := Nat.lt_of_succ_lt_succ hi
        have hi'_k := Nat.lt_of_succ_lt_succ hi_k
        have ih_rec := ih hrest i' hi' hi'_k
        rcases ih_rec with ⟨h₁, j, hj, hj_k, hS, hK⟩ | ⟨n, h₁, j, hj, hj_k, hS, hK⟩ | ⟨h₁, S_l, K_l, e_l, hloop, heq_e, hbranches⟩ | ⟨n, h₁, j, hj, hj_k, hS, hK⟩ | ⟨h₁, j, hj, hj_k, hS, hK⟩ | ⟨h₁, j, hj, hj_k, hS, hK⟩
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail (.unit, _) _ _ _ j hj hj_k
          exact Or.inl ⟨h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail (.unit, _) _ _ _ j hj hj_k
          exact Or.inr (Or.inl ⟨n, h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩)
        · refine Or.inr (Or.inr (Or.inl ⟨h₁, S_l, K_l, e_l, hloop, heq_e, fun l hl hl_k => ?_⟩))
          obtain ⟨j_sub, hj_sub, hj_k_sub, hS_sub, hK_sub⟩ := hbranches l hl hl_k
          obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail (.unit, _) _ _ _ j_sub hj_sub hj_k_sub
          exact ⟨j', hj', hj'_k, hS'.trans hS_sub, hK'.trans hK_sub⟩
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail (.unit, _) _ _ _ j hj hj_k
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩)))
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail (.unit, _) _ _ _ j hj hj_k
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩))))
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail (.unit, _) _ _ _ j hj hj_k
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩))))
    | consBreakOuter hrest =>
      cases i with
      | zero =>
        exact Or.inr (Or.inl ⟨_, rfl, 0, by simp, by simp, rfl, rfl⟩)
      | succ i' =>
        have hi' := Nat.lt_of_succ_lt_succ hi
        have hi'_k := Nat.lt_of_succ_lt_succ hi_k
        have ih_rec := ih hrest i' hi' hi'_k
        rcases ih_rec with ⟨h₁, j, hj, hj_k, hS, hK⟩ | ⟨n', h₁, j, hj, hj_k, hS, hK⟩ | ⟨h₁, S_l, K_l, e_l, hloop, heq_e, hbranches⟩ | ⟨n', h₁, j, hj, hj_k, hS, hK⟩ | ⟨h₁, j, hj, hj_k, hS, hK⟩ | ⟨h₁, j, hj, hj_k, hS, hK⟩
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail _ _ _ _ j hj hj_k
          exact Or.inl ⟨h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail _ _ _ _ j hj hj_k
          exact Or.inr (Or.inl ⟨n', h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩)
        · refine Or.inr (Or.inr (Or.inl ⟨h₁, S_l, K_l, e_l, hloop, heq_e, fun l hl hl_k => ?_⟩))
          obtain ⟨j_sub, hj_sub, hj_k_sub, hS_sub, hK_sub⟩ := hbranches l hl hl_k
          obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail _ _ _ _ j_sub hj_sub hj_k_sub
          exact ⟨j', hj', hj'_k, hS'.trans hS_sub, hK'.trans hK_sub⟩
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail _ _ _ _ j hj hj_k
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n', h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩)))
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail _ _ _ _ j hj hj_k
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩))))
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail _ _ _ _ j hj hj_k
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩))))
    | consContinueInner hloop hrest =>
      cases i with
      | zero =>
        refine Or.inr (Or.inr (Or.inl ⟨rfl, _, _, _, hloop, rfl, fun l hl _hl_k => ?_⟩))
        obtain ⟨j', hj', hj'_k, _, hS, hK⟩ := SymEvalLoopContHLLC.index_continueInner_head hloop hrest l hl
        exact ⟨j', hj', hj'_k, hS, hK⟩
      | succ i' =>
        have hi' := Nat.lt_of_succ_lt_succ hi
        have hi'_k := Nat.lt_of_succ_lt_succ hi_k
        have ih_rec := ih hrest i' hi' hi'_k
        rcases ih_rec with ⟨h₁, j, hj, hj_k, hS, hK⟩ | ⟨n, h₁, j, hj, hj_k, hS, hK⟩ | ⟨h₁, S_l, K_l, e_l, hloop', heq_e, hbranches⟩ | ⟨n, h₁, j, hj, hj_k, hS, hK⟩ | ⟨h₁, j, hj, hj_k, hS, hK⟩ | ⟨h₁, j, hj, hj_k, hS, hK⟩
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_continueInner_tail hloop hrest j hj hj_k
          exact Or.inl ⟨h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_continueInner_tail hloop hrest j hj hj_k
          exact Or.inr (Or.inl ⟨n, h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩)
        · refine Or.inr (Or.inr (Or.inl ⟨h₁, S_l, K_l, e_l, hloop', heq_e, fun l hl hl_k => ?_⟩))
          obtain ⟨j_sub, hj_sub, hj_k_sub, hS_sub, hK_sub⟩ := hbranches l hl hl_k
          obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_continueInner_tail hloop hrest j_sub hj_sub hj_k_sub
          exact ⟨j', hj', hj'_k, hS'.trans hS_sub, hK'.trans hK_sub⟩
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_continueInner_tail hloop hrest j hj hj_k
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩)))
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_continueInner_tail hloop hrest j hj hj_k
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩))))
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_continueInner_tail hloop hrest j hj hj_k
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩))))
    | consContinueOuter hrest =>
      cases i with
      | zero =>
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, 0, by simp, by simp, rfl, rfl⟩)))
      | succ i' =>
        have hi' := Nat.lt_of_succ_lt_succ hi
        have hi'_k := Nat.lt_of_succ_lt_succ hi_k
        have ih_rec := ih hrest i' hi' hi'_k
        rcases ih_rec with ⟨h₁, j, hj, hj_k, hS, hK⟩ | ⟨n', h₁, j, hj, hj_k, hS, hK⟩ | ⟨h₁, S_l, K_l, e_l, hloop, heq_e, hbranches⟩ | ⟨n', h₁, j, hj, hj_k, hS, hK⟩ | ⟨h₁, j, hj, hj_k, hS, hK⟩ | ⟨h₁, j, hj, hj_k, hS, hK⟩
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail _ _ _ _ j hj hj_k
          exact Or.inl ⟨h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail _ _ _ _ j hj hj_k
          exact Or.inr (Or.inl ⟨n', h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩)
        · refine Or.inr (Or.inr (Or.inl ⟨h₁, S_l, K_l, e_l, hloop, heq_e, fun l hl hl_k => ?_⟩))
          obtain ⟨j_sub, hj_sub, hj_k_sub, hS_sub, hK_sub⟩ := hbranches l hl hl_k
          obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail _ _ _ _ j_sub hj_sub hj_k_sub
          exact ⟨j', hj', hj'_k, hS'.trans hS_sub, hK'.trans hK_sub⟩
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail _ _ _ _ j hj hj_k
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n', h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩)))
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail _ _ _ _ j hj hj_k
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩))))
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail _ _ _ _ j hj hj_k
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩))))
    | consPanic hrest =>
      cases i with
      | zero =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 0, by simp, by simp, rfl, rfl⟩))))
      | succ i' =>
        have hi' := Nat.lt_of_succ_lt_succ hi
        have hi'_k := Nat.lt_of_succ_lt_succ hi_k
        have ih_rec := ih hrest i' hi' hi'_k
        rcases ih_rec with ⟨h₁, j, hj, hj_k, hS, hK⟩ | ⟨n, h₁, j, hj, hj_k, hS, hK⟩ | ⟨h₁, S_l, K_l, e_l, hloop, heq_e, hbranches⟩ | ⟨n, h₁, j, hj, hj_k, hS, hK⟩ | ⟨h₁, j, hj, hj_k, hS, hK⟩ | ⟨h₁, j, hj, hj_k, hS, hK⟩
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail (.panic, _) _ _ _ j hj hj_k
          exact Or.inl ⟨h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail (.panic, _) _ _ _ j hj hj_k
          exact Or.inr (Or.inl ⟨n, h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩)
        · refine Or.inr (Or.inr (Or.inl ⟨h₁, S_l, K_l, e_l, hloop, heq_e, fun l hl hl_k => ?_⟩))
          obtain ⟨j_sub, hj_sub, hj_k_sub, hS_sub, hK_sub⟩ := hbranches l hl hl_k
          obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail (.panic, _) _ _ _ j_sub hj_sub hj_k_sub
          exact ⟨j', hj', hj'_k, hS'.trans hS_sub, hK'.trans hK_sub⟩
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail (.panic, _) _ _ _ j hj hj_k
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩)))
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail (.panic, _) _ _ _ j hj hj_k
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩))))
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail (.panic, _) _ _ _ j hj hj_k
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩))))
    | consReturn hrest =>
      cases i with
      | zero =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, 0, by simp, by simp, rfl, rfl⟩))))
      | succ i' =>
        have hi' := Nat.lt_of_succ_lt_succ hi
        have hi'_k := Nat.lt_of_succ_lt_succ hi_k
        have ih_rec := ih hrest i' hi' hi'_k
        rcases ih_rec with ⟨h₁, j, hj, hj_k, hS, hK⟩ | ⟨n, h₁, j, hj, hj_k, hS, hK⟩ | ⟨h₁, S_l, K_l, e_l, hloop, heq_e, hbranches⟩ | ⟨n, h₁, j, hj, hj_k, hS, hK⟩ | ⟨h₁, j, hj, hj_k, hS, hK⟩ | ⟨h₁, j, hj, hj_k, hS, hK⟩
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail (.ret, _) _ _ _ j hj hj_k
          exact Or.inl ⟨h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail (.ret, _) _ _ _ j hj hj_k
          exact Or.inr (Or.inl ⟨n, h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩)
        · refine Or.inr (Or.inr (Or.inl ⟨h₁, S_l, K_l, e_l, hloop, heq_e, fun l hl hl_k => ?_⟩))
          obtain ⟨j_sub, hj_sub, hj_k_sub, hS_sub, hK_sub⟩ := hbranches l hl hl_k
          obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail (.ret, _) _ _ _ j_sub hj_sub hj_k_sub
          exact ⟨j', hj', hj'_k, hS'.trans hS_sub, hK'.trans hK_sub⟩
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail (.ret, _) _ _ _ j hj hj_k
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩)))
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail (.ret, _) _ _ _ j hj hj_k
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩))))
        · obtain ⟨j', hj', hj'_k, hS', hK'⟩ := SymEvalLoopContHLLC.index_cons_tail (.ret, _) _ _ _ j hj hj_k
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, j', hj', hj'_k, hS'.trans hS, hK'.trans hK⟩))))

/-! ## Section 5: Evaluation Lemmas for sumInj and matchExit -/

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
    dsimp [sumInj, valInj]
    split
    · exact HLLC.StepEval.val n v
    · exact HLLC.StepEval.inlVal (HLLC.StepEval.val n v)
  | succ j' ih =>
    dsimp [sumInj, valInj]
    split
    · exact HLLC.StepEval.val n v
    · exact HLLC.StepEval.inrVal (ih (m - 1))

/-- Reduction of `valInj 0 m v` when `1 < m`. -/
theorem valInj_zero_of_gt_one {m : Nat} (hm : 1 < m) (v : HLLC.Val) :
    valInj 0 m v = .inl v := by
  dsimp [valInj]
  split
  · rename_i hle; omega
  · rfl

/-- Reduction of `valInj (j + 1) m v` when `1 < m`. -/
theorem valInj_succ_of_gt_one (j : Nat) {m : Nat} (hm : 1 < m) (v : HLLC.Val) :
    valInj (j + 1) m v = .inr (valInj j (m - 1) v) := by
  dsimp [valInj]
  split
  · rename_i hle; omega
  · rfl

/-- Value expressions are invariant under substitution. -/
theorem subst_val (x : String) (v : HLLC.Val) (w : HLLC.Val) :
    (HLLC.Expr.val w).subst x v = HLLC.Expr.val w := rfl

/-- Evaluating `matchExit` with a singleton continuation vector for `sumInj`. -/
theorem matchExit_sumInj_singleton (prog : HLLC.Prog) (n : Nat) (k : HLLC.Expr)
    (v : HLLC.Val) (depth : Nat) (res : HLLC.Result)
    (hk : HLLC.StepEval prog n k res) :
    HLLC.StepEval prog n (matchExit (sumInj 0 1 (.val v)) [k] depth) res := by
  dsimp [sumInj, matchExit]
  exact hk

/-- Evaluating `matchExit` with a singleton continuation vector for value scrutinee. -/
theorem matchExit_val_singleton (prog : HLLC.Prog) (n : Nat) (k : HLLC.Expr)
    (v : HLLC.Val) (depth : Nat) (res : HLLC.Result)
    (hk : HLLC.StepEval prog n k res) :
    HLLC.StepEval prog n (matchExit (.val (valInj 0 1 v)) [k] depth) res := by
  dsimp [valInj, matchExit]
  exact hk

/-- Evaluating `matchExit` head branch for pair continuation with `sumInj`. -/
theorem matchExit_sumInj_pair_head (prog : HLLC.Prog) (n : Nat) (k₀ k₁ : HLLC.Expr)
    (v : HLLC.Val) (depth : Nat) (res : HLLC.Result)
    (hk : HLLC.StepEval prog (n + 1) (k₀.subst s!"_exit_{depth}" v) res) :
    HLLC.StepEval prog (n + 1) (matchExit (sumInj 0 2 (.val v)) [k₀, k₁] depth) res := by
  dsimp [sumInj, matchExit]
  exact HLLC.StepEval.matchInl (HLLC.StepEval.inlVal (HLLC.StepEval.val n v)) hk

/-- Evaluating `matchExit` tail branch for pair continuation with `sumInj`. -/
theorem matchExit_sumInj_pair_tail (prog : HLLC.Prog) (n : Nat) (k₀ k₁ : HLLC.Expr)
    (v : HLLC.Val) (depth : Nat) (res : HLLC.Result)
    (hk : HLLC.StepEval prog (n + 1) (k₁.subst s!"_exit_rest_{depth}" v) res) :
    HLLC.StepEval prog (n + 1) (matchExit (sumInj 1 2 (.val v)) [k₀, k₁] depth) res := by
  dsimp [sumInj, matchExit]
  exact HLLC.StepEval.matchInr (HLLC.StepEval.inrVal (HLLC.StepEval.val n v)) hk

/-- Evaluating `matchExit` head branch for pair continuation with value scrutinee. -/
theorem matchExit_val_pair_head (prog : HLLC.Prog) (n : Nat) (k₀ k₁ : HLLC.Expr)
    (v : HLLC.Val) (depth : Nat) (res : HLLC.Result)
    (hk : HLLC.StepEval prog (n + 1) (k₀.subst s!"_exit_{depth}" v) res) :
    HLLC.StepEval prog (n + 1) (matchExit (.val (valInj 0 2 v)) [k₀, k₁] depth) res := by
  dsimp [valInj, matchExit]
  exact HLLC.StepEval.matchInl (HLLC.StepEval.val n (.inl v)) hk

/-- Evaluating `matchExit` tail branch for pair continuation with value scrutinee. -/
theorem matchExit_val_pair_tail (prog : HLLC.Prog) (n : Nat) (k₀ k₁ : HLLC.Expr)
    (v : HLLC.Val) (depth : Nat) (res : HLLC.Result)
    (hk : HLLC.StepEval prog (n + 1) (k₁.subst s!"_exit_rest_{depth}" v) res) :
    HLLC.StepEval prog (n + 1) (matchExit (.val (valInj 1 2 v)) [k₀, k₁] depth) res := by
  dsimp [valInj, matchExit]
  exact HLLC.StepEval.matchInr (HLLC.StepEval.val n (.inr v)) hk

/-- Evaluating `matchExit` head branch for general continuation list with `sumInj`. -/
theorem matchExit_sumInj_cons_head (prog : HLLC.Prog) (n : Nat) (k : HLLC.Expr) (k' : HLLC.Expr) (ks : List HLLC.Expr)
    (v : HLLC.Val) (depth : Nat) (res : HLLC.Result)
    (hk : HLLC.StepEval prog (n + 1) (k.subst s!"_exit_{depth}" v) res) :
    HLLC.StepEval prog (n + 1) (matchExit (sumInj 0 (ks.length + 2) (.val v)) (k :: k' :: ks) depth) res := by
  dsimp [sumInj, matchExit]
  exact HLLC.StepEval.matchInl (HLLC.StepEval.inlVal (HLLC.StepEval.val n v)) hk

/-- Evaluating `matchExit` step for general continuation list with `sumInj`. -/
theorem matchExit_sumInj_cons_step (prog : HLLC.Prog) (n : Nat) (j : Nat)
    (k : HLLC.Expr) (k' : HLLC.Expr) (ks : List HLLC.Expr)
    (v : HLLC.Val) (depth : Nat) (res : HLLC.Result)
    (hrest : HLLC.StepEval prog (n + 1)
      ((matchExit (.var s!"_exit_rest_{depth}") (k' :: ks) (depth + 1)).subst
        s!"_exit_rest_{depth}" (valInj j (ks.length + 1) v)) res) :
    HLLC.StepEval prog (n + 1) (matchExit (sumInj (j + 1) (ks.length + 2) (.val v)) (k :: k' :: ks) depth) res := by
  dsimp [sumInj, matchExit]
  exact HLLC.StepEval.matchInr (HLLC.StepEval.inrVal (sumInj_val_eval prog n j (ks.length + 1) v)) hrest

/-- Evaluating `matchExit` head branch for general continuation list with value scrutinee. -/
theorem matchExit_val_cons_head (prog : HLLC.Prog) (n : Nat) (k : HLLC.Expr) (k' : HLLC.Expr) (ks : List HLLC.Expr)
    (v : HLLC.Val) (depth : Nat) (res : HLLC.Result)
    (hk : HLLC.StepEval prog (n + 1) (k.subst s!"_exit_{depth}" v) res) :
    HLLC.StepEval prog (n + 1) (matchExit (.val (valInj 0 (ks.length + 2) v)) (k :: k' :: ks) depth) res := by
  dsimp [valInj, matchExit]
  exact HLLC.StepEval.matchInl (HLLC.StepEval.val n (.inl v)) hk

/-- Evaluating `matchExit` step for general continuation list with value scrutinee. -/
theorem matchExit_val_cons_step (prog : HLLC.Prog) (n : Nat) (j : Nat)
    (k : HLLC.Expr) (k' : HLLC.Expr) (ks : List HLLC.Expr)
    (v : HLLC.Val) (depth : Nat) (res : HLLC.Result)
    (hrest : HLLC.StepEval prog (n + 1)
      ((matchExit (.var s!"_exit_rest_{depth}") (k' :: ks) (depth + 1)).subst
        s!"_exit_rest_{depth}" (valInj j (ks.length + 1) v)) res) :
    HLLC.StepEval prog (n + 1) (matchExit (.val (valInj (j + 1) (ks.length + 2) v)) (k :: k' :: ks) depth) res := by
  dsimp [valInj, matchExit]
  exact HLLC.StepEval.matchInr (HLLC.StepEval.val n (.inr (valInj j (ks.length + 1) v))) hrest

/-- Head evaluation for closed pair continuation under `sumInj`. -/
theorem matchExit_sumInj_pair_head_closed (prog : HLLC.Prog) (n : Nat) (k₀ k₁ : HLLC.Expr)
    (v : HLLC.Val) (depth : Nat) (res : HLLC.Result)
    (hk : HLLC.StepEval prog (n + 1) k₀ res)
    (hsubst : k₀.subst s!"_exit_{depth}" v = k₀) :
    HLLC.StepEval prog (n + 1) (matchExit (sumInj 0 2 (.val v)) [k₀, k₁] depth) res := by
  apply matchExit_sumInj_pair_head
  rw [hsubst]
  exact hk

/-- Tail evaluation for closed pair continuation under `sumInj`. -/
theorem matchExit_sumInj_pair_tail_closed (prog : HLLC.Prog) (n : Nat) (k₀ k₁ : HLLC.Expr)
    (v : HLLC.Val) (depth : Nat) (res : HLLC.Result)
    (hk : HLLC.StepEval prog (n + 1) k₁ res)
    (hsubst : k₁.subst s!"_exit_rest_{depth}" v = k₁) :
    HLLC.StepEval prog (n + 1) (matchExit (sumInj 1 2 (.val v)) [k₀, k₁] depth) res := by
  apply matchExit_sumInj_pair_tail
  rw [hsubst]
  exact hk

/-- Head evaluation for closed pair continuation under value scrutinee. -/
theorem matchExit_val_pair_head_closed (prog : HLLC.Prog) (n : Nat) (k₀ k₁ : HLLC.Expr)
    (v : HLLC.Val) (depth : Nat) (res : HLLC.Result)
    (hk : HLLC.StepEval prog (n + 1) k₀ res)
    (hsubst : k₀.subst s!"_exit_{depth}" v = k₀) :
    HLLC.StepEval prog (n + 1) (matchExit (.val (valInj 0 2 v)) [k₀, k₁] depth) res := by
  apply matchExit_val_pair_head
  rw [hsubst]
  exact hk

/-- Tail evaluation for closed pair continuation under value scrutinee. -/
theorem matchExit_val_pair_tail_closed (prog : HLLC.Prog) (n : Nat) (k₀ k₁ : HLLC.Expr)
    (v : HLLC.Val) (depth : Nat) (res : HLLC.Result)
    (hk : HLLC.StepEval prog (n + 1) k₁ res)
    (hsubst : k₁.subst s!"_exit_rest_{depth}" v = k₁) :
    HLLC.StepEval prog (n + 1) (matchExit (.val (valInj 1 2 v)) [k₀, k₁] depth) res := by
  apply matchExit_val_pair_tail
  rw [hsubst]
  exact hk

/-- Head evaluation for closed continuation list under `sumInj`. -/
theorem matchExit_sumInj_cons_head_closed (prog : HLLC.Prog) (n : Nat) (k : HLLC.Expr) (k' : HLLC.Expr) (ks : List HLLC.Expr)
    (v : HLLC.Val) (depth : Nat) (res : HLLC.Result)
    (hk : HLLC.StepEval prog (n + 1) k res)
    (hsubst : k.subst s!"_exit_{depth}" v = k) :
    HLLC.StepEval prog (n + 1) (matchExit (sumInj 0 (ks.length + 2) (.val v)) (k :: k' :: ks) depth) res := by
  apply matchExit_sumInj_cons_head
  rw [hsubst]
  exact hk

/-- Head evaluation for closed continuation list under value scrutinee. -/
theorem matchExit_val_cons_head_closed (prog : HLLC.Prog) (n : Nat) (k : HLLC.Expr) (k' : HLLC.Expr) (ks : List HLLC.Expr)
    (v : HLLC.Val) (depth : Nat) (res : HLLC.Result)
    (hk : HLLC.StepEval prog (n + 1) k res)
    (hsubst : k.subst s!"_exit_{depth}" v = k) :
    HLLC.StepEval prog (n + 1) (matchExit (.val (valInj 0 (ks.length + 2) v)) (k :: k' :: ks) depth) res := by
  apply matchExit_val_cons_head
  rw [hsubst]
  exact hk

end LeanDev.LLBCSharp
