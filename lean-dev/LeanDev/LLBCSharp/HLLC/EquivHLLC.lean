/-
  Equivalence between `SymEvalStmt` (LLBC# multi-path symbolic evaluation)
  and `SymEvalStmtHLLC` (symbolic evaluation with HLLC extraction).
-/
import LeanDev.LLBCSharp.HLLC.Basic.Semantics
import LeanDev.HLLC

namespace LeanDev.LLBCSharp

/-! ## Helper Lemmas for List Splitting -/

theorem list_split_len {α : Type _} (l : List α) (n m : Nat) (hlen : l.length = n + m) :
    (l.take n).length = n ∧ (l.drop n).length = m ∧ l.take n ++ l.drop n = l := by
  have hle : n ≤ l.length := by omega
  refine ⟨by simp [hle], by simp [hlen], List.take_append_drop n l⟩

theorem list_singleton {α : Type _} (l : List α) (hlen : l.length = 1) :
    ∃ x, l = [x] := by
  match l with
  | [x] => exact ⟨x, rfl⟩
  | [] => simp at hlen
  | _ :: _ :: _ => simp at hlen


/-! ## Step Splitting Helpers for Branching Judgments -/

theorem symEvalStmtHLLC_ifSymbolic {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω Ω' : State} {op : Operand} {v : Val} {σ : SymId}
    {s₀ s₁ : Stmt} {S₀ S₁ : List (Outcome × State)}
    (hcond : EvalOp .llbcSharp Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
    {K : List HLLC.Expr} (hK : K.length = (S₀ ++ S₁).length)
    (ih₀ : ∀ (K₀ : List HLLC.Expr), K₀.length = S₀.length →
      ∃ e₀, SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .true) s₀ S₀ K₀ e₀)
    (ih₁ : ∀ (K₁ : List HLLC.Expr), K₁.length = S₁.length →
      ∃ e₁, SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .false) s₁ S₁ K₁ e₁) :
    ∃ e, SymEvalStmtHLLC prog prog_hllc Ω (.ite op s₀ s₁) (S₀ ++ S₁) K e := by
  have ⟨hlen₀, hlen₁, hcat⟩ := list_split_len K S₀.length S₁.length (by simpa using hK)
  obtain ⟨e₀, he₀⟩ := ih₀ (K.take S₀.length) hlen₀
  obtain ⟨e₁, he₁⟩ := ih₁ (K.drop S₀.length) hlen₁
  have hstep := SymEvalStmtHLLC.ifSymbolic hcond hsym he₀ he₁
  rw [hcat] at hstep
  exact ⟨_, hstep⟩

theorem symEvalStmtHLLC_matchSymbolic {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {s₀ s₁ : Stmt} {S₀ S₁ : List (Outcome × State)}
    (hread : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
    {K : List HLLC.Expr} (hK : K.length = (S₀ ++ S₁).length)
    (ih₀ : ∀ (K₀ : List HLLC.Expr), K₀.length = S₀.length →
      ∃ e₀, SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)) s₀ S₀ K₀ e₀)
    (ih₁ : ∀ (K₁ : List HLLC.Expr), K₁.length = S₁.length →
      ∃ e₁, SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)) s₁ S₁ K₁ e₁) :
    ∃ e, SymEvalStmtHLLC prog prog_hllc Ω (.matchSum p s₀ s₁) (S₀ ++ S₁) K e := by
  have ⟨hlen₀, hlen₁, hcat⟩ := list_split_len K S₀.length S₁.length (by simpa using hK)
  obtain ⟨e₀, he₀⟩ := ih₀ (K.take S₀.length) hlen₀
  obtain ⟨e₁, he₁⟩ := ih₁ (K.drop S₀.length) hlen₁
  have hstep := SymEvalStmtHLLC.matchSymbolic
    hread hsym hfresh₀ hfresh₁ he₀ he₁
  rw [hcat] at hstep
  exact ⟨_, hstep⟩

theorem symEvalContHLLC_consUnit {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {rest S₁ S_rest : List (Outcome × State)} {s₁ : Stmt}
    {K : List HLLC.Expr} (hK : K.length = (S₁ ++ S_rest).length)
    (ih₁ : ∀ (K₁ : List HLLC.Expr), K₁.length = S₁.length →
      ∃ k_unit, SymEvalStmtHLLC prog prog_hllc Ω s₁ S₁ K₁ k_unit)
    (ih_rest : ∀ (K_rest : List HLLC.Expr), K_rest.length = S_rest.length →
      ∃ K₀_rest, K₀_rest.length = rest.length ∧
        SymEvalContHLLC prog prog_hllc rest s₁ S_rest K_rest K₀_rest) :
    ∃ K₀, K₀.length = ((Outcome.unit, Ω) :: rest).length ∧
      SymEvalContHLLC prog prog_hllc ((.unit, Ω) :: rest) s₁ (S₁ ++ S_rest) K K₀ := by
  have ⟨hlen₁, hlen_rest, hcat⟩ := list_split_len K S₁.length S_rest.length (by simpa using hK)
  obtain ⟨k_unit, hk₁⟩ := ih₁ (K.take S₁.length) hlen₁
  obtain ⟨K₀_rest, hlen₀, hrest⟩ := ih_rest (K.drop S₁.length) hlen_rest
  refine ⟨k_unit :: K₀_rest, by simp [hlen₀], ?_⟩
  have hstep := SymEvalContHLLC.consUnit hk₁ hrest
  rw [hcat] at hstep
  exact hstep

theorem symEvalLoopContHLLC_consContinueInner {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {rest S_loop S_rest : List (Outcome × State)} {s : Stmt}
    {K : List HLLC.Expr} (hK : K.length = (S_loop ++ S_rest).length)
    (ih_loop : ∀ (K_loop : List HLLC.Expr), K_loop.length = S_loop.length →
      ∃ e_loop, SymEvalStmtHLLC prog prog_hllc Ω (.loop s) S_loop K_loop e_loop)
    (ih_rest : ∀ (K_rest : List HLLC.Expr), K_rest.length = S_rest.length →
      ∃ K_exit_rest, K_exit_rest.length = rest.length ∧
        SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
    ∃ K_body, K_body.length = ((Outcome.cont 0, Ω) :: rest).length ∧
      SymEvalLoopContHLLC prog prog_hllc ((.cont 0, Ω) :: rest) s (S_loop ++ S_rest) K K_body := by
  have ⟨hlen_loop, hlen_rest, hcat⟩ := list_split_len K S_loop.length S_rest.length (by simpa using hK)
  obtain ⟨e_loop, hloop⟩ := ih_loop (K.take S_loop.length) hlen_loop
  obtain ⟨K_exit_rest, hlen_exit, hrest⟩ := ih_rest (K.drop S_loop.length) hlen_rest
  refine ⟨e_loop :: K_exit_rest, by simp [hlen_exit], ?_⟩
  have hstep := SymEvalLoopContHLLC.consContinueInner hloop hrest
  rw [hcat] at hstep
  exact hstep

theorem symEvalContHLLC_consNonUnit {prog : Prog} {prog_hllc : HLLC.Prog}
    {r : Outcome} {Ω : State} {rest S_rest : List (Outcome × State)} {s₁ : Stmt}
    (hr : r ≠ .unit) {K : List HLLC.Expr} (hK : K.length = ((r, Ω) :: S_rest).length)
    (ih_rest : ∀ (K_rest : List HLLC.Expr), K_rest.length = S_rest.length →
      ∃ K₀_rest, K₀_rest.length = rest.length ∧
        SymEvalContHLLC prog prog_hllc rest s₁ S_rest K_rest K₀_rest) :
    ∃ K₀, K₀.length = ((r, Ω) :: rest).length ∧
      SymEvalContHLLC prog prog_hllc ((r, Ω) :: rest) s₁ ((r, Ω) :: S_rest) K K₀ := by
  match K with
  | k :: K_rest =>
    obtain ⟨K₀_rest, hlen_rest, hrest⟩ := ih_rest K_rest (by simpa using hK)
    exact ⟨k :: K₀_rest, by simp [hlen_rest], .consNonUnit hr hrest⟩

theorem symEvalLoopContHLLC_consBreakInner {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
    {K : List HLLC.Expr} (hK : K.length = ((Outcome.unit, Ω) :: S_rest).length)
    (ih_rest : ∀ (K_rest : List HLLC.Expr), K_rest.length = S_rest.length →
      ∃ K_exit_rest, K_exit_rest.length = rest.length ∧
        SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
    ∃ K_body, K_body.length = ((Outcome.brk 0, Ω) :: rest).length ∧
      SymEvalLoopContHLLC prog prog_hllc ((.brk 0, Ω) :: rest) s ((.unit, Ω) :: S_rest) K K_body := by
  match K with
  | k :: K_rest =>
    obtain ⟨K_exit_rest, hlen_rest, hrest⟩ := ih_rest K_rest (by simpa using hK)
    exact ⟨k :: K_exit_rest, by simp [hlen_rest], .consBreakInner hrest⟩

theorem symEvalLoopContHLLC_consBreakOuter {prog : Prog} {prog_hllc : HLLC.Prog}
    {i : Nat} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
    {K : List HLLC.Expr} (hK : K.length = ((Outcome.brk i, Ω) :: S_rest).length)
    (ih_rest : ∀ (K_rest : List HLLC.Expr), K_rest.length = S_rest.length →
      ∃ K_exit_rest, K_exit_rest.length = rest.length ∧
        SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
    ∃ K_body, K_body.length = ((Outcome.brk (i + 1), Ω) :: rest).length ∧
      SymEvalLoopContHLLC prog prog_hllc ((.brk (i + 1), Ω) :: rest) s ((.brk i, Ω) :: S_rest) K K_body := by
  match K with
  | k :: K_rest =>
    obtain ⟨K_exit_rest, hlen_rest, hrest⟩ := ih_rest K_rest (by simpa using hK)
    exact ⟨k :: K_exit_rest, by simp [hlen_rest], .consBreakOuter hrest⟩

theorem symEvalLoopContHLLC_consContinueOuter {prog : Prog} {prog_hllc : HLLC.Prog}
    {i : Nat} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
    {K : List HLLC.Expr} (hK : K.length = ((Outcome.cont i, Ω) :: S_rest).length)
    (ih_rest : ∀ (K_rest : List HLLC.Expr), K_rest.length = S_rest.length →
      ∃ K_exit_rest, K_exit_rest.length = rest.length ∧
        SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
    ∃ K_body, K_body.length = ((Outcome.cont (i + 1), Ω) :: rest).length ∧
      SymEvalLoopContHLLC prog prog_hllc ((.cont (i + 1), Ω) :: rest) s ((.cont i, Ω) :: S_rest) K K_body := by
  match K with
  | k :: K_rest =>
    obtain ⟨K_exit_rest, hlen_rest, hrest⟩ := ih_rest K_rest (by simpa using hK)
    exact ⟨k :: K_exit_rest, by simp [hlen_rest], .consContinueOuter hrest⟩

theorem symEvalLoopContHLLC_consPanic {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
    {K : List HLLC.Expr} (hK : K.length = ((Outcome.panic, Ω) :: S_rest).length)
    (ih_rest : ∀ (K_rest : List HLLC.Expr), K_rest.length = S_rest.length →
      ∃ K_exit_rest, K_exit_rest.length = rest.length ∧
        SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
    ∃ K_body, K_body.length = ((Outcome.panic, Ω) :: rest).length ∧
      SymEvalLoopContHLLC prog prog_hllc ((.panic, Ω) :: rest) s ((.panic, Ω) :: S_rest) K K_body := by
  match K with
  | k :: K_rest =>
    obtain ⟨K_exit_rest, hlen_rest, hrest⟩ := ih_rest K_rest (by simpa using hK)
    exact ⟨k :: K_exit_rest, by simp [hlen_rest], .consPanic hrest⟩

theorem symEvalLoopContHLLC_consReturn {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
    {K : List HLLC.Expr} (hK : K.length = ((Outcome.ret, Ω) :: S_rest).length)
    (ih_rest : ∀ (K_rest : List HLLC.Expr), K_rest.length = S_rest.length →
      ∃ K_exit_rest, K_exit_rest.length = rest.length ∧
        SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
    ∃ K_body, K_body.length = ((Outcome.ret, Ω) :: rest).length ∧
      SymEvalLoopContHLLC prog prog_hllc ((.ret, Ω) :: rest) s ((.ret, Ω) :: S_rest) K K_body := by
  match K with
  | k :: K_rest =>
    obtain ⟨K_exit_rest, hlen_rest, hrest⟩ := ih_rest K_rest (by simpa using hK)
    exact ⟨k :: K_exit_rest, by simp [hlen_rest], .consReturn hrest⟩

/-! ## Completeness of HLLC Translation -/

/-- Converse direction: any valid symbolic execution in LLBC# can be extracted to a
    corresponding HLLC expression for any continuation vector `K` of matching length. -/
theorem symEvalStmt_to_hllc {prog : Prog} {Ω : State} {s : Stmt} {S : List (Outcome × State)}
    (heval : SymEvalStmt prog Ω s S) :
    ∀ (prog_hllc : HLLC.Prog) (K : List HLLC.Expr), K.length = S.length →
      ∃ e, SymEvalStmtHLLC prog prog_hllc Ω s S K e := by
  refine @SymEvalStmt.rec prog
    (fun Ω s S _ => ∀ (prog_hllc : HLLC.Prog) (K : List HLLC.Expr),
      K.length = S.length → ∃ e, SymEvalStmtHLLC prog prog_hllc Ω s S K e)
    (fun S₀ s₁ S _ => ∀ (prog_hllc : HLLC.Prog) (K : List HLLC.Expr),
      K.length = S.length → ∃ K₀, K₀.length = S₀.length ∧ SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀)
    (fun S_body s S _ => ∀ (prog_hllc : HLLC.Prog) (K : List HLLC.Expr),
      K.length = S.length → ∃ K_body, K_body.length = S_body.length ∧ SymEvalLoopContHLLC prog prog_hllc S_body s S K K_body)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    Ω s S heval
  · intro Ω₀ Ω₁ s S hreorg _ ih prog_hllc K hK
    obtain ⟨e, he⟩ := ih prog_hllc K hK
    obtain ⟨e_reorg, hreorg_hllc⟩ := hreorg.exists_hllc e
    exact ⟨e_reorg, .reorg hreorg_hllc he⟩
  · intro Ω prog_hllc K hK
    obtain ⟨k, rfl⟩ := list_singleton K hK
    exact ⟨k, .skip Ω k⟩
  · intro Ω s₀ s₁ S₀ S _ _ ih₀ ih_cont prog_hllc K hK
    obtain ⟨K₀, hlen₀, hcont⟩ := ih_cont prog_hllc K hK
    obtain ⟨e₀, he₀⟩ := ih₀ prog_hllc K₀ hlen₀
    exact ⟨e₀, .seq he₀ hcont⟩
  · intro Ω Ω' op s₀ s₁ S hcond _ ih prog_hllc K hK
    obtain ⟨e, he⟩ := ih prog_hllc K hK
    exact ⟨e, .ifTrue hcond he⟩
  · intro Ω Ω' op s₀ s₁ S hcond _ ih prog_hllc K hK
    obtain ⟨e, he⟩ := ih prog_hllc K hK
    exact ⟨e, .ifFalse hcond he⟩
  · intro Ω Ω' op v σ s₀ s₁ S₀ S₁ hcond hsym _ _ ih₀ ih₁ prog_hllc K hK
    exact symEvalStmtHLLC_ifSymbolic hcond hsym hK (ih₀ prog_hllc) (ih₁ prog_hllc)
  · intro Ω p s₀ s₁ s v S hread hbranch _ ih prog_hllc K hK
    obtain ⟨e, he⟩ := ih prog_hllc K hK
    exact ⟨e, .matchSum hread hbranch he⟩
  · intro Ω p v σ σ₀ σ₁ τ₀ τ₁ s₀ s₁ S₀ S₁ hread hsym hfresh₀ hfresh₁ _ _ ih₀ ih₁ prog_hllc K hK
    exact symEvalStmtHLLC_matchSymbolic hread hsym hfresh₀ hfresh₁ hK (ih₀ prog_hllc) (ih₁ prog_hllc)
  · intro Ω p v v' hread hcopy prog_hllc K hK
    obtain ⟨k, rfl⟩ := list_singleton K hK
    exact ⟨k, .output hread hcopy⟩
  · intro Ω Ω' Ω'' p rv h v v_p u hrv hres hlook hover hupd hfresh hsize_p hsize_v prog_hllc K hK
    obtain ⟨k, rfl⟩ := list_singleton K hK
    exact ⟨_, .assign hrv hres hlook hover hupd hfresh hsize_p hsize_v⟩
  · intro Ω prog_hllc K hK
    obtain ⟨k, rfl⟩ := list_singleton K hK
    exact ⟨k, .ret Ω k⟩
  · intro Ω prog_hllc K hK
    obtain ⟨k, rfl⟩ := list_singleton K hK
    exact ⟨.panic, .panic Ω k⟩
  · intro Ω i prog_hllc K hK
    obtain ⟨k, rfl⟩ := list_singleton K hK
    exact ⟨k, .brk Ω i k⟩
  · intro Ω i prog_hllc K hK
    obtain ⟨k, rfl⟩ := list_singleton K hK
    exact ⟨k, .cont Ω i k⟩
  · intro Ω s S_body S _ _ ih_body ih_cont prog_hllc K hK
    obtain ⟨K_body, hlen_body, hcont⟩ := ih_cont prog_hllc K hK
    obtain ⟨e_body, hbody⟩ := ih_body prog_hllc K_body hlen_body
    exact ⟨e_body, .loop hbody hcont⟩
  · intro Ω₀ Ω_n Ω_abs Ω' dest fnName args fd argVals As v_out v_p h u
      hfd hargs hinst habs hres hlook hover hupd hfresh hsize_p hsize_v prog_hllc K hK
    obtain ⟨k, rfl⟩ := list_singleton K hK
    exact ⟨_, .callSymbolic hfd hargs hinst habs hres hlook hover hupd hfresh hsize_p hsize_v⟩
  · intro Ω s S₀ S _ hjoin hback ih prog_hllc K hK
    have hjoin_idx : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length), (S₀[i]'hi).1 = (S[j]'hj).1 ∧ StateRel (S₀[i]'hi).2 (S[j]'hj).2 := by
      intro i hi
      have hmem : (S₀[i]'hi) ∈ S₀ := List.getElem_mem hi
      obtain ⟨Ω₁, hmem', hrel⟩ := hjoin (S₀[i]'hi).1 (S₀[i]'hi).2 hmem
      generalize hd : ((S₀[i]'hi).1, Ω₁) = d at hmem'
      have ex_j := List.mem_iff_get.mp hmem'
      obtain ⟨j, heq⟩ := ex_j
      rw [← hd] at heq
      have heq_get : S[j.1]'j.2 = S.get j := rfl
      have heq2 : S[j.1]'j.2 = ((S₀[i]'hi).1, Ω₁) := by rw [heq_get, heq]
      have h1 : (S₀[i]'hi).1 = (S[j.1]'j.2).1 := by rw [heq2]
      have h2 : StateRel (S₀[i]'hi).2 (S[j.1]'j.2).2 := by rw [heq2]; exact hrel
      exact ⟨j.1, j.2, h1, h2⟩
    let f (i : Fin S₀.length) : Fin S.length :=
      ⟨Classical.choose (hjoin_idx i.1 i.2), (Classical.choose_spec (hjoin_idx i.1 i.2)).1⟩
    let K₀ := (List.finRange S₀.length).map (fun i => K[f i]'(by omega))
    have hlen₀ : S₀.length = K₀.length := by simp [K₀]
    obtain ⟨e, he⟩ := ih prog_hllc K₀ hlen₀.symm
    refine ⟨e, .join he hlen₀ hK.symm ?_ hback⟩
    intro i hi
    have hspec := Classical.choose_spec (hjoin_idx i hi)
    exact ⟨(f ⟨i, hi⟩).1, (f ⟨i, hi⟩).isLt, hspec.2.1, hspec.2.2, by simp [K₀]⟩
  · intro Ω₀ Ω_inv s S_body S_exit S hinit _ hinv hexit _ ih_body ih_cont prog_hllc K hK
    obtain ⟨K_exit, hlen_exit, hcont⟩ := ih_cont prog_hllc K hK
    let K_body := makeLoopBodyContinuations "_acc" S_exit.length S_body S_exit
    have hlen_body : K_body.length = S_body.length := length_makeLoopBodyContinuations "_acc" S_exit.length S_body S_exit
    obtain ⟨e_body, hbody⟩ := ih_body prog_hllc K_body hlen_body
    exact ⟨_, .loopFixpoint (x_acc := "_acc") hinit hbody hinv hexit hcont rfl⟩
  · intro s₁ prog_hllc K hK
    cases K with | nil => exact ⟨[], rfl, .nil s₁⟩ | cons _ _ => simp at hK
  · intro Ω rest S₁ S_rest s₁ _ _ ih₁ ih_rest prog_hllc K hK
    exact symEvalContHLLC_consUnit hK (ih₁ prog_hllc) (ih_rest prog_hllc)
  · intro r Ω rest S_rest s₁ hr _ ih_rest prog_hllc K hK
    exact symEvalContHLLC_consNonUnit hr hK (ih_rest prog_hllc)
  · intro s prog_hllc K hK
    cases K with | nil => exact ⟨[], rfl, .nil s⟩ | cons _ _ => simp at hK
  · intro Ω rest S_rest s _ ih_rest prog_hllc K hK
    exact symEvalLoopContHLLC_consBreakInner hK (ih_rest prog_hllc)
  · intro i Ω rest S_rest s _ ih_rest prog_hllc K hK
    exact symEvalLoopContHLLC_consBreakOuter hK (ih_rest prog_hllc)
  · intro Ω rest S_loop S_rest s _ _ ih_loop ih_rest prog_hllc K hK
    exact symEvalLoopContHLLC_consContinueInner hK (ih_loop prog_hllc) (ih_rest prog_hllc)
  · intro i Ω rest S_rest s _ ih_rest prog_hllc K hK
    exact symEvalLoopContHLLC_consContinueOuter hK (ih_rest prog_hllc)
  · intro Ω rest S_rest s _ ih_rest prog_hllc K hK
    exact symEvalLoopContHLLC_consPanic hK (ih_rest prog_hllc)
  · intro Ω rest S_rest s _ ih_rest prog_hllc K hK
    exact symEvalLoopContHLLC_consReturn hK (ih_rest prog_hllc)

/-! ## Top-Level Equivalence Theorem -/

/-- Equivalence between standard LLBC# symbolic evaluation `SymEvalStmt`
    and the HLLC-extracting symbolic evaluation `SymEvalStmtHLLC`. -/
theorem symEvalStmt_iff_symEvalStmtHLLC {prog : Prog} {Ω : State} {s : Stmt}
    {S : List (Outcome × State)} :
    SymEvalStmt prog Ω s S ↔ ∃ prog_hllc K e, SymEvalStmtHLLC prog prog_hllc Ω s S K e := by
  constructor
  · intro heval
    have hlen : (List.replicate S.length (HLLC.Expr.lit .unit)).length = S.length := by simp
    obtain ⟨e, heval_hllc⟩ := symEvalStmt_to_hllc heval [] (List.replicate S.length .unit) hlen
    exact ⟨[], List.replicate S.length .unit, e, heval_hllc⟩
  · rintro ⟨prog_hllc, K, e, heval_hllc⟩
    exact symEvalStmt_of_hllc heval_hllc

end LeanDev.LLBCSharp
