/-
  Basic cases of the HLLC-tracking call-framed forward simulation:
  `skip`, `ret`, `brk`, `cont`, `panic`, `output`, `matchSum`, `ifTrue`, `ifFalse`, `seq`,
  and the three `SymEvalContHLLC` continuation cases.
-/
import LeanDev.LLBCSharp.CallFraming.FwdSimHLLC.Core

namespace LeanDev.LLBCSharp

theorem SymEvalContHLLC.preserves_synthCont {prog : Prog} {prog_hllc : HLLC.Prog}
    {S₀ S : List (Outcome × State)} {s₁ : Stmt} {K K₀ : List HLLC.Expr}
    (h : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀) (hk : ∀ k ∈ K, SynthCont k) :
    ∀ k₀ ∈ K₀, SynthCont k₀ :=
  fun k₀ hk₀ => (h.preserves_synthContMask (fun k hm => (hk k hm).to_synthContMask) k₀ hk₀).to_synthCont

theorem SymEvalLoopContHLLC.preserves_synthCont {prog : Prog} {prog_hllc : HLLC.Prog}
    {S_exit S : List (Outcome × State)} {s : Stmt} {K K_exit : List HLLC.Expr}
    (h : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit) (hk : ∀ k ∈ K, SynthCont k) :
    ∀ k₀ ∈ K_exit, SynthCont k₀ :=
  fun k₀ hk₀ => (h.preserves_synthContMask (fun k hm => (hk k hm).to_synthContMask) k₀ hk₀).to_synthCont

/-! ## Terminal statements -/

theorem fwdSimHLLC_skip {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst} (hcall : CallFrameSubst sub Ω_init Ω_f)
    (Ω : State) (k_e : HLLC.Expr) :
    FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω .skip [(.unit, Ω)] [k_e] k_e := by
  intro τ_out S_l S_fr hctx hK hsynth
  exact .single (progWellTyped_of_borrowChecksHLLC hbc) (progFirstOrder_of_borrowChecksHLLC hbc) hcall.inj hctx
    (by decide) (.skip k S_l) (hsynth k_e List.mem_cons_self) hK.head'

theorem fwdSimHLLC_ret {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst} (hcall : CallFrameSubst sub Ω_init Ω_f)
    (Ω : State) (k_e : HLLC.Expr) :
    FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω .ret [(.ret, Ω)] [k_e] k_e := by
  intro τ_out S_l S_fr hctx hK hsynth
  exact .single (progWellTyped_of_borrowChecksHLLC hbc) (progFirstOrder_of_borrowChecksHLLC hbc) hcall.inj hctx
    (by decide) (.ret k S_l) (hsynth k_e List.mem_cons_self) hK.head'

theorem fwdSimHLLC_brk {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst} (hcall : CallFrameSubst sub Ω_init Ω_f)
    (Ω : State) (i : Nat) (k_e : HLLC.Expr) :
    FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω (.brk i) [(.brk i, Ω)] [k_e] k_e := by
  intro τ_out S_l S_fr hctx hK hsynth
  exact .single (progWellTyped_of_borrowChecksHLLC hbc) (progFirstOrder_of_borrowChecksHLLC hbc) hcall.inj hctx
    (by nofun) (.brk k S_l i) (hsynth k_e List.mem_cons_self) hK.head'

theorem fwdSimHLLC_cont {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst} (hcall : CallFrameSubst sub Ω_init Ω_f)
    (Ω : State) (i : Nat) (k_e : HLLC.Expr) :
    FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω (.cont i) [(.cont i, Ω)] [k_e] k_e := by
  intro τ_out S_l S_fr hctx hK hsynth
  exact .single (progWellTyped_of_borrowChecksHLLC hbc) (progFirstOrder_of_borrowChecksHLLC hbc) hcall.inj hctx
    (by nofun) (.cont k S_l i) (hsynth k_e List.mem_cons_self) hK.head'

theorem fwdSimHLLC_panic {prog : Prog} {prog_hllc : HLLC.Prog} {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst} (Ω : State) (k_e : HLLC.Expr) :
    FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω .panic [(.panic, Ω)] [k_e] .panic := by
  intro _ S_l S_fr _ _ _
  refine Or.inr (Or.inl ⟨⟨S_l, .panic k S_l⟩, 1, ?_⟩)
  rw [show HLLC.Expr.panic.applySubst sub = .panic from rfl, HLLC.Expr.substMany_panic]
  exact .panic 0

theorem fwdSimHLLC_output {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst} (hcall : CallFrameSubst sub Ω_init Ω_f)
    {Ω : State} {p : Place} {v v' : Val} {k_e : HLLC.Expr}
    (hread : ReadPlace Ω .imm p v) (hcopy : CopyVal .llbcSharp Ω v v') :
    FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω (.output p) [(.unit, Ω)] [k_e] k_e := by
  intro τ_out S_l S_fr hctx hK hsynth
  have hread_u : ReadPlace S_fr.Ω .imm p (v.applySubst sub) := by
    rw [hctx.Ω_eq]; exact (hread.applySubst_idVar hcall.inj hcall.var_eq).frame_left (hcall.disjoint hctx.dom)
  have hcopy_u : CopyVal .llbcSharp S_fr.Ω (v.applySubst sub) (v'.applySubst sub) := by
    rw [hctx.Ω_eq]; exact hcopy.frame_applySubst_of_callFrame hcall
  cases hread_u with
  | mk hres_u hlook_u hsize_u =>
    obtain ⟨ρ'_r, hcopy_env⟩ := hcopy_u.exists_env hctx.sem.wf.toRhoWF
      (fun _ hc hf => hf (EnvState.containsSym_of_lookup hlook_u hc))
    obtain ⟨_, _, _, hread_l, hcopy_l, _⟩ := ReadPlace.copy_preserves_rel hctx.wf hctx.rel
      (.mk hres_u hlook_u hsize_u) (hcopy_env.mono_mode (fun _ => Or.inl rfl))
    exact .single (progWellTyped_of_borrowChecksHLLC hbc) (progFirstOrder_of_borrowChecksHLLC hbc) hcall.inj hctx
      (by decide) (.output hread_l hcopy_l) (hsynth k_e List.mem_cons_self) hK.head'

/-! ## Branching on concrete values -/

theorem fwdSimHLLC_matchSum {prog : Prog} {prog_hllc : HLLC.Prog} {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst} (hcall : CallFrameSubst sub Ω_init Ω_f)
    {Ω : State} {p : Place} {s₀ s₁ s : Stmt} {v : Val} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (hread : ReadPlace Ω .imm p v) (hbranch : MatchBranch v s₀ s₁ s)
    (ih : FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω s S K e) :
    FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω (.matchSum p s₀ s₁) S K e := by
  intro τ_out S_l S_fr hctx hK hsynth
  have hread_u : ReadPlace S_fr.Ω .imm p (v.applySubst sub) := by
    rw [hctx.Ω_eq]; exact (hread.applySubst_idVar hcall.inj hcall.var_eq).frame_left (hcall.disjoint hctx.dom)
  obtain ⟨_, hread_l, hbranch_l⟩ :=
    ReadPlace.matchBranch_preserves_rel hctx.wf hctx.rel hread_u (hbranch.applySubst_idVar sub)
  exact (ih τ_out S_l S_fr hctx hK hsynth).map_stmt fun _ h => .matchSum hread_l hbranch_l h

/-- Shared body of the `ifTrue`/`ifFalse` cases: a concrete boolean condition `b`. -/
private theorem fwdSimHLLC_ifBool {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst} (hcall : CallFrameSubst sub Ω_init Ω_f)
    {Ω Ω' : State} {op : Operand} {b : Bool} {s₀ s₁ s_b : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr}
    {e : HLLC.Expr} (hcond : EvalOp .llbcSharp Ω op (.lit (.bool b)) Ω')
    (heval : SymEvalStmtHLLC prog prog_hllc Ω' s_b S K e) (htys : Ω.envTypesPreserved Ω' = Bool.true)
    (hstep : ∀ {S S' : EnvState} {res : StepResultEnv}, EvalOpEnv .llbcPlus S op (.lit (.bool b)) S' →
      StepEvalStmtEnv .llbcPlus prog (k + 1) S' s_b res → StepEvalStmtEnv .llbcPlus prog (k + 1) S (.ite op s₀ s₁) res)
    (ih : FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω' s_b S K e) :
    FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω (.ite op s₀ s₁) S K e := by
  intro τ_out S_l S_fr hctx hK hsynth
  have hprog := progWellTyped_of_borrowChecksHLLC hbc
  have hprog_fo := progFirstOrder_of_borrowChecksHLLC hbc
  have hsig := progSigsMatch_of_forall₂_borrowChecksHLLC hbc
  have hall := hctx.sem.wf.wf_Ω.allUniqueAbs
  have hcond_u : EvalOp .llbcSharp S_fr.Ω op (.lit (.bool b)) (Ω_f.union (Ω'.applySubst sub)) := by
    rw [hctx.Ω_eq]; exact hcond.frame_applySubst_of_callFrame hcall hctx.dom hctx.inv
  obtain ⟨ρ'_fr, hcond_env⟩ := hcond_u.exists_env hctx.sem.wf.toRhoWF
  obtain ⟨_, S'_l, hcond_l, hval_rel⟩ :=
    EvalOpEnv.preserves_rel hctx.wf hctx.rel (EvalOpEnv.llbcPlus_iff_llbcSharp.mpr hcond_env)
  obtain ⟨hS'_wf, _, hev_l⟩ := hcond_l.evalVal_some hctx.wf
  obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv hS'_wf ⟨_, hev_l⟩
  have hS'_l : S'_l.isConcrete := (hcond_l.to_llbc_of_isConcrete hctx.conc).2.1
  have hsem' : (S_fr.stepTo (Ω_f.union (Ω'.applySubst sub)) ρ'_fr).TypedSemWF prog_hllc :=
    ⟨(hcond_env.preserves_semWF_and_out_wt hctx.sem.toSemWF).1,
     envWT_of_framed_envTypesPreserved hctx.sem.env_wt hcond_env.lookup?_ident hctx.Ω_eq rfl hcall.inj htys
       hcond.isSome_and_notBot⟩
  have hctx' : FramedHLLCCtx prog_hllc Ω_f Ω_init sub S'_l (S_fr.stepTo (Ω_f.union (Ω'.applySubst sub)) ρ'_fr) Ω' :=
    ⟨hS'_l, hS'_wf, fun x => (hcond.var_none_iff x).trans (hctx.dom x),
     fun ℓ hnf => ExtBorrowInv.of_evalOp hcond (hctx.inv ℓ hnf), rfl, hsem', hrel'⟩
  obtain ⟨u_s, u_i, u_b, _⟩ := hcond_env.lookup?_unchanged hall
  refine ((ih τ_out S'_l _ hctx' hK hsynth).map_env hprog hprog_fo hcall.inj hsem' (heval.preserves_synthCont hsynth)
    (hctx'.contWellTyped_fr hcall.inj hsig heval hK) u_i
    (fun σ hnf => u_s σ (mt (hcond_env.toEvalOp.freshSym_imp hall) hnf)) u_b).map_stmt fun _ h => hstep hcond_l h

theorem fwdSimHLLC_ifTrue {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst} (hcall : CallFrameSubst sub Ω_init Ω_f)
    {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (hcond : EvalOp .llbcSharp Ω op .true Ω') (heval : SymEvalStmtHLLC prog prog_hllc Ω' s₀ S K e)
    (htys : Ω.envTypesPreserved Ω' = Bool.true)
    (ih : FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω' s₀ S K e) :
    FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω (.ite op s₀ s₁) S K e :=
  fwdSimHLLC_ifBool hbc hcall (s₁ := s₁) hcond heval htys (fun hc h => .ifTrue hc h) ih

theorem fwdSimHLLC_ifFalse {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst} (hcall : CallFrameSubst sub Ω_init Ω_f)
    {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (hcond : EvalOp .llbcSharp Ω op .false Ω') (heval : SymEvalStmtHLLC prog prog_hllc Ω' s₁ S K e)
    (htys : Ω.envTypesPreserved Ω' = Bool.true)
    (ih : FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω' s₁ S K e) :
    FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω (.ite op s₀ s₁) S K e :=
  fwdSimHLLC_ifBool hbc hcall (s₀ := s₀) hcond heval htys (fun hc h => .ifFalse hc h) ih

/-! ## Sequential composition and its continuation cases -/

theorem fwdSimHLLC_seq {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst}
    {Ω : State} {s₀ s₁ : Stmt} {S₀ S : List (Outcome × State)} {K₀ K : List HLLC.Expr} {e₀ : HLLC.Expr}
    (heval₀ : SymEvalStmtHLLC prog prog_hllc Ω s₀ S₀ K₀ e₀) (hcont : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀)
    (ih₀ : FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω s₀ S₀ K₀ e₀)
    (ih_cont : FwdSimHLLCContGoal prog prog_hllc (k + 1) Ω_f Ω_init sub S₀ s₁ S K K₀) :
    FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω (.seq s₀ s₁) S K e₀ := by
  intro τ_out S_l S_fr hctx hK hsynth
  have hsig := progSigsMatch_of_forall₂_borrowChecksHLLC hbc
  rcases ih₀ τ_out S_l S_fr hctx (symEvalContHLLC_hasType hsig hcont hK) (hcont.preserves_synthCont hsynth) with
    hdiv₀ | ⟨⟨S₁_l, hpanic₀⟩, hp₀⟩ | ⟨r₀, S₁_l, i, hi, hiK, S₁_fr, hr₀_np, hr₀_eq, heval₀_l, hΩ₁, hsem₁, hrel₁, hb₁, hteq₀⟩
  · exact Or.inl (.seqDiv hdiv₀)
  · exact Or.inr (Or.inl ⟨⟨S₁_l, .seqPropagate (by decide) hpanic₀⟩, hp₀⟩)
  · have hS₁_l : S₁_l.isConcrete := (heval₀_l.to_llbc_of_isConcrete hctx.conc).1 _ _ rfl
    have hS₁_wf : S₁_l.WF := heval₀_l.preserves_wf hctx.wf
    have hmem : ((S₀[i]'hi).1, (S₀[i]'hi).2) ∈ S₀ := by rw [Prod.eta]; exact List.getElem_mem hi
    have hctx₁ : FramedHLLCCtx prog_hllc Ω_f Ω_init sub S₁_l S₁_fr (S₀[i]'hi).2 :=
      hctx.of_done heval₀ hmem hS₁_l hS₁_wf hΩ₁ hsem₁ hrel₁
    obtain ⟨hunit, hnonunit⟩ := ih_cont i hi hiK τ_out S₁_l S₁_fr hctx₁ hK hsynth
    by_cases hr₀ : (S₀[i]'hi).1 = .unit
    · have hr₀' : r₀ = .unit := hr₀_eq.symm.trans hr₀
      subst hr₀'
      exact ((hunit hr₀).map_expr hteq₀ hb₁).map_stmt fun _ h => .seqUnit heval₀_l h
    · obtain ⟨j, hj, hjK, hS, hK_eq⟩ := hnonunit hr₀
      exact Or.inr (Or.inr ⟨r₀, S₁_l, j, hj, hjK, S₁_fr, hr₀_np, by rw [hS]; exact hr₀_eq,
        .seqPropagate (fun h => hr₀ (hr₀_eq.trans h)) heval₀_l, by rw [hS]; exact hΩ₁, hsem₁, hrel₁, hb₁,
        by rw [hK_eq]; exact hteq₀⟩)

theorem fwdSimHLLCCont_nil {prog : Prog} {prog_hllc : HLLC.Prog} {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst} (s₁ : Stmt) :
    FwdSimHLLCContGoal prog prog_hllc (k + 1) Ω_f Ω_init sub [] s₁ [] [] [] := by
  intro i hi; simp at hi

theorem fwdSimHLLCCont_consUnit {prog : Prog} {prog_hllc : HLLC.Prog} {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst}
    {Ω : State} {rest S₁ S_rest : List (Outcome × State)} {s₁ : Stmt}
    {K₁ K_rest K₀_rest : List HLLC.Expr} {k_unit : HLLC.Expr}
    (heval₁ : SymEvalStmtHLLC prog prog_hllc Ω s₁ S₁ K₁ k_unit)
    (ih₁ : FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω s₁ S₁ K₁ k_unit)
    (ih_rest : FwdSimHLLCContGoal prog prog_hllc (k + 1) Ω_f Ω_init sub rest s₁ S_rest K_rest K₀_rest) :
    FwdSimHLLCContGoal prog prog_hllc (k + 1) Ω_f Ω_init sub ((.unit, Ω) :: rest) s₁ (S₁ ++ S_rest) (K₁ ++ K_rest)
      (k_unit :: K₀_rest) := by
  intro i hi hiK τ_out S₁_l S₁_fr hctx hK hsynth
  cases i with
  | zero =>
    refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
    exact (ih₁ τ_out S₁_l S₁_fr hctx hK.append_left' (synthConts_append_left hsynth)).append_left
  | succ i' =>
    obtain ⟨hunit, hnonunit⟩ := ih_rest i' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hiK) τ_out S₁_l S₁_fr
      hctx (hK.append_right' heval₁.length_eq) (synthConts_append_right hsynth)
    refine ⟨fun hr => (hunit hr).append_right heval₁.length_eq, fun hr => ?_⟩
    obtain ⟨j, hj, hjK, hS, hK_eq⟩ := hnonunit hr
    refine ⟨S₁.length + j, by simp; omega, by have := heval₁.length_eq; simp; omega, ?_, ?_⟩
    · simp [List.getElem_append_right (Nat.le_add_right S₁.length j)]; exact hS
    · simp [heval₁.length_eq, List.getElem_append_right (Nat.le_add_right K₁.length j)]; exact hK_eq

theorem fwdSimHLLCCont_consNonUnit {prog : Prog} {prog_hllc : HLLC.Prog} {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst}
    {r : Outcome} {Ω : State} {rest S_rest : List (Outcome × State)} {s₁ : Stmt}
    {K_rest K₀_rest : List HLLC.Expr} {k_e : HLLC.Expr} (hr : r ≠ .unit)
    (ih_rest : FwdSimHLLCContGoal prog prog_hllc (k + 1) Ω_f Ω_init sub rest s₁ S_rest K_rest K₀_rest) :
    FwdSimHLLCContGoal prog prog_hllc (k + 1) Ω_f Ω_init sub ((r, Ω) :: rest) s₁ ((r, Ω) :: S_rest) (k_e :: K_rest)
      (k_e :: K₀_rest) := by
  intro i hi hiK τ_out S₁_l S₁_fr hctx hK hsynth
  cases i with
  | zero => exact ⟨fun heq => absurd heq hr, fun _ => ⟨0, by simp, by simp, rfl, rfl⟩⟩
  | succ i' =>
    obtain ⟨hunit, hnonunit⟩ := ih_rest i' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hiK) τ_out S₁_l S₁_fr
      hctx hK.tail' (synthConts_tail hsynth)
    refine ⟨fun hr' => (hunit hr').map_index fun l hl hlK => ⟨l + 1, by simp; omega, by simp; omega, rfl, rfl⟩,
      fun hr' => ?_⟩
    obtain ⟨j, hj, hjK, hS, hK_eq⟩ := hnonunit hr'
    exact ⟨j + 1, by simp; omega, by simp; omega, hS, hK_eq⟩

end LeanDev.LLBCSharp
