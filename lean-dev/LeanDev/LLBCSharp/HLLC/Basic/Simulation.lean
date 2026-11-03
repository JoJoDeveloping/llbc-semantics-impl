/-
  HLLC-Instrumented Simulation & Mode Hierarchy (`LeanDev.LLBCSharp.HLLC.Basic.Simulation`)

  This file provides the standalone drop-in replacement for `LeanDev.LLBCSharp.Basic.Simulation`
  operating on both `State` and bundled `EnvState`s (`S = (Ω, ρ)`) and HLLC-instrumented
  symbolic execution judgments (`ReorgHLLCM`, `SymEvalStmtHLLC`, `BorrowChecksHLLC`,
  `ReorgEnv`, `StepEvalStmtEnv`, `SymEvalStmtEnv`, `BorrowChecksEnv`).

  It is organized into four sections:
  1. Concrete-state (`State.isConcrete`, `EnvState.isConcrete`) preservation across state, hole, and place operations.
  2. Mode monotonicity and `.llbcPlus ↔ .llbcSharp` equivalence for all operational
     judgments on `State`, `EnvState`, and `ReorgHLLCM`.
  3. Stability of `.llbc` inside `.llbcPlus` on concrete `State`s and `EnvState`s.
  4. Symbolic substitution recovery (`substSym_of_freshSym`, `substSym_set_sym_of_freshSym`),
     forward simulation from operational to symbolic execution (`to_symEvalStmt`, `to_symEvalStmtEnv`),
     branch safety (`BorrowChecks.branch_safety`, `BorrowChecksEnv.branch_safety`, `BorrowChecksHLLC.branch_safety`),
     and `StateRel.absPerm` simulation on `State` and `EnvState`.
-/
import LeanDev.LLBCSharp.HLLC.Basic.Semantics

namespace LeanDev.LLBCSharp

/-! ## 1. Concrete State Invariant (`State.isConcrete`) Preservation -/

theorem State.isConcrete.empty : State.empty.isConcrete := by
  refine ⟨rfl, ?_⟩
  intro id v h
  simp at h

theorem State.isConcrete.set {Ω : State} (hΩ : Ω.isConcrete) (id : Ident)
    {w : Val} (hw : w.isConcrete = Bool.true) :
    (Ω.set id w).isConcrete := by
  refine ⟨hΩ.1, ?_⟩
  intro id' v h
  simp only [State.set_apply] at h
  split at h
  · cases h; exact hw
  · exact hΩ.2 id' v h

theorem State.isConcrete.erase {Ω : State} (hΩ : Ω.isConcrete) (id : Ident) :
    (Ω.erase id).isConcrete := by
  refine ⟨hΩ.1, ?_⟩
  intro id' v h
  simp only [State.erase_apply] at h
  split at h
  · contradiction
  · exact hΩ.2 id' v h

theorem State.isConcrete.lookup {Ω : State} (hΩ : Ω.isConcrete)
    {h : Hole} {v : Val} (hlook : Ω.lookup h = some v) :
    h.insideAbs = Bool.false ∧ v.isConcrete = Bool.true := by
  induction h generalizing v with
  | id i =>
    exact ⟨rfl, hΩ.2 i v hlook⟩
  | abs absId idx =>
    simp [State.lookup, State.findAbs?, hΩ.1] at hlook
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      obtain ⟨hnotAbs, hp⟩ := ih hpair
      simp [Val.isConcrete] at hp
      exact ⟨hnotAbs, hp.1⟩
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      obtain ⟨hnotAbs, hp⟩ := ih hpair
      simp [Val.isConcrete] at hp
      exact ⟨hnotAbs, hp.2⟩
    · split at hlook <;> try contradiction
      rename_i v₀ _ hleft; cases hlook
      obtain ⟨hnotAbs, hl⟩ := ih hleft
      simpa [Val.isConcrete] using ⟨hnotAbs, hl⟩
    · split at hlook <;> try contradiction
      rename_i v₀ _ hright; cases hlook
      obtain ⟨hnotAbs, hr⟩ := ih hright
      simpa [Val.isConcrete] using ⟨hnotAbs, hr⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      obtain ⟨hnotAbs, hb⟩ := ih hbor
      simpa [Val.isConcrete] using ⟨hnotAbs, hb⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      obtain ⟨hnotAbs, hl⟩ := ih hloan
      simpa [Val.isConcrete] using ⟨hnotAbs, hl⟩

theorem State.isConcrete.update {Ω Ω' : State} (hΩ : Ω.isConcrete)
    {h : Hole} {w : Val} (hw : w.isConcrete = Bool.true)
    (hupd : Ω.update h w = some Ω') :
    Ω'.isConcrete := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    exact hΩ.set i hw
  | abs absId idx =>
    simp [State.update, State.findAbs?, hΩ.1] at hupd
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := (hΩ.lookup hpair).2
      simp [Val.isConcrete] at hp
      exact ih (by simp [Val.isConcrete, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := (hΩ.lookup hpair).2
      simp [Val.isConcrete] at hp
      exact ih (by simp [Val.isConcrete, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simpa [Val.isConcrete] using hw) hupd
    · split at hupd <;> try contradiction
      exact ih (by simpa [Val.isConcrete] using hw) hupd
    · split at hupd <;> try contradiction
      exact ih (by simpa [Val.isConcrete] using hw) hupd
    · split at hupd <;> try contradiction
      exact ih (by simpa [Val.isConcrete] using hw) hupd

theorem ReadPlace.isConcrete {Ω : State} (hΩ : Ω.isConcrete)
    {k : Cap} {p : Place} {v : Val} (hread : ReadPlace Ω k p v) :
    v.isConcrete = Bool.true := by
  cases hread with
  | mk _ hlook => exact (hΩ.lookup hlook).2

theorem Val.stripLoans_isConcrete {v : Val} (hv : v.isConcrete = Bool.true) :
    v.stripLoans.isConcrete = Bool.true := by
  induction v with
  | loanShr _ v ih =>
    simp [Val.isConcrete] at hv
    exact ih hv
  | _ => exact hv

/-! ## 2. Mode Monotonicity & Equivalence Between `.llbcPlus` and `.llbcSharp` -/

theorem CopyVal.mono_mode {m₁ m₂ : SymMode} {Ω : State} {v v' : Val}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (hcopy : CopyVal m₁ Ω v v') :
    CopyVal m₂ Ω v v' := by
  induction hcopy with
  | scalar l => exact .scalar l
  | sharedBorrow ℓ => exact .sharedBorrow ℓ
  | sharedLoan _ ih => exact .sharedLoan ih
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj
  | sym hm₁ hfresh => exact .sym (hm hm₁) hfresh

theorem CopyVal.of_llbc_mode {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal .llbc Ω v v') :
    CopyVal m Ω v v' :=
  hcopy.mono_mode (by intro h; simp at h)

theorem CopyVal.llbcPlus_iff_llbcSharp {Ω : State} {v v' : Val} :
    CopyVal .llbcPlus Ω v v' ↔ CopyVal .llbcSharp Ω v v' :=
  ⟨fun h => h.mono_mode (fun _ => Or.inr rfl), fun h => h.mono_mode (fun _ => Or.inl rfl)⟩

theorem EvalOp.mono_mode {m₁ m₂ : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (heval : EvalOp m₁ Ω op v Ω') :
    EvalOp m₂ Ω op v Ω' := by
  induction heval with
  | move hres hlook hvalid hupd hsize => exact .move hres hlook hvalid hupd hsize
  | copy hread hcopy => exact .copy hread (hcopy.mono_mode hm)
  | const l => exact .const l
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj

theorem EvalOp.of_llbc_mode {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp .llbc Ω op v Ω') :
    EvalOp m Ω op v Ω' :=
  heval.mono_mode (by intro h; simp at h)

theorem EvalOp.llbcPlus_iff_llbcSharp {Ω Ω' : State} {op : Operand} {v : Val} :
    EvalOp .llbcPlus Ω op v Ω' ↔ EvalOp .llbcSharp Ω op v Ω' :=
  ⟨fun h => h.mono_mode (fun _ => Or.inr rfl), fun h => h.mono_mode (fun _ => Or.inl rfl)⟩

theorem EvalRval.mono_mode {m₁ m₂ : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (heval : EvalRval m₁ Ω rv v Ω') :
    EvalRval m₂ Ω rv v Ω' := by
  cases heval with
  | op hop => exact .op (hop.mono_mode hm)
  | mutBorrow hres hlook hvalid hfresh hupd hsize => exact .mutBorrow hres hlook hvalid hfresh hupd hsize
  | sharedBorrow hres hlook hvalid hloan hupd huniq => exact .sharedBorrow hres hlook hvalid hloan hupd huniq
  | reservedBorrow hres hlook hvalid hloan hupd => exact .reservedBorrow hres hlook hvalid hloan hupd
  | unOpNeg hop => exact .unOpNeg (hop.mono_mode hm)
  | unOpNot hop => exact .unOpNot (hop.mono_mode hm)
  | binOpAdd hop₀ hop₁ => exact .binOpAdd (hop₀.mono_mode hm) (hop₁.mono_mode hm)
  | binOpSub hop₀ hop₁ => exact .binOpSub (hop₀.mono_mode hm) (hop₁.mono_mode hm)
  | binOpMul hop₀ hop₁ => exact .binOpMul (hop₀.mono_mode hm) (hop₁.mono_mode hm)
  | binOpLe hop₀ hop₁ => exact .binOpLe (hop₀.mono_mode hm) (hop₁.mono_mode hm)
  | binOpEq hop₀ hop₁ => exact .binOpEq (hop₀.mono_mode hm) (hop₁.mono_mode hm)
  | unOpNegSym hm₁ hop hfresh => exact .unOpNegSym (hm hm₁) (hop.mono_mode hm) hfresh
  | unOpNotSym hm₁ hop hfresh => exact .unOpNotSym (hm hm₁) (hop.mono_mode hm) hfresh
  | binOpArithSym hm₁ hbop hop₀ hop₁ hv₀ hv₁ hsym hfresh =>
    exact .binOpArithSym (hm hm₁) hbop (hop₀.mono_mode hm) (hop₁.mono_mode hm) hv₀ hv₁ hsym hfresh
  | binOpCmpSym hm₁ hbop hop₀ hop₁ hv₀ hv₁ hsym hfresh =>
    exact .binOpCmpSym (hm hm₁) hbop (hop₀.mono_mode hm) (hop₁.mono_mode hm) hv₀ hv₁ hsym hfresh

theorem EvalRval.of_llbc_mode {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (heval : EvalRval .llbc Ω rv v Ω') :
    EvalRval m Ω rv v Ω' :=
  heval.mono_mode (by intro h; simp at h)

theorem EvalRval.llbcPlus_iff_llbcSharp {Ω Ω' : State} {rv : Rval} {v : Val} :
    EvalRval .llbcPlus Ω rv v Ω' ↔ EvalRval .llbcSharp Ω rv v Ω' :=
  ⟨fun h => h.mono_mode (fun _ => Or.inr rfl), fun h => h.mono_mode (fun _ => Or.inl rfl)⟩

theorem Reorg.mono_mode {m₁ m₂ : SymMode} {Ω Ω' : State}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (hreorg : Reorg m₁ Ω Ω') :
    Reorg m₂ Ω Ω' := by
  induction hreorg with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq =>
    exact .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    exact .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    exact .endSharedLoan hlook hnoBor hupd hfres_abs huniq
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    exact .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize
  | expandPair hm₁ hlook hfresh₀ hfresh₁ hne hupd huniq =>
    exact .expandPair (hm hm₁) hlook hfresh₀ hfresh₁ hne hupd huniq
  | endAbstraction hm₁ hA hrel huniq =>
    exact .endAbstraction (hm hm₁) hA hrel huniq
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | none Ω => exact .none Ω

theorem Reorg.of_llbc_mode {m : SymMode} {Ω Ω' : State}
    (hreorg : Reorg .llbc Ω Ω') :
    Reorg m Ω Ω' :=
  hreorg.mono_mode (by intro h; simp at h)

theorem Reorg.llbcPlus_iff_llbcSharp {Ω Ω' : State} :
    Reorg .llbcPlus Ω Ω' ↔ Reorg .llbcSharp Ω Ω' :=
  ⟨fun h => h.mono_mode (fun _ => Or.inr rfl), fun h => h.mono_mode (fun _ => Or.inl rfl)⟩

theorem EvalArgs.mono_mode {m₁ m₂ : SymMode} {Ω Ω' : State} {ops : List Operand} {vs : List Val}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (hargs : EvalArgs m₁ Ω ops vs Ω') :
    EvalArgs m₂ Ω ops vs Ω' := by
  induction hargs with
  | nil Ω => exact .nil Ω
  | cons hhead _ ih => exact .cons (hhead.mono_mode hm) ih

theorem EvalArgs.llbcPlus_iff_llbcSharp {Ω Ω' : State} {ops : List Operand} {vs : List Val} :
    EvalArgs .llbcPlus Ω ops vs Ω' ↔ EvalArgs .llbcSharp Ω ops vs Ω' :=
  ⟨fun h => h.mono_mode (fun _ => Or.inr rfl), fun h => h.mono_mode (fun _ => Or.inl rfl)⟩

theorem PassArgs.mono_mode {m₁ m₂ : SymMode} {Ω Ω' : State} {xs : List (Var × Ty)} {ops : List Operand}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (hargs : PassArgs m₁ Ω xs ops Ω') :
    PassArgs m₂ Ω xs ops Ω' := by
  induction hargs with
  | nil Ω => exact .nil Ω
  | cons hop hfresh _ hsize hdisj ih =>
    exact .cons (hop.mono_mode hm) hfresh ih hsize hdisj

theorem DropVars.mono_mode {m₁ m₂ : SymMode} {Ω Ω' : State} {xs : List (Var × Ty)}
    (hdrop : DropVars m₁ Ω xs Ω') :
    DropVars m₂ Ω xs Ω' := by
  induction hdrop with
  | nil Ω => exact .nil Ω
  | cons hres hlook hoverwrite hupd hfresh _ hsize_p ih =>
    exact .cons hres hlook hoverwrite hupd hfresh ih hsize_p

theorem PopReturn.mono_mode {m₁ m₂ : SymMode} {Ω Ω' : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (hpop : PopReturn m₁ Ω retVar retTy dest Ω') :
    PopReturn m₂ Ω retVar retTy dest Ω' := by
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    exact .mk (hmove.mono_mode hm) hres hlook hoverwrite hupd hfresh hsize_p hsize_v

theorem StepEvalStmt.mono_mode {m₁ m₂ : SymMode} {prog : Prog} {n : Nat} {Ω : State} {s : Stmt} {res : StepResult}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (heval : StepEvalStmt m₁ prog n Ω s res) :
    StepEvalStmt m₂ prog n Ω s res := by
  induction heval with
  | zero Ω s => exact .zero Ω s
  | reorg hreorg _ ih => exact .reorg (hreorg.mono_mode hm) ih
  | skip n Ω => exact .skip n Ω
  | seqUnit _ _ ih₀ ih₁ => exact .seqUnit ih₀ ih₁
  | seqPropagate hr _ ih₀ => exact .seqPropagate hr ih₀
  | seqDiv _ ih₀ => exact .seqDiv ih₀
  | ifTrue hcond _ ih => exact .ifTrue (hcond.mono_mode hm) ih
  | ifFalse hcond _ ih => exact .ifFalse (hcond.mono_mode hm) ih
  | matchSum hread hbranch _ ih => exact .matchSum hread hbranch ih
  | output hread hcopy => exact .output hread (hcopy.mono_mode hm)
  | assign hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    exact .assign (hrv.mono_mode hm) hres hlook hoverwrite hupd hfresh hsize_p hsize_v
  | ret n Ω => exact .ret n Ω
  | panic n Ω => exact .panic n Ω
  | brk n Ω i => exact .brk n Ω i
  | cont n Ω i => exact .cont n Ω i
  | loopBreakInner _ ih => exact .loopBreakInner ih
  | loopBreakOuter _ ih => exact .loopBreakOuter ih
  | loopContinueInner _ _ ih₁ ih₂ => exact .loopContinueInner ih₁ ih₂
  | loopContinueOuter _ ih => exact .loopContinueOuter ih
  | loopPanic _ ih => exact .loopPanic ih
  | loopReturn _ ih => exact .loopReturn ih
  | loopDiv _ ih => exact .loopDiv ih
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    exact .callRet hfd (hargs.mono_mode hm) hinit ih hdrop.mono_mode (hpop.mono_mode hm)
  | callPanic hfd hargs hinit _ ih =>
    exact .callPanic hfd (hargs.mono_mode hm) hinit ih
  | callDiv hfd hargs hinit _ ih =>
    exact .callDiv hfd (hargs.mono_mode hm) hinit ih

theorem StepEvalStmt.of_llbc_mode {m : SymMode} {prog : Prog} {n : Nat} {Ω : State} {s : Stmt} {res : StepResult}
    (heval : StepEvalStmt .llbc prog n Ω s res) :
    StepEvalStmt m prog n Ω s res :=
  heval.mono_mode (by intro h; simp at h)

/-! ## 3. Stability of `.llbc` Inside `.llbcPlus` (and `.llbcSharp`) on Concrete States -/

theorem CopyVal.to_llbc_of_isConcrete {m : SymMode} {Ω : State} {v v' : Val}
    (hv : v.isConcrete = Bool.true) (hcopy : CopyVal m Ω v v') :
    v'.isConcrete = Bool.true ∧ CopyVal .llbc Ω v v' := by
  induction hcopy with
  | scalar l => exact ⟨rfl, .scalar l⟩
  | sharedBorrow ℓ => exact ⟨rfl, .sharedBorrow ℓ⟩
  | sharedLoan _ ih =>
    simp [Val.isConcrete] at hv
    obtain ⟨hv', hc⟩ := ih hv
    exact ⟨hv', .sharedLoan hc⟩
  | sumLeft _ ih =>
    simp [Val.isConcrete] at hv
    obtain ⟨hv', hc⟩ := ih hv
    exact ⟨hv', .sumLeft hc⟩
  | sumRight _ ih =>
    simp [Val.isConcrete] at hv
    obtain ⟨hv', hc⟩ := ih hv
    exact ⟨hv', .sumRight hc⟩
  | pair _ _ hdisj ih₀ ih₁ =>
    simp [Val.isConcrete] at hv
    obtain ⟨hv₀', hc₀⟩ := ih₀ hv.1
    obtain ⟨hv₁', hc₁⟩ := ih₁ hv.2
    exact ⟨by simp [Val.isConcrete, hv₀', hv₁'], .pair hc₀ hc₁ hdisj⟩
  | sym _ _ =>
    simp [Val.isConcrete] at hv

theorem CopyVal.llbcPlus_iff_llbc {Ω : State} {v v' : Val}
    (hv : v.isConcrete = Bool.true) :
    CopyVal .llbcPlus Ω v v' ↔ CopyVal .llbc Ω v v' :=
  ⟨fun h => (h.to_llbc_of_isConcrete hv).2, CopyVal.of_llbc_mode⟩

theorem EvalOp.to_llbc_of_isConcrete {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (hΩ : Ω.isConcrete) (heval : EvalOp m Ω op v Ω') :
    v.isConcrete = Bool.true ∧ Ω'.isConcrete ∧ EvalOp .llbc Ω op v Ω' := by
  induction heval with
  | move hres hlook hvalid hupd hsize =>
    have hv := (hΩ.lookup hlook).2
    have hΩ' := hΩ.update rfl hupd
    exact ⟨hv, hΩ', .move hres hlook hvalid hupd hsize⟩
  | copy hread hcopy =>
    have hv₀ := hread.isConcrete hΩ
    obtain ⟨hv', hcopy'⟩ := hcopy.to_llbc_of_isConcrete hv₀
    exact ⟨hv', hΩ, .copy hread hcopy'⟩
  | const l =>
    exact ⟨rfl, hΩ, .const l⟩
  | sumLeft _ ih =>
    obtain ⟨hv, hΩ', hop⟩ := ih hΩ
    exact ⟨hv, hΩ', .sumLeft hop⟩
  | sumRight _ ih =>
    obtain ⟨hv, hΩ', hop⟩ := ih hΩ
    exact ⟨hv, hΩ', .sumRight hop⟩
  | pair _ _ hdisj ih₀ ih₁ =>
    obtain ⟨hv₀, hΩ₁, hop₀⟩ := ih₀ hΩ
    obtain ⟨hv₁, hΩ₂, hop₁⟩ := ih₁ hΩ₁
    exact ⟨by simp [Val.isConcrete, hv₀, hv₁], hΩ₂, .pair hop₀ hop₁ hdisj⟩

theorem EvalOp.llbcPlus_iff_llbc {Ω Ω' : State} {op : Operand} {v : Val}
    (hΩ : Ω.isConcrete) :
    EvalOp .llbcPlus Ω op v Ω' ↔ EvalOp .llbc Ω op v Ω' :=
  ⟨fun h => (h.to_llbc_of_isConcrete hΩ).2.2, EvalOp.of_llbc_mode⟩

theorem EvalRval.to_llbc_of_isConcrete {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (hΩ : Ω.isConcrete) (heval : EvalRval m Ω rv v Ω') :
    v.isConcrete = Bool.true ∧ Ω'.isConcrete ∧ EvalRval .llbc Ω rv v Ω' := by
  cases heval with
  | op hop =>
    obtain ⟨hv, hΩ', hop'⟩ := hop.to_llbc_of_isConcrete hΩ
    exact ⟨hv, hΩ', .op hop'⟩
  | mutBorrow hres hlook hvalid hfresh hupd hsize =>
    have hv₀ := (hΩ.lookup hlook).2
    have hΩ' := hΩ.update rfl hupd
    exact ⟨hv₀, hΩ', .mutBorrow hres hlook hvalid hfresh hupd hsize⟩
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    rename_i p h v₀ v' ℓ
    have hv₀ := (hΩ.lookup hlook).2
    have hv' : v'.isConcrete = Bool.true := by
      rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact hv₀
      · exact hv₀
    have hΩ' := hΩ.update hv' hupd
    exact ⟨rfl, hΩ', .sharedBorrow hres hlook hvalid hloan hupd huniq⟩
  | reservedBorrow hres hlook hvalid hloan hupd =>
    rename_i p h v₀ v' ℓ
    have hv₀ := (hΩ.lookup hlook).2
    have hv' : v'.isConcrete = Bool.true := by
      rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact hv₀
      · exact hv₀
    have hΩ' := hΩ.update hv' hupd
    exact ⟨rfl, hΩ', .reservedBorrow hres hlook hvalid hloan hupd⟩
  | unOpNeg hop =>
    obtain ⟨_, hΩ', hop'⟩ := hop.to_llbc_of_isConcrete hΩ
    exact ⟨rfl, hΩ', .unOpNeg hop'⟩
  | unOpNot hop =>
    obtain ⟨_, hΩ', hop'⟩ := hop.to_llbc_of_isConcrete hΩ
    exact ⟨rfl, hΩ', .unOpNot hop'⟩
  | binOpAdd hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.to_llbc_of_isConcrete hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.to_llbc_of_isConcrete hΩ₁
    exact ⟨rfl, hΩ₂, .binOpAdd hop₀' hop₁'⟩
  | binOpSub hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.to_llbc_of_isConcrete hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.to_llbc_of_isConcrete hΩ₁
    exact ⟨rfl, hΩ₂, .binOpSub hop₀' hop₁'⟩
  | binOpMul hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.to_llbc_of_isConcrete hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.to_llbc_of_isConcrete hΩ₁
    exact ⟨rfl, hΩ₂, .binOpMul hop₀' hop₁'⟩
  | binOpLe hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.to_llbc_of_isConcrete hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.to_llbc_of_isConcrete hΩ₁
    exact ⟨rfl, hΩ₂, .binOpLe hop₀' hop₁'⟩
  | binOpEq hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := hop₀.to_llbc_of_isConcrete hΩ
    obtain ⟨_, hΩ₂, hop₁'⟩ := hop₁.to_llbc_of_isConcrete hΩ₁
    exact ⟨rfl, hΩ₂, .binOpEq hop₀' hop₁'⟩
  | unOpNegSym _ hop _ =>
    obtain ⟨hv, _, _⟩ := hop.to_llbc_of_isConcrete hΩ
    simp [Val.isConcrete] at hv
  | unOpNotSym _ hop _ =>
    obtain ⟨hv, _, _⟩ := hop.to_llbc_of_isConcrete hΩ
    simp [Val.isConcrete] at hv
  | binOpArithSym _ _ hop₀ hop₁ _ _ hsym _ =>
    obtain ⟨hv₀, hΩ₁, _⟩ := hop₀.to_llbc_of_isConcrete hΩ
    obtain ⟨hv₁, _, _⟩ := hop₁.to_llbc_of_isConcrete hΩ₁
    rcases hsym with h₀ | h₁
    · rw [hv₀] at h₀; contradiction
    · rw [hv₁] at h₁; contradiction
  | binOpCmpSym _ _ hop₀ hop₁ _ _ hsym _ =>
    obtain ⟨hv₀, hΩ₁, _⟩ := hop₀.to_llbc_of_isConcrete hΩ
    obtain ⟨hv₁, _, _⟩ := hop₁.to_llbc_of_isConcrete hΩ₁
    rcases hsym with h₀ | h₁
    · rw [hv₀] at h₀; contradiction
    · rw [hv₁] at h₁; contradiction

theorem EvalRval.llbcPlus_iff_llbc {Ω Ω' : State} {rv : Rval} {v : Val}
    (hΩ : Ω.isConcrete) :
    EvalRval .llbcPlus Ω rv v Ω' ↔ EvalRval .llbc Ω rv v Ω' :=
  ⟨fun h => (h.to_llbc_of_isConcrete hΩ).2.2, EvalRval.of_llbc_mode⟩

theorem Reorg.to_llbc_of_isConcrete {m : SymMode} {Ω Ω' : State}
    (hΩ : Ω.isConcrete) (hreorg : Reorg m Ω Ω') :
    Ω'.isConcrete ∧ Reorg .llbc Ω Ω' := by
  induction hreorg with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq =>
    have hv := (hΩ.lookup hbor).2
    simp [Val.isConcrete] at hv
    have hΩ₁ := hΩ.update rfl hupd₁
    have hΩ' := hΩ₁.update hv hupd₂
    exact ⟨hΩ', .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq⟩
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    have hΩ' := hΩ.update rfl hupd
    exact ⟨hΩ', .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd⟩
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    have hv := (hΩ.lookup hlook).2
    simp [Val.isConcrete] at hv
    have hΩ' := hΩ.update hv hupd
    exact ⟨hΩ', .endSharedLoan hlook hnoBor hupd hfres_abs huniq⟩
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    have hv := (hΩ.lookup hloan).2
    simp [Val.isConcrete] at hv
    have hΩ₃ := hΩ.update (by simpa [Val.isConcrete] using hv) hupd₁
    have hΩ' := hΩ₃.update rfl hupd₂
    exact ⟨hΩ', .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize⟩
  | expandPair _ hlook _ _ _ _ _ =>
    have hv := (hΩ.lookup hlook).2
    simp [Val.isConcrete] at hv
  | endAbstraction _ hA _ _ =>
    simp [State.findAbs?, hΩ.1] at hA
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨hΩ₁, hr₁⟩ := ih₁ hΩ
    obtain ⟨hΩ₂, hr₂⟩ := ih₂ hΩ₁
    exact ⟨hΩ₂, .seq hr₁ hr₂⟩
  | none Ω =>
    exact ⟨hΩ, .none Ω⟩

theorem Reorg.llbcPlus_iff_llbc {Ω Ω' : State}
    (hΩ : Ω.isConcrete) :
    Reorg .llbcPlus Ω Ω' ↔ Reorg .llbc Ω Ω' :=
  ⟨fun h => (h.to_llbc_of_isConcrete hΩ).2, Reorg.of_llbc_mode⟩

theorem ReorgStar.isConcrete {m : SymMode} {Ω Ω' : State}
    (hΩ : Ω.isConcrete) (h : ReorgStar m Ω Ω') : Ω'.isConcrete := by
  induction h with
  | refl _ => exact hΩ
  | step hhead _ ih => exact ih (hhead.to_llbc_of_isConcrete hΩ).1

theorem InitVars.isConcrete {Ω Ω' : State} {xs : List (Var × Ty)}
    (hΩ : Ω.isConcrete) (hinit : InitVars Ω xs Ω') :
    Ω'.isConcrete := by
  induction hinit with
  | nil => exact hΩ
  | @cons Ω₀ _ x _ _ _ _ ih =>
    exact ih (hΩ.set (.var x) rfl)

theorem PassArgs.to_llbc_of_isConcrete {m : SymMode} {Ω Ω' : State} {xs : List (Var × Ty)} {ops : List Operand}
    (hΩ : Ω.isConcrete) (hargs : PassArgs m Ω xs ops Ω') :
    Ω'.isConcrete ∧ PassArgs .llbc Ω xs ops Ω' := by
  induction hargs with
  | nil Ω => exact ⟨hΩ, .nil Ω⟩
  | @cons Ω₀ Ω₁ Ω₂ x τ xs op ops v hop hfresh _ hsize hdisj ih =>
    obtain ⟨hv, hΩ₁, hop'⟩ := hop.to_llbc_of_isConcrete hΩ
    obtain ⟨hΩ₂, hrest'⟩ := ih (hΩ₁.set (.var x) hv)
    exact ⟨hΩ₂, .cons hop' hfresh hrest' hsize hdisj⟩

theorem DropVars.to_llbc_of_isConcrete {m : SymMode} {Ω Ω' : State} {xs : List (Var × Ty)}
    (hΩ : Ω.isConcrete) (hdrop : DropVars m Ω xs Ω') :
    Ω'.isConcrete ∧ DropVars .llbc Ω xs Ω' := by
  induction hdrop with
  | nil Ω => exact ⟨hΩ, .nil Ω⟩
  | @cons Ω₀ Ω₁ Ω₂ x τ xs h v_p u hres hlook hoverwrite hupd hfresh _ hsize_p ih =>
    have hvp := (hΩ.lookup hlook).2
    have hΩ₁ := hΩ.update rfl hupd
    obtain ⟨hΩ₂, hrest'⟩ := ih ((hΩ₁.set (.unnamed u) hvp).erase (.var x))
    exact ⟨hΩ₂, .cons hres hlook hoverwrite hupd hfresh hrest' hsize_p⟩

theorem PopReturn.to_llbc_of_isConcrete {m : SymMode} {Ω Ω' : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hΩ : Ω.isConcrete) (hpop : PopReturn m Ω retVar retTy dest Ω') :
    Ω'.isConcrete ∧ PopReturn .llbc Ω retVar retTy dest Ω' := by
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    rename_i Ω₁ Ω₂ h v_ret v_p u
    obtain ⟨hv_ret, hΩ₁, hmove'⟩ := hmove.to_llbc_of_isConcrete hΩ
    have hΩ₁_erase := hΩ₁.erase (.var retVar)
    have hvp := (hΩ₁_erase.lookup hlook).2
    have hΩ₂ := hΩ₁_erase.update hv_ret hupd
    exact ⟨hΩ₂.set (.unnamed u) hvp, .mk hmove' hres hlook hoverwrite hupd hfresh hsize_p hsize_v⟩

theorem StepEvalStmt.to_llbc_of_isConcrete {m : SymMode} {prog : Prog} {n : Nat} {Ω : State} {s : Stmt} {res : StepResult}
    (hΩ : Ω.isConcrete) (heval : StepEvalStmt m prog n Ω s res) :
    (∀ r Ω', res = .done r Ω' → Ω'.isConcrete) ∧
      StepEvalStmt .llbc prog n Ω s res := by
  induction heval with
  | zero Ω s =>
    exact ⟨(by intro _ _ h; cases h), .zero Ω s⟩
  | reorg hreorg _ ih =>
    obtain ⟨hΩ₁, hreorg'⟩ := hreorg.to_llbc_of_isConcrete hΩ
    obtain ⟨hdone, heval'⟩ := ih hΩ₁
    exact ⟨hdone, .reorg hreorg' heval'⟩
  | skip n Ω =>
    exact ⟨(by intro _ _ h; cases h; exact hΩ), .skip n Ω⟩
  | seqUnit _ _ ih₀ ih₁ =>
    obtain ⟨hdone₀, heval₀'⟩ := ih₀ hΩ
    have hΩ₁ := hdone₀ .unit _ rfl
    obtain ⟨hdone₁, heval₁'⟩ := ih₁ hΩ₁
    exact ⟨hdone₁, .seqUnit heval₀' heval₁'⟩
  | seqPropagate hr _ ih₀ =>
    obtain ⟨hdone₀, heval₀'⟩ := ih₀ hΩ
    exact ⟨hdone₀, .seqPropagate hr heval₀'⟩
  | seqDiv _ ih₀ =>
    obtain ⟨_, heval₀'⟩ := ih₀ hΩ
    exact ⟨(by intro _ _ h; cases h), .seqDiv heval₀'⟩
  | ifTrue hcond _ ih =>
    obtain ⟨_, hΩ', hcond'⟩ := hcond.to_llbc_of_isConcrete hΩ
    obtain ⟨hdone, heval'⟩ := ih hΩ'
    exact ⟨hdone, .ifTrue hcond' heval'⟩
  | ifFalse hcond _ ih =>
    obtain ⟨_, hΩ', hcond'⟩ := hcond.to_llbc_of_isConcrete hΩ
    obtain ⟨hdone, heval'⟩ := ih hΩ'
    exact ⟨hdone, .ifFalse hcond' heval'⟩
  | matchSum hread hbranch _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hΩ
    exact ⟨hdone, .matchSum hread hbranch heval'⟩
  | output hread hcopy =>
    have hv := hread.isConcrete hΩ
    obtain ⟨_, hcopy'⟩ := hcopy.to_llbc_of_isConcrete hv
    exact ⟨(by intro _ _ h; cases h; exact hΩ), .output hread hcopy'⟩
  | assign hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    rename_i Ω₀ Ω' Ω'' p rv h v v_p u
    obtain ⟨hv, hΩ', hrv'⟩ := hrv.to_llbc_of_isConcrete hΩ
    have hvp := (hΩ'.lookup hlook).2
    have hΩ'' := hΩ'.update hv hupd
    exact ⟨(by intro _ _ h; cases h; exact hΩ''.set (.unnamed u) hvp),
      .assign hrv' hres hlook hoverwrite hupd hfresh hsize_p hsize_v⟩
  | ret n Ω =>
    exact ⟨(by intro _ _ h; cases h; exact hΩ), .ret n Ω⟩
  | panic n Ω =>
    exact ⟨(by intro _ _ h; cases h; exact hΩ), .panic n Ω⟩
  | brk n Ω i =>
    exact ⟨(by intro _ _ h; cases h; exact hΩ), .brk n Ω i⟩
  | cont n Ω i =>
    exact ⟨(by intro _ _ h; cases h; exact hΩ), .cont n Ω i⟩
  | loopBreakInner _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hΩ
    exact ⟨(by intro _ _ h; cases h; exact hdone (.brk 0) _ rfl), .loopBreakInner heval'⟩
  | loopBreakOuter _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hΩ
    exact ⟨(by intro _ _ h; cases h; exact hdone (.brk _) _ rfl), .loopBreakOuter heval'⟩
  | loopContinueInner _ _ ih₁ ih₂ =>
    obtain ⟨hdone₁, heval₁'⟩ := ih₁ hΩ
    have hΩ' := hdone₁ (.cont 0) _ rfl
    obtain ⟨hdone₂, heval₂'⟩ := ih₂ hΩ'
    exact ⟨hdone₂, .loopContinueInner heval₁' heval₂'⟩
  | loopContinueOuter _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hΩ
    exact ⟨(by intro _ _ h; cases h; exact hdone (.cont _) _ rfl), .loopContinueOuter heval'⟩
  | loopPanic _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hΩ
    exact ⟨(by intro _ _ h; cases h; exact hdone .panic _ rfl), .loopPanic heval'⟩
  | loopReturn _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hΩ
    exact ⟨(by intro _ _ h; cases h; exact hdone .ret _ rfl), .loopReturn heval'⟩
  | loopDiv _ ih =>
    obtain ⟨_, heval'⟩ := ih hΩ
    exact ⟨(by intro _ _ h; cases h), .loopDiv heval'⟩
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    obtain ⟨hΩ₁, hargs'⟩ := hargs.to_llbc_of_isConcrete hΩ
    have hΩ₂ := hinit.isConcrete hΩ₁
    obtain ⟨hdone_body, hbody'⟩ := ih hΩ₂
    have hΩ₃ := hdone_body .ret _ rfl
    obtain ⟨hΩ₄, hdrop'⟩ := hdrop.to_llbc_of_isConcrete hΩ₃
    obtain ⟨hΩ₅, hpop'⟩ := hpop.to_llbc_of_isConcrete hΩ₄
    exact ⟨(by intro _ _ h; cases h; exact hΩ₅), .callRet hfd hargs' hinit hbody' hdrop' hpop'⟩
  | callPanic hfd hargs hinit _ ih =>
    obtain ⟨hΩ₁, hargs'⟩ := hargs.to_llbc_of_isConcrete hΩ
    have hΩ₂ := hinit.isConcrete hΩ₁
    obtain ⟨hdone_body, hbody'⟩ := ih hΩ₂
    have hΩ₃ := hdone_body .panic _ rfl
    exact ⟨(by intro _ _ h; cases h; exact hΩ₃), .callPanic hfd hargs' hinit hbody'⟩
  | callDiv hfd hargs hinit _ ih =>
    obtain ⟨hΩ₁, hargs'⟩ := hargs.to_llbc_of_isConcrete hΩ
    have hΩ₂ := hinit.isConcrete hΩ₁
    obtain ⟨_, hbody'⟩ := ih hΩ₂
    exact ⟨(by intro _ _ h; cases h), .callDiv hfd hargs' hinit hbody'⟩

/-- Stability of `.llbc` inside `.llbcPlus` on concrete states:
    `Ω ⊢_{llbc+} s ⇝^n res ↔ Ω ⊢_{llbc} s ⇝^n res` whenever `Ω.isConcrete`. -/
theorem stepEvalStmt_llbcPlus_iff_llbc {prog : Prog} {n : Nat} {Ω : State} {s : Stmt} {res : StepResult}
    (hΩ : Ω.isConcrete) :
    StepEvalStmt .llbcPlus prog n Ω s res ↔ StepEvalStmt .llbc prog n Ω s res :=
  ⟨fun h => (h.to_llbc_of_isConcrete hΩ).2, StepEvalStmt.of_llbc_mode⟩

/-- Stability of divergence between `.llbcPlus` and `.llbc` on concrete states. -/
theorem diverges_llbcPlus_iff_llbc {prog : Prog} {Ω : State} {s : Stmt}
    (hΩ : Ω.isConcrete) :
    Diverges .llbcPlus prog Ω s ↔ Diverges .llbc prog Ω s :=
  ⟨fun h n => (stepEvalStmt_llbcPlus_iff_llbc hΩ).mp (h n),
   fun h n => (stepEvalStmt_llbcPlus_iff_llbc hΩ).mpr (h n)⟩

/-! ## 4. Refinement (`StateRel`), Symbolic Substitution Recovery, and `LLBC#` ↔ `LLBC+` ↔ `LLBC` Simulation -/

theorem Val.substSym_of_not_containsSym {v : Val} {σ : SymId}
    (hnot : v.containsSym σ = Bool.false) (w : Val) :
    Val.substSym σ w v = v := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ignored _ => rfl
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simp [Val.containsSym] at hnot
    simp [Val.substSym, ih hnot]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.containsSym] at hnot
    simp [Val.substSym, ih₀ hnot.1, ih₁ hnot.2]
  | sym σ' τ =>
    simp [Val.containsSym] at hnot
    have hne : (σ' == σ) = Bool.false := beq_false_of_ne (Ne.symm hnot)
    simp [Val.substSym, hne]

theorem Val.containsSym_false_of_isConcrete {v : Val}
    (hv : v.isConcrete = Bool.true) (σ : SymId) :
    v.containsSym σ = Bool.false := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ => rfl
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simp [Val.isConcrete] at hv
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.isConcrete] at hv
    simp [Val.containsSym, ih₀ hv.1, ih₁ hv.2]
  | sym _ _ | ignored _ =>
    simp [Val.isConcrete] at hv

theorem State.FreshSym.of_isConcrete {Ω : State}
    (hΩ : Ω.isConcrete) (σ : SymId) :
    Ω.FreshSym σ := by
  rintro (⟨id, v, hlook, hsym⟩ | ⟨A, hA, _⟩)
  · rw [Val.containsSym_false_of_isConcrete (hΩ.2 id v hlook) σ] at hsym
    contradiction
  · rw [hΩ.1] at hA
    contradiction

theorem RegionAbs.substSym_of_not_containsSym {A : RegionAbs} {σ : SymId}
    (hnot : A.containsSym σ = Bool.false) (w : Val) :
    A.substSym σ w = A := by
  cases A with
  | mk absId regions vals =>
    simp only [RegionAbs.containsSym] at hnot
    simp only [RegionAbs.substSym, mk.injEq, true_and]
    induction vals with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at hnot
      simp only [List.map_cons, Val.substSym_of_not_containsSym hnot.1 w, ih hnot.2]

theorem List.map_substSym_eq_self {As : List RegionAbs} {σ : SymId} {w : Val}
    (habs : ∀ A ∈ As, A.substSym σ w = A) :
    As.map (RegionAbs.substSym σ w) = As := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    have hhead : A.substSym σ w = A := habs A (.head As)
    have htail : ∀ A' ∈ As, A'.substSym σ w = A' := fun A' hA' => habs A' (.tail A hA')
    simp only [List.map_cons, hhead, ih htail]

theorem State.substSym_of_freshSym {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (w : Val) :
    Ω.substSym σ w = Ω := by
  apply State.ext
  · intro id
    simp only [State.substSym_apply]
    cases h : Ω id with
    | none => rfl
    | some v =>
      have hnot : v.containsSym σ = Bool.false := by
        rcases Bool.eq_false_or_eq_true (v.containsSym σ) with htrue | hfalse
        · exfalso; exact hfresh (Or.inl ⟨id, v, h, htrue⟩)
        · exact hfalse
      simp only [Option.map_some, Val.substSym_of_not_containsSym hnot w]
  · simp only [State.substSym]
    apply List.map_substSym_eq_self
    intro A hA
    have hnot : A.containsSym σ = Bool.false := by
      rcases Bool.eq_false_or_eq_true (A.containsSym σ) with htrue | hfalse
      · exfalso; exact hfresh (Or.inr ⟨A, hA, htrue⟩)
      · exact hfalse
    exact RegionAbs.substSym_of_not_containsSym hnot w

/-- If `σ` is fresh in `Ω` and we replace the value `v` at environment identifier `id` with `.sym σ τ`
    (as in `StateRel.toSymbolic`), substituting `v` for `σ` recovers `Ω` identically. -/
theorem State.substSym_set_sym_of_freshSym {Ω : State} {id : Ident} {v : Val} {σ : SymId} {τ : Ty}
    (hfresh : Ω.FreshSym σ) (hlook : Ω id = some v) (hsize : v.sizeof = τ.sizeof := by rfl) :
    ((Ω.set id (.sym σ τ)).substSym σ v) = Ω := by
  apply State.ext
  · intro id'
    simp only [State.substSym_apply, State.set_apply]
    by_cases h : id' == id
    · have hEq : id' = id := eq_of_beq h
      subst hEq
      simp [Val.substSym, hlook, hsize]
    · have hfalse : (id' == id) = Bool.false := Bool.eq_false_iff.mpr h
      rw [hfalse]
      cases hget : Ω id' with
      | none => rfl
      | some v' =>
        have hnot : v'.containsSym σ = Bool.false := by
          rcases Bool.eq_false_or_eq_true (v'.containsSym σ) with htrue | hfalse
          · exfalso; exact hfresh (Or.inl ⟨id', v', hget, htrue⟩)
          · exact hfalse
        simp [Val.substSym_of_not_containsSym hnot v]
  · simp only [State.substSym, State.set_abs]
    apply List.map_substSym_eq_self
    intro A hA
    have hnot : A.containsSym σ = Bool.false := by
      rcases Bool.eq_false_or_eq_true (A.containsSym σ) with htrue | hfalse
      · exfalso; exact hfresh (Or.inr ⟨A, hA, htrue⟩)
      · exact hfalse
    exact RegionAbs.substSym_of_not_containsSym hnot v

/-! ### Simulation Between `SymEvalStmt` (`LLBC#`) and `StepEvalStmt` (`LLBC+` / `LLBC`) -/

/-- Whether a statement contains no `.call` constructs (loops are allowed). -/
def Stmt.isCallFree : Stmt → Bool
  | .skip | .assign _ _ | .output _ | .ret | .panic | .brk _ | .cont _ => Bool.true
  | .seq s₀ s₁ | .ite _ s₀ s₁ | .matchSum _ s₀ s₁ =>
    s₀.isCallFree && s₁.isCallFree
  | .loop s => s.isCallFree
  | .call _ _ _ => Bool.false

/-- Forward simulation from `StepEvalStmt` (`.llbc` / `.llbcPlus`) to `SymEvalStmt` (`LLBC#`)
    on call-free statements (including loops): any terminating execution produces a singleton branch
    in `SymEvalStmt`. -/
theorem StepEvalStmt.to_symEvalStmt {prog : Prog} {m : SymMode} {n : Nat}
    {Ω Ω' : State} {s : Stmt} {r : Outcome}
    (hfree : s.isCallFree = Bool.true)
    (heval : StepEvalStmt m prog n Ω s (.done r Ω')) :
    SymEvalStmt prog Ω s [(r, Ω')] := by
  generalize hres : StepResult.done r Ω' = res at heval
  induction heval generalizing r Ω' with
  | zero => cases hres
  | reorg hreorg _ ih =>
    exact .reorg (hreorg.mono_mode (fun _ => Or.inr rfl)) (ih hfree hres)
  | skip _ Ω₀ =>
    cases hres
    exact .skip Ω₀
  | seqUnit heval₀ heval₁ ih₀ ih₁ =>
    simp [Stmt.isCallFree] at hfree
    have hsym₀ := ih₀ hfree.1 rfl
    have hsym₁ := ih₁ hfree.2 hres
    have hcont : SymEvalCont prog [(.unit, _)] _ ([(r, Ω')] ++ []) :=
      .consUnit hsym₁ (.nil _)
    simp only [List.append_nil] at hcont
    exact .seq hsym₀ hcont
  | seqPropagate hr _ ih₀ =>
    cases hres
    simp [Stmt.isCallFree] at hfree
    have hsym₀ := ih₀ hfree.1 rfl
    exact .seq hsym₀ (.consNonUnit hr (.nil _))
  | seqDiv => cases hres
  | ifTrue hcond _ ih =>
    simp [Stmt.isCallFree] at hfree
    exact .ifTrue (hcond.mono_mode (fun _ => Or.inr rfl)) (ih hfree.1 hres)
  | ifFalse hcond _ ih =>
    simp [Stmt.isCallFree] at hfree
    exact .ifFalse (hcond.mono_mode (fun _ => Or.inr rfl)) (ih hfree.2 hres)
  | matchSum hread hbranch _ ih =>
    rename_i k Ω₀ p s₀ s₁ s_b v res₀ _
    simp [Stmt.isCallFree] at hfree
    have hfree_b : s_b.isCallFree = Bool.true := by
      rcases hbranch with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · exact hfree.1
      · exact hfree.2
    exact .matchSum hread hbranch (ih hfree_b hres)
  | output hread hcopy =>
    cases hres
    exact .output hread (hcopy.mono_mode (fun _ => Or.inr rfl))
  | assign hrv hres_p hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    cases hres
    exact .assign (hrv.mono_mode (fun _ => Or.inr rfl)) hres_p hlook hoverwrite hupd hfresh hsize_p hsize_v
  | ret _ Ω₀ =>
    cases hres
    exact .ret Ω₀
  | panic _ Ω₀ =>
    cases hres
    exact .panic Ω₀
  | brk _ Ω₀ i =>
    cases hres
    exact .brk Ω₀ i
  | cont _ Ω₀ i =>
    cases hres
    exact .cont Ω₀ i
  | loopBreakInner _ ih =>
    cases hres
    simp [Stmt.isCallFree] at hfree
    exact .loop (ih hfree rfl) (.consBreakInner (.nil _))
  | loopBreakOuter _ ih =>
    cases hres
    simp [Stmt.isCallFree] at hfree
    exact .loop (ih hfree rfl) (.consBreakOuter (.nil _))
  | loopContinueInner _ _ ih₁ ih₂ =>
    have hsym₁ := ih₁ hfree rfl
    have hsym₂ := ih₂ hfree hres
    have hcont : SymEvalLoopCont prog [(.cont 0, _)] _ ([(r, Ω')] ++ []) :=
      .consContinueInner hsym₂ (.nil _)
    simp only [List.append_nil] at hcont
    exact .loop hsym₁ hcont
  | loopContinueOuter _ ih =>
    cases hres
    simp [Stmt.isCallFree] at hfree
    exact .loop (ih hfree rfl) (.consContinueOuter (.nil _))
  | loopPanic _ ih =>
    cases hres
    simp [Stmt.isCallFree] at hfree
    exact .loop (ih hfree rfl) (.consPanic (.nil _))
  | loopReturn _ ih =>
    cases hres
    simp [Stmt.isCallFree] at hfree
    exact .loop (ih hfree rfl) (.consReturn (.nil _))
  | loopDiv =>
    cases hres
  | callRet | callPanic | callDiv =>
    simp [Stmt.isCallFree] at hfree

/-- Every branch `(r, Ω')` produced by a borrow-checked function `fd` (`BorrowChecks prog fd`)
    either panics (`r = .panic`) or returns (`r = .ret`) in a state refining a target symbolic
    state `Ω₁` satisfying `FunBorrowSpec fd Ω₀ Ω' Ω₁` (`StateRel Ω' Ω₁`). -/
theorem BorrowChecks.branch_safety {prog : Prog} {fd : FunDecl}
    (hbc : BorrowChecks prog fd) :
    ∃ absIds A_ext paramVals Ω₀ S,
      InitSym fd absIds A_ext paramVals Ω₀ ∧
      SymEvalStmt prog Ω₀ fd.body S ∧
      ∀ r Ω', (r, Ω') ∈ S →
        r = .panic ∨ (r = .ret ∧ ∃ Ω₁, FunBorrowSpec fd Ω₀ Ω' Ω₁ ∧ StateRel Ω' Ω₁) := by
  obtain ⟨absIds, A_ext, paramVals, Ω₀, S, hinit, heval, hbranches⟩ := hbc
  refine ⟨absIds, A_ext, paramVals, Ω₀, S, hinit, heval, ?_⟩
  intro r Ω' hmem
  rcases hbranches (r, Ω') hmem with ⟨Ω'', hEq⟩ | ⟨Ω'', Ω₁, hEq, hspec, hrel⟩
  · injection hEq with hr _
    exact Or.inl hr
  · injection hEq with hr hΩ
    subst hΩ
    exact Or.inr ⟨hr, Ω₁, ⟨hinit, hspec⟩, hrel⟩

/-! ### Forward Simulation of `CopyVal`, `EvalOp`, and `EvalRval` Across `StateRel.absPerm` -/

theorem State.FreshSym.of_perm_absVals {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {σ : SymId} (hfresh : Ω.FreshSym σ) :
    (Ω.updateAbsVals A.absId vals').FreshSym σ := by
  rintro (⟨id, v, hlook, hsym⟩ | ⟨B', hB', hsym⟩)
  · exact hfresh (Or.inl ⟨id, v, hlook, hsym⟩)
  · simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, hB'_eq⟩ := hB'
    by_cases h : B.absId == A.absId
    · simp only [h, ↓reduceIte] at hB'_eq
      subst hB'_eq
      simp only [RegionAbs.containsSym, List.any_eq_true] at hsym
      obtain ⟨v, hv', hvsym⟩ := hsym
      have hv : v ∈ A.vals := hperm.symm.subset hv'
      have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
      apply hfresh (Or.inr ⟨A, hA_mem, ?_⟩)
      simp only [RegionAbs.containsSym, List.any_eq_true]
      exact ⟨v, hv, hvsym⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hB'_eq
      subst hB'_eq
      exact hfresh (Or.inr ⟨B, hB, hsym⟩)

theorem State.FreshLoan.of_perm_absVals {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {ℓ : Loan} (hfresh : Ω.FreshLoan ℓ) :
    (Ω.updateAbsVals A.absId vals').FreshLoan ℓ := by
  rintro (⟨id, v, hlook, hloan⟩ | ⟨B', hB', hloan⟩)
  · exact hfresh (Or.inl ⟨id, v, hlook, hloan⟩)
  · simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, hB'_eq⟩ := hB'
    by_cases h : B.absId == A.absId
    · simp only [h, ↓reduceIte] at hB'_eq
      subst hB'_eq
      simp only [RegionAbs.containsLoan, List.any_eq_true] at hloan
      obtain ⟨v, hv', hvloan⟩ := hloan
      have hv : v ∈ A.vals := hperm.symm.subset hv'
      have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
      apply hfresh (Or.inr ⟨A, hA_mem, ?_⟩)
      simp only [RegionAbs.containsLoan, List.any_eq_true]
      exact ⟨v, hv, hvloan⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hB'_eq
      subst hB'_eq
      exact hfresh (Or.inr ⟨B, hB, hloan⟩)

theorem State.FreshAbsId.updateAbsVals {Ω : State} {absId id : AbsId} {vals' : List Val} :
    (Ω.updateAbsVals absId vals').FreshAbsId id ↔ Ω.FreshAbsId id := by
  constructor
  · intro hfresh ⟨B, hB, hEq⟩
    apply hfresh
    refine ⟨if B.absId == absId then { B with vals := vals' } else B, ?_, ?_⟩
    · simp only [State.updateAbsVals, List.mem_map]
      exact ⟨B, hB, rfl⟩
    · cases B.absId == absId <;> exact hEq
  · intro hfresh ⟨B', hB', hEq⟩
    simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    apply hfresh ⟨B, hB, ?_⟩
    cases h : B.absId == absId <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hEq <;> exact hEq

theorem CopyVal.of_perm_absVals {m : SymMode} {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {v v' : Val} (hcopy : CopyVal m Ω v v') :
    CopyVal m (Ω.updateAbsVals A.absId vals') v v' := by
  induction hcopy with
  | scalar l => exact .scalar l
  | sharedBorrow ℓ => exact .sharedBorrow ℓ
  | sharedLoan _ ih => exact .sharedLoan ih
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj
  | sym hm hfresh => exact .sym hm (hfresh.of_perm_absVals hA hperm)

theorem State.update_updateAbsVals_of_not_insideAbs {Ω Ω₁ : State} {h : Hole} {w : Val}
    (hnotAbs : h.insideAbs = Bool.false) (hupd : Ω.update h w = some Ω₁)
    (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').update h w = some (Ω₁.updateAbsVals absId vals') := by
  induction h generalizing w Ω₁ with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rfl
  | abs _ _ =>
    simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    have hlook_eq := State.lookup_updateAbsVals_of_not_insideAbs hnotAbs absId vals' (Ω := Ω)
    cases δ <;> simp only [State.update] at hupd ⊢ <;> rw [hlook_eq]
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd

/-- Forward simulation of `EvalOp` across `StateRel.absPerm` (`A.vals.Perm vals'`):
    operand evaluation never modifies `Ω.abs`, commutes with `updateAbsVals`,
    and preserves `StateRel.absPerm`. -/
theorem EvalOp.of_perm_absVals {m : SymMode} {Ω Ω₁ : State} {A : RegionAbs} {vals' : List Val}
    {op : Operand} {v : Val}
    (hA : Ω.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    (heval : EvalOp m Ω op v Ω₁)
    (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide) :
    Ω₁.abs = Ω.abs ∧
      EvalOp m (Ω.updateAbsVals A.absId vals') op v (Ω₁.updateAbsVals A.absId vals') ∧
      StateRel Ω₁ (Ω₁.updateAbsVals A.absId vals') := by
  induction heval generalizing A vals' with
  | move hres hlook hvalid hupd hsize =>
    rename_i Ω₀ Ω₁' p h v₀
    have hnotAbs : h.insideAbs = Bool.false := hres.insideAbs_false_of_ne_imm (by decide)
    have habs : Ω₁'.abs = Ω₀.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd
    obtain ⟨h', hres', _, _, _, _, hnotAbs_eq, hprop⟩ := hres.of_perm_absVals hA hperm
    have hlook' := (hprop v₀ hlook).1
    rw [hnotAbs_eq hnotAbs] at hres' hlook'
    have hupd' := State.update_updateAbsVals_of_not_insideAbs hnotAbs hupd A.absId vals'
    have hA₁ : Ω₁'.findAbs? A.absId = some A := by simp only [State.findAbs?, habs]; exact hA
    have huniq₁ : Ω₁'.UniqueAbsAt A.absId := by simp only [State.UniqueAbsAt, habs]; exact huniq
    exact ⟨habs, .move hres' hlook' hvalid hupd' hsize, StateRel.absPerm hA₁ hperm huniq₁⟩
  | copy hread hcopy =>
    exact ⟨rfl, .copy (hread.of_perm_absVals hA hperm) (hcopy.of_perm_absVals hA hperm),
      StateRel.absPerm hA hperm huniq⟩
  | const l =>
    exact ⟨rfl, .const l, StateRel.absPerm hA hperm huniq⟩
  | sumLeft _ ih =>
    obtain ⟨habs, heval', hrel⟩ := ih hA hperm huniq
    exact ⟨habs, .sumLeft heval', hrel⟩
  | sumRight _ ih =>
    obtain ⟨habs, heval', hrel⟩ := ih hA hperm huniq
    exact ⟨habs, .sumRight heval', hrel⟩
  | pair _ _ hdisj ih₀ ih₁ =>
    rename_i Ω₀ Ω_mid Ω₂ op₀ op₁ v₀ v₁ _ _
    obtain ⟨habs₀, heval₀', _⟩ := ih₀ hA hperm huniq
    have hA₁ : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    have huniq_mid : Ω_mid.UniqueAbsAt A.absId := by simp only [State.UniqueAbsAt, habs₀]; exact huniq
    obtain ⟨habs₁, heval₁', hrel₁⟩ := ih₁ hA₁ hperm huniq_mid
    exact ⟨habs₁.trans habs₀, .pair heval₀' heval₁' hdisj, hrel₁⟩

theorem SharedLoanStep.of_perm_absVals {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {v v' : Val} {ℓ : Loan} (hstep : SharedLoanStep Ω v v' ℓ) :
    SharedLoanStep (Ω.updateAbsVals A.absId vals') v v' ℓ := by
  rcases hstep with ⟨v'', hv, hv'⟩ | ⟨hnot, hfresh, hv'⟩
  · exact Or.inl ⟨v'', hv, hv'⟩
  · exact Or.inr ⟨hnot, hfresh.of_perm_absVals hA hperm, hv'⟩

/-- Forward simulation of `EvalRval` across `StateRel.absPerm` (`A.vals.Perm vals'`). -/
theorem EvalRval.of_perm_absVals {m : SymMode} {Ω Ω₁ : State} {A : RegionAbs} {vals' : List Val}
    {rv : Rval} {v : Val}
    (hA : Ω.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    (heval : EvalRval m Ω rv v Ω₁)
    (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide) :
    ∃ (A₁ : RegionAbs) (vals₁' : List Val),
      Ω₁.findAbs? A.absId = some A₁ ∧
      A₁.vals.Perm vals₁' ∧
      EvalRval m (Ω.updateAbsVals A.absId vals') rv v (Ω₁.updateAbsVals A.absId vals₁') ∧
      StateRel Ω₁ (Ω₁.updateAbsVals A.absId vals₁') := by
  cases heval with
  | op hop =>
    obtain ⟨habs, hop', hrel⟩ := hop.of_perm_absVals hA hperm huniq
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs]; exact hA
    exact ⟨A, vals', hA₁, hperm, .op hop', hrel⟩
  | mutBorrow hres hlook hvalid hfresh hupd hsize =>
    obtain ⟨h', hres', _, _, _, _, _, hprop⟩ := hres.of_perm_absVals hA hperm
    obtain ⟨hlook', hupd'⟩ := hprop _ hlook
    obtain ⟨A₁, vals₁', hA₁, hperm₁, hupd₁⟩ := hupd' (.loanMut _ _) Ω₁ hupd
    have hId : A₁.absId = A.absId := by
      simp only [State.findAbs?] at hA₁
      exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA₁)
    have huniq₁ : Ω₁.UniqueAbsAt A₁.absId := hId ▸ (huniq.of_update hupd)
    refine ⟨A₁, vals₁', hA₁, hperm₁,
      .mutBorrow hres' hlook' hvalid (hfresh.of_perm_absVals hA hperm) hupd₁ hsize, ?_⟩
    rw [← hId]
    exact StateRel.absPerm (hId ▸ hA₁) hperm₁ huniq₁
  | sharedBorrow hres hlook hvalid hloan hupd huniq_h =>
    obtain ⟨h', hres', habsId, _, _, _, _, hprop⟩ := hres.of_perm_absVals hA hperm
    obtain ⟨hlook', hupd'⟩ := hprop _ hlook
    obtain ⟨A₁, vals₁', hA₁, hperm₁, hupd₁⟩ := hupd' _ Ω₁ hupd
    have hId : A₁.absId = A.absId := by
      simp only [State.findAbs?] at hA₁
      exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA₁)
    have huniq_h' : h'.UniqueAbsIn (Ω.updateAbsVals A.absId vals') :=
      (Hole.uniqueAbsIn_updateAbsVals h' Ω A.absId vals').mpr (huniq_h.of_absId?_eq habsId)
    have huniq₁ : Ω₁.UniqueAbsAt A₁.absId := hId ▸ (huniq.of_update hupd)
    refine ⟨A₁, vals₁', hA₁, hperm₁,
      .sharedBorrow hres' hlook' hvalid (hloan.of_perm_absVals hA hperm) hupd₁ huniq_h', ?_⟩
    rw [← hId]
    exact StateRel.absPerm (hId ▸ hA₁) hperm₁ huniq₁
  | reservedBorrow hres hlook hvalid hloan hupd =>
    obtain ⟨h', hres', _, _, _, _, _, hprop⟩ := hres.of_perm_absVals hA hperm
    obtain ⟨hlook', hupd'⟩ := hprop _ hlook
    obtain ⟨A₁, vals₁', hA₁, hperm₁, hupd₁⟩ := hupd' _ Ω₁ hupd
    have hId : A₁.absId = A.absId := by
      simp only [State.findAbs?] at hA₁
      exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA₁)
    have huniq₁ : Ω₁.UniqueAbsAt A₁.absId := hId ▸ (huniq.of_update hupd)
    refine ⟨A₁, vals₁', hA₁, hperm₁,
      .reservedBorrow hres' hlook' hvalid (hloan.of_perm_absVals hA hperm) hupd₁, ?_⟩
    rw [← hId]
    exact StateRel.absPerm (hId ▸ hA₁) hperm₁ huniq₁
  | unOpNeg hop =>
    obtain ⟨habs, hop', hrel⟩ := hop.of_perm_absVals hA hperm huniq
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs]; exact hA
    exact ⟨A, vals', hA₁, hperm, .unOpNeg hop', hrel⟩
  | unOpNot hop =>
    obtain ⟨habs, hop', hrel⟩ := hop.of_perm_absVals hA hperm huniq
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs]; exact hA
    exact ⟨A, vals', hA₁, hperm, .unOpNot hop', hrel⟩
  | binOpAdd hop₀ hop₁ =>
    rename_i Ω_mid _ _ _ _
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm huniq
    have hA_mid : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    have huniq_mid : Ω_mid.UniqueAbsAt A.absId := by simp only [State.UniqueAbsAt, habs₀]; exact huniq
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals hA_mid hperm huniq_mid
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₁, habs₀]; exact hA
    exact ⟨A, vals', hA₁, hperm, .binOpAdd hop₀' hop₁', hrel₁⟩
  | binOpSub hop₀ hop₁ =>
    rename_i Ω_mid _ _ _ _
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm huniq
    have hA_mid : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    have huniq_mid : Ω_mid.UniqueAbsAt A.absId := by simp only [State.UniqueAbsAt, habs₀]; exact huniq
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals hA_mid hperm huniq_mid
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₁, habs₀]; exact hA
    exact ⟨A, vals', hA₁, hperm, .binOpSub hop₀' hop₁', hrel₁⟩
  | binOpMul hop₀ hop₁ =>
    rename_i Ω_mid _ _ _ _
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm huniq
    have hA_mid : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    have huniq_mid : Ω_mid.UniqueAbsAt A.absId := by simp only [State.UniqueAbsAt, habs₀]; exact huniq
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals hA_mid hperm huniq_mid
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₁, habs₀]; exact hA
    exact ⟨A, vals', hA₁, hperm, .binOpMul hop₀' hop₁', hrel₁⟩
  | binOpLe hop₀ hop₁ =>
    rename_i Ω_mid _ _ _ _
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm huniq
    have hA_mid : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    have huniq_mid : Ω_mid.UniqueAbsAt A.absId := by simp only [State.UniqueAbsAt, habs₀]; exact huniq
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals hA_mid hperm huniq_mid
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₁, habs₀]; exact hA
    exact ⟨A, vals', hA₁, hperm, .binOpLe hop₀' hop₁', hrel₁⟩
  | binOpEq hop₀ hop₁ =>
    rename_i Ω_mid _ _ _ _
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm huniq
    have hA_mid : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    have huniq_mid : Ω_mid.UniqueAbsAt A.absId := by simp only [State.UniqueAbsAt, habs₀]; exact huniq
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals hA_mid hperm huniq_mid
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₁, habs₀]; exact hA
    exact ⟨A, vals', hA₁, hperm, .binOpEq hop₀' hop₁', hrel₁⟩
  | unOpNegSym hm hop hfresh =>
    obtain ⟨habs, hop', hrel⟩ := hop.of_perm_absVals hA hperm huniq
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs]; exact hA
    exact ⟨A, vals', hA₁, hperm, .unOpNegSym hm hop' (hfresh.of_perm_absVals hA₁ hperm), hrel⟩
  | unOpNotSym hm hop hfresh =>
    obtain ⟨habs, hop', hrel⟩ := hop.of_perm_absVals hA hperm huniq
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs]; exact hA
    exact ⟨A, vals', hA₁, hperm, .unOpNotSym hm hop' (hfresh.of_perm_absVals hA₁ hperm), hrel⟩
  | binOpArithSym hm hbop hop₀ hop₁ hv₀ hv₁ hsym hfresh =>
    rename_i Ω_mid _ _ _ _ _ _
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm huniq
    have hA_mid : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    have huniq_mid : Ω_mid.UniqueAbsAt A.absId := by simp only [State.UniqueAbsAt, habs₀]; exact huniq
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals hA_mid hperm huniq_mid
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₁, habs₀]; exact hA
    exact ⟨A, vals', hA₁, hperm,
      .binOpArithSym hm hbop hop₀' hop₁' hv₀ hv₁ hsym (hfresh.of_perm_absVals hA₁ hperm), hrel₁⟩
  | binOpCmpSym hm hbop hop₀ hop₁ hv₀ hv₁ hsym hfresh =>
    rename_i Ω_mid _ _ _ _ _ _
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm huniq
    have hA_mid : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    have huniq_mid : Ω_mid.UniqueAbsAt A.absId := by simp only [State.UniqueAbsAt, habs₀]; exact huniq
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals hA_mid hperm huniq_mid
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₁, habs₀]; exact hA
    exact ⟨A, vals', hA₁, hperm,
      .binOpCmpSym hm hbop hop₀' hop₁' hv₀ hv₁ hsym (hfresh.of_perm_absVals hA₁ hperm), hrel₁⟩


/-! ## 5. Bundled `EnvState` and `HLLC` Simulation Theorems -/

/-! ### 5.1 Concrete State Invariant (`EnvState.isConcrete`) Preservation -/

theorem EnvState.isConcrete.empty : EnvState.empty.isConcrete :=
  State.isConcrete.empty

theorem EnvState.isConcrete.set {S : EnvState} (hS : S.isConcrete) (id : Ident)
    {w : Val} (hw : w.isConcrete = Bool.true) :
    (S.set id w).isConcrete :=
  State.isConcrete.set hS id hw

theorem EnvState.isConcrete.erase {S : EnvState} (hS : S.isConcrete) (id : Ident) :
    (S.erase id).isConcrete :=
  State.isConcrete.erase hS id

theorem EnvState.isConcrete.lookup {S : EnvState} (hS : S.isConcrete)
    {h : Hole} {v : Val} (hlook : S.lookup h = some v) :
    h.insideAbs = Bool.false ∧ v.isConcrete = Bool.true :=
  State.isConcrete.lookup hS hlook

theorem EnvState.isConcrete.update {S S' : EnvState} (hS : S.isConcrete)
    {h : Hole} {w : Val} (hw : w.isConcrete = Bool.true)
    (hupd : S.update h w = some S') :
    S'.isConcrete :=
  State.isConcrete.update hS hw (EnvState.update_Ω_eq hupd)

theorem ReadPlace.isConcrete_env {S : EnvState} (hS : S.isConcrete)
    {k : Cap} {p : Place} {v : Val} (hread : ReadPlace S.Ω k p v) :
    v.isConcrete = Bool.true :=
  ReadPlace.isConcrete hS hread

/-! ### 5.2 Mode Monotonicity & Equivalence Between `.llbcPlus` and `.llbcSharp` on `EnvState` and `ReorgHLLCM` -/

theorem CopyValEnv.mono_mode {m₁ m₂ : SymMode} {S : EnvState} {v v' : Val}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (hcopy : CopyValEnv m₁ S v v') :
    CopyValEnv m₂ S v v' :=
  CopyVal.mono_mode hm hcopy

theorem CopyValEnv.of_llbc_mode {m : SymMode} {S : EnvState} {v v' : Val}
    (hcopy : CopyValEnv .llbc S v v') :
    CopyValEnv m S v v' :=
  CopyVal.of_llbc_mode hcopy

theorem CopyValEnv.llbcPlus_iff_llbcSharp {S : EnvState} {v v' : Val} :
    CopyValEnv .llbcPlus S v v' ↔ CopyValEnv .llbcSharp S v v' :=
  CopyVal.llbcPlus_iff_llbcSharp

theorem EvalOpEnv.mono_mode {m₁ m₂ : SymMode} {S S' : EnvState} {op : Operand} {v : Val}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (heval : EvalOpEnv m₁ S op v S') :
    EvalOpEnv m₂ S op v S' :=
  EvalOp.mono_mode hm heval

theorem EvalOpEnv.of_llbc_mode {m : SymMode} {S S' : EnvState} {op : Operand} {v : Val}
    (heval : EvalOpEnv .llbc S op v S') :
    EvalOpEnv m S op v S' :=
  EvalOp.of_llbc_mode heval

theorem EvalOpEnv.llbcPlus_iff_llbcSharp {S S' : EnvState} {op : Operand} {v : Val} :
    EvalOpEnv .llbcPlus S op v S' ↔ EvalOpEnv .llbcSharp S op v S' :=
  EvalOp.llbcPlus_iff_llbcSharp

theorem EvalRvalEnv.mono_mode {m₁ m₂ : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (heval : EvalRvalEnv m₁ S rv v S') :
    EvalRvalEnv m₂ S rv v S' :=
  EvalRval.mono_mode hm heval

theorem EvalRvalEnv.of_llbc_mode {m : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (heval : EvalRvalEnv .llbc S rv v S') :
    EvalRvalEnv m S rv v S' :=
  EvalRval.of_llbc_mode heval

theorem EvalRvalEnv.llbcPlus_iff_llbcSharp {S S' : EnvState} {rv : Rval} {v : Val} :
    EvalRvalEnv .llbcPlus S rv v S' ↔ EvalRvalEnv .llbcSharp S rv v S' :=
  EvalRval.llbcPlus_iff_llbcSharp

theorem ReorgEnv.mono_mode {m₁ m₂ : SymMode} {S S' : EnvState}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (hreorg : ReorgEnv m₁ S S') :
    ReorgEnv m₂ S S' := by
  induction hreorg with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq =>
    exact .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    exact .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    exact .endSharedLoan hlook hnoBor hupd hfres_abs huniq
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    exact .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize
  | expandPair hm₁ hlook hfresh₀ hfresh₁ hne hupd huniq =>
    exact .expandPair (hm hm₁) hlook hfresh₀ hfresh₁ hne hupd huniq
  | endAbstraction hm₁ hA hrel huniq =>
    exact .endAbstraction (hm hm₁) hA hrel huniq
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | none => exact .none
  | ofReorg hreorg => exact .ofReorg (Reorg.mono_mode hm hreorg)

theorem ReorgEnv.of_llbc_mode {m : SymMode} {S S' : EnvState}
    (hreorg : ReorgEnv .llbc S S') :
    ReorgEnv m S S' :=
  hreorg.mono_mode (by intro h; simp at h)

theorem ReorgEnv.llbcPlus_iff_llbcSharp {S S' : EnvState} :
    ReorgEnv .llbcPlus S S' ↔ ReorgEnv .llbcSharp S S' :=
  ⟨fun h => h.mono_mode (fun _ => Or.inr rfl), fun h => h.mono_mode (fun _ => Or.inl rfl)⟩

theorem ReorgHLLCM.mono_mode {m₁ m₂ : SymMode} {Ω Ω' : State} {k e : HLLC.Expr}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (hreorg : ReorgHLLCM m₁ Ω Ω' k e) :
    ReorgHLLCM m₂ Ω Ω' k e := by
  induction hreorg with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq =>
    exact .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    exact .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    exact .endSharedLoan hlook hnoBor hupd hfres_abs huniq
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    exact .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize
  | expandPair hm₁ hlook hfresh₀ hfresh₁ hne hupd huniq =>
    exact .expandPair (hm hm₁) hlook hfresh₀ hfresh₁ hne hupd huniq
  | endAbstraction hm₁ hA hrel huniq =>
    exact .endAbstraction (hm hm₁) hA hrel huniq
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | none => exact .none

theorem ReorgHLLCM.of_llbc_mode {m : SymMode} {Ω Ω' : State} {k e : HLLC.Expr}
    (hreorg : ReorgHLLCM .llbc Ω Ω' k e) :
    ReorgHLLCM m Ω Ω' k e :=
  hreorg.mono_mode (by intro h; simp at h)

theorem ReorgHLLCM.llbcPlus_iff_llbcSharp {Ω Ω' : State} {k e : HLLC.Expr} :
    ReorgHLLCM .llbcPlus Ω Ω' k e ↔ ReorgHLLCM .llbcSharp Ω Ω' k e :=
  ⟨fun h => h.mono_mode (fun _ => Or.inr rfl), fun h => h.mono_mode (fun _ => Or.inl rfl)⟩

theorem EvalArgsEnv.mono_mode {m₁ m₂ : SymMode} {S S' : EnvState} {ops : List Operand} {vs : List Val}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (hargs : EvalArgsEnv m₁ S ops vs S') :
    EvalArgsEnv m₂ S ops vs S' :=
  EvalArgs.mono_mode hm hargs

theorem EvalArgsEnv.llbcPlus_iff_llbcSharp {S S' : EnvState} {ops : List Operand} {vs : List Val} :
    EvalArgsEnv .llbcPlus S ops vs S' ↔ EvalArgsEnv .llbcSharp S ops vs S' :=
  EvalArgs.llbcPlus_iff_llbcSharp

theorem PassArgsEnv.mono_mode {m₁ m₂ : SymMode} {S S' : EnvState} {xs : List (Var × Ty)} {ops : List Operand}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (hargs : PassArgsEnv m₁ S xs ops S') :
    PassArgsEnv m₂ S xs ops S' :=
  PassArgs.mono_mode hm hargs

theorem DropVarsEnv.mono_mode {m₁ m₂ : SymMode} {S S' : EnvState} {xs : List (Var × Ty)}
    (hdrop : DropVarsEnv m₁ S xs S') :
    DropVarsEnv m₂ S xs S' :=
  DropVars.mono_mode hdrop

theorem PopReturnEnv.mono_mode {m₁ m₂ : SymMode} {S S' : EnvState} {retVar : Var} {retTy : Ty} {dest : Place}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (hpop : PopReturnEnv m₁ S retVar retTy dest S') :
    PopReturnEnv m₂ S retVar retTy dest S' :=
  PopReturn.mono_mode hm hpop

theorem StepEvalStmtEnv.mono_mode {m₁ m₂ : SymMode} {prog : Prog} {n : Nat} {S : EnvState} {s : Stmt} {res : StepResultEnv}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (heval : StepEvalStmtEnv m₁ prog n S s res) :
    StepEvalStmtEnv m₂ prog n S s res :=
  StepEvalStmt.mono_mode hm heval

theorem StepEvalStmtEnv.of_llbc_mode {m : SymMode} {prog : Prog} {n : Nat} {S : EnvState} {s : Stmt} {res : StepResultEnv}
    (heval : StepEvalStmtEnv .llbc prog n S s res) :
    StepEvalStmtEnv m prog n S s res :=
  StepEvalStmt.of_llbc_mode heval

/-! ### 5.3 Stability of `.llbc` Inside `.llbcPlus` on Concrete `EnvState`s -/

theorem CopyValEnv.to_llbc_of_isConcrete {m : SymMode} {S : EnvState} {v v' : Val}
    (hv : v.isConcrete = Bool.true) (hcopy : CopyValEnv m S v v') :
    v'.isConcrete = Bool.true ∧ CopyValEnv .llbc S v v' :=
  CopyVal.to_llbc_of_isConcrete hv hcopy

theorem CopyValEnv.llbcPlus_iff_llbc {S : EnvState} {v v' : Val}
    (hv : v.isConcrete = Bool.true) :
    CopyValEnv .llbcPlus S v v' ↔ CopyValEnv .llbc S v v' :=
  CopyVal.llbcPlus_iff_llbc hv

theorem EvalOpEnv.to_llbc_of_isConcrete {m : SymMode} {S S' : EnvState} {op : Operand} {v : Val}
    (hS : S.isConcrete) (heval : EvalOpEnv m S op v S') :
    v.isConcrete = Bool.true ∧ S'.isConcrete ∧ EvalOpEnv .llbc S op v S' :=
  EvalOp.to_llbc_of_isConcrete hS heval

theorem EvalOpEnv.llbcPlus_iff_llbc {S S' : EnvState} {op : Operand} {v : Val}
    (hS : S.isConcrete) :
    EvalOpEnv .llbcPlus S op v S' ↔ EvalOpEnv .llbc S op v S' :=
  EvalOp.llbcPlus_iff_llbc hS

theorem EvalRvalEnv.to_llbc_of_isConcrete {m : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (hS : S.isConcrete) (heval : EvalRvalEnv m S rv v S') :
    v.isConcrete = Bool.true ∧ S'.isConcrete ∧ EvalRvalEnv .llbc S rv v S' :=
  EvalRval.to_llbc_of_isConcrete hS heval

theorem EvalRvalEnv.llbcPlus_iff_llbc {S S' : EnvState} {rv : Rval} {v : Val}
    (hS : S.isConcrete) :
    EvalRvalEnv .llbcPlus S rv v S' ↔ EvalRvalEnv .llbc S rv v S' :=
  EvalRval.llbcPlus_iff_llbc hS

theorem ReorgEnv.to_llbc_of_isConcrete {m : SymMode} {S S' : EnvState}
    (hS : S.isConcrete) (hreorg : ReorgEnv m S S') :
    S'.isConcrete ∧ ReorgEnv .llbc S S' := by
  have ⟨hS', hr⟩ := Reorg.to_llbc_of_isConcrete hS hreorg.toReorg
  exact ⟨hS', .ofReorg hr⟩

theorem ReorgEnv.llbcPlus_iff_llbc {S S' : EnvState}
    (hS : S.isConcrete) :
    ReorgEnv .llbcPlus S S' ↔ ReorgEnv .llbc S S' :=
  ⟨fun h => (h.to_llbc_of_isConcrete hS).2, ReorgEnv.of_llbc_mode⟩

theorem ReorgHLLCM.to_llbc_of_isConcrete {m : SymMode} {Ω Ω' : State} {k e : HLLC.Expr}
    (hΩ : Ω.isConcrete) (hreorg : ReorgHLLCM m Ω Ω' k e) :
    Ω'.isConcrete ∧ ReorgHLLCM .llbc Ω Ω' k e := by
  induction hreorg with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq =>
    have hv := (hΩ.lookup hbor).2
    simp [Val.isConcrete] at hv
    have hΩ₁ := hΩ.update rfl hupd₁
    have hΩ' := hΩ₁.update hv hupd₂
    exact ⟨hΩ', .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq⟩
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    have hΩ' := hΩ.update rfl hupd
    exact ⟨hΩ', .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd⟩
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    have hv := (hΩ.lookup hlook).2
    simp [Val.isConcrete] at hv
    have hΩ' := hΩ.update hv hupd
    exact ⟨hΩ', .endSharedLoan hlook hnoBor hupd hfres_abs huniq⟩
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    have hv := (hΩ.lookup hloan).2
    simp [Val.isConcrete] at hv
    have hΩ₃ := hΩ.update (by simpa [Val.isConcrete] using hv) hupd₁
    have hΩ' := hΩ₃.update rfl hupd₂
    exact ⟨hΩ', .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize⟩
  | expandPair _ hlook _ _ _ _ _ =>
    have hv := (hΩ.lookup hlook).2
    simp [Val.isConcrete] at hv
  | endAbstraction _ hA _ _ =>
    simp [State.findAbs?, hΩ.1] at hA
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨hΩ₁, hr₁⟩ := ih₁ hΩ
    obtain ⟨hΩ₂, hr₂⟩ := ih₂ hΩ₁
    exact ⟨hΩ₂, .seq hr₁ hr₂⟩
  | none =>
    exact ⟨hΩ, .none⟩

theorem ReorgHLLCM.llbcPlus_iff_llbc {Ω Ω' : State} {k e : HLLC.Expr}
    (hΩ : Ω.isConcrete) :
    ReorgHLLCM .llbcPlus Ω Ω' k e ↔ ReorgHLLCM .llbc Ω Ω' k e :=
  ⟨fun h => (h.to_llbc_of_isConcrete hΩ).2, ReorgHLLCM.of_llbc_mode⟩

theorem ReorgStarEnv.isConcrete {m : SymMode} {S S' : EnvState}
    (hS : S.isConcrete) (h : ReorgStarEnv m S S') : S'.isConcrete :=
  ReorgStar.isConcrete hS h

theorem InitVarsEnv.isConcrete {S S' : EnvState} {xs : List (Var × Ty)}
    (hS : S.isConcrete) (hinit : InitVarsEnv S xs S') :
    S'.isConcrete :=
  InitVars.isConcrete hS hinit

theorem PassArgsEnv.to_llbc_of_isConcrete {m : SymMode} {S S' : EnvState} {xs : List (Var × Ty)} {ops : List Operand}
    (hS : S.isConcrete) (hargs : PassArgsEnv m S xs ops S') :
    S'.isConcrete ∧ PassArgsEnv .llbc S xs ops S' :=
  PassArgs.to_llbc_of_isConcrete hS hargs

theorem DropVarsEnv.to_llbc_of_isConcrete {m : SymMode} {S S' : EnvState} {xs : List (Var × Ty)}
    (hS : S.isConcrete) (hdrop : DropVarsEnv m S xs S') :
    S'.isConcrete ∧ DropVarsEnv .llbc S xs S' :=
  DropVars.to_llbc_of_isConcrete hS hdrop

theorem PopReturnEnv.to_llbc_of_isConcrete {m : SymMode} {S S' : EnvState} {retVar : Var} {retTy : Ty} {dest : Place}
    (hS : S.isConcrete) (hpop : PopReturnEnv m S retVar retTy dest S') :
    S'.isConcrete ∧ PopReturnEnv .llbc S retVar retTy dest S' :=
  PopReturn.to_llbc_of_isConcrete hS hpop

theorem StepEvalStmtEnv.to_llbc_of_isConcrete {m : SymMode} {prog : Prog} {n : Nat} {S : EnvState} {s : Stmt} {res : StepResultEnv}
    (hS : S.isConcrete) (heval : StepEvalStmtEnv m prog n S s res) :
    (∀ r S', res = .done r S' → S'.isConcrete) ∧
      StepEvalStmtEnv .llbc prog n S s res := by
  obtain ⟨hdone, heval_llbc⟩ := StepEvalStmt.to_llbc_of_isConcrete hS heval
  refine ⟨?_, heval_llbc⟩
  intro r S' hEq
  subst hEq
  exact hdone r S'.Ω rfl

theorem stepEvalStmtEnv_llbcPlus_iff_llbc {prog : Prog} {n : Nat} {S : EnvState} {s : Stmt} {res : StepResultEnv}
    (hS : S.isConcrete) :
    StepEvalStmtEnv .llbcPlus prog n S s res ↔ StepEvalStmtEnv .llbc prog n S s res :=
  stepEvalStmt_llbcPlus_iff_llbc hS

theorem divergesEnv_llbcPlus_iff_llbc {prog : Prog} {S : EnvState} {s : Stmt}
    (hS : S.isConcrete) :
    DivergesEnv .llbcPlus prog S s ↔ DivergesEnv .llbc prog S s :=
  diverges_llbcPlus_iff_llbc hS

/-! ### 5.4 Symbolic Substitution Recovery and Forward Simulation on `EnvState` -/

theorem EnvState.FreshSym.of_isConcrete {S : EnvState}
    (hS : S.isConcrete) (σ : SymId) :
    S.FreshSym σ :=
  State.FreshSym.of_isConcrete hS σ

theorem EnvState.substSym_of_freshSym {S : EnvState} {σ : SymId}
    (hfresh : S.FreshSym σ) (w : Val) :
    S.substSym σ w = S := by
  cases S with
  | mk Ω ρ =>
    simp [EnvState.substSym, State.substSym_of_freshSym hfresh w]

theorem EnvState.substSym_set_sym_of_freshSym {S : EnvState} {id : Ident} {v : Val} {σ : SymId} {τ : Ty}
    (hfresh : S.FreshSym σ) (hlook : S id = some v) (hsize : v.sizeof = τ.sizeof := by rfl) :
    (S.set id (.sym σ τ)).substSym σ v = S := by
  cases S with
  | mk Ω ρ =>
    simp [EnvState.set, EnvState.substSym, State.substSym_set_sym_of_freshSym hfresh hlook hsize]

theorem EnvState.substSym_Ω_of_freshSym {S : EnvState} {σ : SymId}
    (hfresh : S.FreshSym σ) (w : Val) :
    (S.substSym σ w).Ω = S.Ω :=
  State.substSym_of_freshSym hfresh w

theorem EnvState.substSym_set_sym_Ω_of_freshSym {S : EnvState} {id : Ident} {v : Val} {σ : SymId} {τ : Ty}
    (hfresh : S.FreshSym σ) (hlook : S id = some v) (hsize : v.sizeof = τ.sizeof := by rfl) :
    ((S.set id (.sym σ τ)).substSym σ v).Ω = S.Ω :=
  State.substSym_set_sym_of_freshSym hfresh hlook hsize

/-- Forward simulation from `StepEvalStmtEnv` (`.llbc` / `.llbcPlus`) to `SymEvalStmtEnv` (`LLBC#`)
    on call-free statements: any terminating execution produces a singleton branch. -/
theorem StepEvalStmtEnv.to_symEvalStmtEnv {prog : Prog} {m : SymMode} {n : Nat}
    {S S' : EnvState} {s : Stmt} {r : Outcome}
    (hfree : s.isCallFree = Bool.true)
    (heval : StepEvalStmtEnv m prog n S s (.done r S')) :
    SymEvalStmtEnv prog S s [(r, S')] :=
  StepEvalStmt.to_symEvalStmt hfree heval

/-- Branch safety for `BorrowChecksEnv` on bundled `EnvState`s. -/
theorem BorrowChecksEnv.branch_safety {prog : Prog} {fd : FunDecl}
    (hbc : BorrowChecksEnv prog fd) :
    ∃ absIds A_ext paramVals Ω₀ S,
      InitSym fd absIds A_ext paramVals Ω₀ ∧
      SymEvalStmt prog Ω₀ fd.body S ∧
      ∀ r Ω', (r, Ω') ∈ S →
        r = .panic ∨ (r = .ret ∧ ∃ Ω₁, FunBorrowSpec fd Ω₀ Ω' Ω₁ ∧ StateRel Ω' Ω₁) :=
  BorrowChecks.branch_safety hbc

/-- Branch safety for `BorrowChecksHLLC`: any function borrow-checked with HLLC translation
    satisfies the `LLBC#` branch safety guarantee. -/
theorem BorrowChecksHLLC.branch_safety {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl}
    (hbc : BorrowChecksHLLC prog prog_hllc fd fd_hllc) :
    ∃ absIds A_ext paramVals Ω₀ S,
      InitSym fd absIds A_ext paramVals Ω₀ ∧
      SymEvalStmt prog Ω₀ fd.body S ∧
      ∀ r Ω', (r, Ω') ∈ S →
        r = .panic ∨ (r = .ret ∧ ∃ Ω₁, FunBorrowSpec fd Ω₀ Ω' Ω₁ ∧ StateRel Ω' Ω₁) :=
  BorrowChecks.branch_safety (borrowChecks_of_borrowChecksHLLC hbc)

/-! ### 5.5 Forward Simulation of `CopyValEnv`, `EvalOpEnv`, and `EvalRvalEnv` Across `StateRel.absPerm` -/

theorem EnvState.FreshSym.of_perm_absVals {S : EnvState} {A : RegionAbs} {vals' : List Val}
    (hA : S.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {σ : SymId} (hfresh : S.FreshSym σ) :
    (S.updateAbsVals A.absId vals').FreshSym σ :=
  State.FreshSym.of_perm_absVals hA hperm hfresh

theorem EnvState.FreshLoan.of_perm_absVals {S : EnvState} {A : RegionAbs} {vals' : List Val}
    (hA : S.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {ℓ : Loan} (hfresh : S.FreshLoan ℓ) :
    (S.updateAbsVals A.absId vals').FreshLoan ℓ :=
  State.FreshLoan.of_perm_absVals hA hperm hfresh

theorem EnvState.FreshAbsId.updateAbsVals {S : EnvState} {absId id : AbsId} {vals' : List Val} :
    (S.updateAbsVals absId vals').FreshAbsId id ↔ S.FreshAbsId id :=
  State.FreshAbsId.updateAbsVals

theorem CopyValEnv.of_perm_absVals {m : SymMode} {S : EnvState} {A : RegionAbs} {vals' : List Val}
    (hA : S.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {v v' : Val} (hcopy : CopyValEnv m S v v') :
    CopyValEnv m (S.updateAbsVals A.absId vals') v v' :=
  CopyVal.of_perm_absVals hA hperm hcopy

theorem EnvState.update_updateAbsVals_of_not_insideAbs {S S₁ : EnvState} {h : Hole} {w : Val}
    (hnotAbs : h.insideAbs = Bool.false) (hupd : S.update h w = some S₁)
    (absId : AbsId) (vals' : List Val) :
    (S.updateAbsVals absId vals').update h w = some (S₁.updateAbsVals absId vals') := by
  have hΩ := State.update_updateAbsVals_of_not_insideAbs hnotAbs (EnvState.update_Ω_eq hupd) absId vals'
  have hρ := EnvState.update_ρ_eq hupd
  cases S with
  | mk Ω ρ =>
    cases S₁ with
    | mk Ω₁ ρ₁ =>
      simp only at hρ
      subst hρ
      simp [EnvState.update, EnvState.updateAbsVals, hΩ]

theorem EnvState.update_updateAbsVals_Ω_of_not_insideAbs {S S₁ : EnvState} {h : Hole} {w : Val}
    (hnotAbs : h.insideAbs = Bool.false) (hupd : S.update h w = some S₁)
    (absId : AbsId) (vals' : List Val) :
    (S.updateAbsVals absId vals').Ω.update h w = some (S₁.updateAbsVals absId vals').Ω :=
  State.update_updateAbsVals_of_not_insideAbs hnotAbs (EnvState.update_Ω_eq hupd) absId vals'

theorem EvalOpEnv.of_perm_absVals {m : SymMode} {S S₁ : EnvState} {A : RegionAbs} {vals' : List Val}
    {op : Operand} {v : Val}
    (hA : S.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    (heval : EvalOpEnv m S op v S₁)
    (huniq : S.UniqueAbsAt A.absId := by first | trivial | decide) :
    S₁.Ω.abs = S.Ω.abs ∧
      EvalOpEnv m (S.updateAbsVals A.absId vals') op v (S₁.updateAbsVals A.absId vals') ∧
      StateRelEnv S₁ (S₁.updateAbsVals A.absId vals') := by
  obtain ⟨habs, heval', hrel'⟩ := EvalOp.of_perm_absVals hA hperm heval huniq
  exact ⟨habs, heval', .ofStateRel hrel'⟩

theorem EvalRvalEnv.of_perm_absVals {m : SymMode} {S S₁ : EnvState} {A : RegionAbs} {vals' : List Val}
    {rv : Rval} {v : Val}
    (hA : S.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    (heval : EvalRvalEnv m S rv v S₁)
    (huniq : S.UniqueAbsAt A.absId := by first | trivial | decide) :
    ∃ (A₁ : RegionAbs) (vals₁' : List Val),
      S₁.findAbs? A.absId = some A₁ ∧
      A₁.vals.Perm vals₁' ∧
      EvalRvalEnv m (S.updateAbsVals A.absId vals') rv v (S₁.updateAbsVals A.absId vals₁') ∧
      StateRelEnv S₁ (S₁.updateAbsVals A.absId vals₁') := by
  obtain ⟨A₁, vals₁', hA₁, hperm₁, heval', hrel'⟩ := EvalRval.of_perm_absVals hA hperm heval huniq
  exact ⟨A₁, vals₁', hA₁, hperm₁, heval', .ofStateRel hrel'⟩

end LeanDev.LLBCSharp
