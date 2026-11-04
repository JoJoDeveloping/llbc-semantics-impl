import LeanDev.LLBCSharp.Basic.Simulation
import LeanDev.LLBCSharp.HLLC.EquivHLLC

namespace LeanDev.LLBCSharp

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
  (CopyVal.mono_mode hm hcopy.toCopyVal).toCopyValEnv S.ρ

theorem CopyValEnv.of_llbc_mode {m : SymMode} {S : EnvState} {v v' : Val}
    (hcopy : CopyValEnv .llbc S v v') :
    CopyValEnv m S v v' :=
  (CopyVal.of_llbc_mode hcopy.toCopyVal).toCopyValEnv S.ρ

theorem CopyValEnv.llbcPlus_iff_llbcSharp {S : EnvState} {v v' : Val} :
    CopyValEnv .llbcPlus S v v' ↔ CopyValEnv .llbcSharp S v v' :=
  ⟨fun h => h.mono_mode (fun _ => Or.inr rfl), fun h => h.mono_mode (fun _ => Or.inl rfl)⟩

theorem EvalOpEnv.mono_mode {m₁ m₂ : SymMode} {S S' : EnvState} {op : Operand} {v : Val}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (heval : EvalOpEnv m₁ S op v S') :
    EvalOpEnv m₂ S op v S' := by
  have hρ := heval.ρ_eq
  cases S; cases S'; simp only at hρ; subst hρ
  exact (EvalOp.mono_mode hm heval.toEvalOp).toEvalOpEnv _

theorem EvalOpEnv.of_llbc_mode {m : SymMode} {S S' : EnvState} {op : Operand} {v : Val}
    (heval : EvalOpEnv .llbc S op v S') :
    EvalOpEnv m S op v S' :=
  heval.mono_mode (by intro h; simp at h)

theorem EvalOpEnv.llbcPlus_iff_llbcSharp {S S' : EnvState} {op : Operand} {v : Val} :
    EvalOpEnv .llbcPlus S op v S' ↔ EvalOpEnv .llbcSharp S op v S' :=
  ⟨fun h => h.mono_mode (fun _ => Or.inr rfl), fun h => h.mono_mode (fun _ => Or.inl rfl)⟩

theorem EvalRvalEnv.mono_mode {m₁ m₂ : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (heval : EvalRvalEnv m₁ S rv v S') :
    EvalRvalEnv m₂ S rv v S' := by
  have hρ := heval.ρ_eq
  cases S; cases S'; simp only at hρ; subst hρ
  exact (EvalRval.mono_mode hm heval.toEvalRval).toEvalRvalEnv _

theorem EvalRvalEnv.of_llbc_mode {m : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (heval : EvalRvalEnv .llbc S rv v S') :
    EvalRvalEnv m S rv v S' :=
  heval.mono_mode (by intro h; simp at h)

theorem EvalRvalEnv.llbcPlus_iff_llbcSharp {S S' : EnvState} {rv : Rval} {v : Val} :
    EvalRvalEnv .llbcPlus S rv v S' ↔ EvalRvalEnv .llbcSharp S rv v S' :=
  ⟨fun h => h.mono_mode (fun _ => Or.inr rfl), fun h => h.mono_mode (fun _ => Or.inl rfl)⟩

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
    EvalArgsEnv m₂ S ops vs S' := by
  induction hargs with
  | nil S => exact .nil S
  | cons hhead _ ih => exact .cons (hhead.mono_mode hm) ih

theorem EvalArgsEnv.llbcPlus_iff_llbcSharp {S S' : EnvState} {ops : List Operand} {vs : List Val} :
    EvalArgsEnv .llbcPlus S ops vs S' ↔ EvalArgsEnv .llbcSharp S ops vs S' :=
  ⟨fun h => h.mono_mode (fun _ => Or.inr rfl), fun h => h.mono_mode (fun _ => Or.inl rfl)⟩

theorem PassArgsEnv.mono_mode {m₁ m₂ : SymMode} {S S' : EnvState} {xs : List (Var × Ty)} {ops : List Operand}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (hargs : PassArgsEnv m₁ S xs ops S') :
    PassArgsEnv m₂ S xs ops S' := by
  induction hargs with
  | nil S => exact .nil S
  | cons hop hfresh _ hsize hdisj ih =>
    exact .cons (hop.mono_mode hm) hfresh ih hsize hdisj

theorem DropVarsEnv.mono_mode {m₁ m₂ : SymMode} {S S' : EnvState} {xs : List (Var × Ty)}
    (hdrop : DropVarsEnv m₁ S xs S') :
    DropVarsEnv m₂ S xs S' := by
  induction hdrop with
  | nil S => exact .nil S
  | cons hres hlook hoverwrite hupd hfresh _ hsize_p ih =>
    exact .cons hres hlook hoverwrite hupd hfresh ih hsize_p

theorem PopReturnEnv.mono_mode {m₁ m₂ : SymMode} {S S' : EnvState} {retVar : Var} {retTy : Ty} {dest : Place}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (hpop : PopReturnEnv m₁ S retVar retTy dest S') :
    PopReturnEnv m₂ S retVar retTy dest S' := by
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    exact .mk (hmove.mono_mode hm) hres hlook hoverwrite hupd hfresh hsize_p hsize_v

theorem StepEvalStmtEnv.mono_mode {m₁ m₂ : SymMode} {prog : Prog} {n : Nat} {S : EnvState} {s : Stmt} {res : StepResultEnv}
    (hm : (m₁ = .llbcPlus ∨ m₁ = .llbcSharp) → (m₂ = .llbcPlus ∨ m₂ = .llbcSharp))
    (heval : StepEvalStmtEnv m₁ prog n S s res) :
    StepEvalStmtEnv m₂ prog n S s res := by
  induction heval with
  | zero S s => exact .zero S s
  | reorg hreorg _ ih => exact .reorg (hreorg.mono_mode hm) ih
  | postReorg _ hreorg ih => exact .postReorg ih (hreorg.mono_mode hm)
  | skip n S => exact .skip n S
  | seqUnit _ _ ih₀ ih₁ => exact .seqUnit ih₀ ih₁
  | seqPropagate hr _ ih₀ => exact .seqPropagate hr ih₀
  | seqDiv _ ih₀ => exact .seqDiv ih₀
  | ifTrue hcond _ ih => exact .ifTrue (hcond.mono_mode hm) ih
  | ifFalse hcond _ ih => exact .ifFalse (hcond.mono_mode hm) ih
  | matchSum hread hbranch _ ih => exact .matchSum hread hbranch ih
  | output hread hcopy => exact .output hread (hcopy.mono_mode hm)
  | assign hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    exact .assign (hrv.mono_mode hm) hres hlook hoverwrite hupd hfresh hsize_p hsize_v
  | ret n S => exact .ret n S
  | panic n S => exact .panic n S
  | brk n S i => exact .brk n S i
  | cont n S i => exact .cont n S i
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

theorem StepEvalStmtEnv.of_llbc_mode {m : SymMode} {prog : Prog} {n : Nat} {S : EnvState} {s : Stmt} {res : StepResultEnv}
    (heval : StepEvalStmtEnv .llbc prog n S s res) :
    StepEvalStmtEnv m prog n S s res :=
  heval.mono_mode (by intro h; simp at h)

/-! ### 5.3 Stability of `.llbc` Inside `.llbcPlus` on Concrete `EnvState`s -/

theorem CopyValEnv.to_llbc_of_isConcrete {m : SymMode} {S : EnvState} {v v' : Val}
    (hv : v.isConcrete = Bool.true) (hcopy : CopyValEnv m S v v') :
    v'.isConcrete = Bool.true ∧ CopyValEnv .llbc S v v' :=
  let ⟨hv', hcopy'⟩ := CopyVal.to_llbc_of_isConcrete hv hcopy.toCopyVal
  ⟨hv', hcopy'.toCopyValEnv S.ρ⟩

theorem CopyValEnv.llbcPlus_iff_llbc {S : EnvState} {v v' : Val}
    (hv : v.isConcrete = Bool.true) :
    CopyValEnv .llbcPlus S v v' ↔ CopyValEnv .llbc S v v' :=
  ⟨fun h => (h.to_llbc_of_isConcrete hv).2, CopyValEnv.of_llbc_mode⟩

theorem EvalOpEnv.to_llbc_of_isConcrete {m : SymMode} {S S' : EnvState} {op : Operand} {v : Val}
    (hS : S.isConcrete) (heval : EvalOpEnv m S op v S') :
    v.isConcrete = Bool.true ∧ S'.isConcrete ∧ EvalOpEnv .llbc S op v S' := by
  have hρ := heval.ρ_eq
  obtain ⟨hv, hS', heval'⟩ := EvalOp.to_llbc_of_isConcrete hS heval.toEvalOp
  refine ⟨hv, hS', ?_⟩
  cases S; cases S'; simp only at hρ; subst hρ
  exact heval'.toEvalOpEnv _

theorem EvalOpEnv.llbcPlus_iff_llbc {S S' : EnvState} {op : Operand} {v : Val}
    (hS : S.isConcrete) :
    EvalOpEnv .llbcPlus S op v S' ↔ EvalOpEnv .llbc S op v S' :=
  ⟨fun h => (h.to_llbc_of_isConcrete hS).2.2, EvalOpEnv.of_llbc_mode⟩

theorem EvalRvalEnv.to_llbc_of_isConcrete {m : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (hS : S.isConcrete) (heval : EvalRvalEnv m S rv v S') :
    v.isConcrete = Bool.true ∧ S'.isConcrete ∧ EvalRvalEnv .llbc S rv v S' := by
  have hρ := heval.ρ_eq
  obtain ⟨hv, hS', heval'⟩ := EvalRval.to_llbc_of_isConcrete hS heval.toEvalRval
  refine ⟨hv, hS', ?_⟩
  cases S; cases S'; simp only at hρ; subst hρ
  exact heval'.toEvalRvalEnv _

theorem EvalRvalEnv.llbcPlus_iff_llbc {S S' : EnvState} {rv : Rval} {v : Val}
    (hS : S.isConcrete) :
    EvalRvalEnv .llbcPlus S rv v S' ↔ EvalRvalEnv .llbc S rv v S' :=
  ⟨fun h => (h.to_llbc_of_isConcrete hS).2.2, EvalRvalEnv.of_llbc_mode⟩

theorem ReorgEnv.to_llbc_of_isConcrete {m : SymMode} {S S' : EnvState}
    (hS : S.isConcrete) (hreorg : ReorgEnv m S S') :
    S'.isConcrete ∧ ReorgEnv .llbc S S' := by
  induction hreorg with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq =>
    have hv := (hS.lookup hbor).2
    simp [Val.isConcrete] at hv
    have hΩ₁ := State.isConcrete.update hS rfl hupd₁
    have hΩ' := State.isConcrete.update hΩ₁ hv hupd₂
    exact ⟨hΩ', .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq⟩
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    have hΩ' := State.isConcrete.update hS rfl hupd
    exact ⟨hΩ', .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd⟩
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    have hv := (hS.lookup hlook).2
    simp [Val.isConcrete] at hv
    have hΩ' := State.isConcrete.update hS hv hupd
    exact ⟨hΩ', .endSharedLoan hlook hnoBor hupd hfres_abs huniq⟩
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    have hv := (hS.lookup hloan).2
    simp [Val.isConcrete] at hv
    have hΩ₃ := State.isConcrete.update hS (by simpa [Val.isConcrete] using hv) hupd₁
    have hΩ' := State.isConcrete.update hΩ₃ rfl hupd₂
    exact ⟨hΩ', .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize⟩
  | expandPair _ hlook _ _ _ _ _ =>
    have hv := (hS.lookup hlook).2
    simp [Val.isConcrete] at hv
  | endAbstraction _ hA _ _ =>
    simp [EnvState.findAbs?, State.findAbs?, hS.1] at hA
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨hS₁, hr₁⟩ := ih₁ hS
    obtain ⟨hS₂, hr₂⟩ := ih₂ hS₁
    exact ⟨hS₂, .seq hr₁ hr₂⟩
  | none =>
    exact ⟨hS, .none⟩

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
  ReorgStar.isConcrete hS h.toReorgStar

theorem InitVarsEnv.isConcrete {S S' : EnvState} {xs : List (Var × Ty)}
    (hS : S.isConcrete) (hinit : InitVarsEnv S xs S') :
    S'.isConcrete :=
  InitVars.isConcrete hS hinit.toInitVars

theorem PassArgsEnv.to_llbc_of_isConcrete {m : SymMode} {S S' : EnvState} {xs : List (Var × Ty)} {ops : List Operand}
    (hS : S.isConcrete) (hargs : PassArgsEnv m S xs ops S') :
    S'.isConcrete ∧ PassArgsEnv .llbc S xs ops S' := by
  induction hargs with
  | nil S => exact ⟨hS, .nil S⟩
  | @cons S₀ S₁ S₂ x τ xs op ops v hop hfresh _ hsize hdisj ih =>
    obtain ⟨hv, hS₁, hop'⟩ := hop.to_llbc_of_isConcrete hS
    obtain ⟨hS₂, hrest'⟩ := ih (State.isConcrete.set hS₁ (.var x) hv)
    exact ⟨hS₂, .cons hop' hfresh hrest' hsize hdisj⟩

theorem DropVarsEnv.to_llbc_of_isConcrete {m : SymMode} {S S' : EnvState} {xs : List (Var × Ty)}
    (hS : S.isConcrete) (hdrop : DropVarsEnv m S xs S') :
    S'.isConcrete ∧ DropVarsEnv .llbc S xs S' := by
  induction hdrop with
  | nil S => exact ⟨hS, .nil S⟩
  | @cons S₀ S₂ Ω₁ x τ xs h v_p u hres hlook hoverwrite hupd hfresh _ hsize_p ih =>
    have hvp := (hS.lookup hlook).2
    have hΩ₁ := State.isConcrete.update hS rfl hupd
    obtain ⟨hS₂, hrest'⟩ := ih ((hΩ₁.set (.unnamed u) hvp).erase (.var x))
    exact ⟨hS₂, .cons hres hlook hoverwrite hupd hfresh hrest' hsize_p⟩

theorem PopReturnEnv.to_llbc_of_isConcrete {m : SymMode} {S S' : EnvState} {retVar : Var} {retTy : Ty} {dest : Place}
    (hS : S.isConcrete) (hpop : PopReturnEnv m S retVar retTy dest S') :
    S'.isConcrete ∧ PopReturnEnv .llbc S retVar retTy dest S' := by
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    rename_i S₁ Ω₂ h v_ret v_p u
    obtain ⟨hv_ret, hS₁, hmove'⟩ := hmove.to_llbc_of_isConcrete hS
    have hΩ₁_erase := State.isConcrete.erase hS₁ (.var retVar)
    have hvp := (hΩ₁_erase.lookup hlook).2
    have hΩ₂ := hΩ₁_erase.update hv_ret hupd
    exact ⟨hΩ₂.set (.unnamed u) hvp, .mk hmove' hres hlook hoverwrite hupd hfresh hsize_p hsize_v⟩

theorem StepEvalStmtEnv.to_llbc_of_isConcrete {m : SymMode} {prog : Prog} {n : Nat} {S : EnvState} {s : Stmt} {res : StepResultEnv}
    (hS : S.isConcrete) (heval : StepEvalStmtEnv m prog n S s res) :
    (∀ r S', res = .done r S' → S'.isConcrete) ∧
      StepEvalStmtEnv .llbc prog n S s res := by
  induction heval with
  | zero S s =>
    exact ⟨(by intro _ _ h; cases h), .zero S s⟩
  | reorg hreorg _ ih =>
    obtain ⟨hS₁, hreorg'⟩ := hreorg.to_llbc_of_isConcrete hS
    obtain ⟨hdone, heval'⟩ := ih hS₁
    exact ⟨hdone, .reorg hreorg' heval'⟩
  | postReorg _ hreorg ih =>
    obtain ⟨hdone, heval'⟩ := ih hS
    have hS₁ := hdone _ _ rfl
    obtain ⟨hS', hreorg'⟩ := hreorg.to_llbc_of_isConcrete hS₁
    exact ⟨(by intro _ _ h; cases h; exact hS'), .postReorg heval' hreorg'⟩
  | skip n S =>
    exact ⟨(by intro _ _ h; cases h; exact hS), .skip n S⟩
  | seqUnit _ _ ih₀ ih₁ =>
    obtain ⟨hdone₀, heval₀'⟩ := ih₀ hS
    have hS₁ := hdone₀ .unit _ rfl
    obtain ⟨hdone₁, heval₁'⟩ := ih₁ hS₁
    exact ⟨hdone₁, .seqUnit heval₀' heval₁'⟩
  | seqPropagate hr _ ih₀ =>
    obtain ⟨hdone₀, heval₀'⟩ := ih₀ hS
    exact ⟨hdone₀, .seqPropagate hr heval₀'⟩
  | seqDiv _ ih₀ =>
    obtain ⟨_, heval₀'⟩ := ih₀ hS
    exact ⟨(by intro _ _ h; cases h), .seqDiv heval₀'⟩
  | ifTrue hcond _ ih =>
    obtain ⟨_, hS', hcond'⟩ := hcond.to_llbc_of_isConcrete hS
    obtain ⟨hdone, heval'⟩ := ih hS'
    exact ⟨hdone, .ifTrue hcond' heval'⟩
  | ifFalse hcond _ ih =>
    obtain ⟨_, hS', hcond'⟩ := hcond.to_llbc_of_isConcrete hS
    obtain ⟨hdone, heval'⟩ := ih hS'
    exact ⟨hdone, .ifFalse hcond' heval'⟩
  | matchSum hread hbranch _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hS
    exact ⟨hdone, .matchSum hread hbranch heval'⟩
  | output hread hcopy =>
    have hv := hread.isConcrete hS
    obtain ⟨_, hcopy'⟩ := hcopy.to_llbc_of_isConcrete hv
    exact ⟨(by intro _ _ h; cases h; exact hS), .output hread hcopy'⟩
  | assign hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    rename_i S₀ S' Ω'' p rv h v v_p u
    obtain ⟨hv, hS', hrv'⟩ := hrv.to_llbc_of_isConcrete hS
    have hvp := (hS'.lookup hlook).2
    have hΩ'' := State.isConcrete.update hS' hv hupd
    exact ⟨(by intro _ _ h; cases h; exact hΩ''.set (.unnamed u) hvp),
      .assign hrv' hres hlook hoverwrite hupd hfresh hsize_p hsize_v⟩
  | ret n S =>
    exact ⟨(by intro _ _ h; cases h; exact hS), .ret n S⟩
  | panic n S =>
    exact ⟨(by intro _ _ h; cases h; exact hS), .panic n S⟩
  | brk n S i =>
    exact ⟨(by intro _ _ h; cases h; exact hS), .brk n S i⟩
  | cont n S i =>
    exact ⟨(by intro _ _ h; cases h; exact hS), .cont n S i⟩
  | loopBreakInner _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hS
    exact ⟨(by intro _ _ h; cases h; exact hdone (.brk 0) _ rfl), .loopBreakInner heval'⟩
  | loopBreakOuter _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hS
    exact ⟨(by intro _ _ h; cases h; exact hdone (.brk _) _ rfl), .loopBreakOuter heval'⟩
  | loopContinueInner _ _ ih₁ ih₂ =>
    obtain ⟨hdone₁, heval₁'⟩ := ih₁ hS
    have hS' := hdone₁ (.cont 0) _ rfl
    obtain ⟨hdone₂, heval₂'⟩ := ih₂ hS'
    exact ⟨hdone₂, .loopContinueInner heval₁' heval₂'⟩
  | loopContinueOuter _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hS
    exact ⟨(by intro _ _ h; cases h; exact hdone (.cont _) _ rfl), .loopContinueOuter heval'⟩
  | loopPanic _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hS
    exact ⟨(by intro _ _ h; cases h; exact hdone .panic _ rfl), .loopPanic heval'⟩
  | loopReturn _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hS
    exact ⟨(by intro _ _ h; cases h; exact hdone .ret _ rfl), .loopReturn heval'⟩
  | loopDiv _ ih =>
    obtain ⟨_, heval'⟩ := ih hS
    exact ⟨(by intro _ _ h; cases h), .loopDiv heval'⟩
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    obtain ⟨hS₁, hargs'⟩ := hargs.to_llbc_of_isConcrete hS
    have hS₂ := hinit.isConcrete hS₁
    obtain ⟨hdone_body, hbody'⟩ := ih hS₂
    have hS₃ := hdone_body .ret _ rfl
    obtain ⟨hS₄, hdrop'⟩ := hdrop.to_llbc_of_isConcrete hS₃
    obtain ⟨hS₅, hpop'⟩ := hpop.to_llbc_of_isConcrete hS₄
    exact ⟨(by intro _ _ h; cases h; exact hS₅), .callRet hfd hargs' hinit hbody' hdrop' hpop'⟩
  | callPanic hfd hargs hinit _ ih =>
    obtain ⟨hS₁, hargs'⟩ := hargs.to_llbc_of_isConcrete hS
    have hS₂ := hinit.isConcrete hS₁
    obtain ⟨hdone_body, hbody'⟩ := ih hS₂
    have hS₃ := hdone_body .panic _ rfl
    exact ⟨(by intro _ _ h; cases h; exact hS₃), .callPanic hfd hargs' hinit hbody'⟩
  | callDiv hfd hargs hinit _ ih =>
    obtain ⟨hS₁, hargs'⟩ := hargs.to_llbc_of_isConcrete hS
    have hS₂ := hinit.isConcrete hS₁
    obtain ⟨_, hbody'⟩ := ih hS₂
    exact ⟨(by intro _ _ h; cases h), .callDiv hfd hargs' hinit hbody'⟩

theorem stepEvalStmtEnv_llbcPlus_iff_llbc {prog : Prog} {n : Nat} {S : EnvState} {s : Stmt} {res : StepResultEnv}
    (hS : S.isConcrete) :
    StepEvalStmtEnv .llbcPlus prog n S s res ↔ StepEvalStmtEnv .llbc prog n S s res :=
  ⟨fun h => (h.to_llbc_of_isConcrete hS).2, StepEvalStmtEnv.of_llbc_mode⟩

theorem divergesEnv_llbcPlus_iff_llbc {prog : Prog} {S : EnvState} {s : Stmt}
    (hS : S.isConcrete) :
    DivergesEnv .llbcPlus prog S s ↔ DivergesEnv .llbc prog S s :=
  ⟨fun h n => (stepEvalStmtEnv_llbcPlus_iff_llbc hS).mp (h n),
   fun h n => (stepEvalStmtEnv_llbcPlus_iff_llbc hS).mpr (h n)⟩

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

/-- Forward simulation from `StepEvalStmtEnv` (`.llbc` / `.llbcPlus`) to `SymEvalStmtHLLC` (`LLBC#`)
    on call-free statements: any terminating execution produces a singleton branch. -/
theorem StepEvalStmtEnv.to_symEvalStmtHLLC {prog : Prog} {prog_hllc : HLLC.Prog} {m : SymMode} {n : Nat}
    {S S' : EnvState} {s : Stmt} {r : Outcome} (k : HLLC.Expr)
    (hfree : s.isCallFree = Bool.true)
    (heval : StepEvalStmtEnv m prog n S s (.done r S')) :
    ∃ e, SymEvalStmtHLLC prog prog_hllc S.Ω s [(r, S'.Ω)] [k] e := by
  have hsym : SymEvalStmt prog S.Ω s [(r, S'.Ω)] :=
    StepEvalStmt.to_symEvalStmt hfree heval.toStepEvalStmt
  exact symEvalStmt_to_hllc hsym prog_hllc [k] rfl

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
  (CopyVal.of_perm_absVals hA hperm hcopy.toCopyVal).toCopyValEnv _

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
  have hρ := heval.ρ_eq
  obtain ⟨habs, heval', _hrel'⟩ := EvalOp.of_perm_absVals hA hperm heval.toEvalOp huniq
  have hA₁ : S₁.findAbs? A.absId = some A := by
    unfold EnvState.findAbs? State.findAbs? at hA ⊢
    rw [habs]
    exact hA
  have huniq₁ : S₁.UniqueAbsAt A.absId := by
    unfold EnvState.UniqueAbsAt State.UniqueAbsAt at huniq ⊢
    rw [habs]
    exact huniq
  refine ⟨habs, ?_, StateRelEnv.absPerm hA₁ hperm huniq₁⟩
  cases S; cases S₁; simp only at hρ; subst hρ
  exact heval'.toEvalOpEnv _

private theorem EvalOp.abs_eq_self {m : SymMode} {Ω Ω₁ : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω₁) : Ω₁.abs = Ω.abs := by
  induction heval with
  | move hres _ _ hupd _ =>
    exact State.update_abs_eq_of_not_insideAbs (hres.insideAbs_false_of_ne_imm (by decide)) hupd
  | copy _ _ | const _ => rfl
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀

private theorem EvalRval.preserves_uniqueAbsAt {m : SymMode} {Ω Ω₁ : State} {rv : Rval} {v : Val}
    {absId : AbsId} (huniq : Ω.UniqueAbsAt absId) (heval : EvalRval m Ω rv v Ω₁) :
    Ω₁.UniqueAbsAt absId := by
  cases heval with
  | op hop | unOpNeg hop | unOpNot hop | unOpNegSym _ hop _ | unOpNotSym _ hop _ =>
    simp only [State.UniqueAbsAt, hop.abs_eq_self]; exact huniq
  | binOpAdd hop₀ hop₁ | binOpSub hop₀ hop₁ | binOpMul hop₀ hop₁
  | binOpLe hop₀ hop₁ | binOpEq hop₀ hop₁
  | binOpArithSym _ _ hop₀ hop₁ _ _ _ _ | binOpCmpSym _ _ hop₀ hop₁ _ _ _ _ =>
    simp only [State.UniqueAbsAt, hop₁.abs_eq_self, hop₀.abs_eq_self]; exact huniq
  | mutBorrow _ _ _ _ hupd _ | sharedBorrow _ _ _ _ hupd _ | reservedBorrow _ _ _ _ hupd =>
    exact huniq.of_update hupd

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
  have hρ := heval.ρ_eq
  obtain ⟨A₁, vals₁', hA₁, hperm₁, heval', _hrel'⟩ := EvalRval.of_perm_absVals hA hperm heval.toEvalRval huniq
  have hId : A₁.absId = A.absId := by
    simp only [State.findAbs?] at hA₁
    exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA₁)
  have huniq₁ : S₁.UniqueAbsAt A₁.absId := hId ▸ (EvalRval.preserves_uniqueAbsAt huniq heval.toEvalRval)
  refine ⟨A₁, vals₁', hA₁, hperm₁, ?_,
    hId ▸ StateRelEnv.absPerm (hId ▸ hA₁) hperm₁ huniq₁⟩
  cases S; cases S₁; simp only at hρ; subst hρ
  exact heval'.toEvalRvalEnv _

end LeanDev.LLBCSharp
