/-
  Simulation and Stability Theorems Relating `LLBC#`, `LLBC+`, `LLBCSharp` (`.llbc`),
  and `LeanDev.LLBC` (`.llbc`).

  Contents:
  1. Concrete state invariant (`State.isConcrete`) preservation across lookups, updates, and places.
  2. Mode monotonicity (`SymMode.llbc` → `.llbcPlus` ↔ `.llbcSharp`) for expressions and reorganizations.
  3. Stability of `.llbc` inside `.llbcPlus` (and `.llbcSharp`) on concrete states (`Ω.isConcrete`).
  4. End-to-end composition connecting `LeanDev.LLBC` (`.llbc`) and `LeanDev.LLBCSharp` (`.llbcPlus`).
  5. Refinement (`StateRel`) embedding, symbolic substitution recovery, and `LLBC#` ↔ `LLBC+` ↔ `LLBC`
     simulation theorems.
-/
import LeanDev.LLBCSharp.Translation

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
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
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
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁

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
  | sharedBorrow hres hlook hvalid hloan hupd => exact .sharedBorrow hres hlook hvalid hloan hupd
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
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize =>
    exact .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    exact .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd
  | endSharedLoan hlook hnoBor hupd =>
    exact .endSharedLoan hlook hnoBor hupd
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    exact .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize
  | expandPair hm₁ hlook hfresh₀ hfresh₁ hne =>
    exact .expandPair (hm hm₁) hlook hfresh₀ hfresh₁ hne
  | expandSumLeft hm₁ hlook hfresh₀ =>
    exact .expandSumLeft (hm hm₁) hlook hfresh₀
  | expandSumRight hm₁ hlook hfresh₁ =>
    exact .expandSumRight (hm hm₁) hlook hfresh₁
  | expandBoolTrue hm₁ hlook =>
    exact .expandBoolTrue (hm hm₁) hlook
  | expandBoolFalse hm₁ hlook =>
    exact .expandBoolFalse (hm hm₁) hlook
  | expandMutBorrow hm₁ hlook hfreshLoan hfreshSym hupd =>
    exact .expandMutBorrow (hm hm₁) hlook hfreshLoan hfreshSym hupd
  | expandSharedBorrow hm₁ hlook hfreshLoan hupd =>
    exact .expandSharedBorrow (hm hm₁) hlook hfreshLoan hupd
  | endAbstraction hm₁ hA hcanEnd hrel =>
    exact .endAbstraction (hm hm₁) hA hcanEnd hrel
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
  | cons hop hfresh _ hsize ih =>
    exact .cons (hop.mono_mode hm) hfresh ih hsize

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
  | pair _ _ ih₀ ih₁ =>
    simp [Val.isConcrete] at hv
    obtain ⟨hv₀', hc₀⟩ := ih₀ hv.1
    obtain ⟨hv₁', hc₁⟩ := ih₁ hv.2
    exact ⟨by simp [Val.isConcrete, hv₀', hv₁'], .pair hc₀ hc₁⟩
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
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨hv₀, hΩ₁, hop₀⟩ := ih₀ hΩ
    obtain ⟨hv₁, hΩ₂, hop₁⟩ := ih₁ hΩ₁
    exact ⟨by simp [Val.isConcrete, hv₀, hv₁], hΩ₂, .pair hop₀ hop₁⟩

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
  | sharedBorrow hres hlook hvalid hloan hupd =>
    rename_i p h v₀ v' ℓ
    have hv₀ := (hΩ.lookup hlook).2
    have hv' : v'.isConcrete = Bool.true := by
      rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact hv₀
      · exact hv₀
    have hΩ' := hΩ.update hv' hupd
    exact ⟨rfl, hΩ', .sharedBorrow hres hlook hvalid hloan hupd⟩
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
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize =>
    have hv := (hΩ.lookup hbor).2
    simp [Val.isConcrete] at hv
    have hΩ₁ := hΩ.update rfl hupd₁
    have hΩ' := hΩ₁.update hv hupd₂
    exact ⟨hΩ', .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize⟩
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    have hΩ' := hΩ.update rfl hupd
    exact ⟨hΩ', .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd⟩
  | endSharedLoan hlook hnoBor hupd =>
    have hv := (hΩ.lookup hlook).2
    simp [Val.isConcrete] at hv
    have hΩ' := hΩ.update hv hupd
    exact ⟨hΩ', .endSharedLoan hlook hnoBor hupd⟩
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    have hv := (hΩ.lookup hloan).2
    simp [Val.isConcrete] at hv
    have hΩ₃ := hΩ.update (by simpa [Val.isConcrete] using hv) hupd₁
    have hΩ' := hΩ₃.update rfl hupd₂
    exact ⟨hΩ', .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize⟩
  | expandPair _ hlook _ _ _
  | expandSumLeft _ hlook _
  | expandSumRight _ hlook _
  | expandBoolTrue _ hlook
  | expandBoolFalse _ hlook
  | expandMutBorrow _ hlook _ _ _
  | expandSharedBorrow _ hlook _ _ =>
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
  | @cons Ω₀ Ω₁ Ω₂ x τ xs op ops v hop hfresh _ hsize ih =>
    obtain ⟨hv, hΩ₁, hop'⟩ := hop.to_llbc_of_isConcrete hΩ
    obtain ⟨hΩ₂, hrest'⟩ := ih (hΩ₁.set (.var x) hv)
    exact ⟨hΩ₂, .cons hop' hfresh hrest' hsize⟩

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

/-! ## 4. End-to-End Composition Between `LeanDev.LLBC` (`.llbc`) and `LeanDev.LLBCSharp` (`.llbcPlus`) -/

/-- Full equivalence of terminating step-indexed evaluations between `LeanDev.LLBC` (`.llbc`)
    and `LeanDev.LLBCSharp` (`.llbcPlus`). -/
theorem stepEvalStmt_llbcPlus_done_compile_iff {prog : LeanDev.LLBC.Prog} {n : Nat} {Ω Ω' : LeanDev.LLBC.State}
    {s : LeanDev.LLBC.Stmt} {r : LeanDev.LLBC.Outcome}
    (hΩ : Ω.isLLBC) (hΩ' : Ω'.isLLBC) :
    StepEvalStmt .llbcPlus (compileProg prog) n (compileState Ω) (compileStmt s)
        (.done (compileOutcome r) (compileState Ω')) ↔
      LeanDev.LLBC.StepEvalStmt .llbc prog n Ω s (.done r Ω') := by
  rw [stepEvalStmt_llbcPlus_iff_llbc (compileState_isConcrete Ω),
      stepEvalStmt_done_compile_iff hΩ hΩ']

/-- Full equivalence of divergence (`Diverges`) between `LeanDev.LLBC` (`.llbc`)
    and `LeanDev.LLBCSharp` (`.llbcPlus`). -/
theorem diverges_llbcPlus_compile_iff {prog : LeanDev.LLBC.Prog} {Ω : LeanDev.LLBC.State} {s : LeanDev.LLBC.Stmt}
    (hΩ : Ω.isLLBC) :
    Diverges .llbcPlus (compileProg prog) (compileState Ω) (compileStmt s) ↔
      LeanDev.LLBC.Diverges .llbc prog Ω s := by
  rw [diverges_llbcPlus_iff_llbc (compileState_isConcrete Ω),
      diverges_compile_iff hΩ]

/-! ## 5. Refinement (`StateRel`), Symbolic Substitution Recovery, and `LLBC#` ↔ `LLBC+` ↔ `LLBC` Simulation -/

/-- Every compiled `LeanDev.LLBC` state refines itself in `LLBC+` via `StateRel.refl`. -/
theorem compileState_stateRel_refl (Ω : LeanDev.LLBC.State) :
    StateRel (compileState Ω) (compileState Ω) :=
  StateRel.refl (compileState Ω)

theorem Val.substSym_of_not_containsSym {v : Val} {σ : SymId}
    (hnot : v.containsSym σ = Bool.false) (w : Val) :
    Val.substSym σ w v = v := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ignored => rfl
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
  | sym _ _ | ignored =>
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
  | mk absId regions canEnd vals =>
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
    (hfresh : Ω.FreshSym σ) (hlook : Ω id = some v) :
    ((Ω.set id (.sym σ τ)).substSym σ v) = Ω := by
  apply State.ext
  · intro id'
    simp only [State.substSym_apply, State.set_apply]
    by_cases h : id' == id
    · have hEq : id' = id := eq_of_beq h
      subst hEq
      simp [Val.substSym, hlook]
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

/-- Symbolic boolean expansion in `LLBC+` (`Reorg.expandBoolTrue`) inverts `StateRel.toSymbolic`
    when a concrete `true` binding was abstracted to `.sym σ .bool`. -/
theorem Reorg.expandBoolTrue_recover {Ω : State} {id : Ident} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (hlook : Ω id = some .true) :
    StateRel Ω (Ω.set id (.sym σ .bool)) ∧
      Reorg .llbcPlus (Ω.set id (.sym σ .bool)) Ω := by
  refine ⟨StateRel.toSymbolic (h := .id id) hlook rfl hfresh rfl, ?_⟩
  have hreorg : Reorg .llbcPlus (Ω.set id (.sym σ .bool))
      ((Ω.set id (.sym σ .bool)).substSym σ .true) :=
    Reorg.expandBoolTrue (h := .id id) (Or.inl rfl) (by simp [State.lookup])
  rwa [State.substSym_set_sym_of_freshSym hfresh hlook] at hreorg

/-- Symbolic boolean expansion in `LLBC+` (`Reorg.expandBoolFalse`) inverts `StateRel.toSymbolic`
    when a concrete `false` binding was abstracted to `.sym σ .bool`. -/
theorem Reorg.expandBoolFalse_recover {Ω : State} {id : Ident} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (hlook : Ω id = some .false) :
    StateRel Ω (Ω.set id (.sym σ .bool)) ∧
      Reorg .llbcPlus (Ω.set id (.sym σ .bool)) Ω := by
  refine ⟨StateRel.toSymbolic (h := .id id) hlook rfl hfresh rfl, ?_⟩
  have hreorg : Reorg .llbcPlus (Ω.set id (.sym σ .bool))
      ((Ω.set id (.sym σ .bool)).substSym σ .false) :=
    Reorg.expandBoolFalse (h := .id id) (Or.inl rfl) (by simp [State.lookup])
  rwa [State.substSym_set_sym_of_freshSym hfresh hlook] at hreorg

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
    exact .loopBreakInner (ih hfree rfl)
  | loopBreakOuter _ ih =>
    cases hres
    simp [Stmt.isCallFree] at hfree
    exact .loopBreakOuter (ih hfree rfl)
  | loopContinueInner _ _ ih₁ ih₂ =>
    exact .loopContinueInner (ih₁ hfree rfl) (ih₂ hfree hres)
  | loopContinueOuter _ ih =>
    cases hres
    simp [Stmt.isCallFree] at hfree
    exact .loopContinueOuter (ih hfree rfl)
  | loopPanic _ ih =>
    cases hres
    simp [Stmt.isCallFree] at hfree
    exact .loopPanic (ih hfree rfl)
  | loopReturn _ ih =>
    cases hres
    simp [Stmt.isCallFree] at hfree
    exact .loopReturn (ih hfree rfl)
  | loopDiv =>
    cases hres
  | callRet | callPanic | callDiv =>
    simp [Stmt.isCallFree] at hfree

/-- Backward simulation from `SymEvalStmt` (`LLBC#`) to `StepEvalStmt` (`.llbc` and `.llbcPlus`)
    on concrete states (`Ω.isConcrete`) for call-free statements (including loops):
    symbolic evaluation is deterministic (producing a singleton `S = [(r, Ω')]`), preserves
    `Ω'.isConcrete`, and yields a valid `StepEvalStmt` at some step index `n + 1` in both
    `.llbc` and `.llbcPlus`. -/
theorem SymEvalStmt.to_stepEvalStmt_of_isConcrete {prog : Prog} {Ω : State} {s : Stmt}
    {S : List (Outcome × State)}
    (hfree : s.isCallFree = Bool.true)
    (hΩ : Ω.isConcrete)
    (heval : SymEvalStmt prog Ω s S) :
    ∃ r Ω' n, S = [(r, Ω')] ∧ Ω'.isConcrete ∧
      StepEvalStmt .llbc prog (n + 1) Ω s (.done r Ω') ∧
      StepEvalStmt .llbcPlus prog (n + 1) Ω s (.done r Ω') := by
  refine @SymEvalStmt.rec prog
    (fun Ω s S _ =>
      s.isCallFree = Bool.true → Ω.isConcrete →
        ∃ r Ω' n, S = [(r, Ω')] ∧ Ω'.isConcrete ∧
          StepEvalStmt .llbc prog (n + 1) Ω s (.done r Ω') ∧
          StepEvalStmt .llbcPlus prog (n + 1) Ω s (.done r Ω'))
    (fun S₀ s₁ S _ =>
      s₁.isCallFree = Bool.true →
        ∀ r₀ Ω₁, S₀ = [(r₀, Ω₁)] → Ω₁.isConcrete →
          ∃ r Ω' n, S = [(r, Ω')] ∧ Ω'.isConcrete ∧
            ((r₀ = .unit ∧ StepEvalStmt .llbc prog (n + 1) Ω₁ s₁ (.done r Ω')) ∨
             (r₀ ≠ .unit ∧ r = r₀ ∧ Ω' = Ω₁)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
    Ω s S heval hfree hΩ
  · -- reorg
    intro Ω₀ Ω₁ s S hreorg _ ih hfree hΩ₀
    obtain ⟨hΩ₁, hreorg_llbc⟩ := hreorg.to_llbc_of_isConcrete hΩ₀
    obtain ⟨r, Ω', n, hS, hΩ', hs_llbc, hs_plus⟩ := ih hfree hΩ₁
    exact ⟨r, Ω', n, hS, hΩ', .reorg hreorg_llbc hs_llbc, .reorg hreorg_llbc.of_llbc_mode hs_plus⟩
  · -- skip
    intro Ω₀ _ hΩ₀
    exact ⟨.unit, Ω₀, 0, rfl, hΩ₀, .skip 0 Ω₀, .skip 0 Ω₀⟩
  · -- seq
    intro Ω₀ s₀ s₁ S₀ S _ _ ih₀ ih_cont hfree hΩ₀
    simp [Stmt.isCallFree] at hfree
    obtain ⟨r₀, Ω₁, n₀, hS₀, hΩ₁, hs₀_llbc, _⟩ := ih₀ hfree.1 hΩ₀
    obtain ⟨r, Ω', n₁, hS, hΩ', hstep₁⟩ := ih_cont hfree.2 r₀ Ω₁ hS₀ hΩ₁
    have hs₀' : StepEvalStmt .llbc prog (n₀ + n₁ + 1) Ω₀ s₀ (.done r₀ Ω₁) :=
      hs₀_llbc.mono_done (by omega)
    rcases hstep₁ with ⟨rfl, hs₁⟩ | ⟨hr₀, rfl, rfl⟩
    · have hs₁' : StepEvalStmt .llbc prog (n₀ + n₁ + 1) Ω₁ s₁ (.done r Ω') :=
        hs₁.mono_done (by omega)
      have hseq : StepEvalStmt .llbc prog (n₀ + n₁ + 1) Ω₀ (.seq s₀ s₁) (.done r Ω') :=
        .seqUnit hs₀' hs₁'
      exact ⟨r, Ω', n₀ + n₁, hS, hΩ', hseq, hseq.of_llbc_mode⟩
    · have hseq : StepEvalStmt .llbc prog (n₀ + n₁ + 1) Ω₀ (.seq s₀ s₁) (.done r Ω') :=
        .seqPropagate hr₀ hs₀'
      exact ⟨r, Ω', n₀ + n₁, hS, hΩ', hseq, hseq.of_llbc_mode⟩
  · -- ifTrue
    intro Ω₀ Ω₁ op s₀ s₁ S hcond _ ih hfree hΩ₀
    simp [Stmt.isCallFree] at hfree
    obtain ⟨_, hΩ₁, hcond_llbc⟩ := hcond.to_llbc_of_isConcrete hΩ₀
    obtain ⟨r, Ω', n, hS, hΩ', hs_llbc, hs_plus⟩ := ih hfree.1 hΩ₁
    exact ⟨r, Ω', n, hS, hΩ', .ifTrue hcond_llbc hs_llbc, .ifTrue hcond_llbc.of_llbc_mode hs_plus⟩
  · -- ifFalse
    intro Ω₀ Ω₁ op s₀ s₁ S hcond _ ih hfree hΩ₀
    simp [Stmt.isCallFree] at hfree
    obtain ⟨_, hΩ₁, hcond_llbc⟩ := hcond.to_llbc_of_isConcrete hΩ₀
    obtain ⟨r, Ω', n, hS, hΩ', hs_llbc, hs_plus⟩ := ih hfree.2 hΩ₁
    exact ⟨r, Ω', n, hS, hΩ', .ifFalse hcond_llbc hs_llbc, .ifFalse hcond_llbc.of_llbc_mode hs_plus⟩
  · -- ifSymbolic (impossible on concrete state)
    intro Ω₀ Ω₁ op v σ s₀ s₁ S₀ S₁ hcond hsym _ _ _ _ _ hΩ₀
    obtain ⟨hv, _, _⟩ := hcond.to_llbc_of_isConcrete hΩ₀
    have hstrip := Val.stripLoans_isConcrete hv
    rw [hsym] at hstrip
    simp [Val.isConcrete] at hstrip
  · -- matchSum
    intro Ω₀ p s₀ s₁ s_b v S hread hbranch _ ih hfree hΩ₀
    simp [Stmt.isCallFree] at hfree
    have hfree_b : s_b.isCallFree = Bool.true := by
      rcases hbranch with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · exact hfree.1
      · exact hfree.2
    obtain ⟨r, Ω', n, hS, hΩ', hs_llbc, hs_plus⟩ := ih hfree_b hΩ₀
    exact ⟨r, Ω', n, hS, hΩ', .matchSum hread hbranch hs_llbc, .matchSum hread hbranch hs_plus⟩
  · -- matchSymbolic (impossible on concrete state)
    intro Ω₀ p v σ σ₀ σ₁ τ₀ τ₁ s₀ s₁ S₀ S₁ hread hsym _ _ _ _ _ _ _ hΩ₀
    have hv := hread.isConcrete hΩ₀
    have hstrip := Val.stripLoans_isConcrete hv
    rw [hsym] at hstrip
    simp [Val.isConcrete] at hstrip
  · -- output
    intro Ω₀ p v v' hread hcopy _ hΩ₀
    have hv := hread.isConcrete hΩ₀
    obtain ⟨_, hcopy_llbc⟩ := hcopy.to_llbc_of_isConcrete hv
    exact ⟨.unit, Ω₀, 0, rfl, hΩ₀, .output hread hcopy_llbc, .output hread hcopy_llbc.of_llbc_mode⟩
  · -- assign
    intro Ω₀ Ω₁ Ω₂ p rv h v v_p u hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v _ hΩ₀
    obtain ⟨hv, hΩ₁, hrv_llbc⟩ := hrv.to_llbc_of_isConcrete hΩ₀
    have hvp := (hΩ₁.lookup hlook).2
    have hΩ₂ := hΩ₁.update hv hupd
    refine ⟨.unit, Ω₂.set (.unnamed u) v_p, 0, rfl, hΩ₂.set (.unnamed u) hvp, ?_⟩
    exact ⟨.assign hrv_llbc hres hlook hoverwrite hupd hfresh hsize_p hsize_v,
           .assign hrv_llbc.of_llbc_mode hres hlook hoverwrite hupd hfresh hsize_p hsize_v⟩
  · -- ret
    intro Ω₀ _ hΩ₀
    exact ⟨.ret, Ω₀, 0, rfl, hΩ₀, .ret 0 Ω₀, .ret 0 Ω₀⟩
  · -- panic
    intro Ω₀ _ hΩ₀
    exact ⟨.panic, Ω₀, 0, rfl, hΩ₀, .panic 0 Ω₀, .panic 0 Ω₀⟩
  · -- brk
    intro Ω₀ i _ hΩ₀
    exact ⟨.brk i, Ω₀, 0, rfl, hΩ₀, .brk 0 Ω₀ i, .brk 0 Ω₀ i⟩
  · -- cont
    intro Ω₀ i _ hΩ₀
    exact ⟨.cont i, Ω₀, 0, rfl, hΩ₀, .cont 0 Ω₀ i, .cont 0 Ω₀ i⟩
  · -- loopBreakInner
    intro Ω₀ Ω' s _ ih hfree hΩ₀
    simp [Stmt.isCallFree] at hfree
    obtain ⟨r, Ω₁, n, hS, hΩ₁, hs_llbc, _⟩ := ih hfree hΩ₀
    injection hS with hhead _
    injection hhead with hr hΩ_eq
    subst hr; subst hΩ_eq
    have hloop : StepEvalStmt .llbc prog (n + 1) Ω₀ (.loop s) (.done .unit Ω') :=
      .loopBreakInner hs_llbc
    exact ⟨.unit, Ω', n, rfl, hΩ₁, hloop, hloop.of_llbc_mode⟩
  · -- loopBreakOuter
    intro Ω₀ Ω' s i _ ih hfree hΩ₀
    simp [Stmt.isCallFree] at hfree
    obtain ⟨r, Ω₁, n, hS, hΩ₁, hs_llbc, _⟩ := ih hfree hΩ₀
    injection hS with hhead _
    injection hhead with hr hΩ_eq
    subst hr; subst hΩ_eq
    have hloop : StepEvalStmt .llbc prog (n + 1) Ω₀ (.loop s) (.done (.brk i) Ω') :=
      .loopBreakOuter hs_llbc
    exact ⟨.brk i, Ω', n, rfl, hΩ₁, hloop, hloop.of_llbc_mode⟩
  · -- loopContinueInner
    intro Ω₀ Ω₁ s S _ _ ih₁ ih₂ hfree hΩ₀
    have hfree_body : s.isCallFree = Bool.true := by simpa [Stmt.isCallFree] using hfree
    obtain ⟨r₁, Ω₁', n₁, hS₁, hΩ₁', hs₁_llbc, _⟩ := ih₁ hfree_body hΩ₀
    injection hS₁ with hhead _
    injection hhead with hr₁ hΩ₁_eq
    subst hr₁; subst hΩ₁_eq
    obtain ⟨r, Ω', n₂, hS, hΩ', hs₂_llbc, _⟩ := ih₂ hfree hΩ₁'
    have hs₁' : StepEvalStmt .llbc prog (n₁ + n₂ + 1 + 1) Ω₀ s (.done (.cont 0) Ω₁) :=
      hs₁_llbc.mono_done (by omega)
    have hs₂' : StepEvalStmt .llbc prog (n₁ + n₂ + 1) Ω₁ (.loop s) (.done r Ω') :=
      hs₂_llbc.mono_done (by omega)
    have hloop : StepEvalStmt .llbc prog (n₁ + n₂ + 1 + 1) Ω₀ (.loop s) (.done r Ω') :=
      .loopContinueInner hs₁' hs₂'
    exact ⟨r, Ω', n₁ + n₂ + 1, hS, hΩ', hloop, hloop.of_llbc_mode⟩
  · -- loopContinueOuter
    intro Ω₀ Ω' s i _ ih hfree hΩ₀
    simp [Stmt.isCallFree] at hfree
    obtain ⟨r, Ω₁, n, hS, hΩ₁, hs_llbc, _⟩ := ih hfree hΩ₀
    injection hS with hhead _
    injection hhead with hr hΩ_eq
    subst hr; subst hΩ_eq
    have hloop : StepEvalStmt .llbc prog (n + 1) Ω₀ (.loop s) (.done (.cont i) Ω') :=
      .loopContinueOuter hs_llbc
    exact ⟨.cont i, Ω', n, rfl, hΩ₁, hloop, hloop.of_llbc_mode⟩
  · -- loopPanic
    intro Ω₀ Ω' s _ ih hfree hΩ₀
    simp [Stmt.isCallFree] at hfree
    obtain ⟨r, Ω₁, n, hS, hΩ₁, hs_llbc, _⟩ := ih hfree hΩ₀
    injection hS with hhead _
    injection hhead with hr hΩ_eq
    subst hr; subst hΩ_eq
    have hloop : StepEvalStmt .llbc prog (n + 1) Ω₀ (.loop s) (.done .panic Ω') :=
      .loopPanic hs_llbc
    exact ⟨.panic, Ω', n, rfl, hΩ₁, hloop, hloop.of_llbc_mode⟩
  · -- loopReturn
    intro Ω₀ Ω' s _ ih hfree hΩ₀
    simp [Stmt.isCallFree] at hfree
    obtain ⟨r, Ω₁, n, hS, hΩ₁, hs_llbc, _⟩ := ih hfree hΩ₀
    injection hS with hhead _
    injection hhead with hr hΩ_eq
    subst hr; subst hΩ_eq
    have hloop : StepEvalStmt .llbc prog (n + 1) Ω₀ (.loop s) (.done .ret Ω') :=
      .loopReturn hs_llbc
    exact ⟨.ret, Ω', n, rfl, hΩ₁, hloop, hloop.of_llbc_mode⟩
  · -- callSymbolic (impossible when call-free)
    intros
    simp [Stmt.isCallFree] at *
  · -- SymEvalCont.nil
    intro s₁ _ r₀ Ω₁ hS₀
    cases hS₀
  · -- SymEvalCont.consUnit
    intro Ω₁ rest S₁ S_rest s₁ heval₁ hrest ih₁ _ hfree r₀ Ω₁' hS₀ hΩ₁'
    injection hS₀ with hhead hrest_nil
    injection hhead with hr₀ hΩ₁_eq
    subst hr₀; subst hΩ₁_eq; subst hrest_nil
    obtain ⟨r, Ω', n, hS₁, hΩ', hstep₁_llbc, _⟩ := ih₁ hfree hΩ₁'
    cases hrest
    rw [List.append_nil]
    exact ⟨r, Ω', n, hS₁, hΩ', Or.inl ⟨rfl, hstep₁_llbc⟩⟩
  · -- SymEvalCont.consNonUnit
    intro r₀ Ω₁ rest S_rest s₁ hr hrest _ _ r₀' Ω₁' hS₀ hΩ₁'
    injection hS₀ with hhead hrest_nil
    injection hhead with hr₀ hΩ₁_eq
    subst hr₀; subst hΩ₁_eq; subst hrest_nil
    cases hrest
    exact ⟨r₀, Ω₁, 0, rfl, hΩ₁', Or.inr ⟨hr, rfl, rfl⟩⟩

/-- Every branch `(r, Ω')` produced by a borrow-checked function `fd` (`BorrowChecks prog fd`)
    either panics (`r = .panic`) or returns (`r = .ret`) in a state refining the target symbolic
    state `Ω₁` (`StateRel Ω' Ω₁`). -/
theorem BorrowChecks.branch_safety {prog : Prog} {fd : FunDecl}
    (hbc : BorrowChecks prog fd) :
    ∃ Ω₀ Ω₁ S,
      FunBorrowSpec fd Ω₀ Ω₁ ∧
      SymEvalStmt prog Ω₀ fd.body S ∧
      ∀ r Ω', (r, Ω') ∈ S → r = .panic ∨ (r = .ret ∧ StateRel Ω' Ω₁) := by
  obtain ⟨Ω₀, Ω₁, S, hspec, heval, hbranches⟩ := hbc
  refine ⟨Ω₀, Ω₁, S, hspec, heval, ?_⟩
  intro r Ω' hmem
  rcases hbranches (r, Ω') hmem with ⟨Ω'', hEq⟩ | ⟨Ω'', hEq, hrel⟩
  · injection hEq with hr _
    exact Or.inl hr
  · injection hEq with hr hΩ
    subst hΩ
    exact Or.inr ⟨hr, hrel⟩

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
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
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
    (heval : EvalOp m Ω op v Ω₁) :
    Ω₁.abs = Ω.abs ∧
      EvalOp m (Ω.updateAbsVals A.absId vals') op v (Ω₁.updateAbsVals A.absId vals') ∧
      StateRel Ω₁ (Ω₁.updateAbsVals A.absId vals') := by
  induction heval generalizing A vals' with
  | move hres hlook hvalid hupd hsize =>
    rename_i Ω₀ Ω₁' p h v₀
    have hnotAbs : h.insideAbs = Bool.false := hres.insideAbs_false_of_ne_imm (by decide)
    have habs : Ω₁'.abs = Ω₀.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd
    obtain ⟨h', hres', _, _, _, hnotAbs_eq, hprop⟩ := hres.of_perm_absVals hA hperm
    have hlook' := (hprop v₀ hlook).1
    rw [hnotAbs_eq hnotAbs] at hres' hlook'
    have hupd' := State.update_updateAbsVals_of_not_insideAbs hnotAbs hupd A.absId vals'
    have hA₁ : Ω₁'.findAbs? A.absId = some A := by simp only [State.findAbs?, habs]; exact hA
    exact ⟨habs, .move hres' hlook' hvalid hupd' hsize, StateRel.absPerm hA₁ hperm⟩
  | copy hread hcopy =>
    exact ⟨rfl, .copy (hread.of_perm_absVals hA hperm) (hcopy.of_perm_absVals hA hperm),
      StateRel.absPerm hA hperm⟩
  | const l =>
    exact ⟨rfl, .const l, StateRel.absPerm hA hperm⟩
  | sumLeft _ ih =>
    obtain ⟨habs, heval', hrel⟩ := ih hA hperm
    exact ⟨habs, .sumLeft heval', hrel⟩
  | sumRight _ ih =>
    obtain ⟨habs, heval', hrel⟩ := ih hA hperm
    exact ⟨habs, .sumRight heval', hrel⟩
  | pair _ _ ih₀ ih₁ =>
    rename_i Ω₀ Ω_mid Ω₂ op₀ op₁ v₀ v₁ _ _
    obtain ⟨habs₀, heval₀', _⟩ := ih₀ hA hperm
    have hA₁ : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    obtain ⟨habs₁, heval₁', hrel₁⟩ := ih₁ hA₁ hperm
    exact ⟨habs₁.trans habs₀, .pair heval₀' heval₁', hrel₁⟩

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
    (heval : EvalRval m Ω rv v Ω₁) :
    ∃ (A₁ : RegionAbs) (vals₁' : List Val),
      Ω₁.findAbs? A.absId = some A₁ ∧
      A₁.vals.Perm vals₁' ∧
      EvalRval m (Ω.updateAbsVals A.absId vals') rv v (Ω₁.updateAbsVals A.absId vals₁') ∧
      StateRel Ω₁ (Ω₁.updateAbsVals A.absId vals₁') := by
  cases heval with
  | op hop =>
    obtain ⟨habs, hop', hrel⟩ := hop.of_perm_absVals hA hperm
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs]; exact hA
    exact ⟨A, vals', hA₁, hperm, .op hop', hrel⟩
  | mutBorrow hres hlook hvalid hfresh hupd hsize =>
    obtain ⟨h', hres', _, _, _, _, hprop⟩ := hres.of_perm_absVals hA hperm
    obtain ⟨hlook', hupd'⟩ := hprop _ hlook
    obtain ⟨A₁, vals₁', hA₁, hperm₁, hupd₁⟩ := hupd' (.loanMut _ _) Ω₁ hupd
    have hId : A₁.absId = A.absId := by
      simp only [State.findAbs?] at hA₁
      exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA₁)
    refine ⟨A₁, vals₁', hA₁, hperm₁,
      .mutBorrow hres' hlook' hvalid (hfresh.of_perm_absVals hA hperm) hupd₁ hsize, ?_⟩
    rw [← hId]
    exact StateRel.absPerm (hId ▸ hA₁) hperm₁
  | sharedBorrow hres hlook hvalid hloan hupd =>
    obtain ⟨h', hres', _, _, _, _, hprop⟩ := hres.of_perm_absVals hA hperm
    obtain ⟨hlook', hupd'⟩ := hprop _ hlook
    obtain ⟨A₁, vals₁', hA₁, hperm₁, hupd₁⟩ := hupd' _ Ω₁ hupd
    have hId : A₁.absId = A.absId := by
      simp only [State.findAbs?] at hA₁
      exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA₁)
    refine ⟨A₁, vals₁', hA₁, hperm₁,
      .sharedBorrow hres' hlook' hvalid (hloan.of_perm_absVals hA hperm) hupd₁, ?_⟩
    rw [← hId]
    exact StateRel.absPerm (hId ▸ hA₁) hperm₁
  | reservedBorrow hres hlook hvalid hloan hupd =>
    obtain ⟨h', hres', _, _, _, _, hprop⟩ := hres.of_perm_absVals hA hperm
    obtain ⟨hlook', hupd'⟩ := hprop _ hlook
    obtain ⟨A₁, vals₁', hA₁, hperm₁, hupd₁⟩ := hupd' _ Ω₁ hupd
    have hId : A₁.absId = A.absId := by
      simp only [State.findAbs?] at hA₁
      exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA₁)
    refine ⟨A₁, vals₁', hA₁, hperm₁,
      .reservedBorrow hres' hlook' hvalid (hloan.of_perm_absVals hA hperm) hupd₁, ?_⟩
    rw [← hId]
    exact StateRel.absPerm (hId ▸ hA₁) hperm₁
  | unOpNeg hop =>
    obtain ⟨habs, hop', hrel⟩ := hop.of_perm_absVals hA hperm
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs]; exact hA
    exact ⟨A, vals', hA₁, hperm, .unOpNeg hop', hrel⟩
  | unOpNot hop =>
    obtain ⟨habs, hop', hrel⟩ := hop.of_perm_absVals hA hperm
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs]; exact hA
    exact ⟨A, vals', hA₁, hperm, .unOpNot hop', hrel⟩
  | binOpAdd hop₀ hop₁ =>
    rename_i Ω_mid _ _ _ _
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm
    have hA_mid : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals hA_mid hperm
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₁, habs₀]; exact hA
    exact ⟨A, vals', hA₁, hperm, .binOpAdd hop₀' hop₁', hrel₁⟩
  | binOpSub hop₀ hop₁ =>
    rename_i Ω_mid _ _ _ _
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm
    have hA_mid : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals hA_mid hperm
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₁, habs₀]; exact hA
    exact ⟨A, vals', hA₁, hperm, .binOpSub hop₀' hop₁', hrel₁⟩
  | binOpMul hop₀ hop₁ =>
    rename_i Ω_mid _ _ _ _
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm
    have hA_mid : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals hA_mid hperm
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₁, habs₀]; exact hA
    exact ⟨A, vals', hA₁, hperm, .binOpMul hop₀' hop₁', hrel₁⟩
  | binOpLe hop₀ hop₁ =>
    rename_i Ω_mid _ _ _ _
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm
    have hA_mid : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals hA_mid hperm
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₁, habs₀]; exact hA
    exact ⟨A, vals', hA₁, hperm, .binOpLe hop₀' hop₁', hrel₁⟩
  | binOpEq hop₀ hop₁ =>
    rename_i Ω_mid _ _ _ _
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm
    have hA_mid : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals hA_mid hperm
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₁, habs₀]; exact hA
    exact ⟨A, vals', hA₁, hperm, .binOpEq hop₀' hop₁', hrel₁⟩
  | unOpNegSym hm hop hfresh =>
    obtain ⟨habs, hop', hrel⟩ := hop.of_perm_absVals hA hperm
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs]; exact hA
    exact ⟨A, vals', hA₁, hperm, .unOpNegSym hm hop' (hfresh.of_perm_absVals hA₁ hperm), hrel⟩
  | unOpNotSym hm hop hfresh =>
    obtain ⟨habs, hop', hrel⟩ := hop.of_perm_absVals hA hperm
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs]; exact hA
    exact ⟨A, vals', hA₁, hperm, .unOpNotSym hm hop' (hfresh.of_perm_absVals hA₁ hperm), hrel⟩
  | binOpArithSym hm hbop hop₀ hop₁ hv₀ hv₁ hsym hfresh =>
    rename_i Ω_mid _ _ _ _ _ _
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm
    have hA_mid : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals hA_mid hperm
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₁, habs₀]; exact hA
    exact ⟨A, vals', hA₁, hperm,
      .binOpArithSym hm hbop hop₀' hop₁' hv₀ hv₁ hsym (hfresh.of_perm_absVals hA₁ hperm), hrel₁⟩
  | binOpCmpSym hm hbop hop₀ hop₁ hv₀ hv₁ hsym hfresh =>
    rename_i Ω_mid _ _ _ _ _ _
    obtain ⟨habs₀, hop₀', _⟩ := hop₀.of_perm_absVals hA hperm
    have hA_mid : Ω_mid.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₀]; exact hA
    obtain ⟨habs₁, hop₁', hrel₁⟩ := hop₁.of_perm_absVals hA_mid hperm
    have hA₁ : Ω₁.findAbs? A.absId = some A := by simp only [State.findAbs?, habs₁, habs₀]; exact hA
    exact ⟨A, vals', hA₁, hperm,
      .binOpCmpSym hm hbop hop₀' hop₁' hv₀ hv₁ hsym (hfresh.of_perm_absVals hA₁ hperm), hrel₁⟩

end LeanDev.LLBCSharp
