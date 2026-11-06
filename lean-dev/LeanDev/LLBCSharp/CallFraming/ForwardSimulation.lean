import LeanDev.LLBCSharp.CallFraming.IfSymbolic
import LeanDev.LLBCSharp.CallFraming.MatchSymbolic
import LeanDev.LLBCSharp.CallFraming.CallSymbolic
import LeanDev.LLBCSharp.Join.Collapse

namespace LeanDev.LLBCSharp

/-! ## 5. Inductive Forward Simulation (`LLBC# → LLBC+ → LLBC`, Lemma D.5 & Theorem 4.1) -/

/-- Branch lookup lemma for `SymEvalLoopCont`: every branch `(r₀, Ω₁_r) ∈ S_body` is handled
    by the corresponding loop continuation rule in `SymEvalLoopCont prog S_body s S`. -/
theorem SymEvalLoopCont.mem_cases {prog : Prog} {S_body S : List (Outcome × State)} {s : Stmt}
    (hcont : SymEvalLoopCont prog S_body s S)
    {r₀ : Outcome} {Ω₁_r : State} (hmem : (r₀, Ω₁_r) ∈ S_body) :
    (r₀ = .brk 0 ∧ (.unit, Ω₁_r) ∈ S) ∨
    (∃ i, r₀ = .brk (i + 1) ∧ (.brk i, Ω₁_r) ∈ S) ∨
    (r₀ = .cont 0 ∧ ∃ S_loop, SymEvalStmt prog Ω₁_r (.loop s) S_loop ∧ ∀ res ∈ S_loop, res ∈ S) ∨
    (∃ i, r₀ = .cont (i + 1) ∧ (.cont i, Ω₁_r) ∈ S) ∨
    (r₀ = .panic ∧ (.panic, Ω₁_r) ∈ S) ∨
    (r₀ = .ret ∧ (.ret, Ω₁_r) ∈ S) := by
  induction S_body generalizing S with
  | nil => nomatch hmem
  | cons hd tl ih =>
    cases hcont with
    | consBreakInner hrest =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        exact Or.inl ⟨rfl, List.mem_cons_self⟩
      · rcases ih hrest htl with ⟨h₁, h₂⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, S_loop, h₂, h₃⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨h₁, List.mem_cons_of_mem _ h₂⟩
        · exact Or.inr (Or.inl ⟨i, h₁, List.mem_cons_of_mem _ h₂⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h₁, S_loop, h₂, fun res hres => List.mem_cons_of_mem _ (h₃ res hres)⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, h₁, List.mem_cons_of_mem _ h₂⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, List.mem_cons_of_mem _ h₂⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, List.mem_cons_of_mem _ h₂⟩))))
    | @consBreakOuter i₀ _ _ _ _ hrest =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        exact Or.inr (Or.inl ⟨i₀, rfl, List.mem_cons_self⟩)
      · rcases ih hrest htl with ⟨h₁, h₂⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, S_loop, h₂, h₃⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨h₁, List.mem_cons_of_mem _ h₂⟩
        · exact Or.inr (Or.inl ⟨i, h₁, List.mem_cons_of_mem _ h₂⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h₁, S_loop, h₂, fun res hres => List.mem_cons_of_mem _ (h₃ res hres)⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, h₁, List.mem_cons_of_mem _ h₂⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, List.mem_cons_of_mem _ h₂⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, List.mem_cons_of_mem _ h₂⟩))))
    | consContinueInner hloop hrest =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        exact Or.inr (Or.inr (Or.inl ⟨rfl, _, hloop, fun _ hres => List.mem_append_left _ hres⟩))
      · rcases ih hrest htl with ⟨h₁, h₂⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, S_loop, h₂, h₃⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨h₁, List.mem_append_right _ h₂⟩
        · exact Or.inr (Or.inl ⟨i, h₁, List.mem_append_right _ h₂⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h₁, S_loop, h₂, fun res hres => List.mem_append_right _ (h₃ res hres)⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, h₁, List.mem_append_right _ h₂⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, List.mem_append_right _ h₂⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, List.mem_append_right _ h₂⟩))))
    | @consContinueOuter i₀ _ _ _ _ hrest =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i₀, rfl, List.mem_cons_self⟩)))
      · rcases ih hrest htl with ⟨h₁, h₂⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, S_loop, h₂, h₃⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨h₁, List.mem_cons_of_mem _ h₂⟩
        · exact Or.inr (Or.inl ⟨i, h₁, List.mem_cons_of_mem _ h₂⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h₁, S_loop, h₂, fun res hres => List.mem_cons_of_mem _ (h₃ res hres)⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, h₁, List.mem_cons_of_mem _ h₂⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, List.mem_cons_of_mem _ h₂⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, List.mem_cons_of_mem _ h₂⟩))))
    | consPanic hrest =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, List.mem_cons_self⟩))))
      · rcases ih hrest htl with ⟨h₁, h₂⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, S_loop, h₂, h₃⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨h₁, List.mem_cons_of_mem _ h₂⟩
        · exact Or.inr (Or.inl ⟨i, h₁, List.mem_cons_of_mem _ h₂⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h₁, S_loop, h₂, fun res hres => List.mem_cons_of_mem _ (h₃ res hres)⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, h₁, List.mem_cons_of_mem _ h₂⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, List.mem_cons_of_mem _ h₂⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, List.mem_cons_of_mem _ h₂⟩))))
    | consReturn hrest =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, List.mem_cons_self⟩))))
      · rcases ih hrest htl with ⟨h₁, h₂⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, S_loop, h₂, h₃⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨h₁, List.mem_cons_of_mem _ h₂⟩
        · exact Or.inr (Or.inl ⟨i, h₁, List.mem_cons_of_mem _ h₂⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h₁, S_loop, h₂, fun res hres => List.mem_cons_of_mem _ (h₃ res hres)⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, h₁, List.mem_cons_of_mem _ h₂⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, List.mem_cons_of_mem _ h₂⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, List.mem_cons_of_mem _ h₂⟩))))

/-- Modular preservation hypotheses for single-step `LLBC# → LLBC+` operations, reorganization,
    and call-site framing (proved in `ReorgPreservation`, `LLBCPlusPreservation`, and `SubstAndFrame`). -/
structure SimPreservationHyp (prog : Prog) : Prop where
  /-- `Reorg` preservation (Lemma D.4): reorganizing `Ω_r` in `LLBC#` simulates by `ReorgStar .llbcPlus` from `Ω_l`. -/
  reorg_preserves :
    ∀ {Ω_l Ω_r Ω₁_r : State},
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      Reorg .llbcSharp Ω_r Ω₁_r →
      ∃ Ω₁_l, ReorgStar .llbcPlus Ω_l Ω₁_l ∧ StateRel Ω₁_l Ω₁_r

  /-- Concrete `ifTrue` condition preservation. -/
  ifTrue_preserves :
    ∀ {Ω_l Ω_r Ω'_r : State} {op : Operand},
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      EvalOp .llbcSharp Ω_r op .true Ω'_r →
      ∃ Ω₁_l Ω'_l,
        ReorgStar .llbcPlus Ω_l Ω₁_l ∧
        EvalOp .llbcPlus Ω₁_l op .true Ω'_l ∧
        StateRel Ω'_l Ω'_r

  /-- Concrete `ifFalse` condition preservation. -/
  ifFalse_preserves :
    ∀ {Ω_l Ω_r Ω'_r : State} {op : Operand},
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      EvalOp .llbcSharp Ω_r op .false Ω'_r →
      ∃ Ω₁_l Ω'_l,
        ReorgStar .llbcPlus Ω_l Ω₁_l ∧
        EvalOp .llbcPlus Ω₁_l op .false Ω'_l ∧
        StateRel Ω'_l Ω'_r

  /-- Symbolic `ifSymbolic` condition preservation and branch instantiation. -/
  ifSymbolic_preserves :
    ∀ {Ω_l Ω_r Ω'_r : State} {op : Operand} {v : Val} {σ : SymId},
      Ω_l.isConcrete →
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      EvalOp .llbcSharp Ω_r op v Ω'_r →
      v.stripLoans = .sym σ .bool →
      ∃ Ω₁_l Ω'_l,
        ReorgStar .llbcPlus Ω_l Ω₁_l ∧
        ((EvalOp .llbcPlus Ω₁_l op .true Ω'_l ∧ StateRel Ω'_l (Ω'_r.substSym σ .true)) ∨
         (EvalOp .llbcPlus Ω₁_l op .false Ω'_l ∧ StateRel Ω'_l (Ω'_r.substSym σ .false)))

  /-- Concrete `matchSum` place-read preservation. -/
  matchSum_preserves :
    ∀ {Ω_l Ω_r : State} {p : Place} {s₀ s₁ s : Stmt} {v_r : Val},
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      ReadPlace Ω_r .imm p v_r →
      MatchBranch v_r s₀ s₁ s →
      ∃ Ω₁_l v_l,
        ReorgStar .llbcPlus Ω_l Ω₁_l ∧
        ReadPlace Ω₁_l .imm p v_l ∧
        MatchBranch v_l s₀ s₁ s ∧
        StateRel Ω₁_l Ω_r

  /-- Symbolic `matchSymbolic` place-read preservation and sum branch instantiation. -/
  matchSymbolic_preserves :
    ∀ {Ω_l Ω_r : State} {p : Place} {v_r : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt},
      Ω_l.isConcrete →
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      ReadPlace Ω_r .imm p v_r →
      v_r.stripLoans = .sym σ (.sum τ₀ τ₁) →
      Ω_r.FreshSym σ₀ →
      Ω_r.FreshSym σ₁ →
      ∃ Ω₁_l v_l,
        ReorgStar .llbcPlus Ω_l Ω₁_l ∧
        ReadPlace Ω₁_l .imm p v_l ∧
        ((MatchBranch v_l s₀ s₁ s₀ ∧ StateRel Ω₁_l (Ω_r.substSym σ (.left (.sym σ₀ τ₀) τ₁))) ∨
         (MatchBranch v_l s₀ s₁ s₁ ∧ StateRel Ω₁_l (Ω_r.substSym σ (.right (.sym σ₁ τ₁) τ₀))))

  /-- `output` preservation. -/
  output_preserves :
    ∀ {Ω_l Ω_r : State} {p : Place} {v_r v'_r : Val},
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      ReadPlace Ω_r .imm p v_r →
      CopyVal .llbcSharp Ω_r v_r v'_r →
      ∃ Ω₁_l v_l v'_l,
        ReorgStar .llbcPlus Ω_l Ω₁_l ∧
        ReadPlace Ω₁_l .imm p v_l ∧
        CopyVal .llbcPlus Ω₁_l v_l v'_l ∧
        StateRel Ω₁_l Ω_r

  /-- `assign` preservation. -/
  assign_preserves :
    ∀ {Ω_l Ω_r Ω'_r Ω''_r : State} {p : Place} {rv : Rval} {h_r : Hole} {v_r v_p_r : Val} {u_r : Unnamed},
      Ω_l.isConcrete →
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      EvalRval .llbcSharp Ω_r rv v_r Ω'_r →
      ResolvePlace Ω'_r .mut p h_r →
      Ω'_r.lookup h_r = some v_p_r →
      v_p_r.canOverwriteInAssign = Bool.true →
      Ω'_r.update h_r v_r = some Ω''_r →
      Ω''_r (.unnamed u_r) = none →
      v_p_r.sizeof = p.ty.sizeof →
      v_r.sizeof = p.ty.sizeof →
      (h_r.insideBorrowedValue = Bool.true → EqUpToRegions v_r.ty v_p_r.ty) →
      ∃ Ω₁_l Ω'_l Ω''_l h_l v_l v_p_l u_l,
        ReorgStar .llbcPlus Ω_l Ω₁_l ∧
        EvalRval .llbcPlus Ω₁_l rv v_l Ω'_l ∧
        ResolvePlace Ω'_l .mut p h_l ∧
        Ω'_l.lookup h_l = some v_p_l ∧
        v_p_l.canOverwriteInAssign = Bool.true ∧
        Ω'_l.update h_l v_l = some Ω''_l ∧
        Ω''_l (.unnamed u_l) = none ∧
        v_p_l.sizeof = p.ty.sizeof ∧
        v_l.sizeof = p.ty.sizeof ∧
        (h_l.insideBorrowedValue = Bool.true → EqUpToRegions v_l.ty v_p_l.ty) ∧
        StateRel (Ω''_l.set (.unnamed u_l) v_p_l) (Ω''_r.set (.unnamed u_r) v_p_r)

  /-- `callSymbolic` framing and instantiation bridge (Lemmas D.5, D.6, D.7):
      given a borrow-checked callee `fd` (`BorrowChecks prog fd`) and an inductive simulation hypothesis
      at fuel `k` for `(fd.shiftVars _).body`, executing `call dest fnName args` in `LLBC+` at fuel `k + 1`
      satisfies `SimStepOutcome`. -/
  callSymbolic_preserves :
    ∀ {k : Nat} {Ω_l Ω₀_r Ω_n Ω_abs Ω'_r : State}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl} {argVals : List Val}
      {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed},
      BorrowChecks prog fd →
      (∀ {Ω_body_l Ω_body_r : State} {s_body : Stmt} {S_body : List (Outcome × State)},
        Ω_body_l.isConcrete →
        Ω_body_l.WF →
        StateRel Ω_body_l Ω_body_r →
        SymEvalStmt prog Ω_body_r s_body S_body →
        SimStepOutcome prog k Ω_body_l s_body S_body) →
      Ω_l.isConcrete →
      Ω_l.WF →
      StateRel Ω_l Ω₀_r →
      prog.findFun? fnName = some fd →
      EvalArgs .llbcSharp Ω₀_r args argVals Ω_n →
      InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out →
      Ω_abs = Ω_n.pushAbsList As →
      ResolvePlace Ω_abs .mut dest h →
      Ω_abs.lookup h = some v_p →
      v_p.canOverwriteInAssign = Bool.true →
      Ω_abs.update h v_out = some Ω'_r →
      Ω'_r (.unnamed u) = none →
      v_p.sizeof = dest.ty.sizeof →
      v_out.sizeof = dest.ty.sizeof →
      (h.insideBorrowedValue = Bool.true → EqUpToRegions v_out.ty v_p.ty) →
      SimStepOutcome prog (k + 1) Ω_l (.call dest fnName args) [(.unit, Ω'_r.set (.unnamed u) v_p)]

/-- Constructs `SimPreservationHyp prog` from the three symbolic-instantiation / call-framing
    bridges (`ifSymbolic_preserves`, `matchSymbolic_preserves`, `callSymbolic_preserves`),
    discharging all six concrete preservation obligations via `Reorg.preserves_rel`,
    `EvalOp.preserves_rel`, `ValStateRel.lit_inv`, `ReadPlace.matchBranch_preserves_rel`,
    `ReadPlace.copy_preserves_rel`, `EvalRval.preserves_rel`, and `AssignWrite.preserves_rel`. -/
theorem SimPreservationHyp.of_symbolic {prog : Prog}
    (hifSym :
      ∀ {Ω_l Ω_r Ω'_r : State} {op : Operand} {v : Val} {σ : SymId},
        Ω_l.isConcrete →
        Ω_l.WF →
        StateRel Ω_l Ω_r →
        EvalOp .llbcSharp Ω_r op v Ω'_r →
        v.stripLoans = .sym σ .bool →
        ∃ Ω₁_l Ω'_l,
          ReorgStar .llbcPlus Ω_l Ω₁_l ∧
          ((EvalOp .llbcPlus Ω₁_l op .true Ω'_l ∧ StateRel Ω'_l (Ω'_r.substSym σ .true)) ∨
           (EvalOp .llbcPlus Ω₁_l op .false Ω'_l ∧ StateRel Ω'_l (Ω'_r.substSym σ .false))))
    (hmatchSym :
      ∀ {Ω_l Ω_r : State} {p : Place} {v_r : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt},
        Ω_l.isConcrete →
        Ω_l.WF →
        StateRel Ω_l Ω_r →
        ReadPlace Ω_r .imm p v_r →
        v_r.stripLoans = .sym σ (.sum τ₀ τ₁) →
        Ω_r.FreshSym σ₀ →
        Ω_r.FreshSym σ₁ →
        ∃ Ω₁_l v_l,
          ReorgStar .llbcPlus Ω_l Ω₁_l ∧
          ReadPlace Ω₁_l .imm p v_l ∧
          ((MatchBranch v_l s₀ s₁ s₀ ∧ StateRel Ω₁_l (Ω_r.substSym σ (.left (.sym σ₀ τ₀) τ₁))) ∨
           (MatchBranch v_l s₀ s₁ s₁ ∧ StateRel Ω₁_l (Ω_r.substSym σ (.right (.sym σ₁ τ₁) τ₀)))))
    (hcallSym :
      ∀ {k : Nat} {Ω_l Ω₀_r Ω_n Ω_abs Ω'_r : State}
        {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl} {argVals : List Val}
        {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed},
        BorrowChecks prog fd →
        (∀ {Ω_body_l Ω_body_r : State} {s_body : Stmt} {S_body : List (Outcome × State)},
          Ω_body_l.isConcrete →
          Ω_body_l.WF →
          StateRel Ω_body_l Ω_body_r →
          SymEvalStmt prog Ω_body_r s_body S_body →
          SimStepOutcome prog k Ω_body_l s_body S_body) →
        Ω_l.isConcrete →
        Ω_l.WF →
        StateRel Ω_l Ω₀_r →
        prog.findFun? fnName = some fd →
        EvalArgs .llbcSharp Ω₀_r args argVals Ω_n →
        InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out →
        Ω_abs = Ω_n.pushAbsList As →
        ResolvePlace Ω_abs .mut dest h →
        Ω_abs.lookup h = some v_p →
        v_p.canOverwriteInAssign = Bool.true →
        Ω_abs.update h v_out = some Ω'_r →
        Ω'_r (.unnamed u) = none →
        v_p.sizeof = dest.ty.sizeof →
        v_out.sizeof = dest.ty.sizeof →
        (h.insideBorrowedValue = Bool.true → EqUpToRegions v_out.ty v_p.ty) →
        SimStepOutcome prog (k + 1) Ω_l (.call dest fnName args) [(.unit, Ω'_r.set (.unnamed u) v_p)]) :
    SimPreservationHyp prog where
  reorg_preserves := fun {Ω_l Ω_r _} hΩ_wf hrel hreorg_r => by
    obtain ⟨Ω₁_l, hreorg_l, hrel₁⟩ := Reorg.preserves_rel hΩ_wf hrel hreorg_r.to_llbcPlus
    exact ⟨Ω₁_l, .step hreorg_l (.refl Ω₁_l), hrel₁⟩
  ifTrue_preserves := fun {Ω_l _ _ _} hΩ_wf hrel hcond => by
    obtain ⟨v_l, Ω'_l, hcond_l, hval_rel⟩ :=
      EvalOp.preserves_rel hΩ_wf hrel (EvalOp.llbcPlus_iff_llbcSharp.mpr hcond)
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv
    exact ⟨Ω_l, Ω'_l, .refl Ω_l, hcond_l, hrel'⟩
  ifFalse_preserves := fun {Ω_l _ _ _} hΩ_wf hrel hcond => by
    obtain ⟨v_l, Ω'_l, hcond_l, hval_rel⟩ :=
      EvalOp.preserves_rel hΩ_wf hrel (EvalOp.llbcPlus_iff_llbcSharp.mpr hcond)
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv
    exact ⟨Ω_l, Ω'_l, .refl Ω_l, hcond_l, hrel'⟩
  ifSymbolic_preserves := hifSym
  matchSum_preserves := fun {Ω_l _ _ _ _ _ _} hΩ_wf hrel hread hbranch => by
    obtain ⟨v_l, hread_l, hbranch_l⟩ := ReadPlace.matchBranch_preserves_rel hΩ_wf hrel hread hbranch
    exact ⟨Ω_l, v_l, .refl Ω_l, hread_l, hbranch_l, hrel⟩
  matchSymbolic_preserves := hmatchSym
  output_preserves := fun {Ω_l _ _ _ _} hΩ_wf hrel hread hcopy => by
    obtain ⟨v_l, v'_l, hread_l, hcopy_l, _⟩ :=
      ReadPlace.copy_preserves_rel hΩ_wf hrel hread (CopyVal.llbcPlus_iff_llbcSharp.mpr hcopy)
    exact ⟨Ω_l, v_l, v'_l, .refl Ω_l, hread_l, hcopy_l, hrel⟩
  assign_preserves := fun {Ω_l _ _ _ _ _ _ _ _ _} hΩ_l hΩ_wf hrel hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v hty_bor => by
    obtain ⟨v_l, Ω'_l, hrv_l, hval_rel⟩ :=
      EvalRval.preserves_rel hΩ_l hΩ_wf hrel (EvalRval.llbcPlus_iff_llbcSharp.mpr hrv)
    have hwrite_r : AssignWrite _ _ _ _ :=
      ⟨_, _, _, _, hres, hlook, hoverwrite, hupd, hfresh, rfl, hsize_p, hsize_v, hty_bor⟩
    obtain ⟨_, ⟨h_l, v_p_l, Ω''_l, u_l, hres_l, hlook_l, hover_l, hupd_l, hfresh_l, rfl, hsize_p_l, hsize_v_l, hty_bor_l⟩, hrel_out⟩ :=
      AssignWrite.preserves_rel hval_rel hwrite_r hrv.canBeRval_true
    exact ⟨Ω_l, Ω'_l, Ω''_l, h_l, v_l, v_p_l, u_l, .refl Ω_l, hrv_l, hres_l, hlook_l, hover_l,
      hupd_l, hfresh_l, hsize_p_l, hsize_v_l, hty_bor_l, hrel_out⟩
  callSymbolic_preserves := hcallSym

/-- Complete instantiation of `SimPreservationHyp prog` for any symbolic program `prog`. -/
theorem simPreservationHyp_holds {prog : Prog} : SimPreservationHyp prog :=
  SimPreservationHyp.of_symbolic ifSymbolic_preserves matchSymbolic_preserves
    (fun hbc_fd ih_fuel hΩ_l hΩ_wf hrel₀ hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v hty_bor =>
      callSymbolic_preserves hbc_fd ih_fuel hΩ_l hΩ_wf hrel₀ hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v hty_bor)

/-- **Lemma D.5 (`forward_simulation_llbcSharp_to_llbcPlus`, Appendix D of arXiv:2404.02680)**:
    If every function in `prog` borrow-checks (`∀ fd ∈ prog, BorrowChecks prog fd`),
    `StateRel Ω_l Ω_r` (`Ω_l ≤ Ω_r`), and `SymEvalStmt prog Ω_r s S` (`Ω_r ⊢_{llbc#} s ⇝ S`),
    then for every step index `n : Nat`, `SimStepOutcome prog n Ω_l s S` holds:
    1. Either `StepEvalStmt .llbcPlus prog n Ω_l s .div`,
    2. Or `∃ Ω₁_l, StepEvalStmt .llbcPlus prog n Ω_l s (.done .panic Ω₁_l)`,
    3. Or `∃ r Ω₁_l Ω₁_r, r ≠ .panic ∧ StepEvalStmt .llbcPlus prog n Ω_l s (.done r Ω₁_l) ∧ StateRel Ω₁_l Ω₁_r ∧ (r, Ω₁_r) ∈ S`. -/
theorem forward_simulation_llbcSharp_to_llbcPlus
    {prog : Prog}
    (hhyp : SimPreservationHyp prog)
    (hbc : ∀ fd ∈ prog, BorrowChecks prog fd)
    (n : Nat) :
    ∀ {Ω_l Ω_r : State} {s : Stmt} {S : List (Outcome × State)},
      Ω_l.isConcrete →
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      SymEvalStmt prog Ω_r s S →
      SimStepOutcome prog n Ω_l s S := by
  induction n with
  | zero =>
    intro Ω_l _ s _ _ _ _ _
    exact Or.inl (.zero Ω_l s)
  | succ k ih_fuel =>
    intro Ω_l Ω_r s S hΩ_l hΩ_wf hrel heval
    refine @SymEvalStmt.rec prog
      (fun Ω_r s S _ =>
        ∀ (Ω_l : State), Ω_l.isConcrete → Ω_l.WF → StateRel Ω_l Ω_r → SimStepOutcome prog (k + 1) Ω_l s S)
      (fun S₀ s₁ S _ =>
        ∀ (r₀ : Outcome) (Ω₁_l Ω₁_r : State),
          (r₀, Ω₁_r) ∈ S₀ →
          Ω₁_l.isConcrete →
          Ω₁_l.WF →
          StateRel Ω₁_l Ω₁_r →
          (r₀ = .unit → SimStepOutcome prog (k + 1) Ω₁_l s₁ S) ∧
          (r₀ ≠ .unit → (r₀, Ω₁_r) ∈ S))
      (fun _ _ _ _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
      Ω_r s S heval Ω_l hΩ_l hΩ_wf hrel
    · -- reorg
      intro Ω₀_r Ω₁_r s S hreorg _ ih Ω_l hΩ_l hΩ_wf hrel₀
      obtain ⟨Ω₁_l, hreorg_l, hrel₁⟩ := hhyp.reorg_preserves hΩ_wf hrel₀ hreorg
      have hΩ₁_l := hreorg_l.isConcrete hΩ_l
      have hΩ₁_wf := hreorg_l.preserves_wf hΩ_wf
      exact (ih Ω₁_l hΩ₁_l hΩ₁_wf hrel₁).of_reorgStar hreorg_l
    · -- skip
      intro Ω₀_r Ω_l hΩ_l _ hrel₀
      exact Or.inr (Or.inr ⟨.unit, Ω_l, Ω₀_r, by decide, .skip k Ω_l, hrel₀, List.mem_singleton.mpr rfl⟩)
    · -- seq
      intro Ω₀_r s₀ s₁ S₀ S _ _ ih₀ ih_cont Ω_l hΩ_l hΩ_wf hrel₀
      rcases ih₀ Ω_l hΩ_l hΩ_wf hrel₀ with hdiv₀ | ⟨Ω₁_l, hpanic₀⟩ | ⟨r₀, Ω₁_l, Ω₁_r, hr₀_np, heval₀_l, hrel₁, hmem₀⟩
      · exact Or.inl (.seqDiv hdiv₀)
      · exact Or.inr (Or.inl ⟨Ω₁_l, .seqPropagate (by decide) hpanic₀⟩)
      · have hΩ₁_l : Ω₁_l.isConcrete := (StepEvalStmt.to_llbc_of_isConcrete hΩ_l heval₀_l).1 _ _ rfl
        have hΩ₁_wf : Ω₁_l.WF := heval₀_l.preserves_wf hΩ_wf
        obtain ⟨hunit, hnonunit⟩ := ih_cont r₀ Ω₁_l Ω₁_r hmem₀ hΩ₁_l hΩ₁_wf hrel₁
        by_cases hr₀ : r₀ = .unit
        · subst hr₀
          rcases hunit rfl with hdiv₁ | ⟨Ω₂_l, hpanic₁⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval₁_l, hrel₂, hmem⟩
          · exact Or.inl (.seqUnit heval₀_l hdiv₁)
          · exact Or.inr (Or.inl ⟨Ω₂_l, .seqUnit heval₀_l hpanic₁⟩)
          · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .seqUnit heval₀_l heval₁_l, hrel₂, hmem⟩)
        · exact Or.inr (Or.inr ⟨r₀, Ω₁_l, Ω₁_r, hr₀_np, .seqPropagate hr₀ heval₀_l, hrel₁, hnonunit hr₀⟩)
    · -- ifTrue
      intro Ω₀_r Ω'_r op s₀ s₁ S hcond _ _ ih Ω_l hΩ_l hΩ_wf hrel₀
      obtain ⟨Ω₁_l, Ω'_l, hreorg_l, hcond_l, hrel'⟩ := hhyp.ifTrue_preserves hΩ_wf hrel₀ hcond
      have hΩ₁_l := hreorg_l.isConcrete hΩ_l
      have hΩ₁_wf := hreorg_l.preserves_wf hΩ_wf
      have hΩ'_l := (EvalOp.to_llbc_of_isConcrete hΩ₁_l hcond_l).2.1
      have hΩ'_wf := (hcond_l.preserves_wf hΩ₁_wf).1
      apply SimStepOutcome.of_reorgStar hreorg_l
      rcases ih Ω'_l hΩ'_l hΩ'_wf hrel' with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
      · exact Or.inl (.ifTrue hcond_l hdiv)
      · exact Or.inr (Or.inl ⟨Ω₂_l, .ifTrue hcond_l hpanic⟩)
      · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .ifTrue hcond_l heval_l, hrel₂, hmem⟩)
    · -- ifFalse
      intro Ω₀_r Ω'_r op s₀ s₁ S hcond _ _ ih Ω_l hΩ_l hΩ_wf hrel₀
      obtain ⟨Ω₁_l, Ω'_l, hreorg_l, hcond_l, hrel'⟩ := hhyp.ifFalse_preserves hΩ_wf hrel₀ hcond
      have hΩ₁_l := hreorg_l.isConcrete hΩ_l
      have hΩ₁_wf := hreorg_l.preserves_wf hΩ_wf
      have hΩ'_l := (EvalOp.to_llbc_of_isConcrete hΩ₁_l hcond_l).2.1
      have hΩ'_wf := (hcond_l.preserves_wf hΩ₁_wf).1
      apply SimStepOutcome.of_reorgStar hreorg_l
      rcases ih Ω'_l hΩ'_l hΩ'_wf hrel' with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
      · exact Or.inl (.ifFalse hcond_l hdiv)
      · exact Or.inr (Or.inl ⟨Ω₂_l, .ifFalse hcond_l hpanic⟩)
      · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .ifFalse hcond_l heval_l, hrel₂, hmem⟩)
    · -- ifSymbolic
      intro Ω₀_r Ω'_r op v σ s₀ s₁ S₀ S₁ hcond hsym _ _ _ ih₀ ih₁ Ω_l hΩ_l hΩ_wf hrel₀
      obtain ⟨Ω₁_l, Ω'_l, hreorg_l, hbranch⟩ := hhyp.ifSymbolic_preserves hΩ_l hΩ_wf hrel₀ hcond hsym
      have hΩ₁_l := hreorg_l.isConcrete hΩ_l
      have hΩ₁_wf := hreorg_l.preserves_wf hΩ_wf
      apply SimStepOutcome.of_reorgStar hreorg_l
      rcases hbranch with ⟨hcond_t, hrel_t⟩ | ⟨hcond_f, hrel_f⟩
      · have hΩ'_l := (EvalOp.to_llbc_of_isConcrete hΩ₁_l hcond_t).2.1
        have hΩ'_wf := (hcond_t.preserves_wf hΩ₁_wf).1
        apply SimStepOutcome.mono_branches (S₁ := S₀) _ (fun _ h => List.mem_append_left S₁ h)
        rcases ih₀ Ω'_l hΩ'_l hΩ'_wf hrel_t with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
        · exact Or.inl (.ifTrue hcond_t hdiv)
        · exact Or.inr (Or.inl ⟨Ω₂_l, .ifTrue hcond_t hpanic⟩)
        · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .ifTrue hcond_t heval_l, hrel₂, hmem⟩)
      · have hΩ'_l := (EvalOp.to_llbc_of_isConcrete hΩ₁_l hcond_f).2.1
        have hΩ'_wf := (hcond_f.preserves_wf hΩ₁_wf).1
        apply SimStepOutcome.mono_branches (S₁ := S₁) _ (fun _ h => List.mem_append_right S₀ h)
        rcases ih₁ Ω'_l hΩ'_l hΩ'_wf hrel_f with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
        · exact Or.inl (.ifFalse hcond_f hdiv)
        · exact Or.inr (Or.inl ⟨Ω₂_l, .ifFalse hcond_f hpanic⟩)
        · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .ifFalse hcond_f heval_l, hrel₂, hmem⟩)
    · -- matchSum
      intro Ω₀_r p s₀ s₁ s_b v_r S hread hbranch _ ih Ω_l hΩ_l hΩ_wf hrel₀
      obtain ⟨Ω₁_l, v_l, hreorg_l, hread_l, hbranch_l, hrel₁⟩ :=
        hhyp.matchSum_preserves hΩ_wf hrel₀ hread hbranch
      have hΩ₁_l := hreorg_l.isConcrete hΩ_l
      have hΩ₁_wf := hreorg_l.preserves_wf hΩ_wf
      apply SimStepOutcome.of_reorgStar hreorg_l
      rcases ih Ω₁_l hΩ₁_l hΩ₁_wf hrel₁ with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
      · exact Or.inl (.matchSum hread_l hbranch_l hdiv)
      · exact Or.inr (Or.inl ⟨Ω₂_l, .matchSum hread_l hbranch_l hpanic⟩)
      · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .matchSum hread_l hbranch_l heval_l, hrel₂, hmem⟩)
    · -- matchSymbolic
      intro Ω₀_r p v_r σ σ₀ σ₁ τ₀ τ₁ s₀ s₁ S₀ S₁ hread hsym hfresh₀ hfresh₁ _ _ ih₀ ih₁ Ω_l hΩ_l hΩ_wf hrel₀
      obtain ⟨Ω₁_l, v_l, hreorg_l, hread_l, hbranch⟩ :=
        hhyp.matchSymbolic_preserves hΩ_l hΩ_wf hrel₀ hread hsym hfresh₀ hfresh₁
      have hΩ₁_l := hreorg_l.isConcrete hΩ_l
      have hΩ₁_wf := hreorg_l.preserves_wf hΩ_wf
      apply SimStepOutcome.of_reorgStar hreorg_l
      rcases hbranch with ⟨hbranch_l, hrel_l⟩ | ⟨hbranch_r, hrel_r⟩
      · apply SimStepOutcome.mono_branches (S₁ := S₀) _ (fun _ h => List.mem_append_left S₁ h)
        rcases ih₀ Ω₁_l hΩ₁_l hΩ₁_wf hrel_l with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
        · exact Or.inl (.matchSum hread_l hbranch_l hdiv)
        · exact Or.inr (Or.inl ⟨Ω₂_l, .matchSum hread_l hbranch_l hpanic⟩)
        · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .matchSum hread_l hbranch_l heval_l, hrel₂, hmem⟩)
      · apply SimStepOutcome.mono_branches (S₁ := S₁) _ (fun _ h => List.mem_append_right S₀ h)
        rcases ih₁ Ω₁_l hΩ₁_l hΩ₁_wf hrel_r with hdiv | ⟨Ω₂_l, hpanic⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem⟩
        · exact Or.inl (.matchSum hread_l hbranch_r hdiv)
        · exact Or.inr (Or.inl ⟨Ω₂_l, .matchSum hread_l hbranch_r hpanic⟩)
        · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .matchSum hread_l hbranch_r heval_l, hrel₂, hmem⟩)
    · -- output
      intro Ω₀_r p v_r v'_r hread hcopy Ω_l _ hΩ_wf hrel₀
      obtain ⟨Ω₁_l, v_l, v'_l, hreorg_l, hread_l, hcopy_l, hrel₁⟩ :=
        hhyp.output_preserves hΩ_wf hrel₀ hread hcopy
      apply SimStepOutcome.of_reorgStar hreorg_l
      exact Or.inr (Or.inr ⟨.unit, Ω₁_l, Ω₀_r, by decide, .output hread_l hcopy_l, hrel₁, List.mem_singleton.mpr rfl⟩)
    · -- assign
      intro Ω₀_r Ω'_r Ω''_r p rv h_r v_r v_p_r u_r hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v _ _ _ hty_bor Ω_l hΩ_l hΩ_wf hrel₀
      obtain ⟨Ω₁_l, Ω'_l, Ω''_l, h_l, v_l, v_p_l, u_l, hreorg_l, hrv_l, hres_l, hlook_l, hover_l, hupd_l, hfresh_l, hsize_p_l, hsize_v_l, hty_bor_l, hrel_fin⟩ :=
        hhyp.assign_preserves hΩ_l hΩ_wf hrel₀ hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v hty_bor
      apply SimStepOutcome.of_reorgStar hreorg_l
      exact Or.inr (Or.inr ⟨.unit, Ω''_l.set (.unnamed u_l) v_p_l, Ω''_r.set (.unnamed u_r) v_p_r,
        by decide, .assign hrv_l hres_l hlook_l hover_l hupd_l hfresh_l hsize_p_l hsize_v_l hty_bor_l,
        hrel_fin, List.mem_singleton.mpr rfl⟩)
    · -- ret
      intro Ω₀_r Ω_l _ _ hrel₀
      exact Or.inr (Or.inr ⟨.ret, Ω_l, Ω₀_r, by decide, .ret k Ω_l, hrel₀, List.mem_singleton.mpr rfl⟩)
    · -- panic
      intro _ Ω_l _ _ _
      exact Or.inr (Or.inl ⟨Ω_l, .panic k Ω_l⟩)
    · -- brk
      intro Ω₀_r i Ω_l _ _ hrel₀
      exact Or.inr (Or.inr ⟨.brk i, Ω_l, Ω₀_r, by nofun, .brk k Ω_l i, hrel₀, List.mem_singleton.mpr rfl⟩)
    · -- cont
      intro Ω₀_r i Ω_l _ _ hrel₀
      exact Or.inr (Or.inr ⟨.cont i, Ω_l, Ω₀_r, by nofun, .cont k Ω_l i, hrel₀, List.mem_singleton.mpr rfl⟩)
    · -- loop
      intro Ω₀_r s_body S_body S _ hcont ih_body _ Ω_l hΩ_l hΩ_wf hrel₀
      rcases ih_body Ω_l hΩ_l hΩ_wf hrel₀ with hdiv_b | ⟨Ω₁_l, hpanic_b⟩ | ⟨r₀, Ω₁_l, Ω₁_r, hr₀_np, heval_b, hrel₁, hmem_b⟩
      · exact Or.inl (.loopDiv hdiv_b)
      · exact Or.inr (Or.inl ⟨Ω₁_l, .loopPanic hpanic_b⟩)
      · rcases hcont.mem_cases hmem_b with
          ⟨rfl, hmem_s⟩ | ⟨i, rfl, hmem_s⟩ | ⟨rfl, S_loop, hloop_r, hsub_loop⟩ |
          ⟨i, rfl, hmem_s⟩ | ⟨rfl, _⟩ | ⟨rfl, hmem_s⟩
        · exact Or.inr (Or.inr ⟨.unit, Ω₁_l, Ω₁_r, by decide, .loopBreakInner heval_b, hrel₁, hmem_s⟩)
        · exact Or.inr (Or.inr ⟨.brk i, Ω₁_l, Ω₁_r, by nofun, .loopBreakOuter heval_b, hrel₁, hmem_s⟩)
        · have hΩ₁_l : Ω₁_l.isConcrete := (StepEvalStmt.to_llbc_of_isConcrete hΩ_l heval_b).1 _ _ rfl
          have hΩ₁_wf : Ω₁_l.WF := heval_b.preserves_wf hΩ_wf
          rcases ih_fuel hΩ₁_l hΩ₁_wf hrel₁ hloop_r with hdiv_l | ⟨Ω₂_l, hpanic_l⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem_l⟩
          · exact Or.inl (.loopContinueInner heval_b hdiv_l)
          · exact Or.inr (Or.inl ⟨Ω₂_l, .loopContinueInner heval_b hpanic_l⟩)
          · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .loopContinueInner heval_b heval_l, hrel₂, hsub_loop (r, Ω₂_r) hmem_l⟩)
        · exact Or.inr (Or.inr ⟨.cont i, Ω₁_l, Ω₁_r, by nofun, .loopContinueOuter heval_b, hrel₁, hmem_s⟩)
        · exact False.elim (hr₀_np rfl)
        · exact Or.inr (Or.inr ⟨.ret, Ω₁_l, Ω₁_r, by decide, .loopReturn heval_b, hrel₁, hmem_s⟩)
    · -- callSymbolic
      intro Ω₀_r Ω_n Ω_abs Ω'_r dest fnName args fd argVals As v_out v_p h u
        hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v
        _ _ _ _ _ hty_bor Ω_l hΩ_l hΩ_wf hrel₀
      have hfd_mem : fd ∈ prog := List.mem_of_find?_eq_some hfd
      exact hhyp.callSymbolic_preserves (hbc fd hfd_mem) (fun hΩ_b hΩ_b_wf => ih_fuel hΩ_b hΩ_b_wf) hΩ_l hΩ_wf hrel₀
        hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v hty_bor
    · -- join
      intro Ω₀_r s S₀ S _ hjoin _ ih Ω_l hΩ_l hΩ_wf hrel₀
      rcases ih Ω_l hΩ_l hΩ_wf hrel₀ with hdiv | hpanic | ⟨r, Ω₁_l, Ω₀_post, hr_np, heval_l, hrel₁, hmem₀⟩
      · exact Or.inl hdiv
      · exact Or.inr (Or.inl hpanic)
      · obtain ⟨Ω₁_r, hmem, hrel_join⟩ := hjoin r Ω₀_post hmem₀
        exact Or.inr (Or.inr ⟨r, Ω₁_l, Ω₁_r, hr_np, heval_l, StateRel.trans hrel₁ hrel_join, hmem⟩)
    · -- loopFixpoint
      intro Ω₀_r Ω_inv s_body S_body S_exit S hinit hbody hinv hexit hcont ih_body _ Ω_l hΩ_l hΩ_wf hrel₀
      rcases ih_body Ω_l hΩ_l hΩ_wf (StateRel.trans hrel₀ hinit) with
        hdiv_b | ⟨Ω₁_l, hpanic_b⟩ | ⟨r₀, Ω₁_l, Ω₁_r, hr₀_np, heval_b, hrel₁, hmem_b⟩
      · exact Or.inl (.loopDiv hdiv_b)
      · exact Or.inr (Or.inl ⟨Ω₁_l, .loopPanic hpanic_b⟩)
      · rcases hinv r₀ Ω₁_r hmem_b with ⟨rfl, hrel_inv⟩ | hmem_exit
        · have hloop_inv : SymEvalStmt prog Ω_inv (.loop s_body) S :=
            .loopFixpoint (.refl Ω_inv) hbody hinv hexit hcont
          have hΩ₁_l : Ω₁_l.isConcrete := (StepEvalStmt.to_llbc_of_isConcrete hΩ_l heval_b).1 _ _ rfl
          have hΩ₁_wf : Ω₁_l.WF := heval_b.preserves_wf hΩ_wf
          rcases ih_fuel hΩ₁_l hΩ₁_wf (StateRel.trans hrel₁ hrel_inv) hloop_inv with
            hdiv_l | ⟨Ω₂_l, hpanic_l⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem_l⟩
          · exact Or.inl (.loopContinueInner heval_b hdiv_l)
          · exact Or.inr (Or.inl ⟨Ω₂_l, .loopContinueInner heval_b hpanic_l⟩)
          · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .loopContinueInner heval_b heval_l, hrel₂, hmem_l⟩)
        · rcases hcont.mem_cases hmem_exit with
            ⟨rfl, hmem_s⟩ | ⟨i, rfl, hmem_s⟩ | ⟨rfl, S_loop, hloop_r, hsub_loop⟩ |
            ⟨i, rfl, hmem_s⟩ | ⟨rfl, _⟩ | ⟨rfl, hmem_s⟩
          · exact Or.inr (Or.inr ⟨.unit, Ω₁_l, Ω₁_r, by decide, .loopBreakInner heval_b, hrel₁, hmem_s⟩)
          · exact Or.inr (Or.inr ⟨.brk i, Ω₁_l, Ω₁_r, by nofun, .loopBreakOuter heval_b, hrel₁, hmem_s⟩)
          · have hΩ₁_l : Ω₁_l.isConcrete := (StepEvalStmt.to_llbc_of_isConcrete hΩ_l heval_b).1 _ _ rfl
            have hΩ₁_wf : Ω₁_l.WF := heval_b.preserves_wf hΩ_wf
            rcases ih_fuel hΩ₁_l hΩ₁_wf hrel₁ hloop_r with hdiv_l | ⟨Ω₂_l, hpanic_l⟩ | ⟨r, Ω₂_l, Ω₂_r, hr_np, heval_l, hrel₂, hmem_l⟩
            · exact Or.inl (.loopContinueInner heval_b hdiv_l)
            · exact Or.inr (Or.inl ⟨Ω₂_l, .loopContinueInner heval_b hpanic_l⟩)
            · exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₂_r, hr_np, .loopContinueInner heval_b heval_l, hrel₂, hsub_loop (r, Ω₂_r) hmem_l⟩)
          · exact Or.inr (Or.inr ⟨.cont i, Ω₁_l, Ω₁_r, by nofun, .loopContinueOuter heval_b, hrel₁, hmem_s⟩)
          · exact False.elim (hr₀_np rfl)
          · exact Or.inr (Or.inr ⟨.ret, Ω₁_l, Ω₁_r, by decide, .loopReturn heval_b, hrel₁, hmem_s⟩)
    · -- postReorg
      intro Ω₀_r s S₀ S _ hreorg _ ih Ω_l hΩ_l hΩ_wf hrel₀
      rcases ih Ω_l hΩ_l hΩ_wf hrel₀ with hdiv | hpanic | ⟨r, Ω₁_l, Ω₀_post, hr_np, heval_l, hrel₁, hmem₀⟩
      · exact Or.inl hdiv
      · exact Or.inr (Or.inl hpanic)
      · obtain ⟨Ω₁_r, hmem, hreorg_r⟩ := hreorg r Ω₀_post hmem₀
        have hΩ₁_wf : Ω₁_l.WF := heval_l.preserves_wf hΩ_wf
        obtain ⟨Ω₂_l, hreorg_l, hrel₂⟩ := hhyp.reorg_preserves hΩ₁_wf hrel₁ hreorg_r
        exact Or.inr (Or.inr ⟨r, Ω₂_l, Ω₁_r, hr_np, heval_l.postReorgStar hreorg_l, hrel₂, hmem⟩)
    · -- SymEvalCont.nil
      intro _ _ _ _ hmem
      nomatch hmem
    · -- SymEvalCont.consUnit
      intro Ω₀_r rest S₁ S_rest s₁ _ _ ih₁ ih_rest r₀ Ω₁_l Ω₁_r hmem hΩ₁_l hΩ₁_wf hrel₁
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        refine ⟨fun _ => (ih₁ Ω₁_l hΩ₁_l hΩ₁_wf hrel₁).mono_branches (fun _ h => List.mem_append_left S_rest h),
                fun hne => False.elim (hne rfl)⟩
      · obtain ⟨hunit, hnonunit⟩ := ih_rest r₀ Ω₁_l Ω₁_r htl hΩ₁_l hΩ₁_wf hrel₁
        refine ⟨fun hr₀ => (hunit hr₀).mono_branches (fun _ h => List.mem_append_right S₁ h),
                fun hr₀ => List.mem_append_right S₁ (hnonunit hr₀)⟩
    · -- SymEvalCont.consNonUnit
      intro r_hd Ω₀_r rest S_rest s₁ hr_hd _ ih_rest r₀ Ω₁_l Ω₁_r hmem hΩ₁_l hΩ₁_wf hrel₁
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        exact ⟨fun heq => False.elim (hr_hd heq), fun _ => List.mem_cons_self⟩
      · obtain ⟨hunit, hnonunit⟩ := ih_rest r₀ Ω₁_l Ω₁_r htl hΩ₁_l hΩ₁_wf hrel₁
        refine ⟨fun hr₀ => (hunit hr₀).mono_branches (fun _ h => List.mem_cons_of_mem _ h),
                fun hr₀ => List.mem_cons_of_mem _ (hnonunit hr₀)⟩
    · -- SymEvalLoopCont cases (trivial since Motive 3 is True)
      intro _; trivial
    · intro _ _ _ _ _ _; trivial
    · intro _ _ _ _ _ _ _; trivial
    · intro _ _ _ _ _ _ _ _; trivial
    · intro _ _ _ _ _ _ _; trivial
    · intro _ _ _ _ _ _; trivial
    · intro _ _ _ _ _ _; trivial

/-- **Theorem 4.1 (`forward_simulation_llbcSharp_to_llbc`, Section 4 of arXiv:2404.02680)**:
    Specializing Lemma D.5 to a concrete `LLBC` state `Ω` (`Ω.isConcrete`), if every function in
    `prog` borrow-checks (`∀ fd ∈ prog, BorrowChecks prog fd`), `StateRel Ω Ω_sharp` (`Ω ≤ Ω#`),
    and `SymEvalStmt prog Ω_sharp s S`, then for every step index `n`:
    1. Either `StepEvalStmt .llbc prog n Ω s .div` (`Ω ⊢_{llbc} s ⇝^n ∞`),
    2. Or `∃ Ω₁, StepEvalStmt .llbc prog n Ω s (.done .panic Ω₁)` (`Ω ⊢_{llbc} s ⇝^n (panic, Ω₁)`),
    3. Or `∃ r Ω₁ Ω₁_sharp, r ≠ .panic ∧ StepEvalStmt .llbc prog n Ω s (.done r Ω₁) ∧ StateRel Ω₁ Ω₁_sharp ∧ (r, Ω₁_sharp) ∈ S`. -/
theorem forward_simulation_llbcSharp_to_llbc
    {prog : Prog} {Ω Ω_sharp : State} {s : Stmt} {S : List (Outcome × State)}
    (hhyp : SimPreservationHyp prog)
    (hbc : ∀ fd ∈ prog, BorrowChecks prog fd)
    (hΩ : Ω.isConcrete)
    (hΩ_wf : Ω.WF)
    (hrel : StateRel Ω Ω_sharp)
    (heval : SymEvalStmt prog Ω_sharp s S)
    (n : Nat) :
    StepEvalStmt .llbc prog n Ω s .div ∨
    (∃ Ω₁, StepEvalStmt .llbc prog n Ω s (.done .panic Ω₁)) ∨
    (∃ r Ω₁ Ω₁_sharp,
      r ≠ .panic ∧
      StepEvalStmt .llbc prog n Ω s (.done r Ω₁) ∧
      StateRel Ω₁ Ω₁_sharp ∧
      (r, Ω₁_sharp) ∈ S) := by
  rcases forward_simulation_llbcSharp_to_llbcPlus hhyp hbc n hΩ hΩ_wf hrel heval with
    hdiv | ⟨Ω₁, hpanic⟩ | ⟨r, Ω₁, Ω₁_sharp, hr, hdone, hrel₁, hmem⟩
  · exact Or.inl ((stepEvalStmt_llbcPlus_iff_llbc hΩ).mp hdiv)
  · exact Or.inr (Or.inl ⟨Ω₁, (stepEvalStmt_llbcPlus_iff_llbc hΩ).mp hpanic⟩)
  · exact Or.inr (Or.inr ⟨r, Ω₁, Ω₁_sharp, hr, (stepEvalStmt_llbcPlus_iff_llbc hΩ).mp hdone, hrel₁, hmem⟩)

end LeanDev.LLBCSharp
