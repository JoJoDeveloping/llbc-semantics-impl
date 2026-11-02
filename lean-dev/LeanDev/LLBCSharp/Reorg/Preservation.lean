import LeanDev.LLBCSharp.Reorg.Base
import LeanDev.LLBCSharp.Reorg.EndShrResBorrow
import LeanDev.LLBCSharp.Reorg.ActivateReserved
import LeanDev.LLBCSharp.Reorg.EndSharedLoan
import LeanDev.LLBCSharp.Reorg.EndMutBorrow
import LeanDev.LLBCSharp.Reorg.ExpandPair.Edge
import LeanDev.LLBCSharp.Reorg.EndAbstraction.Edge

namespace LeanDev.LLBCSharp

/-! ## Section 6: `ReorgEdgeCaseHyp` and `Reorg.preserves_rel` (Lemma C.3 of arXiv:2404.02680) -/

/-- Hypothesis bundle capturing the remaining reorganization preservation subcases across `StateRel`
    that depend on the side-condition refinements in `Refinement.lean` / `Semantics.lean`
    (analogous to `RvalEdgeCaseHyp` in `LLBCPlusPreservation.lean`). -/
structure ReorgEdgeCaseHyp : Prop where
  endAbstraction_toSymbolic_in_abs :
    ∀ {Ω_l Ω_r Ω'_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty} {A : RegionAbs},
      Ω_l.WF →
      Ω_l.lookup h = some v →
      v.isPlainVal = Bool.true →
      Ω_l.FreshSym σ →
      Ω_l.update h (.sym σ τ) = some Ω_r →
      v.sizeof = τ.sizeof →
      v.ty = τ →
      h.UniqueAbsIn Ω_l →
      h.root.absId? = some A.absId →
      Ω_r.findAbs? A.absId = some A →
      ReleaseAbsVals (Ω_r.removeAbs A.absId) A.vals Ω'_r →
      Ω_r.UniqueAbsAt A.absId →
      ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r

  endAbstraction_toAbs_mem :
    ∀ {Ω_l Ω'_r : State} {u : Unnamed} {v : Val} {As : List RegionAbs} {A : RegionAbs},
      Ω_l.WF →
      Ω_l (.unnamed u) = some v →
      ToAbs v As →
      (As.map RegionAbs.absId).Nodup →
      (∀ B ∈ As, Ω_l.FreshAbsId B.absId) →
      (¬ ∀ B ∈ As, B.absId ≠ A.absId) →
      ((Ω_l.erase (.unnamed u)).pushAbsList As).findAbs? A.absId = some A →
      ReleaseAbsVals (((Ω_l.erase (.unnamed u)).pushAbsList As).removeAbs A.absId) A.vals Ω'_r →
      ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r

  endAbstraction_edge :
    ∀ {Ω_l Ω_r Ω'_r : State} {A : RegionAbs},
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      Ω_r.findAbs? A.absId = some A →
      ReleaseAbsVals (Ω_r.removeAbs A.absId) A.vals Ω'_r →
      Ω_r.UniqueAbsAt A.absId →
      ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r

  endSharedLoan_not_insideAbs_edge :
    ∀ {Ω_l Ω_r Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val},
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      h.insideAbs = Bool.false →
      Ω_r.lookup h = some (.loanShr ℓ v) →
      ¬ Ω_r.containsBorrowShrRes ℓ →
      Ω_r.update h v = some Ω'_r →
      ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r

  endSharedReservedBorrow_edge :
    ∀ {Ω_l Ω_r Ω'_r : State} {h h_loan : Hole} {ℓ : Loan} {v v' : Val},
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      Ω_r.lookup h = some v →
      (v = .borrowShr ℓ ∨ v = .borrowRes ℓ) →
      h.insideBorrowedValue = Bool.false →
      h.insideAbs = Bool.false →
      Ω_r.lookup h_loan = some (.loanShr ℓ v') →
      Ω_r.update h .bot = some Ω'_r →
      ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r

  activateReserved_edge :
    ∀ {Ω_l Ω_r Ω₁_r Ω₂_r Ω₃_r Ω'_r : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val},
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      Ω_r.lookup h_loan = some (.loanShr ℓ v) →
      Ω_r.lookup h_borrow = some (.borrowRes ℓ) →
      h_loan.insideAbs = Bool.false →
      h_borrow.insideAbs = Bool.false →
      v.canEndMutBor = Bool.true →
      h_loan.insideSharedValue = Bool.false →
      Ω_r.update h_borrow .bot = some Ω₁_r →
      Ω₁_r.update h_loan v = some Ω₂_r →
      Ω₂_r.FreshLoan ℓ →
      Ω_r.update h_borrow (.borrowMut ℓ v) = some Ω₃_r →
      Ω₃_r.update h_loan (.loanMut ℓ τ) = some Ω'_r →
      v.sizeof = τ.sizeof →
      ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r

  endMutBorrow_edge :
    ∀ {Ω_l Ω_r Ω₁_r Ω'_r : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val},
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      Ω_r.lookup h_loan = some (.loanMut ℓ τ) →
      Ω_r.lookup h_borrow = some (.borrowMut ℓ v) →
      h_borrow.insideBorrowedValue = Bool.false →
      h_borrow.insideAbs = Bool.false →
      v.canEndMutBor = Bool.true →
      Ω_r.update h_borrow .bot = some Ω₁_r →
      Ω₁_r.update h_loan v = some Ω'_r →
      v.sizeof = τ.sizeof →
      (h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true) →
      h_loan.UniqueAbsIn Ω_r →
      ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r

  expandPair_edge :
    ∀ {Ω_l Ω_r Ω'_r : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty},
      Ω_l.WF →
      StateRel Ω_l Ω_r →
      Ω_r.lookup h = some (.sym σ (.pair τ₀ τ₁)) →
      Ω_r.FreshSym σ₀ →
      Ω_r.FreshSym σ₁ →
      σ₀ ≠ σ₁ →
      Ω_r.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r →
      h.UniqueAbsIn Ω_r →
      ∃ Ω'_l,
        Reorg .llbcPlus Ω_l Ω'_l ∧
        StateRel Ω'_l Ω'_r

/-- Preservation of `StateRel` across `Reorg.endAbstraction`. -/
theorem Reorg.endAbstraction_preserves_rel (hhyp : ReorgEdgeCaseHyp)
    {Ω_l Ω_r Ω'_r : State} {A : RegionAbs}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hA : Ω_r.findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals (Ω_r.removeAbs A.absId) A.vals Ω'_r)
    (huniqA : Ω_r.UniqueAbsAt A.absId) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hrel₀ := hrel
  cases hrel with
  | refl _ =>
    exact ⟨Ω'_r, .endAbstraction (Or.inl rfl) hA hrel_vals huniqA, .refl Ω'_r⟩
  | @toSymbolic _ _ h_sym _ _ _ hlook hplain hfresh hupd hsize hty huniq_sym =>
    by_cases hne : h_sym.root.absId? = some A.absId
    · exact hhyp.endAbstraction_toSymbolic_in_abs hΩ_l hlook hplain hfresh hupd hsize hty huniq_sym hne hA hrel_vals huniqA
    · exact Reorg.endAbstraction_comm_toSymbolic_ne hlook hplain hfresh hupd hsize hty huniq_sym hne hA hrel_vals huniqA
  | moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh hsize =>
    exact Reorg.endAbstraction_comm_moveValue
      hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh hsize hA hrel_vals huniqA
  | @toAbs _ _ _ As hlook htoAbs hnodup hfresh =>
    by_cases hne : ∀ B ∈ As, B.absId ≠ A.absId
    · exact Reorg.endAbstraction_comm_toAbs_not_mem hlook htoAbs hnodup hfresh hne hA hrel_vals huniqA
    · exact hhyp.endAbstraction_toAbs_mem hΩ_l hlook htoAbs hnodup hfresh hne hA hrel_vals
  | clearAbs hA_clear hempty huniq_clear =>
    exact Reorg.endAbstraction_comm_clearAbs hA_clear hempty huniq_clear hA hrel_vals huniqA
  | anonValue hfreshAnon hclear =>
    exact Reorg.endAbstraction_comm_anonValue hfreshAnon hclear hA hrel_vals huniqA
  | absClearValue hA_clear hplain hvals huniq_clear =>
    exact Reorg.endAbstraction_comm_absClearValue hA_clear hplain hvals huniq_clear hA hrel_vals huniqA
  | absPerm hA_perm hperm huniq_perm =>
    exact Reorg.endAbstraction_comm_absPerm hA_perm hperm huniq_perm hA hrel_vals huniqA
  | _ =>
    exact hhyp.endAbstraction_edge hΩ_l hrel₀ hA hrel_vals huniqA

/-- Preservation of `StateRel` across `Reorg.endSharedLoan`. -/
theorem Reorg.endSharedLoan_preserves_rel (hhyp : ReorgEdgeCaseHyp)
    {Ω_l Ω_r Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hlook : Ω_r.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω_r.containsBorrowShrRes ℓ)
    (hupd : Ω_r.update h v = some Ω'_r)
    (hfres_abs : h.insideAbs = Bool.true → Ω'_r.FreshLoan ℓ)
    (huniq : h.UniqueAbsIn Ω_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  by_cases hinAbs : h.insideAbs = Bool.true
  · exact Reorg.endSharedLoan_of_insideAbs hrel hinAbs hlook hnoBor hupd hfres_abs huniq
  · have hnotAbs : h.insideAbs = Bool.false := Bool.eq_false_iff.mpr hinAbs
    have hrel₀ := hrel
    cases hrel with
    | refl _ =>
      exact ⟨Ω'_r, .endSharedLoan hlook hnoBor hupd hfres_abs huniq, .refl Ω'_r⟩
    | anonValue hfreshAnon hclear =>
      exact Reorg.endSharedLoan_comm_anonValue hfreshAnon hclear hnotAbs hlook hnoBor hupd
    | _ =>
      exact hhyp.endSharedLoan_not_insideAbs_edge hΩ_l hrel₀ hnotAbs hlook hnoBor hupd

/-- Preservation of `StateRel` across `Reorg.endSharedReservedBorrow`. -/
theorem Reorg.endSharedReservedBorrow_preserves_rel (hhyp : ReorgEdgeCaseHyp)
    {Ω_l Ω_r Ω'_r : State} {h h_loan : Hole} {ℓ : Loan} {v v' : Val}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hlook : Ω_r.lookup h = some v)
    (hv : v = .borrowShr ℓ ∨ v = .borrowRes ℓ)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hloan : Ω_r.lookup h_loan = some (.loanShr ℓ v'))
    (hupd : Ω_r.update h .bot = some Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hrel₀ := hrel
  cases hrel with
  | refl _ =>
    exact ⟨Ω'_r, .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd, .refl Ω'_r⟩
  | freshSharedBorrow hloan₀ hfreshAnon =>
    exact Reorg.endSharedReservedBorrow_comm_freshSharedBorrow
      hloan₀ hfreshAnon hlook hv hnotInBor hnotInAbs hloan hupd
  | anonValue hfreshAnon hclear =>
    exact Reorg.endSharedReservedBorrow_comm_anonValue
      hfreshAnon hclear hlook hv hnotInBor hnotInAbs hloan hupd
  | clearAbs hA hempty huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs hloanAbs hloan hupd rfl
        (fun x => StateRel.clearAbs  hA hempty huniq)
    · exact hhyp.endSharedReservedBorrow_edge hΩ_l hrel₀
        hlook hv hnotInBor hnotInAbs hloan hupd
  | absClearValue hA hplain hvals huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs hloanAbs hloan hupd rfl
        (fun x => StateRel.absClearValue  hA hplain hvals huniq)
    · exact hhyp.endSharedReservedBorrow_edge hΩ_l hrel₀
        hlook hv hnotInBor hnotInAbs hloan hupd
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs hloanAbs hloan hupd rfl
        (fun x => StateRel.absDeconstructPair  hA hvals hplain₀ hplain₁ huniq)
    · exact hhyp.endSharedReservedBorrow_edge hΩ_l hrel₀
        hlook hv hnotInBor hnotInAbs hloan hupd
  | absDeconstructSum hA hw hvals hplain huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs hloanAbs hloan hupd rfl
        (fun x => StateRel.absDeconstructSum  hA hw hvals hplain huniq)
    · exact hhyp.endSharedReservedBorrow_edge hΩ_l hrel₀
        hlook hv hnotInBor hnotInAbs hloan hupd
  | absPerm hA hperm huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs hloanAbs hloan hupd rfl
        (fun x => StateRel.absPerm  hA hperm huniq)
    · exact hhyp.endSharedReservedBorrow_edge hΩ_l hrel₀
        hlook hv hnotInBor hnotInAbs hloan hupd
  | _ =>
    exact hhyp.endSharedReservedBorrow_edge hΩ_l hrel₀ hlook hv hnotInBor hnotInAbs hloan hupd

/-- Preservation of `StateRel` across `Reorg.activateReserved`. -/
theorem Reorg.activateReserved_preserves_rel (hhyp : ReorgEdgeCaseHyp)
    {Ω_l Ω_r Ω₁_r Ω₂_r Ω₃_r Ω'_r : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hloan : Ω_r.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω_r.lookup h_borrow = some (.borrowRes ℓ))
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : Ω_r.update h_borrow .bot = some Ω₁_r)
    (hclear₂ : Ω₁_r.update h_loan v = some Ω₂_r)
    (hnoLoan : Ω₂_r.FreshLoan ℓ)
    (hupd₁ : Ω_r.update h_borrow (.borrowMut ℓ v) = some Ω₃_r)
    (hupd₂ : Ω₃_r.update h_loan (.loanMut ℓ τ) = some Ω'_r)
    (hsize : v.sizeof = τ.sizeof) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hrel₀ := hrel
  cases hrel with
  | refl _ =>
    exact ⟨Ω'_r,
      .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
        hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize,
      .refl Ω'_r⟩
  | anonValue hfreshAnon hclear =>
    exact Reorg.activateReserved_comm_anonValue
      hfreshAnon hclear hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize
  | _ =>
    exact hhyp.activateReserved_edge hΩ_l hrel₀
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize

/-- Preservation of `StateRel` across `Reorg.endMutBorrow`. -/
theorem Reorg.endMutBorrow_preserves_rel (hhyp : ReorgEdgeCaseHyp)
    {Ω_l Ω_r Ω₁_r Ω'_r : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hloan : Ω_r.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω_r.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω_r.update h_borrow .bot = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v = some Ω'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn Ω_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hrel₀ := hrel
  cases hrel with
  | refl _ =>
    exact ⟨Ω'_r,
      .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq_loan,
      .refl Ω'_r⟩
  | anonValue hfreshAnon hclear =>
    exact Reorg.endMutBorrow_comm_anonValue
      hfreshAnon hclear hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq_loan
  | clearAbs hA hempty huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endMutBorrow_comm_abs_only
        hloan hbor hnotInBor hnotInAbs hloanAbs hvalid hupd₁ hupd₂ hsize hplain_abs rfl
        (fun x => StateRel.clearAbs  hA hempty huniq)
    · exact hhyp.endMutBorrow_edge hΩ_l hrel₀
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq_loan
  | absClearValue hA hplain hvals huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endMutBorrow_comm_abs_only
        hloan hbor hnotInBor hnotInAbs hloanAbs hvalid hupd₁ hupd₂ hsize hplain_abs rfl
        (fun x => StateRel.absClearValue  hA hplain hvals huniq)
    · exact hhyp.endMutBorrow_edge hΩ_l hrel₀
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq_loan
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endMutBorrow_comm_abs_only
        hloan hbor hnotInBor hnotInAbs hloanAbs hvalid hupd₁ hupd₂ hsize hplain_abs rfl
        (fun x => StateRel.absDeconstructPair  hA hvals hplain₀ hplain₁ huniq)
    · exact hhyp.endMutBorrow_edge hΩ_l hrel₀
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq_loan
  | absDeconstructSum hA hw hvals hplain huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endMutBorrow_comm_abs_only
        hloan hbor hnotInBor hnotInAbs hloanAbs hvalid hupd₁ hupd₂ hsize hplain_abs rfl
        (fun x => StateRel.absDeconstructSum  hA hw hvals hplain huniq)
    · exact hhyp.endMutBorrow_edge hΩ_l hrel₀
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq_loan
  | absPerm hA hperm huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endMutBorrow_comm_abs_only
        hloan hbor hnotInBor hnotInAbs hloanAbs hvalid hupd₁ hupd₂ hsize hplain_abs rfl
        (fun x => StateRel.absPerm  hA hperm huniq)
    · exact hhyp.endMutBorrow_edge hΩ_l hrel₀
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq_loan
  | _ =>
    exact hhyp.endMutBorrow_edge hΩ_l hrel₀
      hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq_loan

/-- Preservation of `StateRel` across `Reorg.expandPair`. -/
theorem Reorg.expandPair_preserves_rel (hhyp : ReorgEdgeCaseHyp)
    {Ω_l Ω_r Ω'_r : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hlook : Ω_r.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω_r.FreshSym σ₀)
    (hfresh₁ : Ω_r.FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd : Ω_r.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r)
    (huniq : h.UniqueAbsIn Ω_r) :
    ∃ Ω'_l,
      Reorg .llbcPlus Ω_l Ω'_l ∧
      StateRel Ω'_l Ω'_r := by
  have hrel₀ := hrel
  cases hrel with
  | refl _ =>
    exact ⟨Ω'_r, .expandPair (Or.inl rfl) hlook hfresh₀ hfresh₁ hne hupd huniq, .refl Ω'_r⟩
  | _ =>
    exact hhyp.expandPair_edge hΩ_l hrel₀ hlook hfresh₀ hfresh₁ hne hupd huniq

/-- Complete instantiation of `ReorgEdgeCaseHyp` from the proven reorganization edge-case theorems. -/
theorem reorgEdgeCaseHyp_holds : ReorgEdgeCaseHyp where
  endAbstraction_toSymbolic_in_abs := fun _hΩ_l => Reorg.endAbstraction_toSymbolic_in_abs_holds
  endAbstraction_toAbs_mem := fun _hΩ_l => Reorg.endAbstraction_toAbs_mem_holds
  endAbstraction_edge := Reorg.endAbstraction_edge_holds
  endSharedLoan_not_insideAbs_edge := fun _hΩ_l => Reorg.endSharedLoan_not_insideAbs_edge_holds
  endSharedReservedBorrow_edge := Reorg.endSharedReservedBorrow_edge_holds
  activateReserved_edge := fun _hΩ_l => Reorg.activateReserved_edge_holds
  endMutBorrow_edge := Reorg.endMutBorrow_edge_holds
  expandPair_edge := Reorg.expandPair_edge_holds

/-- **Lemma C.3 of arXiv:2404.02680 (`Reorg.preserves_rel`)**:
    If `Ω_l ≤ Ω_r` (`StateRel Ω_l Ω_r`) and `Ω_r ↪_{LLBC+} Ω'_r` (`Reorg .llbcPlus Ω_r Ω'_r`),
    then there exists `Ω'_l` such that `Ω_l ↪_{LLBC+} Ω'_l` and `Ω'_l ≤ Ω'_r`. -/
theorem Reorg.preserves_rel (hhyp : ReorgEdgeCaseHyp := reorgEdgeCaseHyp_holds)
    {Ω_l Ω_r Ω'_r : State}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hreorg : Reorg .llbcPlus Ω_r Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  induction hreorg generalizing Ω_l with
  | none _ =>
    exact ⟨Ω_l, .none Ω_l, hrel⟩
  | seq hreorg₁ hreorg₂ ih₁ ih₂ =>
    obtain ⟨Ω_mid, hreorg₁, hrel_mid⟩ := ih₁ hΩ_l hrel
    obtain ⟨Ω'_l, hreorg₂, hrel'⟩ := ih₂ (hreorg₁.preserves_wf hΩ_l) hrel_mid
    exact ⟨Ω'_l, .seq hreorg₁ hreorg₂, hrel'⟩
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq =>
    exact Reorg.endMutBorrow_preserves_rel hhyp hΩ_l hrel
      hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    exact Reorg.endSharedReservedBorrow_preserves_rel hhyp hΩ_l hrel
      hlook hv hnotInBor hnotInAbs hloan hupd
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    exact Reorg.endSharedLoan_preserves_rel hhyp hΩ_l hrel hlook hnoBor hupd hfres_abs huniq
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    exact Reorg.activateReserved_preserves_rel hhyp hΩ_l hrel
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize
  | expandPair _ hlook hfresh₀ hfresh₁ hne hupd huniq =>
    exact Reorg.expandPair_preserves_rel hhyp hΩ_l hrel hlook hfresh₀ hfresh₁ hne hupd huniq
  | endAbstraction _ hA hrel_vals huniqA =>
    exact Reorg.endAbstraction_preserves_rel hhyp hΩ_l hrel hA hrel_vals huniqA

/-- Unconditional Lemma C.3 (`Reorg.preserves_rel_holds`). -/
theorem Reorg.preserves_rel_holds
    {Ω_l Ω_r Ω'_r : State}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hreorg : Reorg .llbcPlus Ω_r Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r :=
  Reorg.preserves_rel reorgEdgeCaseHyp_holds hΩ_l hrel hreorg

/-- Unconditional preservation of `StateRel` across `ReorgStar .llbcPlus`. -/
theorem ReorgStar.preserves_rel
    {Ω_l Ω_r Ω'_r : State}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hstar : ReorgStar .llbcPlus Ω_r Ω'_r) :
    ∃ Ω'_l, ReorgStar .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  induction hstar generalizing Ω_l with
  | refl _ => exact ⟨Ω_l, .refl Ω_l, hrel⟩
  | step hhead _ ih =>
    obtain ⟨Ω₁_l, hhead_l, hrel₁⟩ := Reorg.preserves_rel reorgEdgeCaseHyp_holds hΩ_l hrel hhead
    obtain ⟨Ω'_l, htail_l, hrel'⟩ := ih (hhead_l.preserves_wf hΩ_l) hrel₁
    exact ⟨Ω'_l, .step hhead_l htail_l, hrel'⟩

/-- Mode conversion: any `Reorg m Ω Ω'` holds in `.llbcSharp`. -/
theorem Reorg.to_llbcSharp {m : SymMode} {Ω Ω' : State}
    (h : Reorg m Ω Ω') : Reorg .llbcSharp Ω Ω' :=
  h.mono_mode (fun _ => Or.inr rfl)

/-- Mode-polymorphic corollary of `Reorg.preserves_rel`. -/
theorem Reorg.preserves_rel_of_mode (hhyp : ReorgEdgeCaseHyp := reorgEdgeCaseHyp_holds)
    {m : SymMode} {Ω_l Ω_r Ω'_r : State}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hreorg : Reorg m Ω_r Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r :=
  Reorg.preserves_rel hhyp hΩ_l hrel hreorg.to_llbcPlus

/-- Corollary of `Reorg.preserves_rel` for `Reorg .llbcSharp`. -/
theorem Reorg.preserves_rel_llbcSharp (hhyp : ReorgEdgeCaseHyp := reorgEdgeCaseHyp_holds)
    {Ω_l Ω_r Ω'_r : State}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hreorg : Reorg .llbcSharp Ω_r Ω'_r) :
    ∃ Ω'_l, Reorg .llbcSharp Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨Ω'_l, hreorg_l, hrel'⟩ := Reorg.preserves_rel hhyp hΩ_l hrel hreorg.to_llbcPlus
  exact ⟨Ω'_l, hreorg_l.to_llbcSharp, hrel'⟩

end LeanDev.LLBCSharp
