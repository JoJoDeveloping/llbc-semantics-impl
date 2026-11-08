import LeanDev.LLBCSharp.Reorg.Base
import LeanDev.LLBCSharp.Reorg.EndShrResBorrow
import LeanDev.LLBCSharp.Reorg.ActivateReserved
import LeanDev.LLBCSharp.Reorg.EndSharedLoan
import LeanDev.LLBCSharp.Reorg.EndMutBorrow
import LeanDev.LLBCSharp.Reorg.ExpandPair.Preservation
import LeanDev.LLBCSharp.Reorg.EndAbstraction.Preservation

namespace LeanDev.LLBCSharp

/-! ## Section 6: `ReorgEnv.preserves_rel` (Lemma C.3 of arXiv:2404.02680) -/

/-- Preservation of `StateRelEnv` across `ReorgEnv.endAbstraction`. -/
theorem ReorgEnv.endAbstraction_preserves_rel {prog_hllc : HLLC.Prog}
    {S_l S_r : EnvState} {Ω'_r : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.SemWF prog_hllc)
    (hrel : StateRelEnv S_l S_r)
    (hA : S_r.findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC (S_r.Ω.removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv (S_r.Ω.removeAbs A.absId) A.absId S_r.ρ pairs shrPairs ρ'_r)
    (huniqA : S_r.UniqueAbsAt A.absId) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l (S_r.stepTo Ω'_r ρ'_r) :=
  ReorgEnv.endAbstraction_r2l hS_l hrel hA hrel_vals happly huniqA

/-- Preservation of `StateRelEnv` across `ReorgEnv.endSharedLoan`. -/
theorem ReorgEnv.endSharedLoan_preserves_rel
    {S_l S_r : EnvState} {Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hlook : S_r.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ S_r.Ω.containsBorrowShrRes ℓ)
    (hupd : S_r.Ω.update h v = some Ω'_r)
    (hfres_abs : h.insideAbs = Bool.true → Ω'_r.FreshLoan ℓ)
    (huniq : h.UniqueAbsIn S_r.Ω) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l (S_r.stepTo Ω'_r S_r.ρ) := by
  by_cases hinAbs : h.insideAbs = Bool.true
  · exact ReorgEnv.endSharedLoan_of_insideAbs hrel hinAbs hlook hnoBor hupd hfres_abs huniq
  · have hnotAbs : h.insideAbs = Bool.false := Bool.eq_false_iff.mpr hinAbs
    exact ReorgEnv.endSharedLoan_not_insideAbs_r2l hS_l hrel hnotAbs hlook hnoBor hupd

/-- Preservation of `StateRelEnv` across `ReorgEnv.endSharedReservedBorrow`. -/
theorem ReorgEnv.endSharedReservedBorrow_preserves_rel
    {S_l S_r : EnvState} {Ω'_r : State} {h h_loan : Hole} {ℓ : Loan} {v v' : Val}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hlook : S_r.lookup h = some v)
    (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hloan : S_r.lookup h_loan = some (.loanShr ℓ v'))
    (hupd : S_r.Ω.update h (.bot v.ty) = some Ω'_r) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l (S_r.stepTo Ω'_r S_r.ρ) :=
  ReorgEnv.endSharedReservedBorrow_r2l hS_l hrel hlook hv hnotInBor hnotInAbs hloan hupd

/-- Preservation of `StateRelEnv` across `ReorgEnv.activateReserved`. -/
theorem ReorgEnv.activateReserved_preserves_rel
    {S_l S_r : EnvState} {Ω₁_r Ω₂_r Ω₃_r Ω'_r : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ τ_b : Ty} {v : Val} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hloan : S_r.lookup h_loan = some (.loanShr ℓ v))
    (hbor : S_r.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : S_r.Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁_r)
    (hclear₂ : Ω₁_r.update h_loan v = some Ω₂_r)
    (hnoLoan : Ω₂_r.FreshLoan ℓ)
    (hupd₁ : S_r.Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃_r)
    (hupd₂ : Ω₃_r.update h_loan (.loanMut ℓ τ) = some Ω'_r)
    (href : RefreshHoleRootEnv Ω'_r h_borrow S_r.ρ ρ'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hty : EqUpToRegions (stateValTy S_r.Ω v) τ) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l (S_r.stepTo Ω'_r ρ'_r) :=
  ReorgEnv.activateReserved_r2l hS_l hrel
    hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
    hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href hsize hty

/-- Preservation of `StateRelEnv` across `ReorgEnv.endMutBorrow`. -/
theorem ReorgEnv.endMutBorrow_preserves_rel
    {S_l S_r : EnvState} {Ω₁_r Ω'_r : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ : Ty} {v : Val} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hloan : S_r.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : S_r.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : S_r.Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v = some Ω'_r)
    (happly_r : ApplyReorgEndMutEnv S_r.Ω Ω'_r h_loan h_borrow ℓ τ v S_r.ρ ρ'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn S_r.Ω)
    (hty : EqUpToRegions (stateValTy S_r.Ω v) τ) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l (S_r.stepTo Ω'_r ρ'_r) :=
  ReorgEnv.endMutBorrow_r2l hS_l hrel
    hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly_r hsize hplain_abs huniq_loan hty

/-- Preservation of `StateRelEnv` across `ReorgEnv.expandPair`. -/
theorem ReorgEnv.expandPair_preserves_rel
    {S_l S_r : EnvState} {Ω'_r : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {hv₀ hv₁ : HLLC.Val}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hlook : S_r.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hlook_ρ : S_r.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁))
    (hfresh₀ : S_r.FreshSym σ₀)
    (hfresh₁ : S_r.FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd : S_r.Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r)
    (huniq : h.UniqueAbsIn S_r.Ω) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧
      StateRelEnv S'_l (S_r.stepTo Ω'_r ((S_r.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) :=
  ReorgEnv.expandPair_r2l hS_l hrel hlook hlook_ρ hfresh₀ hfresh₁ hne hupd huniq

/-- **Lemma C.3 of arXiv:2404.02680 (`ReorgEnv.preserves_rel`)**:
    If `S_l ≤ S_r` (`StateRelEnv S_l S_r`) and `S_r ↪_{LLBC+} S'_r` (`ReorgEnv .llbcPlus S_r S'_r`),
    then there exists `S'_l` such that `S_l ↪_{LLBC+} S'_l` and `S'_l ≤ S'_r`.
    The left state is required to be semantically well-formed (`SemWF`) because ending a merged
    abstraction evaluates the merged backward closure, whose well-typedness is needed to
    replay the merge on the left. -/
theorem ReorgEnv.preserves_rel {prog_hllc : HLLC.Prog}
    {S_l S_r S'_r : EnvState}
    (hS_l : S_l.SemWF prog_hllc)
    (hrel : StateRelEnv S_l S_r)
    (hreorg : ReorgEnv .llbcPlus S_r S'_r) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  induction hreorg generalizing S_l with
  | none =>
    exact ⟨S_l, .none, hrel⟩
  | seq hreorg₁ hreorg₂ ih₁ ih₂ =>
    obtain ⟨S_mid, hreorg₁', hrel_mid⟩ := ih₁ hS_l hrel
    obtain ⟨S'_l, hreorg₂', hrel'⟩ := ih₂ (hreorg₁'.preserves_semWF hS_l) hrel_mid
    exact ⟨S'_l, .seq hreorg₁' hreorg₂', hrel'⟩
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly hsize hplain_abs huniq hty =>
    exact ReorgEnv.endMutBorrow_preserves_rel hS_l.wf hrel
      hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly hsize hplain_abs huniq hty
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    exact ReorgEnv.endSharedReservedBorrow_preserves_rel hS_l.wf hrel
      hlook hv hnotInBor hnotInAbs hloan hupd
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    exact ReorgEnv.endSharedLoan_preserves_rel hS_l.wf hrel hlook hnoBor hupd hfres_abs huniq
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href hsize hty =>
    exact ReorgEnv.activateReserved_preserves_rel hS_l.wf hrel
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href hsize hty
  | expandPair _ hlook hlook_ρ hfresh₀ hfresh₁ hne hupd huniq =>
    exact ReorgEnv.expandPair_preserves_rel hS_l.wf hrel hlook hlook_ρ hfresh₀ hfresh₁ hne hupd huniq
  | endAbstraction _ hA hrel_vals happly huniqA =>
    exact ReorgEnv.endAbstraction_preserves_rel hS_l hrel hA hrel_vals happly huniqA

/-- Unconditional Lemma C.3 (`ReorgEnv.preserves_rel_holds`). -/
theorem ReorgEnv.preserves_rel_holds {prog_hllc : HLLC.Prog}
    {S_l S_r S'_r : EnvState}
    (hS_l : S_l.SemWF prog_hllc)
    (hrel : StateRelEnv S_l S_r)
    (hreorg : ReorgEnv .llbcPlus S_r S'_r) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l S'_r :=
  ReorgEnv.preserves_rel hS_l hrel hreorg

/-- Unconditional preservation of `StateRelEnv` across `ReorgStarEnv .llbcPlus`. -/
theorem ReorgStarEnv.preserves_rel {prog_hllc : HLLC.Prog}
    {S_l S_r S'_r : EnvState}
    (hS_l : S_l.SemWF prog_hllc)
    (hrel : StateRelEnv S_l S_r)
    (hstar : ReorgStarEnv .llbcPlus S_r S'_r) :
    ∃ S'_l, ReorgStarEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  induction hstar generalizing S_l with
  | refl _ => exact ⟨S_l, .refl S_l, hrel⟩
  | step hhead _ ih =>
    obtain ⟨S₁_l, hhead_l, hrel₁⟩ := ReorgEnv.preserves_rel hS_l hrel hhead
    obtain ⟨S'_l, htail_l, hrel'⟩ := ih (hhead_l.preserves_semWF hS_l) hrel₁
    exact ⟨S'_l, .step hhead_l htail_l, hrel'⟩

/-- Mode conversion: any `ReorgEnv m S S'` holds in `.llbcSharp`. -/
theorem ReorgEnv.to_llbcSharp {m : SymMode} {S S' : EnvState}
    (h : ReorgEnv m S S') : ReorgEnv .llbcSharp S S' :=
  h.mono_mode (fun _ => Or.inr rfl)

/-- Mode-polymorphic corollary of `ReorgEnv.preserves_rel`. -/
theorem ReorgEnv.preserves_rel_of_mode {prog_hllc : HLLC.Prog}
    {m : SymMode} {S_l S_r S'_r : EnvState}
    (hS_l : S_l.SemWF prog_hllc)
    (hrel : StateRelEnv S_l S_r)
    (hreorg : ReorgEnv m S_r S'_r) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l S'_r :=
  ReorgEnv.preserves_rel hS_l hrel hreorg.to_llbcPlus

/-- Corollary of `ReorgEnv.preserves_rel` for `ReorgEnv .llbcSharp`. -/
theorem ReorgEnv.preserves_rel_llbcSharp {prog_hllc : HLLC.Prog}
    {S_l S_r S'_r : EnvState}
    (hS_l : S_l.SemWF prog_hllc)
    (hrel : StateRelEnv S_l S_r)
    (hreorg : ReorgEnv .llbcSharp S_r S'_r) :
    ∃ S'_l, ReorgEnv .llbcSharp S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  obtain ⟨S'_l, hreorg_l, hrel'⟩ := ReorgEnv.preserves_rel hS_l hrel hreorg.to_llbcPlus
  exact ⟨S'_l, hreorg_l.to_llbcSharp, hrel'⟩

end LeanDev.LLBCSharp
