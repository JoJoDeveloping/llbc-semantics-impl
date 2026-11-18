/-
  State Reorganizations as Ghost Updates (`={E}=∗`) in `LLBC.Iris` (`LeanDev/LLBC/Iris/Reorg.lean`).

  Proves that all four `LLBC` reorganization rules (`Reorg-End-MutBorrow`,
  `Reorg-End-SharedReservedBorrow`, `Reorg-End-SharedLoan`, and `Reorg-Activate-Reserved`)
  are local ghost updates under `LLBCInv` that preserve `addrof` and `heap` identically.
-/
import LeanDev.LLBC.Iris.GhostState

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic

namespace LeanDev.LLBC.Iris

/-! ## Section 1: `LLBCInvWF` Preservation Helpers -/

/-- Generic single-location update preservation for `LLBCInvWF`. -/
theorem LLBCInvWF.update_loc {Ω : RtStateLLBC}
    {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (hwf : LLBCInvWF Ω m_addr addrof)
    {loc : RtLoc} {v_loc' : Val}
    (hisLLBC : v_loc'.isLLBC = Bool.true) :
    LLBCInvWF (Ω.set loc v_loc') m_addr addrof where
  loc_isLLBC loc' v' hloc' := by
    simp only [RtStateLLBC.set_apply] at hloc'
    by_cases h : loc' = loc
    · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hloc'
      subst hloc'; exact hisLLBC
    · simp only [beq_false_of_ne h] at hloc'
      exact hwf.loc_isLLBC loc' v' hloc'
  addr_sound := hwf.addr_sound

/-- Generic two-location update preservation for `LLBCInvWF`. -/
theorem LLBCInvWF.update_loc₂ {Ω : RtStateLLBC}
    {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (hwf : LLBCInvWF Ω m_addr addrof)
    {loc₁ loc₂ : RtLoc} {v₁' v₂' : Val}
    (hisLLBC₁ : v₁'.isLLBC = Bool.true)
    (hisLLBC₂ : v₂'.isLLBC = Bool.true) :
    LLBCInvWF ((Ω.set loc₁ v₁').set loc₂ v₂') m_addr addrof :=
  (hwf.update_loc hisLLBC₁).update_loc hisLLBC₂

/-! ## Section 2: Opening `LLBCInv` for Ghost Updates -/

section InvariantOpen

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]

/-- Open `LLBCInv` around a 1-argument basic update `LLBCInvBody -∗ P ==∗ LLBCInvBody ∗ Q`. -/
theorem llbcInv_open {E : CoPset} {P Q : IProp GF} (hsub : ↑llbcN ⊆ E)
    (Hupd : ⊢@{IProp GF} LLBCInvBody -∗ P ==∗ LLBCInvBody ∗ Q) :
    ⊢@{IProp GF} LLBCInv -∗ P ={E}=∗ Q := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  unfold LLBCInv
  iintro #Hinv HP
  imod (inv_acc_timeless (N := llbcN) (P := LLBCInvBody) hsub) $$ Hinv with ⟨Hbody, Hclose⟩
  imod Hupd $$ Hbody HP with ⟨Hbody', HQ⟩
  imod Hclose $$ Hbody' with -
  imodintro
  iexact HQ

/-- Open `LLBCInv` around a 2-argument basic update `LLBCInvBody -∗ P₁ -∗ P₂ ==∗ LLBCInvBody ∗ Q`. -/
theorem llbcInv_open₂ {E : CoPset} {P₁ P₂ Q : IProp GF} (hsub : ↑llbcN ⊆ E)
    (Hupd : ⊢@{IProp GF} LLBCInvBody -∗ P₁ -∗ P₂ ==∗ LLBCInvBody ∗ Q) :
    ⊢@{IProp GF} LLBCInv -∗ P₁ -∗ P₂ ={E}=∗ Q := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  unfold LLBCInv
  iintro #Hinv HP₁ HP₂
  imod (inv_acc_timeless (N := llbcN) (P := LLBCInvBody) hsub) $$ Hinv with ⟨Hbody, Hclose⟩
  imod Hupd $$ Hbody HP₁ HP₂ with ⟨Hbody', HQ⟩
  imod Hclose $$ Hbody' with -
  imodintro
  iexact HQ

/-- Open `LLBCInv` around a 3-argument basic update `LLBCInvBody -∗ P₁ -∗ P₂ -∗ P₃ ==∗ LLBCInvBody ∗ Q`. -/
theorem llbcInv_open₃ {E : CoPset} {P₁ P₂ P₃ Q : IProp GF} (hsub : ↑llbcN ⊆ E)
    (Hupd : ⊢@{IProp GF} LLBCInvBody -∗ P₁ -∗ P₂ -∗ P₃ ==∗ LLBCInvBody ∗ Q) :
    ⊢@{IProp GF} LLBCInv -∗ P₁ -∗ P₂ -∗ P₃ ={E}=∗ Q := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  unfold LLBCInv
  iintro #Hinv HP₁ HP₂ HP₃
  imod (inv_acc_timeless (N := llbcN) (P := LLBCInvBody) hsub) $$ Hinv with ⟨Hbody, Hclose⟩
  imod Hupd $$ Hbody HP₁ HP₂ HP₃ with ⟨Hbody', HQ⟩
  imod Hclose $$ Hbody' with -
  imodintro
  iexact HQ

end InvariantOpen

/-! ## Section 3: Rule 1 — `Reorg-End-MutBorrow` (`reorg_endMutBorrow`, `reorg_endMutBorrow_same`) -/

theorem LLBCInvWF.endMutBorrow {Ω : RtStateLLBC}
    {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (hwf : LLBCInvWF Ω m_addr addrof)
    {loc_loan loc_bor : RtLoc} {v_loan v_bor v_loan' v_bor' v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ_bor : Ty}
    (hget_loan : Ω loc_loan = some v_loan)
    (hget_bor : Ω loc_bor = some v_bor)
    (hlook_bor : v_bor.lookup vh_bor = some (.borrowMut ℓ v))
    (hupd_loan : v_loan.update vh_loan v = some v_loan')
    (hupd_bor : v_bor.update vh_bor (.bot τ_bor) = some v_bor') :
    LLBCInvWF ((Ω.set loc_bor v_bor').set loc_loan v_loan') m_addr addrof := by
  have hisLLBC_loan := hwf.loc_isLLBC loc_loan v_loan hget_loan
  have hisLLBC_bor := hwf.loc_isLLBC loc_bor v_bor hget_bor
  have hv_llbc : v.isLLBC = Bool.true := by
    simpa [Val.isLLBC] using Val.lookup_isLLBC hisLLBC_bor hlook_bor
  exact hwf.update_loc₂
    (Val.update_isLLBC hisLLBC_bor rfl hupd_bor)
    (Val.update_isLLBC hisLLBC_loan hv_llbc hupd_loan)

theorem LLBCInvWF.endMutBorrow_same {Ω : RtStateLLBC}
    {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (hwf : LLBCInvWF Ω m_addr addrof)
    {loc : RtLoc} {v_loc v₁ v_loc' v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ_bor : Ty}
    (hget : Ω loc = some v_loc)
    (hlook_bor : v_loc.lookup vh_bor = some (.borrowMut ℓ v))
    (hupd₁ : v_loc.update vh_bor (.bot τ_bor) = some v₁)
    (hupd₂ : v₁.update vh_loan v = some v_loc') :
    LLBCInvWF (Ω.set loc v_loc') m_addr addrof := by
  have hisLLBC := hwf.loc_isLLBC loc v_loc hget
  have hv_llbc : v.isLLBC = Bool.true := by
    simpa [Val.isLLBC] using Val.lookup_isLLBC hisLLBC hlook_bor
  have hisLLBC₁ : v₁.isLLBC = Bool.true := Val.update_isLLBC hisLLBC rfl hupd₁
  exact hwf.update_loc (Val.update_isLLBC hisLLBC₁ hv_llbc hupd₂)

section ReorgEndMutBorrow

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]

theorem locCells_endMutBorrow {addrof : Loan → PL.Addr}
    {loc_loan loc_bor : RtLoc} {v_loan v_bor v_loan' v_bor' v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ τ_bor : Ty}
    (hlook_loan : v_loan.lookup vh_loan = some (.loanMut ℓ τ))
    (hlook_bor : v_bor.lookup vh_bor = some (.borrowMut ℓ v))
    (hupd_loan : v_loan.update vh_loan v = some v_loan')
    (hupd_bor : v_bor.update vh_bor (.bot τ_bor) = some v_bor')
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hsize_bor : τ_bor.sizeof = 1 := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    locCells addrof loc_bor v_bor ∗ locCells addrof loc_loan v_loan ⊢@{IProp GF}
      locCells addrof loc_bor v_bor' ∗ locCells addrof loc_loan v_loan' := by
  unfold locCells
  have hsz_b' : v_bor'.sizeof = v_bor.sizeof := Val.update_sizeof_eq hlook_bor hupd_bor hsize_bor
  have hsz_l' : v_loan'.sizeof = v_loan.sizeof := Val.update_sizeof_eq hlook_loan hupd_loan hsize
  rw [hsz_b', hsz_l']
  iintro ⟨⟨Hsz_b, Hc_b⟩, ⟨Hsz_l, Hc_l⟩⟩
  icases valCellsOpt_lookup_acc vh_bor hlook_bor hnotShr_bor $$ Hc_b with ⟨Hbor, Hclose_b⟩
  icases valCellsOpt_borrowMut_to_bot hsize_bor $$ Hbor with ⟨Hbot, Hv⟩
  icases valCellsOpt_lookup_acc vh_loan hlook_loan hnotShr_loan $$ Hc_l with ⟨Hloan, Hclose_l⟩
  icases valCellsOpt_loanMut_to_val $$ [Hloan Hv] with Hv_loan
  · iframe Hloan Hv
  iframe Hsz_b Hsz_l
  isplitl [Hclose_b Hbot]
  · iapply Hclose_b $$ %(.bot τ_bor) %v_bor' [] Hbot
    ipureintro; exact ⟨hsize_bor, hupd_bor⟩
  · iapply Hclose_l $$ %v %v_loan' [] Hv_loan
    ipureintro; exact ⟨hsize, hupd_loan⟩

theorem locCells_endMutBorrow_same {addrof : Loan → PL.Addr}
    {loc : RtLoc} {v_loc v₁ v_loc' v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ τ_bor : Ty}
    (hdisj : vh_loan.Disjoint vh_bor)
    (hlook_loan : v_loc.lookup vh_loan = some (.loanMut ℓ τ))
    (hlook_bor : v_loc.lookup vh_bor = some (.borrowMut ℓ v))
    (hupd₁ : v_loc.update vh_bor (.bot τ_bor) = some v₁)
    (hupd₂ : v₁.update vh_loan v = some v_loc')
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hsize_bor : τ_bor.sizeof = 1 := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    locCells addrof loc v_loc ⊢@{IProp GF} locCells addrof loc v_loc' := by
  unfold locCells
  have hlook_loan₁ : v₁.lookup vh_loan = some (.loanMut ℓ τ) := by
    rw [Val.lookup_of_update_disjoint hdisj.symm hupd₁, hlook_loan]
  have hsz₁ : v₁.sizeof = v_loc.sizeof := Val.update_sizeof_eq hlook_bor hupd₁ hsize_bor
  have hsz₂ : v_loc'.sizeof = v_loc.sizeof :=
    (Val.update_sizeof_eq hlook_loan₁ hupd₂ hsize).trans hsz₁
  rw [hsz₂]
  iintro ⟨Hsz, Hc⟩
  icases valCellsOpt_lookup_acc vh_bor hlook_bor hnotShr_bor $$ Hc with ⟨Hbor, Hclose₁⟩
  icases valCellsOpt_borrowMut_to_bot hsize_bor $$ Hbor with ⟨Hbot, Hv⟩
  ihave Hc₁ := Hclose₁ $$ %(.bot τ_bor) %v₁ [] Hbot
  · ipureintro; exact ⟨hsize_bor, hupd₁⟩
  icases valCellsOpt_lookup_acc vh_loan hlook_loan₁ hnotShr_loan $$ Hc₁ with ⟨Hloan, Hclose₂⟩
  icases valCellsOpt_loanMut_to_val $$ [Hloan Hv] with Hv_loan
  · iframe Hloan Hv
  iframe Hsz
  iapply Hclose₂ $$ %v %v_loc' [] Hv_loan
  ipureintro; exact ⟨hsize, hupd₂⟩

/-- Basic update (`==∗`) on `LLBCInvBody` for `Reorg-End-MutBorrow` across two locations. -/
theorem reorg_endMutBorrow_body
    {loc_loan loc_bor : RtLoc} {v_loan v_bor v_loan' v_bor' v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ τ_bor : Ty}
    (hlook_loan : v_loan.lookup vh_loan = some (.loanMut ℓ τ))
    (hlook_bor : v_bor.lookup vh_bor = some (.borrowMut ℓ v))
    (hupd_loan : v_loan.update vh_loan v = some v_loan')
    (hupd_bor : v_bor.update vh_bor (.bot τ_bor) = some v_bor')
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hsize_bor : τ_bor.sizeof = 1 := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInvBody -∗ (loc_loan ↦llbc v_loan) -∗ (loc_bor ↦llbc v_bor) ==∗
      LLBCInvBody ∗ (loc_loan ↦llbc v_loan') ∗ (loc_bor ↦llbc v_bor') := by
  unfold LLBCInvBody pointsToLoc
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hpt_loan Hpt_bor
  icases ghost_map_elem_ne $$ Hpt_loan Hpt_bor with %hne
  icases ghost_map_lookup $$ Hloc Hpt_loan with %hget_loan
  icases ghost_map_lookup $$ Hloc Hpt_bor with %hget_bor
  imod ghost_map_update v_bor' $$ Hloc Hpt_bor with ⟨Hloc₁, Hpt_bor'⟩
  imod ghost_map_update v_loan' $$ Hloc₁ Hpt_loan with ⟨Hloc₂, Hpt_loan'⟩
  imodintro
  iframe Hpt_loan' Hpt_bor'
  iexists ((Ω.set loc_bor v_bor').set loc_loan v_loan'), m_addr, addrof
  iframe Haddr
  isplit
  · ipureintro
    exact hwf.endMutBorrow hget_loan hget_bor hlook_bor hupd_loan hupd_bor
  · isplitl [Hloc₂]
    · dsimp only [RtStateLLBC.set]; iexact Hloc₂
    · icases ownStateCells_insert_acc₂ hne.symm hget_bor hget_loan $$ Hcells
        with ⟨Hc_bor, Hc_loan, Hclose⟩
      icases locCells_endMutBorrow hlook_loan hlook_bor hupd_loan hupd_bor
        hsize hsize_bor hnotShr_loan hnotShr_bor $$ [Hc_bor Hc_loan] with ⟨Hc_bor', Hc_loan'⟩
      · iframe Hc_bor Hc_loan
      iapply Hclose $$ %v_bor' %v_loan' Hc_bor' Hc_loan'

/-- Ghost update (`={E}=∗`) under `LLBCInv` for `Reorg-End-MutBorrow` across two locations. -/
theorem reorg_endMutBorrow {E : CoPset} (hsub : ↑llbcN ⊆ E)
    {loc_loan loc_bor : RtLoc} {v_loan v_bor v_loan' v_bor' v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ τ_bor : Ty}
    (hlook_loan : v_loan.lookup vh_loan = some (.loanMut ℓ τ))
    (hlook_bor : v_bor.lookup vh_bor = some (.borrowMut ℓ v))
    (hupd_loan : v_loan.update vh_loan v = some v_loan')
    (hupd_bor : v_bor.update vh_bor (.bot τ_bor) = some v_bor')
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hsize_bor : τ_bor.sizeof = 1 := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInv -∗ (loc_loan ↦llbc v_loan) -∗ (loc_bor ↦llbc v_bor) ={E}=∗
      (loc_loan ↦llbc v_loan') ∗ (loc_bor ↦llbc v_bor') :=
  llbcInv_open₂ hsub
    (reorg_endMutBorrow_body hlook_loan hlook_bor hupd_loan hupd_bor
      hsize hsize_bor hnotShr_loan hnotShr_bor)

/-- Basic update (`==∗`) on `LLBCInvBody` for single-location `Reorg-End-MutBorrow`. -/
theorem reorg_endMutBorrow_same_body
    {loc : RtLoc} {v_loc v₁ v_loc' v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ τ_bor : Ty}
    (hdisj : vh_loan.Disjoint vh_bor)
    (hlook_loan : v_loc.lookup vh_loan = some (.loanMut ℓ τ))
    (hlook_bor : v_loc.lookup vh_bor = some (.borrowMut ℓ v))
    (hupd₁ : v_loc.update vh_bor (.bot τ_bor) = some v₁)
    (hupd₂ : v₁.update vh_loan v = some v_loc')
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hsize_bor : τ_bor.sizeof = 1 := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInvBody -∗ (loc ↦llbc v_loc) ==∗
      LLBCInvBody ∗ (loc ↦llbc v_loc') := by
  unfold LLBCInvBody pointsToLoc
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hpt
  icases ghost_map_lookup $$ Hloc Hpt with %hget
  imod ghost_map_update v_loc' $$ Hloc Hpt with ⟨Hloc', Hpt'⟩
  imodintro
  iframe Hpt'
  iexists (Ω.set loc v_loc'), m_addr, addrof
  iframe Haddr
  isplit
  · ipureintro
    exact hwf.endMutBorrow_same hget hlook_bor hupd₁ hupd₂
  · isplitl [Hloc']
    · dsimp only [RtStateLLBC.set]; iexact Hloc'
    · icases ownStateCells_insert_acc hget $$ Hcells with ⟨Hc, Hclose⟩
      iapply Hclose $$ %v_loc'
      iapply locCells_endMutBorrow_same hdisj hlook_loan hlook_bor hupd₁ hupd₂
        hsize hsize_bor hnotShr_loan hnotShr_bor $$ Hc

/-- Ghost update (`={E}=∗`) under `LLBCInv` for single-location `Reorg-End-MutBorrow`. -/
theorem reorg_endMutBorrow_same {E : CoPset} (hsub : ↑llbcN ⊆ E)
    {loc : RtLoc} {v_loc v₁ v_loc' v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ τ_bor : Ty}
    (hdisj : vh_loan.Disjoint vh_bor)
    (hlook_loan : v_loc.lookup vh_loan = some (.loanMut ℓ τ))
    (hlook_bor : v_loc.lookup vh_bor = some (.borrowMut ℓ v))
    (hupd₁ : v_loc.update vh_bor (.bot τ_bor) = some v₁)
    (hupd₂ : v₁.update vh_loan v = some v_loc')
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hsize_bor : τ_bor.sizeof = 1 := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInv -∗ (loc ↦llbc v_loc) ={E}=∗ (loc ↦llbc v_loc') :=
  llbcInv_open hsub
    (reorg_endMutBorrow_same_body hdisj hlook_loan hlook_bor hupd₁ hupd₂
      hsize hsize_bor hnotShr_loan hnotShr_bor)

end ReorgEndMutBorrow

/-! ## Section 4: Rule 2 — `Reorg-End-SharedReservedBorrow` -/

theorem LLBCInvWF.endSharedReservedBorrow {Ω : RtStateLLBC}
    {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (hwf : LLBCInvWF Ω m_addr addrof)
    {loc_bor : RtLoc} {v_bor v_bor' : Val}
    {vh_bor : ValHole} {τ_bor : Ty}
    (hget_bor : Ω loc_bor = some v_bor)
    (hupd_bor : v_bor.update vh_bor (.bot τ_bor) = some v_bor') :
    LLBCInvWF (Ω.set loc_bor v_bor') m_addr addrof :=
  hwf.update_loc (Val.update_isLLBC (hwf.loc_isLLBC loc_bor v_bor hget_bor) rfl hupd_bor)

section ReorgEndSharedReservedBorrow

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]

theorem locCells_endSharedReservedBorrow {addrof : Loan → PL.Addr}
    {loc_bor : RtLoc} {v_bor v_bor' v_b : Val}
    {vh_bor : ValHole} {ℓ : Loan} {τ_bor : Ty}
    (hlook_bor : v_bor.lookup vh_bor = some v_b)
    (hv_b : v_b = .borrowShr ℓ ∨ v_b = .borrowRes ℓ)
    (hupd_bor : v_bor.update vh_bor (.bot τ_bor) = some v_bor')
    (hsize_bor : τ_bor.sizeof = 1 := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    locCells addrof loc_bor v_bor ⊢@{IProp GF} locCells addrof loc_bor v_bor' := by
  unfold locCells
  have hv_b_sz : v_b.sizeof = 1 := by rcases hv_b with rfl | rfl <;> rfl
  have hsize_eq : (Val.bot τ_bor).sizeof = v_b.sizeof := by
    simp [Val.sizeof, hsize_bor, hv_b_sz]
  have hsz' : v_bor'.sizeof = v_bor.sizeof := Val.update_sizeof_eq hlook_bor hupd_bor hsize_eq
  rw [hsz']
  iintro ⟨Hsz, Hc⟩
  icases valCellsOpt_lookup_acc vh_bor hlook_bor hnotShr_bor $$ Hc with ⟨Hbor, Hclose⟩
  icases valCellsOpt_borrowShrRes_to_bot hv_b hsize_bor $$ Hbor with Hbot
  iframe Hsz
  iapply Hclose $$ %(.bot τ_bor) %v_bor' [] Hbot
  ipureintro; exact ⟨hsize_eq, hupd_bor⟩

/-- Basic update (`==∗`) on `LLBCInvBody` for `Reorg-End-SharedReservedBorrow`
    (purely local on `loc_bor ↦llbc v_bor`). -/
theorem reorg_endSharedReservedBorrow_body
    {loc_bor : RtLoc} {v_bor v_bor' v_b : Val}
    {vh_bor : ValHole} {ℓ : Loan} {τ_bor : Ty}
    (hlook_bor : v_bor.lookup vh_bor = some v_b)
    (hv_b : v_b = .borrowShr ℓ ∨ v_b = .borrowRes ℓ)
    (hupd_bor : v_bor.update vh_bor (.bot τ_bor) = some v_bor')
    (hsize_bor : τ_bor.sizeof = 1 := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInvBody -∗ (loc_bor ↦llbc v_bor) ==∗
      LLBCInvBody ∗ (loc_bor ↦llbc v_bor') := by
  unfold LLBCInvBody pointsToLoc
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hpt_bor
  icases ghost_map_lookup $$ Hloc Hpt_bor with %hget_bor
  imod ghost_map_update v_bor' $$ Hloc Hpt_bor with ⟨Hloc', Hpt_bor'⟩
  imodintro
  iframe Hpt_bor'
  iexists (Ω.set loc_bor v_bor'), m_addr, addrof
  iframe Haddr
  isplit
  · ipureintro
    exact hwf.endSharedReservedBorrow hget_bor hupd_bor
  · isplitl [Hloc']
    · dsimp only [RtStateLLBC.set]; iexact Hloc'
    · icases ownStateCells_insert_acc hget_bor $$ Hcells with ⟨Hc, Hclose⟩
      iapply Hclose $$ %v_bor'
      iapply locCells_endSharedReservedBorrow hlook_bor hv_b hupd_bor hsize_bor hnotShr_bor $$ Hc

/-- Ghost update (`={E}=∗`) under `LLBCInv` for `Reorg-End-SharedReservedBorrow`
    (purely local on `loc_bor ↦llbc v_bor`). -/
theorem reorg_endSharedReservedBorrow {E : CoPset} (hsub : ↑llbcN ⊆ E)
    {loc_bor : RtLoc} {v_bor v_bor' v_b : Val}
    {vh_bor : ValHole} {ℓ : Loan} {τ_bor : Ty}
    (hlook_bor : v_bor.lookup vh_bor = some v_b)
    (hv_b : v_b = .borrowShr ℓ ∨ v_b = .borrowRes ℓ)
    (hupd_bor : v_bor.update vh_bor (.bot τ_bor) = some v_bor')
    (hsize_bor : τ_bor.sizeof = 1 := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInv -∗ (loc_bor ↦llbc v_bor) ={E}=∗
      (loc_bor ↦llbc v_bor') :=
  llbcInv_open hsub
    (reorg_endSharedReservedBorrow_body hlook_bor hv_b hupd_bor hsize_bor hnotShr_bor)

/-- Specialized ghost update (`={E}=∗`) for ending a shared borrow `.borrowShr ℓ`. -/
theorem reorg_endSharedBorrow {E : CoPset} (hsub : ↑llbcN ⊆ E)
    {loc_bor : RtLoc} {v_bor v_bor' : Val}
    {vh_bor : ValHole} {ℓ : Loan} {τ_bor : Ty}
    (hlook_bor : v_bor.lookup vh_bor = some (.borrowShr ℓ))
    (hupd_bor : v_bor.update vh_bor (.bot τ_bor) = some v_bor')
    (hsize_bor : τ_bor.sizeof = 1 := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInv -∗ (loc_bor ↦llbc v_bor) ={E}=∗
      (loc_bor ↦llbc v_bor') :=
  reorg_endSharedReservedBorrow hsub hlook_bor (Or.inl rfl) hupd_bor hsize_bor hnotShr_bor

/-- Specialized ghost update (`={E}=∗`) for ending a reserved borrow `.borrowRes ℓ`. -/
theorem reorg_endReservedBorrow {E : CoPset} (hsub : ↑llbcN ⊆ E)
    {loc_bor : RtLoc} {v_bor v_bor' : Val}
    {vh_bor : ValHole} {ℓ : Loan} {τ_bor : Ty}
    (hlook_bor : v_bor.lookup vh_bor = some (.borrowRes ℓ))
    (hupd_bor : v_bor.update vh_bor (.bot τ_bor) = some v_bor')
    (hsize_bor : τ_bor.sizeof = 1 := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInv -∗ (loc_bor ↦llbc v_bor) ={E}=∗
      (loc_bor ↦llbc v_bor') :=
  reorg_endSharedReservedBorrow hsub hlook_bor (Or.inr rfl) hupd_bor hsize_bor hnotShr_bor

end ReorgEndSharedReservedBorrow

/-! ## Section 5: Rule 3 — `Reorg-End-SharedLoan` (`reorg_endSharedLoan`) -/

theorem LLBCInvWF.endSharedLoan {Ω : RtStateLLBC}
    {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (hwf : LLBCInvWF Ω m_addr addrof)
    {loc : RtLoc} {v_loc v_loc' v : Val}
    {vh : ValHole} {ℓ : Loan}
    (hget : Ω loc = some v_loc)
    (hlook : v_loc.lookup vh = some (.loanShr ℓ v))
    (hupd : v_loc.update vh v = some v_loc') :
    LLBCInvWF (Ω.set loc v_loc') m_addr addrof := by
  have hisLLBC := hwf.loc_isLLBC loc v_loc hget
  have hv_llbc : v.isLLBC = Bool.true := by
    simpa [Val.isLLBC] using Val.lookup_isLLBC hisLLBC hlook
  exact hwf.update_loc (Val.update_isLLBC hisLLBC hv_llbc hupd)

section ReorgEndSharedLoan

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]

theorem locCells_endSharedLoan {addrof : Loan → PL.Addr}
    {loc : RtLoc} {v_loc v_loc' v₀ v : Val}
    {vh : ValHole} {ℓ : Loan}
    (hlook : v_loc.lookup vh = some (.loanShr ℓ v₀))
    (hupd : v_loc.update vh v = some v_loc')
    (hsize : v.sizeof = v₀.sizeof := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    locCells addrof loc v_loc ∗ valCells addrof (addrof ℓ) v ⊢@{IProp GF}
      locCells addrof loc v_loc' := by
  unfold locCells
  have hsize_loan : v.sizeof = (Val.loanShr ℓ v₀).sizeof := hsize
  have hsz' : v_loc'.sizeof = v_loc.sizeof := Val.update_sizeof_eq hlook hupd hsize_loan
  rw [hsz']
  iintro ⟨⟨Hsz, Hc⟩, Hv⟩
  icases valCellsOpt_lookup_acc vh hlook hnotShr $$ Hc with ⟨Hloan, Hclose⟩
  icases valCellsOpt_loanShr_to_val $$ [Hloan Hv] with Hv_opt
  · iframe Hloan Hv
  iframe Hsz
  iapply Hclose $$ %v %v_loc' [] Hv_opt
  ipureintro; exact ⟨hsize_loan, hupd⟩

/-- Basic update (`==∗`) on `LLBCInvBody` for `Reorg-End-SharedLoan`,
    reabsorbing full detached shared ownership `ℓ ↦shr v` (`q = 1`) into `(loc, vh)`. -/
theorem reorg_endSharedLoan_body
    {loc : RtLoc} {v_loc v_loc' v : Val}
    {vh : ValHole} {ℓ : Loan}
    (hlook : v_loc.lookup vh = some (.loanShr ℓ v))
    (hupd : v_loc.update vh v = some v_loc')
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInvBody -∗ (loc ↦llbc v_loc) -∗ (ℓ ↦shr v) ==∗
      LLBCInvBody ∗ (loc ↦llbc v_loc') := by
  unfold LLBCInvBody pointsToLoc shrLoanTok
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hpt_loc ⟨%a_tok, #Htok, Hshr⟩
  icases ghost_map_lookup $$ Hloc Hpt_loc with %hget_loc
  icases ownAddrMap_lookup hwf.addr_sound $$ Haddr Htok with ⟨%ha_eq, Haddr⟩
  subst ha_eq
  icases shrValCells_to_valCells hwf.addr_sound $$ Haddr Hshr with ⟨Haddr, Hv_cells⟩
  imod ghost_map_update v_loc' $$ Hloc Hpt_loc with ⟨Hloc', Hpt_loc'⟩
  imodintro
  iframe Hpt_loc'
  iexists (Ω.set loc v_loc'), m_addr, addrof
  iframe Haddr
  isplit
  · ipureintro
    exact hwf.endSharedLoan hget_loc hlook hupd
  · isplitl [Hloc']
    · dsimp only [RtStateLLBC.set]; iexact Hloc'
    · icases ownStateCells_insert_acc hget_loc $$ Hcells with ⟨Hc, Hclose⟩
      iapply Hclose $$ %v_loc'
      iapply locCells_endSharedLoan hlook hupd rfl hnotShr
      iframe Hc Hv_cells

/-- Ghost update (`={E}=∗`) under `LLBCInv` for `Reorg-End-SharedLoan`,
    consuming `(loc ↦llbc v_loc)` and `(ℓ ↦shr v)` (`q = 1`) to restore `(loc ↦llbc v_loc')`. -/
theorem reorg_endSharedLoan {E : CoPset} (hsub : ↑llbcN ⊆ E)
    {loc : RtLoc} {v_loc v_loc' v : Val}
    {vh : ValHole} {ℓ : Loan}
    (hlook : v_loc.lookup vh = some (.loanShr ℓ v))
    (hupd : v_loc.update vh v = some v_loc')
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInv -∗ (loc ↦llbc v_loc) -∗ (ℓ ↦shr v) ={E}=∗
      (loc ↦llbc v_loc') :=
  llbcInv_open₂ hsub (reorg_endSharedLoan_body hlook hupd hnotShr)

end ReorgEndSharedLoan

/-! ## Section 6: Rule 4 — `Reorg-Activate-Reserved` (`reorg_activateReserved`, `reorg_activateReserved_same`) -/

theorem LLBCInvWF.activateReserved {Ω : RtStateLLBC}
    {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (hwf : LLBCInvWF Ω m_addr addrof)
    {loc_loan loc_bor : RtLoc} {v_loan v_bor v_loan' v_bor' v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hget_loan : Ω loc_loan = some v_loan)
    (hget_bor : Ω loc_bor = some v_bor)
    (hlook_loan : v_loan.lookup vh_loan = some (.loanShr ℓ v))
    (hupd_loan : v_loan.update vh_loan (.loanMut ℓ τ) = some v_loan')
    (hupd_bor : v_bor.update vh_bor (.borrowMut ℓ v) = some v_bor') :
    LLBCInvWF ((Ω.set loc_bor v_bor').set loc_loan v_loan') m_addr addrof := by
  have hisLLBC_loan := hwf.loc_isLLBC loc_loan v_loan hget_loan
  have hisLLBC_bor := hwf.loc_isLLBC loc_bor v_bor hget_bor
  have hv_llbc : v.isLLBC = Bool.true := by
    simpa [Val.isLLBC] using Val.lookup_isLLBC hisLLBC_loan hlook_loan
  exact hwf.update_loc₂
    (Val.update_isLLBC (w := .borrowMut ℓ v) hisLLBC_bor hv_llbc hupd_bor)
    (Val.update_isLLBC hisLLBC_loan rfl hupd_loan)

theorem LLBCInvWF.activateReserved_same {Ω : RtStateLLBC}
    {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (hwf : LLBCInvWF Ω m_addr addrof)
    {loc : RtLoc} {v_loc v₁ v_loc' v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hget : Ω loc = some v_loc)
    (hlook_loan : v_loc.lookup vh_loan = some (.loanShr ℓ v))
    (hupd₁ : v_loc.update vh_bor (.borrowMut ℓ v) = some v₁)
    (hupd₂ : v₁.update vh_loan (.loanMut ℓ τ) = some v_loc') :
    LLBCInvWF (Ω.set loc v_loc') m_addr addrof := by
  have hisLLBC := hwf.loc_isLLBC loc v_loc hget
  have hv_llbc : v.isLLBC = Bool.true := by
    simpa [Val.isLLBC] using Val.lookup_isLLBC hisLLBC hlook_loan
  have hisLLBC₁ : v₁.isLLBC = Bool.true := Val.update_isLLBC (w := .borrowMut ℓ v) hisLLBC hv_llbc hupd₁
  exact hwf.update_loc (Val.update_isLLBC hisLLBC₁ rfl hupd₂)

section ReorgActivateReserved

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]

theorem locCells_activateReserved {addrof : Loan → PL.Addr}
    {loc_loan loc_bor : RtLoc} {v_loan v_bor v_loan' v_bor' v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hlook_loan : v_loan.lookup vh_loan = some (.loanShr ℓ v))
    (hlook_bor : v_bor.lookup vh_bor = some (.borrowRes ℓ))
    (hupd_loan : v_loan.update vh_loan (.loanMut ℓ τ) = some v_loan')
    (hupd_bor : v_bor.update vh_bor (.borrowMut ℓ v) = some v_bor')
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    locCells addrof loc_bor v_bor ∗ locCells addrof loc_loan v_loan ∗
      valCells addrof (addrof ℓ) v ⊢@{IProp GF}
      locCells addrof loc_bor v_bor' ∗ locCells addrof loc_loan v_loan' := by
  unfold locCells
  have hsize_loan : (Val.loanMut ℓ τ).sizeof = (Val.loanShr ℓ v).sizeof := by
    simp [Val.sizeof, hsize]
  have hsz_b' : v_bor'.sizeof = v_bor.sizeof := Val.update_sizeof_eq hlook_bor hupd_bor rfl
  have hsz_l' : v_loan'.sizeof = v_loan.sizeof := Val.update_sizeof_eq hlook_loan hupd_loan hsize_loan
  rw [hsz_b', hsz_l']
  iintro ⟨⟨Hsz_b, Hc_b⟩, ⟨Hsz_l, Hc_l⟩, Hv⟩
  icases valCellsOpt_lookup_acc vh_loan hlook_loan hnotShr_loan $$ Hc_l with ⟨Hloan, Hclose_l⟩
  icases valCellsOpt_loanShr_to_loanMut (τ := τ) $$ Hloan with HloanMut
  icases valCellsOpt_lookup_acc vh_bor hlook_bor hnotShr_bor $$ Hc_b with ⟨Hbor, Hclose_b⟩
  icases valCellsOpt_borrowRes_to_borrowMut $$ [Hbor Hv] with HborMut
  · iframe Hbor Hv
  iframe Hsz_b Hsz_l
  isplitl [Hclose_b HborMut]
  · iapply Hclose_b $$ %(.borrowMut ℓ v) %v_bor' [] HborMut
    ipureintro; exact ⟨rfl, hupd_bor⟩
  · iapply Hclose_l $$ %(.loanMut ℓ τ) %v_loan' [] HloanMut
    ipureintro; exact ⟨hsize_loan, hupd_loan⟩

theorem locCells_activateReserved_same {addrof : Loan → PL.Addr}
    {loc : RtLoc} {v_loc v₁ v_loc' v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hdisj : vh_loan.Disjoint vh_bor)
    (hlook_loan : v_loc.lookup vh_loan = some (.loanShr ℓ v))
    (hlook_bor : v_loc.lookup vh_bor = some (.borrowRes ℓ))
    (hupd₁ : v_loc.update vh_bor (.borrowMut ℓ v) = some v₁)
    (hupd₂ : v₁.update vh_loan (.loanMut ℓ τ) = some v_loc')
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    locCells addrof loc v_loc ∗ valCells addrof (addrof ℓ) v ⊢@{IProp GF}
      locCells addrof loc v_loc' := by
  unfold locCells
  have hsize_loan : (Val.loanMut ℓ τ).sizeof = (Val.loanShr ℓ v).sizeof := by
    simp [Val.sizeof, hsize]
  obtain ⟨v_mid, hupd_mid₁, _⟩ := v_loc.update_lookup_self vh_loan hlook_loan (.loanMut ℓ τ)
  have hlook_bor_mid : v_mid.lookup vh_bor = some (.borrowRes ℓ) := by
    rw [Val.lookup_of_update_disjoint hdisj hupd_mid₁, hlook_bor]
  obtain ⟨v_loc'', hupd_mid₂, hupd_mid₂'⟩ := Val.update_comm_of_disjoint hdisj hupd_mid₁ hupd₁
  have heq : v_loc'' = v_loc' := Option.some.inj (hupd_mid₂'.symm.trans hupd₂)
  subst heq
  have hsz_mid : v_mid.sizeof = v_loc.sizeof := Val.update_sizeof_eq hlook_loan hupd_mid₁ hsize_loan
  have hsz_final : v_loc''.sizeof = v_loc.sizeof :=
    (Val.update_sizeof_eq hlook_bor_mid hupd_mid₂ rfl).trans hsz_mid
  rw [hsz_final]
  iintro ⟨⟨Hsz, Hc⟩, Hv⟩
  icases valCellsOpt_lookup_acc vh_loan hlook_loan hnotShr_loan $$ Hc with ⟨Hloan, Hclose₁⟩
  icases valCellsOpt_loanShr_to_loanMut (τ := τ) $$ Hloan with HloanMut
  ihave Hc_mid := Hclose₁ $$ %(.loanMut ℓ τ) %v_mid [] HloanMut
  · ipureintro; exact ⟨hsize_loan, hupd_mid₁⟩
  icases valCellsOpt_lookup_acc vh_bor hlook_bor_mid hnotShr_bor $$ Hc_mid with ⟨Hbor, Hclose₂⟩
  icases valCellsOpt_borrowRes_to_borrowMut $$ [Hbor Hv] with HborMut
  · iframe Hbor Hv
  iframe Hsz
  iapply Hclose₂ $$ %(.borrowMut ℓ v) %v_loc'' [] HborMut
  ipureintro; exact ⟨rfl, hupd_mid₂⟩

/-- Basic update (`==∗`) on `LLBCInvBody` for `Reorg-Activate-Reserved` across two locations,
    plugging full detached shared ownership `ℓ ↦shr v` (`q = 1`) into `.borrowMut ℓ v`. -/
theorem reorg_activateReserved_body
    {loc_loan loc_bor : RtLoc} {v_loan v_bor v_loan' v_bor' v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hlook_loan : v_loan.lookup vh_loan = some (.loanShr ℓ v))
    (hlook_bor : v_bor.lookup vh_bor = some (.borrowRes ℓ))
    (hupd_loan : v_loan.update vh_loan (.loanMut ℓ τ) = some v_loan')
    (hupd_bor : v_bor.update vh_bor (.borrowMut ℓ v) = some v_bor')
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInvBody -∗ (loc_loan ↦llbc v_loan) -∗ (loc_bor ↦llbc v_bor) -∗ (ℓ ↦shr v) ==∗
      LLBCInvBody ∗ (loc_loan ↦llbc v_loan') ∗ (loc_bor ↦llbc v_bor') := by
  unfold LLBCInvBody pointsToLoc shrLoanTok
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hpt_loan Hpt_bor ⟨%a_tok, #Htok, Hshr⟩
  icases ghost_map_elem_ne $$ Hpt_loan Hpt_bor with %hne
  icases ghost_map_lookup $$ Hloc Hpt_loan with %hget_loan
  icases ghost_map_lookup $$ Hloc Hpt_bor with %hget_bor
  icases ownAddrMap_lookup hwf.addr_sound $$ Haddr Htok with ⟨%ha_eq, Haddr⟩
  subst ha_eq
  icases shrValCells_to_valCells hwf.addr_sound $$ Haddr Hshr with ⟨Haddr, Hv_cells⟩
  imod ghost_map_update v_bor' $$ Hloc Hpt_bor with ⟨Hloc₁, Hpt_bor'⟩
  imod ghost_map_update v_loan' $$ Hloc₁ Hpt_loan with ⟨Hloc₂, Hpt_loan'⟩
  imodintro
  iframe Hpt_loan' Hpt_bor'
  iexists ((Ω.set loc_bor v_bor').set loc_loan v_loan'), m_addr, addrof
  iframe Haddr
  isplit
  · ipureintro
    exact hwf.activateReserved hget_loan hget_bor hlook_loan hupd_loan hupd_bor
  · isplitl [Hloc₂]
    · dsimp only [RtStateLLBC.set]; iexact Hloc₂
    · icases ownStateCells_insert_acc₂ hne.symm hget_bor hget_loan $$ Hcells
        with ⟨Hc_bor, Hc_loan, Hclose⟩
      icases locCells_activateReserved hlook_loan hlook_bor hupd_loan hupd_bor
        hsize hnotShr_loan hnotShr_bor $$ [Hc_bor Hc_loan Hv_cells] with ⟨Hc_bor', Hc_loan'⟩
      · iframe Hc_bor Hc_loan Hv_cells
      iapply Hclose $$ %v_bor' %v_loan' Hc_bor' Hc_loan'

/-- Ghost update (`={E}=∗`) under `LLBCInv` for `Reorg-Activate-Reserved` across two locations. -/
theorem reorg_activateReserved {E : CoPset} (hsub : ↑llbcN ⊆ E)
    {loc_loan loc_bor : RtLoc} {v_loan v_bor v_loan' v_bor' v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hlook_loan : v_loan.lookup vh_loan = some (.loanShr ℓ v))
    (hlook_bor : v_bor.lookup vh_bor = some (.borrowRes ℓ))
    (hupd_loan : v_loan.update vh_loan (.loanMut ℓ τ) = some v_loan')
    (hupd_bor : v_bor.update vh_bor (.borrowMut ℓ v) = some v_bor')
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInv -∗ (loc_loan ↦llbc v_loan) -∗ (loc_bor ↦llbc v_bor) -∗ (ℓ ↦shr v) ={E}=∗
      (loc_loan ↦llbc v_loan') ∗ (loc_bor ↦llbc v_bor') :=
  llbcInv_open₃ hsub
    (reorg_activateReserved_body hlook_loan hlook_bor hupd_loan hupd_bor
      hsize hnotShr_loan hnotShr_bor)

/-- Basic update (`==∗`) on `LLBCInvBody` for single-location `Reorg-Activate-Reserved`. -/
theorem reorg_activateReserved_same_body
    {loc : RtLoc} {v_loc v₁ v_loc' v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hdisj : vh_loan.Disjoint vh_bor)
    (hlook_loan : v_loc.lookup vh_loan = some (.loanShr ℓ v))
    (hlook_bor : v_loc.lookup vh_bor = some (.borrowRes ℓ))
    (hupd₁ : v_loc.update vh_bor (.borrowMut ℓ v) = some v₁)
    (hupd₂ : v₁.update vh_loan (.loanMut ℓ τ) = some v_loc')
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInvBody -∗ (loc ↦llbc v_loc) -∗ (ℓ ↦shr v) ==∗
      LLBCInvBody ∗ (loc ↦llbc v_loc') := by
  unfold LLBCInvBody pointsToLoc shrLoanTok
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hpt ⟨%a_tok, #Htok, Hshr⟩
  icases ghost_map_lookup $$ Hloc Hpt with %hget
  icases ownAddrMap_lookup hwf.addr_sound $$ Haddr Htok with ⟨%ha_eq, Haddr⟩
  subst ha_eq
  icases shrValCells_to_valCells hwf.addr_sound $$ Haddr Hshr with ⟨Haddr, Hv_cells⟩
  imod ghost_map_update v_loc' $$ Hloc Hpt with ⟨Hloc', Hpt'⟩
  imodintro
  iframe Hpt'
  iexists (Ω.set loc v_loc'), m_addr, addrof
  iframe Haddr
  isplit
  · ipureintro
    exact hwf.activateReserved_same hget hlook_loan hupd₁ hupd₂
  · isplitl [Hloc']
    · dsimp only [RtStateLLBC.set]; iexact Hloc'
    · icases ownStateCells_insert_acc hget $$ Hcells with ⟨Hc, Hclose⟩
      iapply Hclose $$ %v_loc'
      iapply locCells_activateReserved_same hdisj hlook_loan hlook_bor hupd₁ hupd₂
        hsize hnotShr_loan hnotShr_bor
      iframe Hc Hv_cells

/-- Ghost update (`={E}=∗`) under `LLBCInv` for single-location `Reorg-Activate-Reserved`. -/
theorem reorg_activateReserved_same {E : CoPset} (hsub : ↑llbcN ⊆ E)
    {loc : RtLoc} {v_loc v₁ v_loc' v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hdisj : vh_loan.Disjoint vh_bor)
    (hlook_loan : v_loc.lookup vh_loan = some (.loanShr ℓ v))
    (hlook_bor : v_loc.lookup vh_bor = some (.borrowRes ℓ))
    (hupd₁ : v_loc.update vh_bor (.borrowMut ℓ v) = some v₁)
    (hupd₂ : v₁.update vh_loan (.loanMut ℓ τ) = some v_loc')
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInv -∗ (loc ↦llbc v_loc) -∗ (ℓ ↦shr v) ={E}=∗
      (loc ↦llbc v_loc') :=
  llbcInv_open₂ hsub
    (reorg_activateReserved_same_body hdisj hlook_loan hlook_bor hupd₁ hupd₂
      hsize hnotShr_loan hnotShr_bor)

end ReorgActivateReserved

/-! ## Section 7: Shared Loan Creation & 0-Cell In-Loan Updates -/

section SharedLoanUpdates

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]

/-- Look up `HasHoleAddr loc v_loc vh a` against `ownAddrMap m_addr` to obtain `valHoleAddr? = some a`. -/
theorem ownAddrMap_hasHoleAddr_valHoleAddr? {m_addr : LoanMapF PL.Addr} {addrof : Loan → PL.Addr}
    (haddr : ∀ ℓ a, Iris.Std.PartialMap.get? (M := LoanMapF) m_addr ℓ = some a → addrof ℓ = a)
    {loc : RtLoc} {v_loc : Val} {vh : ValHole} {a : PL.Addr} :
    ⊢@{IProp GF} ownAddrMap m_addr -∗ HasHoleAddr loc v_loc vh a -∗
      ⌜valHoleAddr? addrof v_loc loc.toAddr? vh = some a⌝ := by
  unfold ownAddrMap
  iintro ⟨Hauth, _⟩ #Hha
  iapply hasHoleAddr_valHoleAddr? haddr $$ Hauth Hha

/-- Basic update (`==∗`) on `LLBCInvBody` creating a fresh detached shared loan `.loanShr ℓ_fresh v`
    at `(loc, vh)` and returning `(loc ↦llbc v_loc') ∗ (ℓ_fresh ↦addr a) ∗ (ℓ_fresh ↦shr v)`. -/
theorem llbcInvBody_create_shr_loan
    {loc : RtLoc} {v_loc v : Val} {vh : ValHole} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some v)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInvBody -∗ HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc v_loc) ==∗
      LLBCInvBody ∗
      (∃ ℓ_fresh v_loc',
        ⌜v_loc.update vh (.loanShr ℓ_fresh v) = some v_loc'⌝ ∗
        (loc ↦llbc v_loc') ∗
        (ℓ_fresh ↦addr a) ∗
        (ℓ_fresh ↦shr v)) := by
  unfold LLBCInvBody pointsToLoc
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ #Hha Hpt
  icases ghost_map_lookup $$ Hloc Hpt with %hget
  let ℓ := freshLoan Ω m_addr
  let addrof' : Loan → PL.Addr := fun ℓ' => if ℓ' = ℓ then a else addrof ℓ'
  have hwf_a' : ∀ ℓ' a', Iris.Std.PartialMap.get? (M := LoanMapF) m_addr ℓ' = some a' → addrof' ℓ' = a' := by
    intro ℓ' a' hget_a'
    have hne_ℓ : ℓ' ≠ ℓ := by
      rintro rfl; rw [freshLoan_addr_none Ω m_addr] at hget_a'; cases hget_a'
    simp only [addrof', hne_ℓ, ↓reduceIte]
    exact hwf.addr_sound ℓ' a' hget_a'
  have hcongr : ∀ loc₀ v₀ ℓ', Ω loc₀ = some v₀ → v₀.containsLoan ℓ' = Bool.true → addrof ℓ' = addrof' ℓ' := by
    intro loc₀ v₀ ℓ' hget₀ hcon
    have hne_ℓ : ℓ' ≠ ℓ := by
      rintro rfl; rw [freshLoan_containsLoan_false Ω m_addr hget₀] at hcon; cases hcon
    simp [addrof', hne_ℓ]
  ihave Hcells' := ownStateCells_congr_addrof hcongr $$ Hcells
  icases ownAddrMap_hasHoleAddr_valHoleAddr? hwf_a' $$ Haddr Hha with %hvh
  obtain ⟨v_loc', hupd, _⟩ := Val.update_lookup_self v_loc vh hlook (.loanShr ℓ v)
  have hsz_loc' : v_loc'.sizeof = v_loc.sizeof := Val.update_sizeof_eq hlook hupd rfl
  have hisLLBC_loc := hwf.loc_isLLBC loc v_loc hget
  have hisLLBC_v : v.isLLBC = Bool.true := Val.lookup_isLLBC hisLLBC_loc hlook
  have hisLLBC_loc' : v_loc'.isLLBC = Bool.true :=
    Val.update_isLLBC (w := .loanShr ℓ v) hisLLBC_loc hisLLBC_v hupd
  have hcells_acc := ownStateCells_insert_acc (GF := GF) (addrof := addrof') hget
  unfold locCells at hcells_acc
  icases hcells_acc $$ Hcells' with ⟨⟨Hsz, Hv_root⟩, Hclose_s⟩
  have hv_acc := valCellsOpt_lookup_acc (GF := GF) (addrof := addrof') (a_root := loc.toAddr?) vh hlook hnotShr
  simp only [hvh, valCellsOpt_some] at hv_acc
  icases hv_acc $$ Hv_root with ⟨Hv, Hclose_v⟩
  have ha_eq : addrof' ℓ = a := by simp [addrof']
  have hpin_lem := ownAddrMap_pin (GF := GF) hwf_a' ℓ
  rw [ha_eq] at hpin_lem
  imod hpin_lem $$ Haddr with ⟨%m_addr₁, %hpin, Haddr₁, #Htok⟩
  imod valCells_to_shrValCells hpin.1 $$ Haddr₁ Hv with ⟨%m_addr₂, %haddr₂, Haddr₂, Hshr⟩
  imod ghost_map_update v_loc' $$ Hloc Hpt with ⟨Hloc', Hpt'⟩
  imodintro
  isplitr [Hpt' Hshr]
  · iexists (Ω.set loc v_loc'), m_addr₂, addrof'
    have hwf_loc' : LLBCInvWF (Ω.set loc v_loc') m_addr₂ addrof' :=
      ⟨(LLBCInvWF.mk hwf.loc_isLLBC haddr₂ |>.update_loc hisLLBC_loc').loc_isLLBC, haddr₂⟩
    iframe Haddr₂
    isplit; · ipureintro; exact hwf_loc'
    isplitl [Hloc']
    · dsimp only [RtStateLLBC.set]; iexact Hloc'
    · iapply Hclose_s $$ %v_loc'
      rw [hsz_loc']
      iframe Hsz
      iapply Hclose_v $$ %(.loanShr ℓ v) %v_loc' []
      · ipureintro; exact ⟨rfl, hupd⟩
      · dsimp only [valCellsOpt, valCells]; ipureintro; exact ha_eq
  · iexists ℓ, v_loc'
    iframe Hpt' Htok
    isplit; · ipureintro; exact hupd
    unfold shrLoanTok
    iexists a; iframe Htok Hshr

/-- Ghost update (`={E}=∗`) under `LLBCInv` creating a fresh detached shared loan `.loanShr ℓ_fresh v`
    at `(loc, vh)` and returning `(loc ↦llbc v_loc') ∗ (ℓ_fresh ↦addr a) ∗ (ℓ_fresh ↦shr v)`. -/
theorem llbcInv_create_shr_loan {E : CoPset} (hsub : ↑llbcN ⊆ E)
    {loc : RtLoc} {v_loc v : Val} {vh : ValHole} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some v)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCInv -∗ HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc v_loc) ={E}=∗
      ∃ ℓ_fresh v_loc',
        ⌜v_loc.update vh (.loanShr ℓ_fresh v) = some v_loc'⌝ ∗
        (loc ↦llbc v_loc') ∗
        (ℓ_fresh ↦addr a) ∗
        (ℓ_fresh ↦shr v) :=
  llbcInv_open₂ hsub (llbcInvBody_create_shr_loan hlook hnotShr)

/-- 0-cell basic update (`==∗`) on `LLBCInvBody` updating `.loanShr ℓ v` to `.loanShr ℓ v'`
    at ANY hole `vh` (even nested inside shared loans!) when `v'.isLLBC = Bool.true` and `v'.sizeof = v.sizeof`. -/
theorem llbcInvBody_update_inside_loanShr
    {loc : RtLoc} {v_loc v_loc' v v' : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v_loc.lookup vh = some (.loanShr ℓ v))
    (hupd : v_loc.update vh (.loanShr ℓ v') = some v_loc')
    (hisLLBC : v'.isLLBC = Bool.true)
    (hsize : v'.sizeof = v.sizeof := by rfl) :
    ⊢@{IProp GF} LLBCInvBody -∗ (loc ↦llbc v_loc) ==∗
      LLBCInvBody ∗ (loc ↦llbc v_loc') := by
  unfold LLBCInvBody pointsToLoc
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hpt
  icases ghost_map_lookup $$ Hloc Hpt with %hget
  have hisLLBC_loc := hwf.loc_isLLBC loc v_loc hget
  have hisLLBC_loc' : v_loc'.isLLBC = Bool.true :=
    Val.update_isLLBC (w := .loanShr ℓ v') hisLLBC_loc hisLLBC hupd
  have hsz_loc' : v_loc'.sizeof = v_loc.sizeof :=
    Val.update_sizeof_eq hlook hupd (by simp [Val.sizeof, hsize])
  imod ghost_map_update v_loc' $$ Hloc Hpt with ⟨Hloc', Hpt'⟩
  imodintro
  iframe Hpt'
  iexists (Ω.set loc v_loc'), m_addr, addrof
  iframe Haddr
  isplit; · ipureintro; exact hwf.update_loc hisLLBC_loc'
  isplitl [Hloc']
  · dsimp only [RtStateLLBC.set]; iexact Hloc'
  · have hacc := ownStateCells_insert_acc (GF := GF) (addrof := addrof) hget
    unfold locCells at hacc
    icases hacc $$ Hcells with ⟨⟨Hsz, Hc⟩, Hclose⟩
    iapply Hclose $$ %v_loc'
    rw [hsz_loc']
    iframe Hsz
    iapply valCellsOpt_update_loanShr hlook hupd hsize $$ Hc

/-- 0-cell ghost update (`={E}=∗`) under `LLBCInv` updating `.loanShr ℓ v` to `.loanShr ℓ v'`
    at ANY hole `vh` when `v'.isLLBC = Bool.true` and `v'.sizeof = v.sizeof`. -/
theorem llbcInv_update_inside_loanShr {E : CoPset} (hsub : ↑llbcN ⊆ E)
    {loc : RtLoc} {v_loc v_loc' v v' : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v_loc.lookup vh = some (.loanShr ℓ v))
    (hupd : v_loc.update vh (.loanShr ℓ v') = some v_loc')
    (hisLLBC : v'.isLLBC = Bool.true)
    (hsize : v'.sizeof = v.sizeof := by rfl) :
    ⊢@{IProp GF} LLBCInv -∗ (loc ↦llbc v_loc) ={E}=∗ (loc ↦llbc v_loc') :=
  llbcInv_open hsub (llbcInvBody_update_inside_loanShr hlook hupd hisLLBC hsize)

/-- 0-cell ghost update (`={E}=∗`) under `LLBCInv` updating any sub-value `u` to `w`
    strictly inside a shared loan (`vh.insideSharedValue = Bool.true`) when `w.isLLBC = Bool.true`
    and `w.sizeof = u.sizeof`. -/
theorem llbcInv_update_inside_sharedValue {E : CoPset} (hsub : ↑llbcN ⊆ E)
    {loc : RtLoc} {v_loc v_loc' u w : Val} {vh : ValHole}
    (hlook : v_loc.lookup vh = some u)
    (hupd : v_loc.update vh w = some v_loc')
    (hisLLBC : w.isLLBC = Bool.true)
    (hsize : w.sizeof = u.sizeof := by rfl)
    (hinShr : vh.insideSharedValue = Bool.true := by rfl) :
    ⊢@{IProp GF} LLBCInv -∗ (loc ↦llbc v_loc) ={E}=∗ (loc ↦llbc v_loc') := by
  refine llbcInv_open hsub ?_
  unfold LLBCInvBody pointsToLoc
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hpt
  icases ghost_map_lookup $$ Hloc Hpt with %hget
  have hisLLBC_loc' : v_loc'.isLLBC = Bool.true :=
    Val.update_isLLBC (hwf.loc_isLLBC loc v_loc hget) hisLLBC hupd
  have hsz_loc' : v_loc'.sizeof = v_loc.sizeof := Val.update_sizeof_eq hlook hupd hsize
  imod ghost_map_update v_loc' $$ Hloc Hpt with ⟨Hloc', Hpt'⟩
  imodintro; iframe Hpt'
  iexists (Ω.set loc v_loc'), m_addr, addrof
  iframe Haddr
  isplit; · ipureintro; exact hwf.update_loc hisLLBC_loc'
  isplitl [Hloc']
  · dsimp only [RtStateLLBC.set]; iexact Hloc'
  · have hacc := ownStateCells_insert_acc (GF := GF) (addrof := addrof) hget
    unfold locCells at hacc
    icases hacc $$ Hcells with ⟨⟨Hsz, Hc⟩, Hclose⟩
    iapply Hclose $$ %v_loc'
    rw [hsz_loc']; iframe Hsz
    iapply valCellsOpt_update_insideSharedValue hlook hupd hsize hinShr $$ Hc

end SharedLoanUpdates

end LeanDev.LLBC.Iris
