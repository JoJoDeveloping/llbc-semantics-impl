/-
  State Reorganizations as Thread-Local Ghost Updates (`LUpd γt E`) in `LLBC.Iris`
  (`LeanDev/LLBC/Iris/Reorg.lean`).

  Proves that all four `LLBC` reorganization rules (`Reorg-End-MutBorrow`,
  `Reorg-End-SharedReservedBorrow`, `Reorg-End-SharedLoan`, and `Reorg-Activate-Reserved`)
  are thread-local ghost updates under `LLBCThread γt` (`LUpd γt E`) over per-thread
  `loc ↦llbc[γt]{dq} v`, `ℓ ↦mut[γt] v`, and `ℓ ↦shr[γt]{q} u`, with zero `addrof` maps
  and zero global `LLBCInv`.

  Mask discipline:
  - Rules not invoking `unshareValCells` (`Reorg-End-MutBorrow`, `Reorg-End-SharedReservedBorrow`,
    `Reorg-Activate-Reserved` with `ℓ ↦mut[γt] v` or `ShareRel v v`, shared-loan creation,
    and in-loan updates) hold as basic updates (`==∗`) / `LUpd γt E` for ANY mask `E`.
  - Rules reclaiming general shared loans (`ℓ ↦shr[γt] u_shr`) via `unshareValCells`
    require `↑syncN ⊆ E`.
-/
import LeanDev.LLBC.Iris.GhostState

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic

namespace LeanDev.LLBC.Val

/-- Decidable structural check that an `LLBC.Val` contains no `UnsafeCell`, `Adt`, or `HLPL`
    constructors (`loc`/`ptr`), so `ShareRel v v` and `v.isLLBC = true` hold simultaneously. -/
def isUnsharedVal : Val → Bool
  | .lit _ | .bot _ | .rawPtr _ _ | .borrowShr _ | .borrowRes _ | .loanMut _ _ => Bool.true
  | .loanShr _ v => v.isLLBC
  | .borrowMut _ v | .left v _ | .right v _ => v.isUnsharedVal
  | .pair v₀ v₁ => v₀.isUnsharedVal && v₁.isUnsharedVal
  | .loc _ _ | .ptr _ | .unsafeCell _ _ _ | .unsafeCellShr _ _ _
  | .adt _ _ _ _ | .adtShr _ _ _ => Bool.false

end LeanDev.LLBC.Val

namespace LeanDev.LLBC.Iris

local instance instInvGS_reorg {hlc : HasLC} {GF : BundledGFunctors}
    [inst : PL.Iris.PLGS hlc GF] : InvGS_gen hlc GF := inst.invGS

local instance instGhostMapG_reorg {hlc : HasLC} {GF : BundledGFunctors}
    [inst : LLBCBaseGpreS hlc GF] : GhostMapG GF RtLoc LLBC.Val RtStateF := inst.loc_pre

/-! ## Section 1: Thread-Local State Well-Formedness (`RtStateWF`) Helpers -/

/-- Well-formedness predicate carried by `LLBCThread γt`: every bound location holds a pure
    `LLBC` value (`v.isLLBC = true`). -/
abbrev RtStateWF (Ω : RtStateLLBC) : Prop :=
  ∀ loc v, Ω loc = some v → v.isLLBC = Bool.true

theorem RtStateWF.update_loc {Ω : RtStateLLBC} (hwf : RtStateWF Ω)
    {loc : RtLoc} {v_loc' : Val} (hisLLBC : v_loc'.isLLBC = Bool.true) :
    RtStateWF (Ω.set loc v_loc') := by
  intro loc' v' hloc'
  simp only [RtStateLLBC.set_apply] at hloc'
  by_cases h : loc' = loc
  · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hloc'
    subst hloc'; exact hisLLBC
  · simp only [beq_false_of_ne h] at hloc'
    exact hwf loc' v' hloc'

theorem RtStateWF.update_loc₂ {Ω : RtStateLLBC} (hwf : RtStateWF Ω)
    {loc₁ loc₂ : RtLoc} {v₁' v₂' : Val}
    (hisLLBC₁ : v₁'.isLLBC = Bool.true) (hisLLBC₂ : v₂'.isLLBC = Bool.true) :
    RtStateWF ((Ω.set loc₁ v₁').set loc₂ v₂') :=
  (hwf.update_loc hisLLBC₁).update_loc hisLLBC₂

theorem RtStateWF.endMutBorrow {Ω : RtStateLLBC} (hwf : RtStateWF Ω)
    {loc_loan loc_bor : RtLoc} {v_loan v_bor v_loan' v_bor' v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ_bor : Ty}
    (hget_loan : Ω loc_loan = some v_loan)
    (hget_bor : Ω loc_bor = some v_bor)
    (hlook_bor : v_bor.lookup vh_bor = some (.borrowMut ℓ v))
    (hupd_loan : v_loan.update vh_loan v = some v_loan')
    (hupd_bor : v_bor.update vh_bor (.bot τ_bor) = some v_bor') :
    RtStateWF ((Ω.set loc_bor v_bor').set loc_loan v_loan') := by
  have hisLLBC_loan := hwf loc_loan v_loan hget_loan
  have hisLLBC_bor := hwf loc_bor v_bor hget_bor
  have hv_llbc : v.isLLBC = Bool.true := by
    simpa [Val.isLLBC] using Val.lookup_isLLBC hisLLBC_bor hlook_bor
  exact hwf.update_loc₂
    (Val.update_isLLBC hisLLBC_bor rfl hupd_bor)
    (Val.update_isLLBC hisLLBC_loan hv_llbc hupd_loan)

theorem RtStateWF.endMutBorrow_same {Ω : RtStateLLBC} (hwf : RtStateWF Ω)
    {loc : RtLoc} {v_loc v₁ v_loc' v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ_bor : Ty}
    (hget : Ω loc = some v_loc)
    (hlook_bor : v_loc.lookup vh_bor = some (.borrowMut ℓ v))
    (hupd₁ : v_loc.update vh_bor (.bot τ_bor) = some v₁)
    (hupd₂ : v₁.update vh_loan v = some v_loc') :
    RtStateWF (Ω.set loc v_loc') := by
  have hisLLBC := hwf loc v_loc hget
  have hv_llbc : v.isLLBC = Bool.true := by
    simpa [Val.isLLBC] using Val.lookup_isLLBC hisLLBC hlook_bor
  have hisLLBC₁ : v₁.isLLBC = Bool.true := Val.update_isLLBC hisLLBC rfl hupd₁
  exact hwf.update_loc (Val.update_isLLBC hisLLBC₁ hv_llbc hupd₂)

theorem RtStateWF.endSharedReservedBorrow {Ω : RtStateLLBC} (hwf : RtStateWF Ω)
    {loc_bor : RtLoc} {v_bor v_bor' : Val}
    {vh_bor : ValHole} {τ_bor : Ty}
    (hget_bor : Ω loc_bor = some v_bor)
    (hupd_bor : v_bor.update vh_bor (.bot τ_bor) = some v_bor') :
    RtStateWF (Ω.set loc_bor v_bor') :=
  hwf.update_loc (Val.update_isLLBC (hwf loc_bor v_bor hget_bor) rfl hupd_bor)

theorem RtStateWF.endSharedLoan {Ω : RtStateLLBC} (hwf : RtStateWF Ω)
    {loc : RtLoc} {v_loc v_loc' v : Val}
    {vh : ValHole} (hget : Ω loc = some v_loc)
    (hv_llbc : v.isLLBC = Bool.true)
    (hupd : v_loc.update vh v = some v_loc') :
    RtStateWF (Ω.set loc v_loc') :=
  hwf.update_loc (Val.update_isLLBC (hwf loc v_loc hget) hv_llbc hupd)

theorem RtStateWF.activateReserved {Ω : RtStateLLBC} (hwf : RtStateWF Ω)
    {loc_loan loc_bor : RtLoc} {v_loan v_bor v_loan' v_bor' v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hget_loan : Ω loc_loan = some v_loan)
    (hget_bor : Ω loc_bor = some v_bor)
    (hv_llbc : v.isLLBC = Bool.true)
    (hupd_loan : v_loan.update vh_loan (.loanMut ℓ τ) = some v_loan')
    (hupd_bor : v_bor.update vh_bor (.borrowMut ℓ v) = some v_bor') :
    RtStateWF ((Ω.set loc_bor v_bor').set loc_loan v_loan') :=
  hwf.update_loc₂
    (Val.update_isLLBC (w := .borrowMut ℓ v) (hwf loc_bor v_bor hget_bor) hv_llbc hupd_bor)
    (Val.update_isLLBC (hwf loc_loan v_loan hget_loan) rfl hupd_loan)

theorem RtStateWF.activateReserved_same {Ω : RtStateLLBC} (hwf : RtStateWF Ω)
    {loc : RtLoc} {v_loc v₁ v_loc' v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hget : Ω loc = some v_loc)
    (hv_llbc : v.isLLBC = Bool.true)
    (hupd₁ : v_loc.update vh_bor (.borrowMut ℓ v) = some v₁)
    (hupd₂ : v₁.update vh_loan (.loanMut ℓ τ) = some v_loc') :
    RtStateWF (Ω.set loc v_loc') := by
  have hisLLBC := hwf loc v_loc hget
  have hisLLBC₁ : v₁.isLLBC = Bool.true :=
    Val.update_isLLBC (w := .borrowMut ℓ v) hisLLBC hv_llbc hupd₁
  exact hwf.update_loc (Val.update_isLLBC hisLLBC₁ rfl hupd₂)

/-! ## Section 2: `LUpd` & `LLBCThread` Update Combinators -/

section LUpdCombinators

variable {hlc : HasLC} {GF : BundledGFunctors} [B : LLBCGS hlc GF]

theorem LUpd_bupd {γt : ThreadId} {E : CoPset} {P Q : IProp GF}
    (Hupd : ⊢@{IProp GF} LLBCThread γt -∗ P ==∗ LLBCThread γt ∗ Q) :
    ⊢@{IProp GF} P -∗ LUpd γt E Q := by
  unfold LUpd
  iintro HP Hth
  imod Hupd $$ Hth HP with ⟨Hth', HQ⟩
  imodintro
  iframe Hth' HQ

theorem LUpd_bupd₂ {γt : ThreadId} {E : CoPset} {P₁ P₂ Q : IProp GF}
    (Hupd : ⊢@{IProp GF} LLBCThread γt -∗ P₁ -∗ P₂ ==∗ LLBCThread γt ∗ Q) :
    ⊢@{IProp GF} P₁ -∗ P₂ -∗ LUpd γt E Q := by
  unfold LUpd
  iintro HP₁ HP₂ Hth
  imod Hupd $$ Hth HP₁ HP₂ with ⟨Hth', HQ⟩
  imodintro
  iframe Hth' HQ

theorem LUpd_bupd₃ {γt : ThreadId} {E : CoPset} {P₁ P₂ P₃ Q : IProp GF}
    (Hupd : ⊢@{IProp GF} LLBCThread γt -∗ P₁ -∗ P₂ -∗ P₃ ==∗ LLBCThread γt ∗ Q) :
    ⊢@{IProp GF} P₁ -∗ P₂ -∗ P₃ -∗ LUpd γt E Q := by
  unfold LUpd
  iintro HP₁ HP₂ HP₃ Hth
  imod Hupd $$ Hth HP₁ HP₂ HP₃ with ⟨Hth', HQ⟩
  imodintro
  iframe Hth' HQ

theorem LUpd_mask_mono {γt : ThreadId} {E₁ E₂ : CoPset} {P : IProp GF} (hsub : E₁ ⊆ E₂) :
    LUpd γt E₁ P ⊢@{IProp GF} LUpd γt E₂ P := by
  unfold LUpd
  iintro Hlup Hth
  imod (BIFUpdate.subset hsub) with Hclose
  imod Hlup $$ Hth with ⟨Hth, HP⟩
  imod Hclose
  imodintro
  iframe Hth HP

theorem pointsToLoc_agree {γt : ThreadId} {loc : RtLoc} {dq₁ dq₂ : DFrac} {v₁ v₂ : Val} :
    ⊢@{IProp GF} (loc ↦llbc[γt]{dq₁} v₁) -∗ (loc ↦llbc[γt]{dq₂} v₂) -∗ ⌜v₁ = v₂⌝ := by
  unfold pointsToLoc
  iintro H1 H2
  iapply ghost_map_elem_agree
  iframe H1 H2

theorem pointsToLoc_ne_LUpd {γt : ThreadId} {E : CoPset} {loc₁ loc₂ : RtLoc} {dq : DFrac}
    {v₁ v₂ : Val} :
    ⊢@{IProp GF} (loc₁ ↦llbc[γt] v₁) -∗ (loc₂ ↦llbc[γt]{dq} v₂) -∗
      LUpd γt E iprop(⌜loc₁ ≠ loc₂⌝ ∗ (loc₁ ↦llbc[γt] v₁) ∗ (loc₂ ↦llbc[γt]{dq} v₂)) := by
  iintro H₁ H₂
  icases pointsToLoc_ne $$ H₁ H₂ with %hne
  iapply LUpd_intro
  iframe H₁ H₂
  ipureintro; exact hne

/-- Generic single-location basic update (`==∗`) on `LLBCThread γt`. -/
theorem llbcThread_update_loc_bupd {γt : ThreadId} {loc : RtLoc} {v_loc v_loc' : Val}
    {P Q : IProp GF}
    (Hwf : v_loc.isLLBC = Bool.true → v_loc'.isLLBC = Bool.true)
    (Hstep : ⊢@{IProp GF} locCells γt loc v_loc -∗ P ==∗ locCells γt loc v_loc' ∗ Q) :
    ⊢@{IProp GF} LLBCThread γt -∗ (loc ↦llbc[γt] v_loc) -∗ P ==∗
      LLBCThread γt ∗ (loc ↦llbc[γt] v_loc') ∗ Q := by
  unfold LLBCThread pointsToLoc
  iintro ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩ Hpt HP
  icases ghost_map_lookup $$ Hloc Hpt with %hget
  icases ownStateCells_insert_acc hget $$ Hcells with ⟨Hc, Hclose⟩
  imod Hstep $$ Hc HP with ⟨Hc', HQ⟩
  imod ghost_map_update v_loc' $$ Hloc Hpt with ⟨Hloc', Hpt'⟩
  imodintro
  iframe Hpt' HQ
  iexists (Ω.set loc v_loc')
  iframe Hna
  isplit; · ipureintro; exact RtStateWF.update_loc hwf (Hwf (hwf loc v_loc hget))
  isplitl [Hloc']
  · dsimp only [RtStateLLBC.set]; iexact Hloc'
  · iapply Hclose $$ %v_loc' Hc'

/-- Generic single-location fancy update (`|={E}=>`) on `LLBCThread γt`. -/
theorem llbcThread_update_loc_fupd {γt : ThreadId} {E : CoPset} {loc : RtLoc} {v_loc : Val}
    {P : IProp GF} {Q : Val → IProp GF}
    (Hstep : v_loc.isLLBC = Bool.true →
      ⊢@{IProp GF} locCells γt loc v_loc -∗ P ={E}=∗
        ∃ v_loc', ⌜v_loc'.isLLBC = Bool.true⌝ ∗ locCells γt loc v_loc' ∗ Q v_loc') :
    ⊢@{IProp GF} LLBCThread γt -∗ (loc ↦llbc[γt] v_loc) -∗ P ={E}=∗
      LLBCThread γt ∗ ∃ v_loc', (loc ↦llbc[γt] v_loc') ∗ Q v_loc' := by
  unfold LLBCThread pointsToLoc
  iintro ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩ Hpt HP
  icases ghost_map_lookup $$ Hloc Hpt with %hget
  icases ownStateCells_insert_acc hget $$ Hcells with ⟨Hc, Hclose⟩
  imod Hstep (hwf loc v_loc hget) $$ Hc HP with ⟨%v_loc', %hisLLBC, Hc', HQ⟩
  imod ghost_map_update v_loc' $$ Hloc Hpt with ⟨Hloc', Hpt'⟩
  imodintro
  isplitr [Hpt' HQ]
  · iexists (Ω.set loc v_loc')
    iframe Hna
    isplit; · ipureintro; exact RtStateWF.update_loc hwf hisLLBC
    isplitl [Hloc']
    · dsimp only [RtStateLLBC.set]; iexact Hloc'
    · iapply Hclose $$ %v_loc' Hc'
  · iexists v_loc'; iframe Hpt' HQ

/-- Generic two-location basic update (`==∗`) on `LLBCThread γt`. -/
theorem llbcThread_update_loc₂_bupd {γt : ThreadId} {loc₁ loc₂ : RtLoc}
    {v₁ v₂ v₁' v₂' : Val} {P Q : IProp GF}
    (Hwf : v₁.isLLBC = Bool.true → v₂.isLLBC = Bool.true →
      v₁'.isLLBC = Bool.true ∧ v₂'.isLLBC = Bool.true)
    (Hstep : ⊢@{IProp GF} locCells γt loc₁ v₁ -∗ locCells γt loc₂ v₂ -∗ P ==∗
      locCells γt loc₁ v₁' ∗ locCells γt loc₂ v₂' ∗ Q) :
    ⊢@{IProp GF} LLBCThread γt -∗ (loc₁ ↦llbc[γt] v₁) -∗ (loc₂ ↦llbc[γt] v₂) -∗ P ==∗
      LLBCThread γt ∗ (loc₁ ↦llbc[γt] v₁') ∗ (loc₂ ↦llbc[γt] v₂') ∗ Q := by
  unfold LLBCThread pointsToLoc
  iintro ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩ Hpt₁ Hpt₂ HP
  icases ghost_map_elem_ne $$ Hpt₁ Hpt₂ with %hne
  icases ghost_map_lookup $$ Hloc Hpt₁ with %hget₁
  icases ghost_map_lookup $$ Hloc Hpt₂ with %hget₂
  icases ownStateCells_insert_acc₂ hne hget₁ hget₂ $$ Hcells with ⟨Hc₁, Hc₂, Hclose⟩
  imod Hstep $$ Hc₁ Hc₂ HP with ⟨Hc₁', Hc₂', HQ⟩
  imod ghost_map_update v₁' $$ Hloc Hpt₁ with ⟨Hloc₁, Hpt₁'⟩
  imod ghost_map_update v₂' $$ Hloc₁ Hpt₂ with ⟨Hloc₂, Hpt₂'⟩
  imodintro
  iframe Hpt₁' Hpt₂' HQ
  have hwf' := Hwf (hwf loc₁ v₁ hget₁) (hwf loc₂ v₂ hget₂)
  iexists ((Ω.set loc₁ v₁').set loc₂ v₂')
  iframe Hna
  isplit; · ipureintro; exact RtStateWF.update_loc₂ hwf hwf'.1 hwf'.2
  isplitl [Hloc₂]
  · dsimp only [RtStateLLBC.set]; iexact Hloc₂
  · iapply Hclose $$ %v₁' %v₂' Hc₁' Hc₂'

/-- Generic two-location fancy update (`|={E}=>`) on `LLBCThread γt`. -/
theorem llbcThread_update_loc₂_fupd {γt : ThreadId} {E : CoPset} {loc₁ loc₂ : RtLoc}
    {v₁ v₂ : Val} {P : IProp GF} {Q : Val → Val → IProp GF}
    (Hstep : v₁.isLLBC = Bool.true → v₂.isLLBC = Bool.true →
      ⊢@{IProp GF} locCells γt loc₁ v₁ -∗ locCells γt loc₂ v₂ -∗ P ={E}=∗
        ∃ v₁' v₂', ⌜v₁'.isLLBC = Bool.true ∧ v₂'.isLLBC = Bool.true⌝ ∗
          locCells γt loc₁ v₁' ∗ locCells γt loc₂ v₂' ∗ Q v₁' v₂') :
    ⊢@{IProp GF} LLBCThread γt -∗ (loc₁ ↦llbc[γt] v₁) -∗ (loc₂ ↦llbc[γt] v₂) -∗ P ={E}=∗
      LLBCThread γt ∗ ∃ v₁' v₂', (loc₁ ↦llbc[γt] v₁') ∗ (loc₂ ↦llbc[γt] v₂') ∗ Q v₁' v₂' := by
  unfold LLBCThread pointsToLoc
  iintro ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩ Hpt₁ Hpt₂ HP
  icases ghost_map_elem_ne $$ Hpt₁ Hpt₂ with %hne
  icases ghost_map_lookup $$ Hloc Hpt₁ with %hget₁
  icases ghost_map_lookup $$ Hloc Hpt₂ with %hget₂
  icases ownStateCells_insert_acc₂ hne hget₁ hget₂ $$ Hcells with ⟨Hc₁, Hc₂, Hclose⟩
  imod Hstep (hwf loc₁ v₁ hget₁) (hwf loc₂ v₂ hget₂) $$ Hc₁ Hc₂ HP with
    ⟨%v₁', %v₂', ⟨%hisLLBC₁, %hisLLBC₂⟩, Hc₁', Hc₂', HQ⟩
  imod ghost_map_update v₁' $$ Hloc Hpt₁ with ⟨Hloc₁, Hpt₁'⟩
  imod ghost_map_update v₂' $$ Hloc₁ Hpt₂ with ⟨Hloc₂, Hpt₂'⟩
  imodintro
  isplitr [Hpt₁' Hpt₂' HQ]
  · iexists ((Ω.set loc₁ v₁').set loc₂ v₂')
    iframe Hna
    isplit; · ipureintro; exact RtStateWF.update_loc₂ hwf hisLLBC₁ hisLLBC₂
    isplitl [Hloc₂]
    · dsimp only [RtStateLLBC.set]; iexact Hloc₂
    · iapply Hclose $$ %v₁' %v₂' Hc₁' Hc₂'
  · iexists v₁', v₂'; iframe Hpt₁' Hpt₂' HQ

end LUpdCombinators

/-! ## Section 3: `ShareRel` / Unshared (`Freeze`) Bridges Between `shrLoanTok` and `mutLoanTok` -/

theorem ShareRel.refl_of_isUnsharedVal {v : Val} (h : v.isUnsharedVal = Bool.true) :
    ShareRel v v := by
  induction v with
  | lit l => exact .lit l
  | bot τ => exact .bot τ
  | rawPtr bi off => exact .rawPtr bi off
  | borrowShr ℓ => exact .borrowShr ℓ
  | borrowRes ℓ => exact .borrowRes ℓ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | loanShr ℓ v₀ => exact .loanShr ℓ v₀
  | borrowMut _ _ ih => exact .borrowMut (ih h)
  | left _ _ ih => exact .left (ih h)
  | right _ _ ih => exact .right (ih h)
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isUnsharedVal, Bool.and_eq_true] at h
    exact .pair (ih₀ h.1) (ih₁ h.2)
  | loc _ _ | ptr _ | unsafeCell _ _ _ | unsafeCellShr _ _ _ | adt _ _ _ _ | adtShr _ _ _ =>
    simp [Val.isUnsharedVal] at h

theorem Val.isLLBC_of_isUnsharedVal {v : Val} (h : v.isUnsharedVal = Bool.true) :
    v.isLLBC = Bool.true := by
  induction v with
  | lit _ | bot _ | rawPtr _ _ | borrowShr _ | borrowRes _ | loanMut _ _ => rfl
  | loanShr _ v₀ => exact h
  | borrowMut _ _ ih | left _ _ ih | right _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isUnsharedVal, Bool.and_eq_true] at h
    simp [Val.isLLBC, ih₀ h.1, ih₁ h.2]
  | loc _ _ | ptr _ | unsafeCell _ _ _ | unsafeCellShr _ _ _ | adt _ _ _ _ | adtShr _ _ _ =>
    simp [Val.isUnsharedVal] at h

theorem Val.isLLBC_of_shareRel_self_noLoanShr {v : Val}
    (hrel : ShareRel v v) (hnoShr : v.hasNoLoanShr = Bool.true) :
    v.isLLBC = Bool.true := by
  induction v with
  | lit _ | bot _ | rawPtr _ _ | borrowShr _ | borrowRes _ | loanMut _ _ => rfl
  | loanShr _ _ => simp [Val.hasNoLoanShr] at hnoShr
  | borrowMut _ _ ih =>
    cases hrel with | borrowMut h₀ => exact ih h₀ hnoShr
  | left _ _ ih =>
    cases hrel with | left h₀ => exact ih h₀ hnoShr
  | right _ _ ih =>
    cases hrel with | right h₀ => exact ih h₀ hnoShr
  | pair _ _ ih₀ ih₁ =>
    cases hrel with | pair h₀ h₁ =>
    simp only [Val.hasNoLoanShr, Bool.and_eq_true] at hnoShr
    simp [Val.isLLBC, ih₀ h₀ hnoShr.1, ih₁ h₁ hnoShr.2]
  | loc _ _ | ptr _ | unsafeCell _ _ _ | unsafeCellShr _ _ _ | adt _ _ _ _ | adtShr _ _ _ =>
    cases hrel

section ShareUnshareBridges

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]

/-- Zero-step equivalence between `shrValCells γt 1 a v` and `ownValCells γt a v`
    when `ShareRel v v` (i.e., `v` contains no `unsafeCell`/`adt` nodes). -/
theorem shrValCells_iff_ownValCells_of_shareRel {γt : ThreadId} {a : PL.Addr} {v : Val}
    (h : ShareRel v v) :
    shrValCells (GF := GF) γt 1 a v ⊣⊢ ownValCells γt a v := by
  induction v generalizing a with
  | lit _ | bot _ | rawPtr _ _ | borrowShr _ | borrowRes _ | loanMut _ _ | loanShr _ _ =>
    exact .rfl
  | borrowMut ℓ v₀ ih =>
    cases h with | borrowMut h₀ =>
    dsimp only [shrValCells, ownValCells]
    refine ⟨?_, ?_⟩
    · iintro ⟨%a', #Htok, Hptr, Hs⟩
      iexists a'; iframe Htok Hptr
      iapply (ih h₀).mp $$ Hs
    · iintro ⟨%a', #Htok, Hptr, Ho⟩
      iexists a'; iframe Htok Hptr
      iapply (ih h₀).mpr $$ Ho
  | pair v₀ v₁ ih₀ ih₁ =>
    cases h with | pair h₀ h₁ =>
    dsimp only [shrValCells, ownValCells]
    refine ⟨?_, ?_⟩
    · iintro ⟨Hs₀, Hs₁⟩
      isplitl [Hs₀]; · iapply (ih₀ h₀).mp $$ Hs₀
      · iapply (ih₁ h₁).mp $$ Hs₁
    · iintro ⟨Ho₀, Ho₁⟩
      isplitl [Ho₀]; · iapply (ih₀ h₀).mpr $$ Ho₀
      · iapply (ih₁ h₁).mpr $$ Ho₁
  | left v₀ τ₁ ih =>
    cases h with | left h₀ =>
    dsimp only [shrValCells, ownValCells]
    refine ⟨?_, ?_⟩
    · iintro ⟨Htag, Hs, Hpad⟩
      iframe Htag Hpad
      iapply (ih h₀).mp $$ Hs
    · iintro ⟨Htag, Ho, Hpad⟩
      iframe Htag Hpad
      iapply (ih h₀).mpr $$ Ho
  | right v₀ τ₀ ih =>
    cases h with | right h₀ =>
    dsimp only [shrValCells, ownValCells]
    refine ⟨?_, ?_⟩
    · iintro ⟨Htag, Hs, Hpad⟩
      iframe Htag Hpad
      iapply (ih h₀).mp $$ Hs
    · iintro ⟨Htag, Ho, Hpad⟩
      iframe Htag Hpad
      iapply (ih h₀).mpr $$ Ho
  | unsafeCell _ _ _ | unsafeCellShr _ _ _ | adt _ _ _ _ | adtShr _ _ _ | loc _ _ | ptr _ =>
    cases h

theorem shrValCells_to_ownValCells_of_shareRel {γt : ThreadId} {a : PL.Addr} {v : Val}
    (h : ShareRel v v) :
    shrValCells (GF := GF) γt 1 a v ⊢ ownValCells γt a v :=
  (shrValCells_iff_ownValCells_of_shareRel h).1

theorem ownValCells_to_shrValCells_of_shareRel {γt : ThreadId} {a : PL.Addr} {v : Val}
    (h : ShareRel v v) :
    ownValCells (GF := GF) γt a v ⊢ shrValCells γt 1 a v :=
  (shrValCells_iff_ownValCells_of_shareRel h).2

/-- Zero-step equivalence between detached `ℓ ↦shr[γt] v` and `ℓ ↦mut[γt] v`
    when `ShareRel v v`. -/
theorem shrLoanTok_iff_mutLoanTok_of_shareRel {γt : ThreadId} {ℓ : Loan} {v : Val}
    (h : ShareRel v v) :
    (ℓ ↦shr[γt] v) ⊣⊢@{IProp GF} (ℓ ↦mut[γt] v) := by
  unfold shrLoanTok mutLoanTok
  refine ⟨?_, ?_⟩
  · iintro ⟨%a, #Htok, Hs⟩
    iexists a; iframe Htok
    iapply (shrValCells_to_ownValCells_of_shareRel h) $$ Hs
  · iintro ⟨%a, #Htok, Ho⟩
    iexists a; iframe Htok
    iapply (ownValCells_to_shrValCells_of_shareRel h) $$ Ho

theorem shrLoanTok_to_mutLoanTok_of_shareRel {γt : ThreadId} {ℓ : Loan} {v : Val}
    (h : ShareRel v v) :
    (ℓ ↦shr[γt] v) ⊢@{IProp GF} (ℓ ↦mut[γt] v) :=
  (shrLoanTok_iff_mutLoanTok_of_shareRel h).1

theorem mutLoanTok_to_shrLoanTok_of_shareRel {γt : ThreadId} {ℓ : Loan} {v : Val}
    (h : ShareRel v v) :
    (ℓ ↦mut[γt] v) ⊢@{IProp GF} (ℓ ↦shr[γt] v) :=
  (shrLoanTok_iff_mutLoanTok_of_shareRel h).2

/-- Plain-`fupd` sharing on detached tokens (`ℓ ↦mut[γt] v ={E}=∗ ∃ u_shr, ... ∗ ℓ ↦shr[γt] u_shr`),
    valid at ANY mask `E`. -/
theorem mutLoanTok_share_gen {E : CoPset} {γt : ThreadId} {ℓ : Loan} {v : Val}
    (hisLLBC : v.isLLBC = Bool.true := by rfl) :
    ⊢@{IProp GF} (ℓ ↦mut[γt] v) ={E}=∗
      ∃ u_shr, ⌜ShareRel v u_shr⌝ ∗ (ℓ ↦shr[γt] u_shr) := by
  unfold mutLoanTok shrLoanTok
  iintro ⟨%a, #Htok, Hv⟩
  imod (shareValCells_gen hisLLBC) $$ Hv with ⟨%u_shr, %hrel, Hshr⟩
  imodintro
  iexists u_shr
  isplit; · ipureintro; exact hrel
  iexists a; iframe Htok Hshr

/-- Plain-`fupd` sharing on detached tokens (`ℓ ↦mut[γt] v ={E}=∗ ∃ u_shr, ... ∗ ℓ ↦shr[γt] u_shr`)
    at ANY mask `E`. -/
theorem mutLoanTok_share {E : CoPset} {γt : ThreadId} {ℓ : Loan} {v : Val}
    (hisLLBC : v.isLLBC = Bool.true := by rfl)
    (_hloan : v.hasOuterLoan = Bool.false := by rfl)
    (_hnoShr : v.hasNoLoanShr = Bool.true := by rfl) :
    ⊢@{IProp GF} (ℓ ↦mut[γt] v) ={E}=∗
      ∃ u_shr, ⌜ShareRel v u_shr⌝ ∗ (ℓ ↦shr[γt] u_shr) :=
  mutLoanTok_share_gen hisLLBC

/-- Plain-`fupd` unsharing on detached tokens (`↑syncN ⊆ E`). -/
theorem shrLoanTok_unshare_gen {E : CoPset} {γt : ThreadId} {ℓ : Loan} {u_shr : Val}
    (hsub : ↑syncN ⊆ E) :
    ⊢@{IProp GF} (ℓ ↦shr[γt] u_shr) ={E}=∗
      ∃ v_own,
        ⌜ShareRel v_own u_shr ∧ v_own.isLLBC = u_shr.isLLBC ∧
          v_own.hasOuterLoan = u_shr.hasOuterLoan ∧ v_own.hasNoLoanShr = u_shr.hasNoLoanShr⌝ ∗
        (ℓ ↦mut[γt] v_own) := by
  unfold shrLoanTok mutLoanTok
  iintro ⟨%a, #Htok, Hshr⟩
  imod (unshareValCells_gen hsub) $$ Hshr with ⟨%v_own, %hprops, Hv⟩
  imodintro
  iexists v_own
  isplit; · ipureintro; exact hprops
  iexists a; iframe Htok Hv

/-- Plain-`fupd` unsharing on detached tokens (`↑syncN ⊆ E`) for well-formed shared values. -/
theorem shrLoanTok_unshare {E : CoPset} {γt : ThreadId} {ℓ : Loan} {u_shr : Val}
    (hsub : ↑syncN ⊆ E)
    (hisLLBC : u_shr.isLLBC = Bool.true := by rfl)
    (hloan : u_shr.hasOuterLoan = Bool.false := by rfl)
    (hnoShr : u_shr.hasNoLoanShr = Bool.true := by rfl) :
    ⊢@{IProp GF} (ℓ ↦shr[γt] u_shr) ={E}=∗
      ∃ v_own,
        ⌜ShareRel v_own u_shr ∧ v_own.isLLBC = Bool.true ∧
          v_own.hasOuterLoan = Bool.false ∧ v_own.hasNoLoanShr = Bool.true⌝ ∗
        (ℓ ↦mut[γt] v_own) := by
  iintro Hshr
  imod (shrLoanTok_unshare_gen hsub) $$ Hshr with ⟨%v_own, %hp, Hmut⟩
  imodintro
  iexists v_own
  iframe Hmut
  ipureintro
  exact ⟨hp.1, hp.2.1.trans hisLLBC, hp.2.2.1.trans hloan, hp.2.2.2.trans hnoShr⟩

end ShareUnshareBridges

/-! ## Section 4: Rule 1 — `Reorg-End-MutBorrow` -/

section ReorgEndMutBorrow

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]

theorem locCells_endMutBorrow {γt : ThreadId}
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
    locCells γt loc_bor v_bor ∗ locCells γt loc_loan v_loan ⊢@{IProp GF}
      locCells γt loc_bor v_bor' ∗ locCells γt loc_loan v_loan' := by
  unfold locCells
  have hsz_b' : v_bor'.sizeof = v_bor.sizeof := Val.update_sizeof_eq hlook_bor hupd_bor hsize_bor
  have hsz_l' : v_loan'.sizeof = v_loan.sizeof := Val.update_sizeof_eq hlook_loan hupd_loan hsize
  rw [hsz_b', hsz_l']
  iintro ⟨⟨Hsz_b, Hc_b⟩, ⟨Hsz_l, Hc_l⟩⟩
  icases ownValCellsOpt_lookup_acc vh_bor hlook_bor hnotShr_bor $$ Hc_b with ⟨%a?_b, _, Hbor, Hclose_b⟩
  icases ownValCellsOpt_borrowMut_to_bot hsize_bor $$ Hbor with ⟨Hbot, Hmut⟩
  icases ownValCellsOpt_lookup_acc vh_loan hlook_loan hnotShr_loan $$ Hc_l with ⟨%a?_l, _, Hloan, Hclose_l⟩
  icases ownValCellsOpt_loanMut_to_val $$ [Hloan Hmut] with Hv_loan
  · iframe Hloan Hmut
  iframe Hsz_b Hsz_l
  isplitl [Hclose_b Hbot]
  · iapply Hclose_b $$ %(.bot τ_bor) %v_bor' [] Hbot
    ipureintro; exact ⟨hsize_bor, hupd_bor⟩
  · iapply Hclose_l $$ %v %v_loan' [] Hv_loan
    ipureintro; exact ⟨hsize, hupd_loan⟩

theorem locCells_endMutBorrow_same {γt : ThreadId}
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
    locCells γt loc v_loc ⊢@{IProp GF} locCells γt loc v_loc' := by
  unfold locCells
  have hlook_loan₁ : v₁.lookup vh_loan = some (.loanMut ℓ τ) := by
    rw [Val.lookup_of_update_disjoint hdisj.symm hupd₁, hlook_loan]
  have hsz₁ : v₁.sizeof = v_loc.sizeof := Val.update_sizeof_eq hlook_bor hupd₁ hsize_bor
  have hsz₂ : v_loc'.sizeof = v_loc.sizeof :=
    (Val.update_sizeof_eq hlook_loan₁ hupd₂ hsize).trans hsz₁
  rw [hsz₂]
  iintro ⟨Hsz, Hc⟩
  icases ownValCellsOpt_lookup_acc vh_bor hlook_bor hnotShr_bor $$ Hc with ⟨%a?_b, _, Hbor, Hclose₁⟩
  icases ownValCellsOpt_borrowMut_to_bot hsize_bor $$ Hbor with ⟨Hbot, Hmut⟩
  ihave Hc₁ := Hclose₁ $$ %(.bot τ_bor) %v₁ [] Hbot
  · ipureintro; exact ⟨hsize_bor, hupd₁⟩
  icases ownValCellsOpt_lookup_acc vh_loan hlook_loan₁ hnotShr_loan $$ Hc₁ with ⟨%a?_l, _, Hloan, Hclose₂⟩
  icases ownValCellsOpt_loanMut_to_val $$ [Hloan Hmut] with Hv_loan
  · iframe Hloan Hmut
  iframe Hsz
  iapply Hclose₂ $$ %v %v_loc' [] Hv_loan
  ipureintro; exact ⟨hsize, hupd₂⟩

theorem locCells_detachMutBorrow {γt : ThreadId}
    {loc_bor : RtLoc} {v_bor v_bor' v : Val}
    {vh_bor : ValHole} {ℓ : Loan} {τ_bor : Ty}
    (hlook_bor : v_bor.lookup vh_bor = some (.borrowMut ℓ v))
    (hupd_bor : v_bor.update vh_bor (.bot τ_bor) = some v_bor')
    (hsize_bor : τ_bor.sizeof = 1 := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    locCells γt loc_bor v_bor ⊢@{IProp GF}
      locCells γt loc_bor v_bor' ∗ (ℓ ↦mut[γt] v) := by
  unfold locCells
  have hsz_b' : v_bor'.sizeof = v_bor.sizeof := Val.update_sizeof_eq hlook_bor hupd_bor hsize_bor
  rw [hsz_b']
  iintro ⟨Hsz_b, Hc_b⟩
  icases ownValCellsOpt_lookup_acc vh_bor hlook_bor hnotShr_bor $$ Hc_b with ⟨%a?_b, _, Hbor, Hclose_b⟩
  icases ownValCellsOpt_borrowMut_to_bot hsize_bor $$ Hbor with ⟨Hbot, Hmut⟩
  iframe Hmut Hsz_b
  iapply Hclose_b $$ %(.bot τ_bor) %v_bor' [] Hbot
  ipureintro; exact ⟨hsize_bor, hupd_bor⟩

theorem locCells_endMutBorrow_from_mut {γt : ThreadId}
    {loc_loan : RtLoc} {v_loan v_loan' v : Val}
    {vh_loan : ValHole} {ℓ : Loan} {τ : Ty}
    (hlook_loan : v_loan.lookup vh_loan = some (.loanMut ℓ τ))
    (hupd_loan : v_loan.update vh_loan v = some v_loan')
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl) :
    locCells γt loc_loan v_loan ∗ (ℓ ↦mut[γt] v) ⊢@{IProp GF}
      locCells γt loc_loan v_loan' := by
  unfold locCells
  have hsz_l' : v_loan'.sizeof = v_loan.sizeof := Val.update_sizeof_eq hlook_loan hupd_loan hsize
  rw [hsz_l']
  iintro ⟨⟨Hsz_l, Hc_l⟩, Hmut⟩
  icases ownValCellsOpt_lookup_acc vh_loan hlook_loan hnotShr_loan $$ Hc_l with ⟨%a?_l, _, Hloan, Hclose_l⟩
  icases ownValCellsOpt_loanMut_to_val $$ [Hloan Hmut] with Hv_loan
  · iframe Hloan Hmut
  iframe Hsz_l
  iapply Hclose_l $$ %v %v_loan' [] Hv_loan
  ipureintro; exact ⟨hsize, hupd_loan⟩

/-- Basic update (`==∗`) on `LLBCThread γt` for `Reorg-End-MutBorrow` across two locations. -/
theorem reorg_endMutBorrow_bupd {γt : ThreadId}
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
    ⊢@{IProp GF} LLBCThread γt -∗ (loc_loan ↦llbc[γt] v_loan) -∗ (loc_bor ↦llbc[γt] v_bor) ==∗
      LLBCThread γt ∗ (loc_loan ↦llbc[γt] v_loan') ∗ (loc_bor ↦llbc[γt] v_bor') := by
  iintro Hth Hpt_loan Hpt_bor
  imod (llbcThread_update_loc₂_bupd (P := emp) (Q := emp)
    (fun hll_b hll_l => by
      have hv_llbc : v.isLLBC = Bool.true := by
        simpa [Val.isLLBC] using Val.lookup_isLLBC hll_b hlook_bor
      exact ⟨Val.update_isLLBC hll_b rfl hupd_bor, Val.update_isLLBC hll_l hv_llbc hupd_loan⟩)
    (by
      iintro Hc_b Hc_l _
      ihave ⟨Hc_b', Hc_l'⟩ := (locCells_endMutBorrow hlook_loan hlook_bor hupd_loan hupd_bor
        hsize hsize_bor hnotShr_loan hnotShr_bor) $$ [Hc_b Hc_l]
      · iframe Hc_b Hc_l
      imodintro
      iframe Hc_b' Hc_l')) $$ Hth Hpt_bor Hpt_loan [] with ⟨Hth', Hpt_bor', Hpt_loan', -⟩
  · itrivial
  imodintro; iframe Hth' Hpt_loan' Hpt_bor'

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) for `Reorg-End-MutBorrow` across two locations. -/
theorem reorg_endMutBorrow {γt : ThreadId} {E : CoPset}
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
    ⊢@{IProp GF} (loc_loan ↦llbc[γt] v_loan) -∗ (loc_bor ↦llbc[γt] v_bor) -∗
      LUpd γt E iprop((loc_loan ↦llbc[γt] v_loan') ∗ (loc_bor ↦llbc[γt] v_bor')) :=
  LUpd_bupd₂ (reorg_endMutBorrow_bupd hlook_loan hlook_bor hupd_loan hupd_bor
    hsize hsize_bor hnotShr_loan hnotShr_bor)

/-- Basic update (`==∗`) on `LLBCThread γt` for single-location `Reorg-End-MutBorrow`. -/
theorem reorg_endMutBorrow_same_bupd {γt : ThreadId}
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
    ⊢@{IProp GF} LLBCThread γt -∗ (loc ↦llbc[γt] v_loc) ==∗
      LLBCThread γt ∗ (loc ↦llbc[γt] v_loc') := by
  iintro Hth Hpt
  imod (llbcThread_update_loc_bupd (P := emp) (Q := emp)
    (fun hll => by
      have hv_llbc : v.isLLBC = Bool.true := by
        simpa [Val.isLLBC] using Val.lookup_isLLBC hll hlook_bor
      exact Val.update_isLLBC (Val.update_isLLBC hll rfl hupd₁) hv_llbc hupd₂)
    (by
      iintro Hc _
      imodintro
      isplitr []
      · iapply (locCells_endMutBorrow_same hdisj hlook_loan hlook_bor hupd₁ hupd₂
          hsize hsize_bor hnotShr_loan hnotShr_bor) $$ Hc
      · itrivial)) $$ Hth Hpt [] with ⟨Hth', Hpt', -⟩
  · itrivial
  imodintro; iframe Hth' Hpt'

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) for single-location `Reorg-End-MutBorrow`. -/
theorem reorg_endMutBorrow_same {γt : ThreadId} {E : CoPset}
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
    ⊢@{IProp GF} (loc ↦llbc[γt] v_loc) -∗ LUpd γt E (loc ↦llbc[γt] v_loc') :=
  LUpd_bupd (reorg_endMutBorrow_same_bupd hdisj hlook_loan hlook_bor hupd₁ hupd₂
    hsize hsize_bor hnotShr_loan hnotShr_bor)

/-- Basic update (`==∗`) on `LLBCThread γt` detaching `.borrowMut ℓ v` at `(loc_bor, vh_bor)`
    into `(loc_bor ↦llbc[γt] v_bor') ∗ (ℓ ↦mut[γt] v)`. -/
theorem reorg_detachMutBorrow_bupd {γt : ThreadId}
    {loc_bor : RtLoc} {v_bor v_bor' v : Val}
    {vh_bor : ValHole} {ℓ : Loan} {τ_bor : Ty}
    (hlook_bor : v_bor.lookup vh_bor = some (.borrowMut ℓ v))
    (hupd_bor : v_bor.update vh_bor (.bot τ_bor) = some v_bor')
    (hsize_bor : τ_bor.sizeof = 1 := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ (loc_bor ↦llbc[γt] v_bor) ==∗
      LLBCThread γt ∗ (loc_bor ↦llbc[γt] v_bor') ∗ (ℓ ↦mut[γt] v) := by
  iintro Hth Hpt_bor
  imod (llbcThread_update_loc_bupd (P := emp) (Q := ℓ ↦mut[γt] v)
    (fun hll_b => Val.update_isLLBC hll_b rfl hupd_bor)
    (by
      iintro Hc_b _
      imodintro
      iapply (locCells_detachMutBorrow hlook_bor hupd_bor hsize_bor hnotShr_bor) $$ Hc_b))
    $$ Hth Hpt_bor [] with ⟨Hth', Hpt_bor', Hmut⟩
  · itrivial
  imodintro; iframe Hth' Hpt_bor' Hmut

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) detaching `.borrowMut ℓ v` into `ℓ ↦mut[γt] v`. -/
theorem reorg_detachMutBorrow {γt : ThreadId} {E : CoPset}
    {loc_bor : RtLoc} {v_bor v_bor' v : Val}
    {vh_bor : ValHole} {ℓ : Loan} {τ_bor : Ty}
    (hlook_bor : v_bor.lookup vh_bor = some (.borrowMut ℓ v))
    (hupd_bor : v_bor.update vh_bor (.bot τ_bor) = some v_bor')
    (hsize_bor : τ_bor.sizeof = 1 := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} (loc_bor ↦llbc[γt] v_bor) -∗
      LUpd γt E iprop((loc_bor ↦llbc[γt] v_bor') ∗ (ℓ ↦mut[γt] v)) :=
  LUpd_bupd (reorg_detachMutBorrow_bupd hlook_bor hupd_bor hsize_bor hnotShr_bor)

/-- Basic update (`==∗`) on `LLBCThread γt` consuming detached `ℓ ↦mut[γt] v` into `.loanMut ℓ τ`
    at `(loc_loan, vh_loan)`. -/
theorem reorg_endMutBorrow_from_mut_bupd {γt : ThreadId}
    {loc_loan : RtLoc} {v_loan v_loan' v : Val}
    {vh_loan : ValHole} {ℓ : Loan} {τ : Ty}
    (hlook_loan : v_loan.lookup vh_loan = some (.loanMut ℓ τ))
    (hupd_loan : v_loan.update vh_loan v = some v_loan')
    (hisLLBC : v.isLLBC = Bool.true := by rfl)
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ (loc_loan ↦llbc[γt] v_loan) -∗ (ℓ ↦mut[γt] v) ==∗
      LLBCThread γt ∗ (loc_loan ↦llbc[γt] v_loan') := by
  iintro Hth Hpt_loan Hmut
  imod (llbcThread_update_loc_bupd (P := ℓ ↦mut[γt] v) (Q := emp)
    (fun hll_l => Val.update_isLLBC hll_l hisLLBC hupd_loan)
    (by
      iintro Hc_l Hmut
      imodintro
      isplitr []
      · iapply (locCells_endMutBorrow_from_mut hlook_loan hupd_loan hsize hnotShr_loan)
        iframe Hc_l Hmut
      · itrivial)) $$ Hth Hpt_loan Hmut with ⟨Hth', Hpt_loan', -⟩
  imodintro; iframe Hth' Hpt_loan'

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) consuming detached `ℓ ↦mut[γt] v` into `.loanMut ℓ τ`. -/
theorem reorg_endMutBorrow_from_mut {γt : ThreadId} {E : CoPset}
    {loc_loan : RtLoc} {v_loan v_loan' v : Val}
    {vh_loan : ValHole} {ℓ : Loan} {τ : Ty}
    (hlook_loan : v_loan.lookup vh_loan = some (.loanMut ℓ τ))
    (hupd_loan : v_loan.update vh_loan v = some v_loan')
    (hisLLBC : v.isLLBC = Bool.true := by rfl)
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} (loc_loan ↦llbc[γt] v_loan) -∗ (ℓ ↦mut[γt] v) -∗
      LUpd γt E (loc_loan ↦llbc[γt] v_loan') :=
  LUpd_bupd₂ (reorg_endMutBorrow_from_mut_bupd hlook_loan hupd_loan hisLLBC hsize hnotShr_loan)

end ReorgEndMutBorrow

/-! ## Section 5: Rule 2 — `Reorg-End-SharedReservedBorrow` -/

section ReorgEndSharedReservedBorrow

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]

theorem locCells_endSharedReservedBorrow {γt : ThreadId}
    {loc_bor : RtLoc} {v_bor v_bor' v_b : Val}
    {vh_bor : ValHole} {ℓ : Loan} {τ_bor : Ty}
    (hlook_bor : v_bor.lookup vh_bor = some v_b)
    (hv_b : v_b = .borrowShr ℓ ∨ v_b = .borrowRes ℓ)
    (hupd_bor : v_bor.update vh_bor (.bot τ_bor) = some v_bor')
    (hsize_bor : τ_bor.sizeof = 1 := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    locCells γt loc_bor v_bor ⊢@{IProp GF} locCells γt loc_bor v_bor' := by
  unfold locCells
  have hv_b_sz : v_b.sizeof = 1 := by rcases hv_b with rfl | rfl <;> rfl
  have hsize_eq : (Val.bot τ_bor).sizeof = v_b.sizeof := by
    simp [Val.sizeof, hsize_bor, hv_b_sz]
  have hsz' : v_bor'.sizeof = v_bor.sizeof := Val.update_sizeof_eq hlook_bor hupd_bor hsize_eq
  rw [hsz']
  iintro ⟨Hsz, Hc⟩
  icases ownValCellsOpt_lookup_acc vh_bor hlook_bor hnotShr_bor $$ Hc with ⟨%a?, _, Hbor, Hclose⟩
  icases ownValCellsOpt_borrowShrRes_to_bot hv_b hsize_bor $$ Hbor with Hbot
  iframe Hsz
  iapply Hclose $$ %(.bot τ_bor) %v_bor' [] Hbot
  ipureintro; exact ⟨hsize_eq, hupd_bor⟩

/-- Basic update (`==∗`) on `LLBCThread γt` for `Reorg-End-SharedReservedBorrow`
    (purely local on `loc_bor ↦llbc[γt] v_bor`). -/
theorem reorg_endSharedReservedBorrow_bupd {γt : ThreadId}
    {loc_bor : RtLoc} {v_bor v_bor' v_b : Val}
    {vh_bor : ValHole} {ℓ : Loan} {τ_bor : Ty}
    (hlook_bor : v_bor.lookup vh_bor = some v_b)
    (hv_b : v_b = .borrowShr ℓ ∨ v_b = .borrowRes ℓ)
    (hupd_bor : v_bor.update vh_bor (.bot τ_bor) = some v_bor')
    (hsize_bor : τ_bor.sizeof = 1 := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ (loc_bor ↦llbc[γt] v_bor) ==∗
      LLBCThread γt ∗ (loc_bor ↦llbc[γt] v_bor') := by
  iintro Hth Hpt_bor
  imod (llbcThread_update_loc_bupd (P := emp) (Q := emp)
    (fun hll => Val.update_isLLBC hll rfl hupd_bor)
    (by
      iintro Hc _
      imodintro
      isplitr []
      · iapply (locCells_endSharedReservedBorrow hlook_bor hv_b hupd_bor hsize_bor hnotShr_bor) $$ Hc
      · itrivial)) $$ Hth Hpt_bor [] with ⟨Hth', Hpt_bor', -⟩
  · itrivial
  imodintro; iframe Hth' Hpt_bor'

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) for `Reorg-End-SharedReservedBorrow`
    (purely local on `loc_bor ↦llbc[γt] v_bor`). -/
theorem reorg_endSharedReservedBorrow {γt : ThreadId} {E : CoPset}
    {loc_bor : RtLoc} {v_bor v_bor' v_b : Val}
    {vh_bor : ValHole} {ℓ : Loan} {τ_bor : Ty}
    (hlook_bor : v_bor.lookup vh_bor = some v_b)
    (hv_b : v_b = .borrowShr ℓ ∨ v_b = .borrowRes ℓ)
    (hupd_bor : v_bor.update vh_bor (.bot τ_bor) = some v_bor')
    (hsize_bor : τ_bor.sizeof = 1 := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} (loc_bor ↦llbc[γt] v_bor) -∗ LUpd γt E (loc_bor ↦llbc[γt] v_bor') :=
  LUpd_bupd (reorg_endSharedReservedBorrow_bupd hlook_bor hv_b hupd_bor hsize_bor hnotShr_bor)

end ReorgEndSharedReservedBorrow

/-! ## Section 6: Rule 3 — `Reorg-End-SharedLoan` -/

section ReorgEndSharedLoan

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]

theorem locCells_endSharedLoan {γt : ThreadId}
    {loc : RtLoc} {v_loc v_loc' v₀ v : Val}
    {vh : ValHole} {ℓ : Loan}
    (hlook : v_loc.lookup vh = some (.loanShr ℓ v₀))
    (hupd : v_loc.update vh v = some v_loc')
    (hsize : v.sizeof = v₀.sizeof := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    locCells γt loc v_loc ∗ (ℓ ↦mut[γt] v) ⊢@{IProp GF}
      locCells γt loc v_loc' := by
  unfold locCells
  have hsize_loan : v.sizeof = (Val.loanShr ℓ v₀).sizeof := hsize
  have hsz' : v_loc'.sizeof = v_loc.sizeof := Val.update_sizeof_eq hlook hupd hsize_loan
  rw [hsz']
  iintro ⟨⟨Hsz, Hc⟩, Hmut⟩
  icases ownValCellsOpt_lookup_acc vh hlook hnotShr $$ Hc with ⟨%a?, _, Hloan, Hclose⟩
  icases ownValCellsOpt_loanShr_to_val $$ [Hloan Hmut] with Hv_opt
  · iframe Hloan Hmut
  iframe Hsz
  iapply Hclose $$ %v %v_loc' [] Hv_opt
  ipureintro; exact ⟨hsize_loan, hupd⟩

/-- Basic update (`==∗`) on `LLBCThread γt` for `Reorg-End-SharedLoan`,
    reabsorbing a detached mutable loan token `ℓ ↦mut[γt] v` into `(loc, vh)`. -/
theorem reorg_endSharedLoan_mut_bupd {γt : ThreadId}
    {loc : RtLoc} {v_loc v_loc' v₀ v : Val}
    {vh : ValHole} {ℓ : Loan}
    (hlook : v_loc.lookup vh = some (.loanShr ℓ v₀))
    (hupd : v_loc.update vh v = some v_loc')
    (hisLLBC : v.isLLBC = Bool.true := by rfl)
    (hsize : v.sizeof = v₀.sizeof := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ (loc ↦llbc[γt] v_loc) -∗ (ℓ ↦mut[γt] v) ==∗
      LLBCThread γt ∗ (loc ↦llbc[γt] v_loc') := by
  iintro Hth Hpt Hmut
  imod (llbcThread_update_loc_bupd (P := ℓ ↦mut[γt] v) (Q := emp)
    (fun hll => Val.update_isLLBC hll hisLLBC hupd)
    (by
      iintro Hc Hmut
      imodintro
      isplitr []
      · iapply (locCells_endSharedLoan hlook hupd hsize hnotShr)
        iframe Hc Hmut
      · itrivial)) $$ Hth Hpt Hmut with ⟨Hth', Hpt', -⟩
  imodintro; iframe Hth' Hpt'

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) for `Reorg-End-SharedLoan`
    consuming a detached `ℓ ↦mut[γt] v`. -/
theorem reorg_endSharedLoan_mut {γt : ThreadId} {E : CoPset}
    {loc : RtLoc} {v_loc v_loc' v₀ v : Val}
    {vh : ValHole} {ℓ : Loan}
    (hlook : v_loc.lookup vh = some (.loanShr ℓ v₀))
    (hupd : v_loc.update vh v = some v_loc')
    (hisLLBC : v.isLLBC = Bool.true := by rfl)
    (hsize : v.sizeof = v₀.sizeof := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} (loc ↦llbc[γt] v_loc) -∗ (ℓ ↦mut[γt] v) -∗
      LUpd γt E (loc ↦llbc[γt] v_loc') :=
  LUpd_bupd₂ (reorg_endSharedLoan_mut_bupd hlook hupd hisLLBC hsize hnotShr)

/-- Basic update (`==∗`) on `LLBCThread γt` for `Reorg-End-SharedLoan` on an unshared (`Freeze`)
    shared value `ShareRel v v`, requiring zero `↑syncN ⊆ E` mask! -/
theorem reorg_endSharedLoan_freeze_bupd {γt : ThreadId}
    {loc : RtLoc} {v_loc v_loc' v₀ v : Val}
    {vh : ValHole} {ℓ : Loan}
    (hrel : ShareRel v v)
    (hlook : v_loc.lookup vh = some (.loanShr ℓ v₀))
    (hupd : v_loc.update vh v = some v_loc')
    (hisLLBC : v.isLLBC = Bool.true := by rfl)
    (hsize : v.sizeof = v₀.sizeof := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ (loc ↦llbc[γt] v_loc) -∗ (ℓ ↦shr[γt] v) ==∗
      LLBCThread γt ∗ (loc ↦llbc[γt] v_loc') := by
  iintro Hth Hpt Hshr
  ihave Hmut := (shrLoanTok_to_mutLoanTok_of_shareRel hrel) $$ Hshr
  iapply (reorg_endSharedLoan_mut_bupd hlook hupd hisLLBC hsize hnotShr) $$ Hth Hpt Hmut

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) for `Reorg-End-SharedLoan` on an unshared
    (`Freeze`) value `ShareRel v v`. -/
theorem reorg_endSharedLoan_freeze {γt : ThreadId} {E : CoPset}
    {loc : RtLoc} {v_loc v_loc' v₀ v : Val}
    {vh : ValHole} {ℓ : Loan}
    (hrel : ShareRel v v)
    (hlook : v_loc.lookup vh = some (.loanShr ℓ v₀))
    (hupd : v_loc.update vh v = some v_loc')
    (hisLLBC : v.isLLBC = Bool.true := by rfl)
    (hsize : v.sizeof = v₀.sizeof := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} (loc ↦llbc[γt] v_loc) -∗ (ℓ ↦shr[γt] v) -∗
      LUpd γt E (loc ↦llbc[γt] v_loc') :=
  LUpd_bupd₂ (reorg_endSharedLoan_freeze_bupd hrel hlook hupd hisLLBC hsize hnotShr)

/-- General thread-local update (`LUpd γt E`, `↑syncN ⊆ E`) for `Reorg-End-SharedLoan`,
    unsharing `(ℓ ↦shr[γt] u_shr)` via `unshareValCells_gen` into an owned `v_own` with
    `ShareRel v_own u_shr`. -/
theorem reorg_endSharedLoan_gen {γt : ThreadId} {E : CoPset} (hsub : ↑syncN ⊆ E)
    {loc : RtLoc} {v_loc v₀ u_shr : Val}
    {vh : ValHole} {ℓ : Loan}
    (hlook : v_loc.lookup vh = some (.loanShr ℓ v₀))
    (hisLLBC : u_shr.isLLBC = Bool.true := by rfl)
    (hsize : u_shr.sizeof = v₀.sizeof := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} (loc ↦llbc[γt] v_loc) -∗ (ℓ ↦shr[γt] u_shr) -∗
      LUpd γt E iprop(∃ v_own v_loc',
        ⌜ShareRel v_own u_shr ∧ v_own.isLLBC = Bool.true ∧
          v_own.hasOuterLoan = u_shr.hasOuterLoan ∧ v_own.hasNoLoanShr = u_shr.hasNoLoanShr ∧
          v_loc.update vh v_own = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc')) := by
  unfold LUpd
  iintro Hpt Hshr Hth
  imod (shrLoanTok_unshare_gen hsub) $$ Hshr with ⟨%v_own, %hp, Hmut⟩
  have hv_llbc : v_own.isLLBC = Bool.true := hp.2.1.trans hisLLBC
  have hv_sz : v_own.sizeof = v₀.sizeof := hp.1.sizeof_eq.symm.trans hsize
  obtain ⟨v_loc', hupd, _⟩ := Val.update_lookup_self v_loc vh hlook v_own
  imod (reorg_endSharedLoan_mut_bupd hlook hupd hv_llbc hv_sz hnotShr) $$ Hth Hpt Hmut with ⟨Hth', Hpt'⟩
  imodintro
  iframe Hth'
  iexists v_own, v_loc'
  iframe Hpt'
  ipureintro
  exact ⟨hp.1, hv_llbc, hp.2.2.1, hp.2.2.2, hupd⟩

/-- Thread-local update (`LUpd γt E`, `↑syncN ⊆ E`) for `Reorg-End-SharedLoan`,
    invoking `unshareValCells` to reclaim `(ℓ ↦shr[γt] u_shr)` into `(loc ↦llbc[γt] v_loc')`
    for some `v_own` with `ShareRel v_own u_shr ∧ v_own.isLLBC = true ∧
    v_own.hasOuterLoan = false ∧ v_own.hasNoLoanShr = true`. -/
theorem reorg_endSharedLoan {γt : ThreadId} {E : CoPset} (hsub : ↑syncN ⊆ E)
    {loc : RtLoc} {v_loc v₀ u_shr : Val}
    {vh : ValHole} {ℓ : Loan}
    (hlook : v_loc.lookup vh = some (.loanShr ℓ v₀))
    (hisLLBC : u_shr.isLLBC = Bool.true := by rfl)
    (hloan : u_shr.hasOuterLoan = Bool.false := by rfl)
    (hnoShr : u_shr.hasNoLoanShr = Bool.true := by rfl)
    (hsize : u_shr.sizeof = v₀.sizeof := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} (loc ↦llbc[γt] v_loc) -∗ (ℓ ↦shr[γt] u_shr) -∗
      LUpd γt E iprop(∃ v_own v_loc',
        ⌜ShareRel v_own u_shr ∧ v_own.isLLBC = Bool.true ∧
          v_own.hasOuterLoan = Bool.false ∧ v_own.hasNoLoanShr = Bool.true ∧
          v_loc.update vh v_own = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc')) := by
  unfold LUpd
  iintro Hpt Hshr Hth
  ihave Hlup := (reorg_endSharedLoan_gen hsub hlook hisLLBC hsize hnotShr) $$ Hpt Hshr
  ieval (unfold LUpd) at Hlup
  imod Hlup $$ Hth with ⟨Hth', %v_own, %v_loc', %hp, Hpt'⟩
  imodintro
  iframe Hth'
  iexists v_own, v_loc'
  iframe Hpt'
  ipureintro
  exact ⟨hp.1, hp.2.1, hp.2.2.1.trans hloan, hp.2.2.2.1.trans hnoShr, hp.2.2.2.2⟩

end ReorgEndSharedLoan

/-! ## Section 7: Rule 4 — `Reorg-Activate-Reserved` -/

section ReorgActivateReserved

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]

theorem locCells_activateReserved {γt : ThreadId}
    {loc_loan loc_bor : RtLoc} {v_loan v_bor v_loan' v_bor' v₀ v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hlook_loan : v_loan.lookup vh_loan = some (.loanShr ℓ v₀))
    (hlook_bor : v_bor.lookup vh_bor = some (.borrowRes ℓ))
    (hupd_loan : v_loan.update vh_loan (.loanMut ℓ τ) = some v_loan')
    (hupd_bor : v_bor.update vh_bor (.borrowMut ℓ v) = some v_bor')
    (hsize : v₀.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    locCells γt loc_bor v_bor ∗ locCells γt loc_loan v_loan ∗ (ℓ ↦mut[γt] v) ⊢@{IProp GF}
      locCells γt loc_bor v_bor' ∗ locCells γt loc_loan v_loan' := by
  unfold locCells
  have hsize_loan : (Val.loanMut ℓ τ).sizeof = (Val.loanShr ℓ v₀).sizeof := by
    simp [Val.sizeof, hsize]
  have hsz_b' : v_bor'.sizeof = v_bor.sizeof := Val.update_sizeof_eq hlook_bor hupd_bor rfl
  have hsz_l' : v_loan'.sizeof = v_loan.sizeof := Val.update_sizeof_eq hlook_loan hupd_loan hsize_loan
  rw [hsz_b', hsz_l']
  iintro ⟨⟨Hsz_b, Hc_b⟩, ⟨Hsz_l, Hc_l⟩, Hmut⟩
  icases ownValCellsOpt_lookup_acc vh_loan hlook_loan hnotShr_loan $$ Hc_l with ⟨%a?_l, _, Hloan, Hclose_l⟩
  icases ownValCellsOpt_loanShr_to_loanMut (τ := τ) $$ Hloan with HloanMut
  icases ownValCellsOpt_lookup_acc vh_bor hlook_bor hnotShr_bor $$ Hc_b with ⟨%a?_b, _, Hbor, Hclose_b⟩
  icases ownValCellsOpt_borrowRes_to_borrowMut $$ [Hbor Hmut] with HborMut
  · iframe Hbor Hmut
  iframe Hsz_b Hsz_l
  isplitl [Hclose_b HborMut]
  · iapply Hclose_b $$ %(.borrowMut ℓ v) %v_bor' [] HborMut
    ipureintro; exact ⟨rfl, hupd_bor⟩
  · iapply Hclose_l $$ %(.loanMut ℓ τ) %v_loan' [] HloanMut
    ipureintro; exact ⟨hsize_loan, hupd_loan⟩

theorem locCells_activateReserved_same {γt : ThreadId}
    {loc : RtLoc} {v_loc v₁ v_loc' v₀ v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hdisj : vh_loan.Disjoint vh_bor)
    (hlook_loan : v_loc.lookup vh_loan = some (.loanShr ℓ v₀))
    (hlook_bor : v_loc.lookup vh_bor = some (.borrowRes ℓ))
    (hupd₁ : v_loc.update vh_bor (.borrowMut ℓ v) = some v₁)
    (hupd₂ : v₁.update vh_loan (.loanMut ℓ τ) = some v_loc')
    (hsize : v₀.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    locCells γt loc v_loc ∗ (ℓ ↦mut[γt] v) ⊢@{IProp GF}
      locCells γt loc v_loc' := by
  unfold locCells
  have hsize_loan : (Val.loanMut ℓ τ).sizeof = (Val.loanShr ℓ v₀).sizeof := by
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
  iintro ⟨⟨Hsz, Hc⟩, Hmut⟩
  icases ownValCellsOpt_lookup_acc vh_loan hlook_loan hnotShr_loan $$ Hc with ⟨%a?_l, _, Hloan, Hclose₁⟩
  icases ownValCellsOpt_loanShr_to_loanMut (τ := τ) $$ Hloan with HloanMut
  ihave Hc_mid := Hclose₁ $$ %(.loanMut ℓ τ) %v_mid [] HloanMut
  · ipureintro; exact ⟨hsize_loan, hupd_mid₁⟩
  icases ownValCellsOpt_lookup_acc vh_bor hlook_bor_mid hnotShr_bor $$ Hc_mid with ⟨%a?_b, _, Hbor, Hclose₂⟩
  icases ownValCellsOpt_borrowRes_to_borrowMut $$ [Hbor Hmut] with HborMut
  · iframe Hbor Hmut
  iframe Hsz
  iapply Hclose₂ $$ %(.borrowMut ℓ v) %v_loc'' [] HborMut
  ipureintro; exact ⟨rfl, hupd_mid₂⟩

/-- Basic update (`==∗`) on `LLBCThread γt` for `Reorg-Activate-Reserved` across two locations,
    plugging a detached mutable loan token `ℓ ↦mut[γt] v` into `.borrowMut ℓ v`. -/
theorem reorg_activateReserved_mut_bupd {γt : ThreadId}
    {loc_loan loc_bor : RtLoc} {v_loan v_bor v_loan' v_bor' v₀ v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hlook_loan : v_loan.lookup vh_loan = some (.loanShr ℓ v₀))
    (hlook_bor : v_bor.lookup vh_bor = some (.borrowRes ℓ))
    (hupd_loan : v_loan.update vh_loan (.loanMut ℓ τ) = some v_loan')
    (hupd_bor : v_bor.update vh_bor (.borrowMut ℓ v) = some v_bor')
    (hisLLBC : v.isLLBC = Bool.true := by rfl)
    (hsize : v₀.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ (loc_loan ↦llbc[γt] v_loan) -∗ (loc_bor ↦llbc[γt] v_bor) -∗
      (ℓ ↦mut[γt] v) ==∗
      LLBCThread γt ∗ (loc_loan ↦llbc[γt] v_loan') ∗ (loc_bor ↦llbc[γt] v_bor') := by
  iintro Hth Hpt_loan Hpt_bor Hmut
  imod (llbcThread_update_loc₂_bupd (P := ℓ ↦mut[γt] v) (Q := emp)
    (fun hll_b hll_l =>
      ⟨Val.update_isLLBC (w := .borrowMut ℓ v) hll_b hisLLBC hupd_bor,
       Val.update_isLLBC hll_l rfl hupd_loan⟩)
    (by
      iintro Hc_b Hc_l Hmut
      ihave ⟨Hc_b', Hc_l'⟩ := (locCells_activateReserved hlook_loan hlook_bor hupd_loan hupd_bor
        hsize hnotShr_loan hnotShr_bor) $$ [Hc_b Hc_l Hmut]
      · iframe Hc_b Hc_l Hmut
      imodintro
      iframe Hc_b' Hc_l')) $$ Hth Hpt_bor Hpt_loan Hmut with ⟨Hth', Hpt_bor', Hpt_loan', -⟩
  imodintro; iframe Hth' Hpt_loan' Hpt_bor'

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) for `Reorg-Activate-Reserved` across two
    locations with detached `ℓ ↦mut[γt] v`. -/
theorem reorg_activateReserved_mut {γt : ThreadId} {E : CoPset}
    {loc_loan loc_bor : RtLoc} {v_loan v_bor v_loan' v_bor' v₀ v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hlook_loan : v_loan.lookup vh_loan = some (.loanShr ℓ v₀))
    (hlook_bor : v_bor.lookup vh_bor = some (.borrowRes ℓ))
    (hupd_loan : v_loan.update vh_loan (.loanMut ℓ τ) = some v_loan')
    (hupd_bor : v_bor.update vh_bor (.borrowMut ℓ v) = some v_bor')
    (hisLLBC : v.isLLBC = Bool.true := by rfl)
    (hsize : v₀.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} (loc_loan ↦llbc[γt] v_loan) -∗ (loc_bor ↦llbc[γt] v_bor) -∗ (ℓ ↦mut[γt] v) -∗
      LUpd γt E iprop((loc_loan ↦llbc[γt] v_loan') ∗ (loc_bor ↦llbc[γt] v_bor')) :=
  LUpd_bupd₃ (reorg_activateReserved_mut_bupd hlook_loan hlook_bor hupd_loan hupd_bor
    hisLLBC hsize hnotShr_loan hnotShr_bor)

/-- Basic update (`==∗`) on `LLBCThread γt` for single-location `Reorg-Activate-Reserved`
    with detached `ℓ ↦mut[γt] v`. -/
theorem reorg_activateReserved_same_mut_bupd {γt : ThreadId}
    {loc : RtLoc} {v_loc v₁ v_loc' v₀ v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hdisj : vh_loan.Disjoint vh_bor)
    (hlook_loan : v_loc.lookup vh_loan = some (.loanShr ℓ v₀))
    (hlook_bor : v_loc.lookup vh_bor = some (.borrowRes ℓ))
    (hupd₁ : v_loc.update vh_bor (.borrowMut ℓ v) = some v₁)
    (hupd₂ : v₁.update vh_loan (.loanMut ℓ τ) = some v_loc')
    (hisLLBC : v.isLLBC = Bool.true := by rfl)
    (hsize : v₀.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ (loc ↦llbc[γt] v_loc) -∗ (ℓ ↦mut[γt] v) ==∗
      LLBCThread γt ∗ (loc ↦llbc[γt] v_loc') := by
  iintro Hth Hpt Hmut
  imod (llbcThread_update_loc_bupd (P := ℓ ↦mut[γt] v) (Q := emp)
    (fun hll =>
      Val.update_isLLBC (Val.update_isLLBC (w := .borrowMut ℓ v) hll hisLLBC hupd₁) rfl hupd₂)
    (by
      iintro Hc Hmut
      imodintro
      isplitr []
      · iapply (locCells_activateReserved_same hdisj hlook_loan hlook_bor hupd₁ hupd₂
          hsize hnotShr_loan hnotShr_bor)
        iframe Hc Hmut
      · itrivial)) $$ Hth Hpt Hmut with ⟨Hth', Hpt', -⟩
  imodintro; iframe Hth' Hpt'

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) for single-location `Reorg-Activate-Reserved`
    with detached `ℓ ↦mut[γt] v`. -/
theorem reorg_activateReserved_same_mut {γt : ThreadId} {E : CoPset}
    {loc : RtLoc} {v_loc v₁ v_loc' v₀ v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hdisj : vh_loan.Disjoint vh_bor)
    (hlook_loan : v_loc.lookup vh_loan = some (.loanShr ℓ v₀))
    (hlook_bor : v_loc.lookup vh_bor = some (.borrowRes ℓ))
    (hupd₁ : v_loc.update vh_bor (.borrowMut ℓ v) = some v₁)
    (hupd₂ : v₁.update vh_loan (.loanMut ℓ τ) = some v_loc')
    (hisLLBC : v.isLLBC = Bool.true := by rfl)
    (hsize : v₀.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} (loc ↦llbc[γt] v_loc) -∗ (ℓ ↦mut[γt] v) -∗
      LUpd γt E (loc ↦llbc[γt] v_loc') :=
  LUpd_bupd₂ (reorg_activateReserved_same_mut_bupd hdisj hlook_loan hlook_bor hupd₁ hupd₂
    hisLLBC hsize hnotShr_loan hnotShr_bor)

/-- Basic update (`==∗`) on `LLBCThread γt` for `Reorg-Activate-Reserved` across two locations
    on an unshared (`Freeze`) value `ShareRel v v`, requiring zero `↑syncN ⊆ E` mask! -/
theorem reorg_activateReserved_freeze_bupd {γt : ThreadId}
    {loc_loan loc_bor : RtLoc} {v_loan v_bor v_loan' v_bor' v₀ v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hrel : ShareRel v v)
    (hlook_loan : v_loan.lookup vh_loan = some (.loanShr ℓ v₀))
    (hlook_bor : v_bor.lookup vh_bor = some (.borrowRes ℓ))
    (hupd_loan : v_loan.update vh_loan (.loanMut ℓ τ) = some v_loan')
    (hupd_bor : v_bor.update vh_bor (.borrowMut ℓ v) = some v_bor')
    (hisLLBC : v.isLLBC = Bool.true := by rfl)
    (hsize : v₀.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ (loc_loan ↦llbc[γt] v_loan) -∗ (loc_bor ↦llbc[γt] v_bor) -∗
      (ℓ ↦shr[γt] v) ==∗
      LLBCThread γt ∗ (loc_loan ↦llbc[γt] v_loan') ∗ (loc_bor ↦llbc[γt] v_bor') := by
  iintro Hth Hpt_loan Hpt_bor Hshr
  ihave Hmut := (shrLoanTok_to_mutLoanTok_of_shareRel hrel) $$ Hshr
  iapply (reorg_activateReserved_mut_bupd hlook_loan hlook_bor hupd_loan hupd_bor
    hisLLBC hsize hnotShr_loan hnotShr_bor) $$ Hth Hpt_loan Hpt_bor Hmut

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) for `Reorg-Activate-Reserved` across two
    locations on an unshared (`Freeze`) value `ShareRel v v`. -/
theorem reorg_activateReserved_freeze {γt : ThreadId} {E : CoPset}
    {loc_loan loc_bor : RtLoc} {v_loan v_bor v_loan' v_bor' v₀ v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hrel : ShareRel v v)
    (hlook_loan : v_loan.lookup vh_loan = some (.loanShr ℓ v₀))
    (hlook_bor : v_bor.lookup vh_bor = some (.borrowRes ℓ))
    (hupd_loan : v_loan.update vh_loan (.loanMut ℓ τ) = some v_loan')
    (hupd_bor : v_bor.update vh_bor (.borrowMut ℓ v) = some v_bor')
    (hisLLBC : v.isLLBC = Bool.true := by rfl)
    (hsize : v₀.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} (loc_loan ↦llbc[γt] v_loan) -∗ (loc_bor ↦llbc[γt] v_bor) -∗ (ℓ ↦shr[γt] v) -∗
      LUpd γt E iprop((loc_loan ↦llbc[γt] v_loan') ∗ (loc_bor ↦llbc[γt] v_bor')) :=
  LUpd_bupd₃ (reorg_activateReserved_freeze_bupd hrel hlook_loan hlook_bor hupd_loan hupd_bor
    hisLLBC hsize hnotShr_loan hnotShr_bor)

/-- Basic update (`==∗`) on `LLBCThread γt` for single-location `Reorg-Activate-Reserved`
    on an unshared (`Freeze`) value `ShareRel v v`, requiring zero `↑syncN ⊆ E` mask! -/
theorem reorg_activateReserved_same_freeze_bupd {γt : ThreadId}
    {loc : RtLoc} {v_loc v₁ v_loc' v₀ v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hrel : ShareRel v v)
    (hdisj : vh_loan.Disjoint vh_bor)
    (hlook_loan : v_loc.lookup vh_loan = some (.loanShr ℓ v₀))
    (hlook_bor : v_loc.lookup vh_bor = some (.borrowRes ℓ))
    (hupd₁ : v_loc.update vh_bor (.borrowMut ℓ v) = some v₁)
    (hupd₂ : v₁.update vh_loan (.loanMut ℓ τ) = some v_loc')
    (hisLLBC : v.isLLBC = Bool.true := by rfl)
    (hsize : v₀.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ (loc ↦llbc[γt] v_loc) -∗ (ℓ ↦shr[γt] v) ==∗
      LLBCThread γt ∗ (loc ↦llbc[γt] v_loc') := by
  iintro Hth Hpt Hshr
  ihave Hmut := (shrLoanTok_to_mutLoanTok_of_shareRel hrel) $$ Hshr
  iapply (reorg_activateReserved_same_mut_bupd hdisj hlook_loan hlook_bor hupd₁ hupd₂
    hisLLBC hsize hnotShr_loan hnotShr_bor) $$ Hth Hpt Hmut

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) for single-location `Reorg-Activate-Reserved`
    on an unshared (`Freeze`) value `ShareRel v v`. -/
theorem reorg_activateReserved_same_freeze {γt : ThreadId} {E : CoPset}
    {loc : RtLoc} {v_loc v₁ v_loc' v₀ v : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hrel : ShareRel v v)
    (hdisj : vh_loan.Disjoint vh_bor)
    (hlook_loan : v_loc.lookup vh_loan = some (.loanShr ℓ v₀))
    (hlook_bor : v_loc.lookup vh_bor = some (.borrowRes ℓ))
    (hupd₁ : v_loc.update vh_bor (.borrowMut ℓ v) = some v₁)
    (hupd₂ : v₁.update vh_loan (.loanMut ℓ τ) = some v_loc')
    (hisLLBC : v.isLLBC = Bool.true := by rfl)
    (hsize : v₀.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} (loc ↦llbc[γt] v_loc) -∗ (ℓ ↦shr[γt] v) -∗
      LUpd γt E (loc ↦llbc[γt] v_loc') :=
  LUpd_bupd₂ (reorg_activateReserved_same_freeze_bupd hrel hdisj hlook_loan hlook_bor hupd₁ hupd₂
    hisLLBC hsize hnotShr_loan hnotShr_bor)

/-- General thread-local update (`LUpd γt E`, `↑syncN ⊆ E`) for `Reorg-Activate-Reserved` across
    two locations, unsharing `(ℓ ↦shr[γt] u_shr)` via `unshareValCells_gen` into `.borrowMut ℓ v_own`. -/
theorem reorg_activateReserved_gen {γt : ThreadId} {E : CoPset} (hsub : ↑syncN ⊆ E)
    {loc_loan loc_bor : RtLoc} {v_loan v_bor v_loan' v₀ u_shr : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hlook_loan : v_loan.lookup vh_loan = some (.loanShr ℓ v₀))
    (hlook_bor : v_bor.lookup vh_bor = some (.borrowRes ℓ))
    (hupd_loan : v_loan.update vh_loan (.loanMut ℓ τ) = some v_loan')
    (hisLLBC : u_shr.isLLBC = Bool.true := by rfl)
    (hsize : v₀.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} (loc_loan ↦llbc[γt] v_loan) -∗ (loc_bor ↦llbc[γt] v_bor) -∗ (ℓ ↦shr[γt] u_shr) -∗
      LUpd γt E iprop(∃ v_own v_bor',
        ⌜ShareRel v_own u_shr ∧ v_own.isLLBC = Bool.true ∧
          v_own.hasOuterLoan = u_shr.hasOuterLoan ∧ v_own.hasNoLoanShr = u_shr.hasNoLoanShr ∧
          v_bor.update vh_bor (.borrowMut ℓ v_own) = some v_bor'⌝ ∗
        (loc_loan ↦llbc[γt] v_loan') ∗ (loc_bor ↦llbc[γt] v_bor')) := by
  unfold LUpd
  iintro Hpt_loan Hpt_bor Hshr Hth
  imod (shrLoanTok_unshare_gen hsub) $$ Hshr with ⟨%v_own, %hp, Hmut⟩
  have hv_llbc : v_own.isLLBC = Bool.true := hp.2.1.trans hisLLBC
  obtain ⟨v_bor', hupd_bor, _⟩ := Val.update_lookup_self v_bor vh_bor hlook_bor (.borrowMut ℓ v_own)
  imod (reorg_activateReserved_mut_bupd hlook_loan hlook_bor hupd_loan hupd_bor
    hv_llbc hsize hnotShr_loan hnotShr_bor) $$ Hth Hpt_loan Hpt_bor Hmut
    with ⟨Hth', Hpt_loan', Hpt_bor'⟩
  imodintro
  iframe Hth'
  iexists v_own, v_bor'
  iframe Hpt_loan' Hpt_bor'
  ipureintro
  exact ⟨hp.1, hv_llbc, hp.2.2.1, hp.2.2.2, hupd_bor⟩

/-- Thread-local update (`LUpd γt E`, `↑syncN ⊆ E`) for `Reorg-Activate-Reserved` across two
    locations, invoking `unshareValCells` on `(ℓ ↦shr[γt] u_shr)`. -/
theorem reorg_activateReserved {γt : ThreadId} {E : CoPset} (hsub : ↑syncN ⊆ E)
    {loc_loan loc_bor : RtLoc} {v_loan v_bor v_loan' v₀ u_shr : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hlook_loan : v_loan.lookup vh_loan = some (.loanShr ℓ v₀))
    (hlook_bor : v_bor.lookup vh_bor = some (.borrowRes ℓ))
    (hupd_loan : v_loan.update vh_loan (.loanMut ℓ τ) = some v_loan')
    (hisLLBC : u_shr.isLLBC = Bool.true := by rfl)
    (hloan : u_shr.hasOuterLoan = Bool.false := by rfl)
    (hnoShr : u_shr.hasNoLoanShr = Bool.true := by rfl)
    (hsize : v₀.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} (loc_loan ↦llbc[γt] v_loan) -∗ (loc_bor ↦llbc[γt] v_bor) -∗ (ℓ ↦shr[γt] u_shr) -∗
      LUpd γt E iprop(∃ v_own v_bor',
        ⌜ShareRel v_own u_shr ∧ v_own.isLLBC = Bool.true ∧
          v_own.hasOuterLoan = Bool.false ∧ v_own.hasNoLoanShr = Bool.true ∧
          v_bor.update vh_bor (.borrowMut ℓ v_own) = some v_bor'⌝ ∗
        (loc_loan ↦llbc[γt] v_loan') ∗ (loc_bor ↦llbc[γt] v_bor')) := by
  unfold LUpd
  iintro Hpt_loan Hpt_bor Hshr Hth
  ihave Hlup := (reorg_activateReserved_gen hsub hlook_loan hlook_bor hupd_loan
    hisLLBC hsize hnotShr_loan hnotShr_bor) $$ Hpt_loan Hpt_bor Hshr
  ieval (unfold LUpd) at Hlup
  imod Hlup $$ Hth with ⟨Hth', %v_own, %v_bor', %hp, Hpts⟩
  imodintro
  iframe Hth'
  iexists v_own, v_bor'
  iframe Hpts
  ipureintro
  exact ⟨hp.1, hp.2.1, hp.2.2.1.trans hloan, hp.2.2.2.1.trans hnoShr, hp.2.2.2.2⟩

/-- General thread-local update (`LUpd γt E`, `↑syncN ⊆ E`) for single-location
    `Reorg-Activate-Reserved`, unsharing `(ℓ ↦shr[γt] u_shr)` via `unshareValCells_gen`. -/
theorem reorg_activateReserved_same_gen {γt : ThreadId} {E : CoPset} (hsub : ↑syncN ⊆ E)
    {loc : RtLoc} {v_loc v₀ u_shr : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hdisj : vh_loan.Disjoint vh_bor)
    (hlook_loan : v_loc.lookup vh_loan = some (.loanShr ℓ v₀))
    (hlook_bor : v_loc.lookup vh_bor = some (.borrowRes ℓ))
    (hisLLBC : u_shr.isLLBC = Bool.true := by rfl)
    (hsize : v₀.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} (loc ↦llbc[γt] v_loc) -∗ (ℓ ↦shr[γt] u_shr) -∗
      LUpd γt E iprop(∃ v_own v₁ v_loc',
        ⌜ShareRel v_own u_shr ∧ v_own.isLLBC = Bool.true ∧
          v_own.hasOuterLoan = u_shr.hasOuterLoan ∧ v_own.hasNoLoanShr = u_shr.hasNoLoanShr ∧
          v_loc.update vh_bor (.borrowMut ℓ v_own) = some v₁ ∧
          v₁.update vh_loan (.loanMut ℓ τ) = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc')) := by
  unfold LUpd
  iintro Hpt Hshr Hth
  imod (shrLoanTok_unshare_gen hsub) $$ Hshr with ⟨%v_own, %hp, Hmut⟩
  have hv_llbc : v_own.isLLBC = Bool.true := hp.2.1.trans hisLLBC
  obtain ⟨v₁, hupd₁, _⟩ := Val.update_lookup_self v_loc vh_bor hlook_bor (.borrowMut ℓ v_own)
  have hlook_loan₁ : v₁.lookup vh_loan = some (.loanShr ℓ v₀) := by
    rw [Val.lookup_of_update_disjoint hdisj.symm hupd₁, hlook_loan]
  obtain ⟨v_loc', hupd₂, _⟩ := Val.update_lookup_self v₁ vh_loan hlook_loan₁ (.loanMut ℓ τ)
  imod (reorg_activateReserved_same_mut_bupd hdisj hlook_loan hlook_bor hupd₁ hupd₂
    hv_llbc hsize hnotShr_loan hnotShr_bor) $$ Hth Hpt Hmut with ⟨Hth', Hpt'⟩
  imodintro
  iframe Hth'
  iexists v_own, v₁, v_loc'
  iframe Hpt'
  ipureintro
  exact ⟨hp.1, hv_llbc, hp.2.2.1, hp.2.2.2, hupd₁, hupd₂⟩

/-- Thread-local update (`LUpd γt E`, `↑syncN ⊆ E`) for single-location `Reorg-Activate-Reserved`,
    invoking `unshareValCells` on `(ℓ ↦shr[γt] u_shr)`. -/
theorem reorg_activateReserved_same {γt : ThreadId} {E : CoPset} (hsub : ↑syncN ⊆ E)
    {loc : RtLoc} {v_loc v₀ u_shr : Val}
    {vh_loan vh_bor : ValHole} {ℓ : Loan} {τ : Ty}
    (hdisj : vh_loan.Disjoint vh_bor)
    (hlook_loan : v_loc.lookup vh_loan = some (.loanShr ℓ v₀))
    (hlook_bor : v_loc.lookup vh_bor = some (.borrowRes ℓ))
    (hisLLBC : u_shr.isLLBC = Bool.true := by rfl)
    (hloan : u_shr.hasOuterLoan = Bool.false := by rfl)
    (hnoShr : u_shr.hasNoLoanShr = Bool.true := by rfl)
    (hsize : v₀.sizeof = τ.sizeof := by rfl)
    (hnotShr_loan : vh_loan.insideSharedValue = Bool.false := by rfl)
    (hnotShr_bor : vh_bor.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} (loc ↦llbc[γt] v_loc) -∗ (ℓ ↦shr[γt] u_shr) -∗
      LUpd γt E iprop(∃ v_own v₁ v_loc',
        ⌜ShareRel v_own u_shr ∧ v_own.isLLBC = Bool.true ∧
          v_own.hasOuterLoan = Bool.false ∧ v_own.hasNoLoanShr = Bool.true ∧
          v_loc.update vh_bor (.borrowMut ℓ v_own) = some v₁ ∧
          v₁.update vh_loan (.loanMut ℓ τ) = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc')) := by
  unfold LUpd
  iintro Hpt Hshr Hth
  ihave Hlup := (reorg_activateReserved_same_gen hsub hdisj hlook_loan hlook_bor
    hisLLBC hsize hnotShr_loan hnotShr_bor) $$ Hpt Hshr
  ieval (unfold LUpd) at Hlup
  imod Hlup $$ Hth with ⟨Hth', %v_own, %v₁, %v_loc', %hp, Hpt'⟩
  imodintro
  iframe Hth'
  iexists v_own, v₁, v_loc'
  iframe Hpt'
  ipureintro
  exact ⟨hp.1, hp.2.1, hp.2.2.1.trans hloan, hp.2.2.2.1.trans hnoShr, hp.2.2.2.2⟩

end ReorgActivateReserved

/-! ## Section 8: Shared Loan Creation & 0-Cell In-Loan Updates -/

section SharedLoanUpdates

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) creating a fresh detached shared loan
    `.loanShr ℓ_fresh v` (`ℓ_fresh ∉ L`) at `(loc, vh)` and returning
    `(loc ↦llbc[γt] v_loc') ∗ (ℓ_fresh ↦addr a) ∗ (ℓ_fresh ↦shr[γt] u_shr)`. -/
theorem reorg_create_shr_loan_cofinite (L : List Loan) {γt : ThreadId} {E : CoPset}
    {loc : RtLoc} {v_loc v : Val} {vh : ValHole} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some v)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc[γt] v_loc) -∗
      LUpd γt E iprop(∃ ℓ_fresh u_shr v_loc',
        ⌜ℓ_fresh ∉ L ∧ ShareRel v u_shr ∧
          v_loc.update vh (.loanShr ℓ_fresh v) = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc') ∗
        (ℓ_fresh ↦addr a) ∗
        (ℓ_fresh ↦shr[γt] u_shr)) := by
  unfold LUpd
  iintro #Hha Hpt Hth
  have Hstep :
      ∀ (hll_loc : v_loc.isLLBC = Bool.true),
        ⊢@{IProp GF} locCells γt loc v_loc -∗ HasHoleAddr loc v_loc vh a ={E}=∗
          ∃ v_loc', ⌜v_loc'.isLLBC = Bool.true⌝ ∗ locCells γt loc v_loc' ∗
            (∃ ℓ_fresh u_shr,
              ⌜ℓ_fresh ∉ L ∧ ShareRel v u_shr ∧
                v_loc.update vh (.loanShr ℓ_fresh v) = some v_loc'⌝ ∗
              (ℓ_fresh ↦addr a) ∗
              (ℓ_fresh ↦shr[γt] u_shr)) := by
    intro hll_loc
    have hisLLBC_v : v.isLLBC = Bool.true := Val.lookup_isLLBC hll_loc hlook
    iintro Hc #Hha
    ieval (unfold locCells) at Hc
    icases Hc with ⟨Hsz, Hv_root⟩
    icases ownValCellsOpt_lookup_addr_acc vh hlook hnotShr $$ Hha Hv_root with ⟨Hv, Hclose_v⟩
    imod (loanAddrTok_alloc_cofinite L a) with ⟨%ℓ_fresh, %hnotL, #Htok⟩
    imod (shareValCells_gen hisLLBC_v) $$ Hv with ⟨%u_shr, %hrel, Hshr⟩
    obtain ⟨v_loc', hupd, _⟩ := Val.update_lookup_self v_loc vh hlook (.loanShr ℓ_fresh v)
    have hsz_loc' : v_loc'.sizeof = v_loc.sizeof := Val.update_sizeof_eq hlook hupd rfl
    have hisLLBC_loc' : v_loc'.isLLBC = Bool.true :=
      Val.update_isLLBC (w := .loanShr ℓ_fresh v) hll_loc hisLLBC_v hupd
    imodintro
    iexists v_loc'
    isplit; · ipureintro; exact hisLLBC_loc'
    isplitl [Hsz Hclose_v]
    · unfold locCells
      rw [hsz_loc']
      iframe Hsz
      iapply Hclose_v $$ %(.loanShr ℓ_fresh v) %v_loc' []
      · ipureintro; exact ⟨rfl, hupd⟩
      · dsimp only [ownValCells]; iexact Htok
    · iexists ℓ_fresh, u_shr
      isplit; · ipureintro; exact ⟨hnotL, hrel, hupd⟩
      iframe Htok
      unfold shrLoanTok
      iexists a; iframe Htok Hshr
  imod (llbcThread_update_loc_fupd Hstep) $$ Hth Hpt Hha with
    ⟨Hth', %v_loc', Hpt', %ℓ_fresh, %u_shr, %hp, #Htok, Hshr⟩
  imodintro
  iframe Hth'
  iexists ℓ_fresh, u_shr, v_loc'
  iframe Hpt' Htok Hshr
  ipureintro; exact hp

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) creating a fresh detached shared loan
    `.loanShr ℓ_fresh v` at `(loc, vh)` and returning
    `(loc ↦llbc[γt] v_loc') ∗ (ℓ_fresh ↦addr a) ∗ (ℓ_fresh ↦shr[γt] u_shr)`. -/
theorem reorg_create_shr_loan {γt : ThreadId} {E : CoPset}
    {loc : RtLoc} {v_loc v : Val} {vh : ValHole} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some v)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc[γt] v_loc) -∗
      LUpd γt E iprop(∃ ℓ_fresh u_shr v_loc',
        ⌜ShareRel v u_shr ∧ v_loc.update vh (.loanShr ℓ_fresh v) = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc') ∗
        (ℓ_fresh ↦addr a) ∗
        (ℓ_fresh ↦shr[γt] u_shr)) := by
  unfold LUpd
  iintro #Hha Hpt Hth
  ihave Hlup := (reorg_create_shr_loan_cofinite (E := E) [] hlook hnotShr) $$ Hha Hpt
  ieval (unfold LUpd) at Hlup
  imod Hlup $$ Hth with ⟨Hth', %ℓ_fresh, %u_shr, %v_loc', ⟨-, %hrel, %hupd⟩, Hrest⟩
  imodintro
  iframe Hth'
  iexists ℓ_fresh, u_shr, v_loc'
  iframe Hrest
  ipureintro; exact ⟨hrel, hupd⟩

/-- Basic update (`==∗`) on `LLBCThread γt` creating a fresh detached shared loan `.loanShr ℓ_fresh v`
    when `ShareRel v v` (`Freeze` / unshared value). -/
theorem reorg_create_shr_loan_freeze_bupd {γt : ThreadId}
    {loc : RtLoc} {v_loc v : Val} {vh : ValHole} {a : PL.Addr}
    (hrel : ShareRel v v)
    (hlook : v_loc.lookup vh = some v)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc[γt] v_loc) ==∗
      LLBCThread γt ∗
      ∃ ℓ_fresh v_loc',
        ⌜v_loc.update vh (.loanShr ℓ_fresh v) = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc') ∗
        (ℓ_fresh ↦addr a) ∗
        (ℓ_fresh ↦shr[γt] v) := by
  unfold LLBCThread pointsToLoc
  iintro ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩ #Hha Hpt
  icases ghost_map_lookup $$ Hloc Hpt with %hget
  have hll_loc := hwf loc v_loc hget
  have hll_v := Val.lookup_isLLBC hll_loc hlook
  icases ownStateCells_insert_acc hget $$ Hcells with ⟨Hc_root, Hclose_s⟩
  ieval (unfold locCells) at Hc_root
  icases Hc_root with ⟨Hsz, Hv_root⟩
  icases ownValCellsOpt_lookup_addr_acc vh hlook hnotShr $$ Hha Hv_root with ⟨Hv, Hclose_v⟩
  imod (loanAddrTok_alloc a) with ⟨%ℓ_fresh, #Htok⟩
  obtain ⟨v_loc', hupd, _⟩ := Val.update_lookup_self v_loc vh hlook (.loanShr ℓ_fresh v)
  have hsz_loc' : v_loc'.sizeof = v_loc.sizeof := Val.update_sizeof_eq hlook hupd rfl
  have hll_loc' : v_loc'.isLLBC = Bool.true :=
    Val.update_isLLBC (w := .loanShr ℓ_fresh v) hll_loc hll_v hupd
  imod ghost_map_update v_loc' $$ Hloc Hpt with ⟨Hloc', Hpt'⟩
  imodintro
  isplitr [Hpt' Hv]
  · iexists (Ω.set loc v_loc')
    iframe Hna
    isplit; · ipureintro; exact RtStateWF.update_loc hwf hll_loc'
    isplitl [Hloc']
    · dsimp only [RtStateLLBC.set]; iexact Hloc'
    · iapply Hclose_s $$ %v_loc'
      unfold locCells
      rw [hsz_loc']
      iframe Hsz
      iapply Hclose_v $$ %(.loanShr ℓ_fresh v) %v_loc' []
      · ipureintro; exact ⟨rfl, hupd⟩
      · dsimp only [ownValCells]; iexact Htok
  · iexists ℓ_fresh, v_loc'
    iframe Hpt' Htok
    isplit; · ipureintro; exact hupd
    unfold shrLoanTok
    iexists a; iframe Htok
    iapply (ownValCells_to_shrValCells_of_shareRel hrel) $$ Hv

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) creating a fresh detached shared loan
    `.loanShr ℓ_fresh v` when `ShareRel v v`. -/
theorem reorg_create_shr_loan_freeze {γt : ThreadId} {E : CoPset}
    {loc : RtLoc} {v_loc v : Val} {vh : ValHole} {a : PL.Addr}
    (hrel : ShareRel v v)
    (hlook : v_loc.lookup vh = some v)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc[γt] v_loc) -∗
      LUpd γt E iprop(∃ ℓ_fresh v_loc',
        ⌜v_loc.update vh (.loanShr ℓ_fresh v) = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc') ∗
        (ℓ_fresh ↦addr a) ∗
        (ℓ_fresh ↦shr[γt] v)) :=
  LUpd_bupd₂ (reorg_create_shr_loan_freeze_bupd hrel hlook hnotShr)

/-- Read-only extraction of `ℓ ↦addr a` from `.loanShr ℓ v` at `(loc, vh)` under `LLBCThread γt`
    (works for any `dq : DFrac`, 0-step basic update). -/
theorem reorg_loanShr_addr_bupd {γt : ThreadId}
    {loc : RtLoc} {dq : DFrac} {v_loc v : Val} {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some (.loanShr ℓ v))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc[γt]{dq} v_loc) ==∗
      LLBCThread γt ∗ (loc ↦llbc[γt]{dq} v_loc) ∗ (ℓ ↦addr a) := by
  unfold LLBCThread pointsToLoc
  iintro ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩ #Hha Hpt
  icases ghost_map_lookup $$ Hloc Hpt with %hget
  icases ownStateCells_valCellsOpt_lookup_acc hget $$ Hcells with ⟨Hsz, Hv, Hclose_s⟩
  icases ownValCellsOpt_lookup_self_acc vh hlook hnotShr $$ Hha Hv with ⟨Htok, Hclose_v⟩
  ieval (dsimp only [ownValCells]) at Htok
  icases Htok with #Htok
  imodintro
  iframe Hpt Htok
  iexists Ω
  iframe Hloc Hna
  isplit; · ipureintro; exact hwf
  iapply Hclose_s $$ Hsz
  iapply Hclose_v
  dsimp only [ownValCells]
  iexact Htok

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) extracting `ℓ ↦addr a` from `.loanShr ℓ v`
    at `(loc, vh)`. -/
theorem reorg_loanShr_addr {γt : ThreadId} {E : CoPset}
    {loc : RtLoc} {dq : DFrac} {v_loc v : Val} {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some (.loanShr ℓ v))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc[γt]{dq} v_loc) -∗
      LUpd γt E iprop((loc ↦llbc[γt]{dq} v_loc) ∗ (ℓ ↦addr a)) :=
  LUpd_bupd₂ (reorg_loanShr_addr_bupd hlook hnotShr)

/-- 0-cell basic update (`==∗`) on `LLBCThread γt` updating `.loanShr ℓ v` to `.loanShr ℓ v'`
    at ANY hole `vh` (even nested inside shared loans!) when `v'.isLLBC = Bool.true` and
    `v'.sizeof = v.sizeof`. -/
theorem ghost_update_inside_loanShr_bupd {γt : ThreadId}
    {loc : RtLoc} {v_loc v_loc' v v' : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v_loc.lookup vh = some (.loanShr ℓ v))
    (hupd : v_loc.update vh (.loanShr ℓ v') = some v_loc')
    (hisLLBC : v'.isLLBC = Bool.true)
    (hsize : v'.sizeof = v.sizeof := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ (loc ↦llbc[γt] v_loc) ==∗
      LLBCThread γt ∗ (loc ↦llbc[γt] v_loc') := by
  iintro Hth Hpt
  have hsz_loc' : v_loc'.sizeof = v_loc.sizeof :=
    Val.update_sizeof_eq hlook hupd (by simp [Val.sizeof, hsize])
  imod (llbcThread_update_loc_bupd (P := emp) (Q := emp)
    (fun hll => Val.update_isLLBC (w := .loanShr ℓ v') hll hisLLBC hupd)
    (by
      iintro Hc _
      ieval (unfold locCells) at Hc
      icases Hc with ⟨Hsz, Hc⟩
      imodintro
      isplitr []
      · unfold locCells
        rw [hsz_loc']
        iframe Hsz
        iapply (ownValCellsOpt_update_loanShr hlook hupd hsize) $$ Hc
      · itrivial)) $$ Hth Hpt [] with ⟨Hth', Hpt', -⟩
  · itrivial
  imodintro; iframe Hth' Hpt'

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) updating `.loanShr ℓ v` to `.loanShr ℓ v'`
    at ANY hole `vh` when `v'.isLLBC = Bool.true` and `v'.sizeof = v.sizeof`. -/
theorem ghost_update_inside_loanShr {γt : ThreadId} {E : CoPset}
    {loc : RtLoc} {v_loc v_loc' v v' : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v_loc.lookup vh = some (.loanShr ℓ v))
    (hupd : v_loc.update vh (.loanShr ℓ v') = some v_loc')
    (hisLLBC : v'.isLLBC = Bool.true)
    (hsize : v'.sizeof = v.sizeof := by rfl) :
    ⊢@{IProp GF} (loc ↦llbc[γt] v_loc) -∗ LUpd γt E (loc ↦llbc[γt] v_loc') :=
  LUpd_bupd (ghost_update_inside_loanShr_bupd hlook hupd hisLLBC hsize)

/-- 0-cell basic update (`==∗`) on `LLBCThread γt` updating any sub-value `u` to `w`
    strictly inside a shared loan (`vh.insideSharedValue = Bool.true`) when `w.isLLBC = Bool.true`
    and `w.sizeof = u.sizeof`. -/
theorem ghost_update_inside_sharedValue_bupd {γt : ThreadId}
    {loc : RtLoc} {v_loc v_loc' u w : Val} {vh : ValHole}
    (hlook : v_loc.lookup vh = some u)
    (hupd : v_loc.update vh w = some v_loc')
    (hisLLBC : w.isLLBC = Bool.true)
    (hsize : w.sizeof = u.sizeof := by rfl)
    (hinShr : vh.insideSharedValue = Bool.true := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ (loc ↦llbc[γt] v_loc) ==∗
      LLBCThread γt ∗ (loc ↦llbc[γt] v_loc') := by
  iintro Hth Hpt
  have hsz_loc' : v_loc'.sizeof = v_loc.sizeof := Val.update_sizeof_eq hlook hupd hsize
  imod (llbcThread_update_loc_bupd (P := emp) (Q := emp)
    (fun hll => Val.update_isLLBC hll hisLLBC hupd)
    (by
      iintro Hc _
      ieval (unfold locCells) at Hc
      icases Hc with ⟨Hsz, Hc⟩
      imodintro
      isplitr []
      · unfold locCells
        rw [hsz_loc']
        iframe Hsz
        iapply (ownValCellsOpt_update_insideSharedValue hlook hupd hsize hinShr) $$ Hc
      · itrivial)) $$ Hth Hpt [] with ⟨Hth', Hpt', -⟩
  · itrivial
  imodintro; iframe Hth' Hpt'

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) updating any sub-value `u` to `w`
    strictly inside a shared loan (`vh.insideSharedValue = Bool.true`). -/
theorem ghost_update_inside_sharedValue {γt : ThreadId} {E : CoPset}
    {loc : RtLoc} {v_loc v_loc' u w : Val} {vh : ValHole}
    (hlook : v_loc.lookup vh = some u)
    (hupd : v_loc.update vh w = some v_loc')
    (hisLLBC : w.isLLBC = Bool.true)
    (hsize : w.sizeof = u.sizeof := by rfl)
    (hinShr : vh.insideSharedValue = Bool.true := by rfl) :
    ⊢@{IProp GF} (loc ↦llbc[γt] v_loc) -∗ LUpd γt E (loc ↦llbc[γt] v_loc') :=
  LUpd_bupd (ghost_update_inside_sharedValue_bupd hlook hupd hisLLBC hsize hinShr)

end SharedLoanUpdates

end LeanDev.LLBC.Iris
