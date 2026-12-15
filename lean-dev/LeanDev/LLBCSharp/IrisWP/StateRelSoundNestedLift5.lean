import LeanDev.LLBCSharp.IrisWP.StateRelSoundNestedLift4

/-!
# Stage 1b Nested Lifting of `toAbs` (`StateRelSoundNestedLift5`)

Lifts Stage 1a `StateRelITree.toAbs` directly onto `NestedReorgBaseWF` and
`OwnStateNestedBaseFrameAt` (without `StateNoNestedRef`, `noPendingProjs`, or `noWaitsOn`),
producing `stateRel_toAbs_nested_sound`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

section NestedToAbs

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-! ### Small Pure & Separation-Logic Helpers -/

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private def toTypedSlot_toabs (p : Loan × Ty) : Loan × DataTy :=
  (p.1, eraseTyData p.2)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private def slotListSep_toabs {α : Type} (P : α → DataVal → IProp GF) :
    List α → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | [], _ :: _ => iprop(False)
  | _ :: _, [] => iprop(False)
  | x :: xs, hv :: hvs => iprop(P x hv ∗ slotListSep_toabs P xs hvs)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem slotListSep_append_toabs {α : Type} (P : α → DataVal → IProp GF) :
    ∀ {xs₀ xs₁ : List α} {hvs₀ hvs₁ : List DataVal},
      xs₀.length = hvs₀.length →
      slotListSep_toabs P (xs₀ ++ xs₁) (hvs₀ ++ hvs₁) ⊣⊢
        slotListSep_toabs P xs₀ hvs₀ ∗ slotListSep_toabs P xs₁ hvs₁
  | [], _, [], _, _ => (BI.emp_sep).symm
  | [], _, _ :: _, _, h => by cases h
  | _ :: _, _, [], _, h => by cases h
  | x :: xs₀, xs₁, hv :: hvs₀, hvs₁, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    dsimp only [slotListSep_toabs]
    exact (BI.sep_congr_right (slotListSep_append_toabs P hlen)).trans BI.sep_assoc.symm

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absMutLoanInputs_eq_slotListSep_toabs (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan) :
    ∀ (slots : List (Loan × Ty)) (hvs : List DataVal),
      absMutLoanInputs (GF := GF) γt L slots hvs =
        slotListSep_toabs (fun p hv => iprop(∃ (v_llbc : LLBC.Val),
          ((L p.1) ↦mut[γt] v_llbc) ∗ ⌜OwnPlainValTy p.2 v_llbc hv⌝)) slots hvs
  | [], [] => rfl
  | [], _ :: _ => by simp [absMutLoanInputs, slotListSep_toabs]
  | _ :: _, [] => by simp [absMutLoanInputs, slotListSep_toabs]
  | (ℓ, τ) :: rest, hv :: hvs => by
    dsimp only [absMutLoanInputs, slotListSep_toabs]
    rw [absMutLoanInputs_eq_slotListSep_toabs γt L rest hvs]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem lookupLoanDataVal_append_left_toabs {s₁ s₂ : List (Loan × Ty)} {h₁ h₂ : List DataVal}
    (hlen : s₁.length = h₁.length) {p : Loan × Ty} (hp : p ∈ s₁) :
    lookupLoanDataVal ((s₁.map toTypedSlot_toabs ++ s₂.map toTypedSlot_toabs).zip (h₁ ++ h₂))
        (toTypedSlot_toabs p) =
      lookupLoanDataVal ((s₁.map toTypedSlot_toabs).zip h₁) (toTypedSlot_toabs p) := by
  induction s₁ generalizing h₁ with
  | nil => cases hp
  | cons q s₁ ih =>
    cases h₁ with
    | nil => cases hlen
    | cons hv h₁ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.map_cons, List.cons_append, List.zip_cons_cons, lookupLoanDataVal,
        List.findSome?_cons]
      by_cases he : toTypedSlot_toabs q = toTypedSlot_toabs p
      · simp [he]
      · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact absurd rfl he
        · exact ih hlen hp'

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem lookupLoanDataVal_append_right_toabs {s₁ s₂ : List (Loan × Ty)} {h₁ h₂ : List DataVal}
    (hlen : s₁.length = h₁.length) {p : Loan × Ty} (hnot : p.1 ∉ s₁.map Prod.fst) :
    lookupLoanDataVal ((s₁.map toTypedSlot_toabs ++ s₂.map toTypedSlot_toabs).zip (h₁ ++ h₂))
        (toTypedSlot_toabs p) =
      lookupLoanDataVal ((s₂.map toTypedSlot_toabs).zip h₂) (toTypedSlot_toabs p) := by
  induction s₁ generalizing h₁ with
  | nil => cases h₁ with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons q s₁ ih =>
    cases h₁ with
    | nil => cases hlen
    | cons hv h₁ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      simp only [List.map_cons, List.cons_append, List.zip_cons_cons, lookupLoanDataVal,
        List.findSome?_cons]
      have hne : toTypedSlot_toabs q ≠ toTypedSlot_toabs p := fun he => by
        apply hnot.1
        have := congrArg Prod.fst he
        dsimp only [toTypedSlot_toabs] at this
        exact this.symm
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hlen hnot.2

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nodup_of_count_le_one_toabs {α : Type} [DecidableEq α] {xs : List α}
    (h : ∀ x : α, xs.count x ≤ 1) : xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih fun y => ?_⟩
    · have hc := h x
      have hp : 0 < xs.count x := List.count_pos_iff.mpr hm
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hc
      omega
    · have hc := h y
      simp only [List.count_cons] at hc
      omega

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem loansMutData_eq_map_toabs (A : RegionAbs) :
    A.loansMutData = (regionAbsLoanMutTys A).map toTypedSlot_toabs := by
  dsimp only [RegionAbs.loansMutData, regionAbsLoanMutTys]
  rw [List.map_flatMap]; congr 1; funext v
  induction v <;> simp [Val.activeLoansMutData, activeLoanMutTys, toTypedSlot_toabs, *]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem borrowsMutData_eq_map_toabs (A : RegionAbs) :
    A.borrowsMutData = (regionAbsBorrowMutTys A).map toTypedSlot_toabs := by
  dsimp only [RegionAbs.borrowsMutData, regionAbsBorrowMutTys]
  rw [List.map_flatMap]; congr 1; funext v
  induction v <;> simp [Val.activeBorrowsMutData, activeBorrowMutTys, toTypedSlot_toabs, *]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem loansMutData_length_toabs (A : RegionAbs) :
    A.loansMutData.length = A.numLoansMut := RegionAbs.loansMutData_length A

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem borrowsMutData_length_toabs (A : RegionAbs) :
    A.borrowsMutData.length = A.numBorrowsMut := RegionAbs.borrowsMutData_length A

private theorem OwnAbsListNested.pushAbsList_toabs {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    (abs₀ abs₁ : List RegionAbs)
    (extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF)))
    (extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut (abs₀ ++ abs₁)
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊣⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs₀
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ∗
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs₁
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
  dsimp only [OwnAbsListNested]
  exact BI.BigSepL.bigSepL_append

private theorem OwnAbsListNested.congr_extra_toabs {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs}
    {extraOuts₀ extraOuts₁ extraIn₀ extraIn₁ : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts₀ extraShrOuts₁ extraShrIn₀ extraShrIn₁ : AbsId → List (AbsId × IProp GF)}
    (heo : ∀ A ∈ abs, extraOuts₁ A.absId = extraOuts₀ A.absId)
    (hei : ∀ A ∈ abs, extraIn₁ A.absId = extraIn₀ A.absId)
    (heso : ∀ A ∈ abs, extraShrOuts₁ A.absId = extraShrOuts₀ A.absId)
    (hesi : ∀ A ∈ abs, extraShrIn₁ A.absId = extraShrIn₀ A.absId) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOuts₀ extraIn₀ extraShrOuts₀ extraShrIn₀ ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOuts₁ extraIn₁ extraShrOuts₁ extraShrIn₁ := by
  dsimp only [OwnAbsListNested]
  refine BI.BigSepL.bigSepL_mono fun {k A} hget => ?_
  have hmem := List.mem_of_getElem? hget
  rw [heo A hmem, hei A hmem, heso A hmem, hesi A hmem]

/-! ### Outer-loan & Reconstruction Helpers -/

private theorem toabs_ownValCellsNoAddr_noOuterLoan_lift {γt : LLBC.ThreadId} :
    ∀ (v : LLBC.Val), LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v ⊢ ⌜v.hasOuterLoan = Bool.false⌝
  | .lit _ | .rawPtr _ _ | .bot _ | .borrowShr _ | .borrowRes _ | .borrowMut _ _
  | .unsafeCell _ _ _ | .adt _ _ _ _ => by
      iintro _; ipureintro; rfl
  | .pair v₀ v₁ => by
      dsimp only [LLBC.Iris.ownValCellsNoAddr]
      iintro ⟨H₀, H₁⟩
      icases toabs_ownValCellsNoAddr_noOuterLoan_lift v₀ $$ H₀ with %h₀
      icases toabs_ownValCellsNoAddr_noOuterLoan_lift v₁ $$ H₁ with %h₁
      ipureintro; simp [LLBC.Val.hasOuterLoan, h₀, h₁]
  | .left v _ | .right v _ => by
      dsimp only [LLBC.Iris.ownValCellsNoAddr]
      iintro H; icases toabs_ownValCellsNoAddr_noOuterLoan_lift v $$ H with %h
      ipureintro; simpa [LLBC.Val.hasOuterLoan] using h
  | .loanMut _ _ | .loanShr _ _ | .loc _ _ | .ptr _
  | .unsafeCellShr _ _ _ | .adtShr _ _ _ => by
      dsimp only [LLBC.Iris.ownValCellsNoAddr]; iintro %h; exact h.elim

private theorem OwnValLoanFrac.toabs_hasOuterLoan_lift {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} :
    ∀ {f_bor f_loan : FracMap} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal},
      OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
        ⌜v_llbc.hasOuterLoan = Bool.false → v.hasOuterLoan = Bool.false⌝ := by
  intro f_bor f_loan v; induction v generalizing f_bor f_loan with
  | loanMut ℓ τ =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%τ_llbc, %heq, _⟩; subst heq; ipureintro; intro h; simp [LLBC.Val.hasOuterLoan] at h
  | loanShr ℓ w _ =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%_, %_, %_, %_, %_, ⟨%_, %heq, _⟩, _⟩; subst heq; ipureintro; intro h
    simp [LLBC.Val.hasOuterLoan] at h
  | pair v₀ v₁ ih₀ ih₁ =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %u₁, %_, %_, %_, %_, %_, %_, ⟨%heq, _⟩, H₀, H₁⟩; subst heq
    icases ih₀ $$ H₀ with %g₀; icases ih₁ $$ H₁ with %g₁
    ipureintro; intro h
    simp only [LLBC.Val.hasOuterLoan, Bool.or_eq_false_iff] at h
    simp [Val.hasOuterLoan, g₀ h.1, g₁ h.2]
  | left w τ ih =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %_, %_, ⟨%heq, _⟩, H⟩; subst heq
    icases ih $$ H with %g; ipureintro; intro h
    simpa [Val.hasOuterLoan] using g (by simpa [LLBC.Val.hasOuterLoan] using h)
  | right w τ ih =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %_, %_, ⟨%heq, _⟩, H⟩; subst heq
    icases ih $$ H with %g; ipureintro; intro h
    simpa [Val.hasOuterLoan] using g (by simpa [LLBC.Val.hasOuterLoan] using h)
  | _ => intro _ _; iintro _; ipureintro; intro _; rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem toabs_hasOuterLoan_of_noBorrowMutAndLoans_lift {v : Val}
    (h : valHasNoBorrowMutAndLoans v = Bool.true) : v.hasOuterLoan = Bool.false := by
  induction v <;> simp_all [valHasNoBorrowMutAndLoans, Val.hasOuterLoan]

omit [LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem reconstructBorrowedValITree_eq_ret_of_empty_lift
    {w : Val} {dv : DataVal} {table : List ((Loan × DataTy) × DataVal)}
    (hem : w.activeLoansMutI = []) :
    reconstructBorrowedValITree (E := Eff) w dv table = LeanDev.ITree.ITree.ret dv := by
  induction w with
  | pair v₀ v₁ => simp [Val.activeLoansMutI] at hem; simp [reconstructBorrowedValITree, hem]
  | left v₀ _ => simp [Val.activeLoansMutI] at hem; simp [reconstructBorrowedValITree, hem]
  | right v₁ _ => simp [Val.activeLoansMutI] at hem; simp [reconstructBorrowedValITree, hem]
  | loanMut _ _ => simp [Val.activeLoansMutI] at hem
  | borrowMut _ _ ih | loanShr _ _ ih => simp [Val.activeLoansMutI] at hem; exact ih hem
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => rfl

omit [LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem reconstructBorrowedValITree_congr_table_lift :
    ∀ {w : Val} {dv : DataVal} {t₁ t₂ : List ((Loan × DataTy) × DataVal)},
      (∀ p ∈ w.activeLoansMutData, lookupLoanDataVal t₁ p = lookupLoanDataVal t₂ p) →
      reconstructBorrowedValITree (E := Eff) w dv t₁ = reconstructBorrowedValITree (E := Eff) w dv t₂ := by
  intro w; induction w with
  | loanMut ℓ τ =>
    intro dv t₁ t₂ hcon
    simp only [reconstructBorrowedValITree]
    exact congrArg LeanDev.ITree.ITree.ret (hcon _ (by simp [Val.activeLoansMutData]))
  | pair v₀ v₁ ih₀ ih₁ =>
    intro dv t₁ t₂ hcon
    simp only [reconstructBorrowedValITree]; split
    · rfl
    · cases dv with
      | pair dv₀ dv₁ =>
        dsimp only
        rw [ih₀ (fun p hp => hcon p (by simp [Val.activeLoansMutData, hp])),
          ih₁ (fun p hp => hcon p (by simp [Val.activeLoansMutData, hp]))]
      | _ => rfl
  | left v₀ _ ih =>
    intro dv t₁ t₂ hcon; simp only [reconstructBorrowedValITree]; split
    · rfl
    · cases dv with
      | inl dv₀ => dsimp only; rw [ih (fun p hp => hcon p (by simp [Val.activeLoansMutData, hp]))]
      | _ => rfl
  | right v₁ _ ih =>
    intro dv t₁ t₂ hcon; simp only [reconstructBorrowedValITree]; split
    · rfl
    · cases dv with
      | inr dv₁ => dsimp only; rw [ih (fun p hp => hcon p (by simp [Val.activeLoansMutData, hp]))]
      | _ => rfl
  | borrowMut _ _ ih | loanShr _ _ ih =>
    intro dv t₁ t₂ hcon; exact ih fun p hp => hcon p (by simp [Val.activeLoansMutData, hp])
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    intro _ _ _ _; rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem activeLoansMutData_eq_map_tys_lift (w : Val) :
    w.activeLoansMutData = (activeLoanMutTys w).map toTypedSlot_toabs := by
  induction w <;> simp [Val.activeLoansMutData, activeLoanMutTys, toTypedSlot_toabs, *]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem activeLoansMutI_length_eq_lift (w : Val) :
    w.activeLoansMutI.length = w.activeLoansMutData.length := by
  induction w with
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.activeLoansMutI, Val.activeLoansMutData, List.length_append]
    rw [ih₀, ih₁]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [Val.activeLoansMutI, Val.activeLoansMutData]; exact ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => rfl

private def toabsShape_lift : Val → DataVal → Prop
  | .left v _, .inl hv => toabsShape_lift v hv
  | .right v _, .inr hv => toabsShape_lift v hv
  | .pair a b, .pair ha hb => toabsShape_lift a ha ∧ toabsShape_lift b hb
  | .loanShr _ v, hv => toabsShape_lift v hv
  | .borrowMut _ v, hv => toabsShape_lift v hv
  | .left _ _, _ | .right _ _, _ | .pair _ _, _ => False
  | _, _ => True

private theorem OwnShrPayload.toabs_shape_lift {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} :
    ∀ {q : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal},
      OwnShrPayload (GF := GF) γt L S ρ q a f_bor f_loan v v_llbc hv S_sym ⊢ ⌜toabsShape_lift v hv⌝ := by
  intro q a f_bor f_loan v; induction v generalizing q a f_bor f_loan with
  | pair v₀ v₁ ih₀ ih₁ =>
    intro v_llbc hv; dsimp only [OwnShrPayload]
    iintro ⟨%_, %_, %hv₀, %hv₁, %_, %_, %_, %_, ⟨_, %hhv, _⟩, H₀, H₁⟩
    icases ih₀ $$ H₀ with %h₀; icases ih₁ $$ H₁ with %h₁
    ipureintro; subst hhv; exact ⟨h₀, h₁⟩
  | left w τ ih =>
    intro v_llbc hv; dsimp only [OwnShrPayload]
    iintro ⟨%_, %_, %hv₀, ⟨_, _, %hhv⟩, _, H, _⟩
    icases ih $$ H with %h; ipureintro; subst hhv; exact h
  | right w τ ih =>
    intro v_llbc hv; dsimp only [OwnShrPayload]
    iintro ⟨%_, %_, %hv₀, ⟨_, _, %hhv⟩, _, H, _⟩
    icases ih $$ H with %h; ipureintro; subst hhv; exact h
  | loanShr ℓ w ih =>
    intro v_llbc hv; dsimp only [OwnShrPayload]
    iintro ⟨%_, %_, %_, %_, _, _, H⟩
    icases ih $$ H with %h; ipureintro; exact h
  | borrowMut ℓ w ih =>
    intro v_llbc hv; dsimp only [OwnShrPayload]
    iintro ⟨%_, %_, _, _, _, H⟩
    icases ih $$ H with %h; ipureintro; exact h
  | _ => intro _ _; iintro _; ipureintro; trivial

private theorem OwnValLoanFrac.toabs_shape_lift {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} :
    ∀ {f_bor f_loan : FracMap} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal},
      OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢ ⌜toabsShape_lift v hv⌝ := by
  intro f_bor f_loan v; induction v generalizing f_bor f_loan with
  | pair v₀ v₁ ih₀ ih₁ =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%_, %_, %hv₀, %hv₁, %_, %_, %_, %_, ⟨_, %hhv, _⟩, H₀, H₁⟩
    icases ih₀ $$ H₀ with %h₀; icases ih₁ $$ H₁ with %h₁
    ipureintro; subst hhv; exact ⟨h₀, h₁⟩
  | left w τ ih =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%_, %_, %hv₀, ⟨_, _, %hhv⟩, H⟩
    icases ih $$ H with %h; ipureintro; subst hhv; exact h
  | right w τ ih =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%_, %_, %hv₀, ⟨_, _, %hhv⟩, H⟩
    icases ih $$ H with %h; ipureintro; subst hhv; exact h
  | loanShr ℓ w _ =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%_, %_, %_, %_, %_, _, _, H⟩
    icases OwnShrPayload.toabs_shape_lift $$ H with %h; ipureintro; exact h
  | borrowMut ℓ w ih =>
    intro v_llbc hv; dsimp only [OwnValLoanFrac]
    iintro ⟨%_, _, H⟩
    icases ih $$ H with %h; ipureintro; exact h
  | _ => intro _ _; iintro _; ipureintro; trivial

omit [LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem toabs_reconstructBorrowedValITree_of_shape_lift
    (table : List ((Loan × DataTy) × DataVal)) :
    ∀ {w : Val} {hv : DataVal}, toabsShape_lift w hv →
      ∃ hv_out, reconstructBorrowedValITree (E := Eff) w hv table = LeanDev.ITree.ITree.ret hv_out := by
  intro w; induction w with
  | loanMut ℓ τ => intro _ _; exact ⟨_, rfl⟩
  | left v₀ τ₁ ih =>
    intro hv h
    cases hv with
    | inl hv₀ =>
      obtain ⟨hv₀', hr⟩ := ih (hv := hv₀) h
      refine ⟨.inl hv₀', ?_⟩
      simp only [reconstructBorrowedValITree]; split
      · rename_i hem
        rw [reconstructBorrowedValITree_eq_ret_of_empty_lift (List.isEmpty_iff.mp hem)] at hr
        cases LeanDev.ITree.ret_inj.mp hr; rfl
      · rw [hr, LeanDev.ITree.bind_ret]
    | _ => exact h.elim
  | right v₁ τ₀ ih =>
    intro hv h
    cases hv with
    | inr hv₁ =>
      obtain ⟨hv₁', hr⟩ := ih (hv := hv₁) h
      refine ⟨.inr hv₁', ?_⟩
      simp only [reconstructBorrowedValITree]; split
      · rename_i hem
        rw [reconstructBorrowedValITree_eq_ret_of_empty_lift (List.isEmpty_iff.mp hem)] at hr
        cases LeanDev.ITree.ret_inj.mp hr; rfl
      · rw [hr, LeanDev.ITree.bind_ret]
    | _ => exact h.elim
  | pair v₀ v₁ ih₀ ih₁ =>
    intro hv h
    cases hv with
    | pair hv₀ hv₁ =>
      obtain ⟨hv₀', hr₀⟩ := ih₀ (hv := hv₀) h.1
      obtain ⟨hv₁', hr₁⟩ := ih₁ (hv := hv₁) h.2
      refine ⟨.pair hv₀' hv₁', ?_⟩
      simp only [reconstructBorrowedValITree]; split
      · rename_i hem; simp only [List.isEmpty_iff, List.append_eq_nil_iff] at hem
        rw [reconstructBorrowedValITree_eq_ret_of_empty_lift hem.1] at hr₀
        rw [reconstructBorrowedValITree_eq_ret_of_empty_lift hem.2] at hr₁
        cases LeanDev.ITree.ret_inj.mp hr₀; cases LeanDev.ITree.ret_inj.mp hr₁; rfl
      · rw [hr₀, LeanDev.ITree.bind_ret, hr₁, LeanDev.ITree.bind_ret]
    | _ => exact h.elim
  | loanShr _ _ ih | borrowMut _ _ ih => intro hv h; exact ih h
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    intro hv _; exact ⟨hv, rfl⟩

/-! ### Loan Resolution & Stage 1a `OwnAbsList` Construction -/

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem toabs_resolve_lift {γt : LLBC.ThreadId} {E : CoPset}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} {ls : List Loan}
    (hls : ls.Nodup) :
    ∀ {w : Val} {fb fl F : FracMap} {a : PL.Addr} {w_llbc : LLBC.Val} {hv_u : DataVal}
      {loanHVs : List DataVal},
      w.hasNoBorrowsOrBot = Bool.true → w.isEnvVal = Bool.true →
      ((w.activeLoansMutData.map Prod.fst).Nodup) →
      (∀ ℓ, w.countLoanShr ℓ ≤ 1) →
      (∀ ℓ, w.containsLoanShr ℓ = Bool.true → F ℓ = fl ℓ) →
      (∀ ℓ, (F ℓ).isSome = Bool.true → ℓ ∈ ls) →
      loanHVs.length = w.activeLoansMutData.length →
      absMutLoanInputs (GF := GF) γt L (activeLoanMutTys w) loanHVs -∗
      shrTokBag γt L S F ls -∗
      OwnValLoanFrac γt L S ρ fb fl w w_llbc hv_u S_sym -∗
      LLBC.Iris.ownValCells γt a w_llbc ={E}=∗
      ∃ w_out_llbc hv_out,
        ⌜reconstructBorrowedValITree (E := Eff) w hv_u (w.activeLoansMutData.zip loanHVs) =
            LeanDev.ITree.ITree.ret hv_out ∧
         w_out_llbc.sizeof = w_llbc.sizeof ∧
         OwnPlainValTy w.ty w_out_llbc hv_out⌝ ∗
        shrTokBag γt L S (fun ℓ => if w.containsLoanShr ℓ = Bool.true then none else F ℓ) ls ∗
        LLBC.Iris.ownValCells γt a w_out_llbc := by
  intro w; induction w with
  | lit l =>
    intro fb fl F a w_llbc hv_u loanHVs _ _ _ _ _ _ _
    iintro _ Hbag; dsimp only [OwnValLoanFrac]; iintro %h Hcells
    obtain ⟨hvl, hhv, _⟩ := h
    subst hvl; subst hhv
    have hF : (fun ℓ => if (Val.lit l).containsLoanShr ℓ = Bool.true then none else F ℓ) = F := by
      funext ℓ; simp [Val.containsLoanShr]
    rw [hF]
    imodintro; iexists .lit (toLLBCLit l), .lit (evalLitData l)
    isplitl []
    · ipureintro; refine ⟨rfl, rfl, ?_⟩
      cases l <;> simp [Val.ty, toLLBCLit, evalLitData] <;> constructor
    iframe Hbag Hcells
  | rawPtr bi off τ =>
    intro fb fl F a w_llbc hv_u loanHVs _ _ _ _ _ _ _
    iintro _ Hbag; dsimp only [OwnValLoanFrac]; iintro %h Hcells
    obtain ⟨hvl, hhv, _⟩ := h
    subst hvl; subst hhv
    have hF : (fun ℓ => if (Val.rawPtr bi off τ).containsLoanShr ℓ = Bool.true then none else F ℓ) = F := by
      funext ℓ; simp [Val.containsLoanShr]
    rw [hF]
    imodintro; iexists .rawPtr bi off, .rawPtr bi off
    isplitl []
    · ipureintro; exact ⟨rfl, rfl, .rawPtr bi off τ⟩
    iframe Hbag Hcells
  | sym σ τ =>
    intro fb fl F a w_llbc hv_u loanHVs _ _ _ _ _ _ _
    iintro _ Hbag; dsimp only [OwnValLoanFrac]; iintro %h Hcells
    have hF : (fun ℓ => if (Val.sym σ τ).containsLoanShr ℓ = Bool.true then none else F ℓ) = F := by
      funext ℓ; simp [Val.containsLoanShr]
    rw [hF]
    imodintro; iexists w_llbc, hv_u
    isplitl []; · ipureintro; exact ⟨rfl, rfl, h.2.1⟩
    iframe Hbag Hcells
  | loanMut ℓ τ =>
    intro fb fl F a w_llbc hv_u loanHVs _ _ _ _ _ _ hlen
    have hF : (fun ℓ' => if (Val.loanMut ℓ τ).containsLoanShr ℓ' = Bool.true then none else F ℓ') = F := by
      funext ℓ'; simp [Val.containsLoanShr]
    rw [hF]
    cases loanHVs with
    | nil => cases hlen
    | cons hv₀ rest =>
      cases rest with
      | cons _ _ => cases hlen
      | nil =>
        iintro Hmut Hbag; dsimp only [OwnValLoanFrac]; iintro ⟨%τ_llbc, %h⟩ Hcells
        obtain ⟨hvl, hsz, _⟩ := h
        subst hvl
        dsimp only [activeLoanMutTys, absMutLoanInputs] at *
        icases Hmut with ⟨⟨%v_i_llbc, Hmut_tok, %hp⟩, _⟩
        ihave Haddr : ((L ℓ ↦addr a) : IProp GF) $$ [Hcells]
        · dsimp only [LLBC.Iris.ownValCells]; iexact Hcells
        icases (LLBC.Iris.mutLoanTok_addr_equiv (GF := GF)).1 $$ [Haddr Hmut_tok] with ⟨_, Hcells_out⟩
        · iframe Haddr Hmut_tok
        imodintro; iexists v_i_llbc, hv₀
        isplitl []
        · ipureintro
          exact ⟨by simp [reconstructBorrowedValITree, lookupLoanDataVal, Val.activeLoansMutData],
            hp.sizeof_eq.trans hsz.symm, hp⟩
        iframe Hbag Hcells_out
  | left v₀ τ₁ ih =>
    intro fb fl F a w_llbc hv_u loanHVs hnb henv hnd hcnt hF hcov hlen
    iintro Hmut Hbag; dsimp only [OwnValLoanFrac]
    iintro ⟨%v₀_llbc, %τ₁_llbc, %hv₀, %h, Hv₀⟩
    obtain ⟨hvl, hsz, hhv⟩ := h
    subst hvl; subst hhv
    dsimp only [LLBC.Iris.ownValCells]; iintro ⟨Htag, Hcells₀, Hpad⟩
    ihave Hmut₀ : absMutLoanInputs (GF := GF) γt L (activeLoanMutTys v₀) loanHVs $$ [Hmut]
    · dsimp only [activeLoanMutTys]; iexact Hmut
    imod (ih (fb := fb) (fl := fl) (F := F) (a := a.shift 1) hnb henv hnd (fun ℓ => hcnt ℓ)
      (fun ℓ h => hF ℓ h) hcov hlen) $$ Hmut₀ Hbag Hv₀ Hcells₀ with
      ⟨%w₀_out, %hv₀_out, %hres, Hbag', Hcells₀'⟩
    obtain ⟨hrec₀, hsz₀, hp₀⟩ := hres
    have hrec : reconstructBorrowedValITree (E := Eff) (.left v₀ τ₁) (.inl hv₀)
        ((Val.left v₀ τ₁).activeLoansMutData.zip loanHVs) = LeanDev.ITree.ITree.ret (.inl hv₀_out) := by
      simp only [reconstructBorrowedValITree, Val.activeLoansMutData]; split
      · rename_i hem; rw [List.isEmpty_iff] at hem
        have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero
          (by rw [hlen, Val.activeLoansMutData, ← activeLoansMutI_length_eq_lift, hem]; rfl)
        subst hnil; rw [reconstructBorrowedValITree_eq_ret_of_empty_lift hem] at hrec₀
        cases LeanDev.ITree.ret_inj.mp hrec₀; rfl
      · rw [hrec₀, LeanDev.ITree.bind_ret]
    have hFeq : (fun ℓ => if v₀.containsLoanShr ℓ = Bool.true then none else F ℓ) =
        (fun ℓ => if (Val.left v₀ τ₁).containsLoanShr ℓ = Bool.true then none else F ℓ) := rfl
    imodintro; iexists .left w₀_out τ₁_llbc, .inl hv₀_out
    isplitl []
    · ipureintro; exact ⟨hrec, by simp [LLBC.Val.sizeof, hsz₀], .left hp₀ hsz⟩
    rw [← hFeq]; isplitl [Hbag']; · iexact Hbag'
    dsimp only [LLBC.Iris.ownValCells]; rw [hsz₀]; iframe Htag Hcells₀' Hpad
  | right v₁ τ₀ ih =>
    intro fb fl F a w_llbc hv_u loanHVs hnb henv hnd hcnt hF hcov hlen
    iintro Hmut Hbag; dsimp only [OwnValLoanFrac]
    iintro ⟨%v₁_llbc, %τ₀_llbc, %hv₁, %h, Hv₁⟩
    obtain ⟨hvl, hsz, hhv⟩ := h
    subst hvl; subst hhv
    dsimp only [LLBC.Iris.ownValCells]; iintro ⟨Htag, Hcells₁, Hpad⟩
    ihave Hmut₁ : absMutLoanInputs (GF := GF) γt L (activeLoanMutTys v₁) loanHVs $$ [Hmut]
    · dsimp only [activeLoanMutTys]; iexact Hmut
    imod (ih (fb := fb) (fl := fl) (F := F) (a := a.shift 1) hnb henv hnd (fun ℓ => hcnt ℓ)
      (fun ℓ h => hF ℓ h) hcov hlen) $$ Hmut₁ Hbag Hv₁ Hcells₁ with
      ⟨%w₁_out, %hv₁_out, %hres, Hbag', Hcells₁'⟩
    obtain ⟨hrec₁, hsz₁, hp₁⟩ := hres
    have hrec : reconstructBorrowedValITree (E := Eff) (.right v₁ τ₀) (.inr hv₁)
        ((Val.right v₁ τ₀).activeLoansMutData.zip loanHVs) = LeanDev.ITree.ITree.ret (.inr hv₁_out) := by
      simp only [reconstructBorrowedValITree, Val.activeLoansMutData]; split
      · rename_i hem; rw [List.isEmpty_iff] at hem
        have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero
          (by rw [hlen, Val.activeLoansMutData, ← activeLoansMutI_length_eq_lift, hem]; rfl)
        subst hnil; rw [reconstructBorrowedValITree_eq_ret_of_empty_lift hem] at hrec₁
        cases LeanDev.ITree.ret_inj.mp hrec₁; rfl
      · rw [hrec₁, LeanDev.ITree.bind_ret]
    have hFeq : (fun ℓ => if v₁.containsLoanShr ℓ = Bool.true then none else F ℓ) =
        (fun ℓ => if (Val.right v₁ τ₀).containsLoanShr ℓ = Bool.true then none else F ℓ) := rfl
    imodintro; iexists .right w₁_out τ₀_llbc, .inr hv₁_out
    isplitl []
    · ipureintro; exact ⟨hrec, by simp [LLBC.Val.sizeof, hsz₁], .right hp₁ hsz⟩
    rw [← hFeq]; isplitl [Hbag']; · iexact Hbag'
    dsimp only [LLBC.Iris.ownValCells]; rw [hsz₁]; iframe Htag Hcells₁' Hpad
  | pair v₀ v₁ ih₀ ih₁ =>
    intro fb fl F a w_llbc hv_u loanHVs hnb henv hnd hcnt hF hcov hlen
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hnb
    simp only [Val.isEnvVal, Bool.and_eq_true] at henv
    simp only [Val.activeLoansMutData, List.map_append, List.nodup_append] at hnd
    iintro Hmut Hbag; dsimp only [OwnValLoanFrac]
    iintro ⟨%v₀_llbc, %v₁_llbc, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %h, Hv₀, Hv₁⟩
    obtain ⟨hvl, hhv, _, hfl⟩ := h
    subst hvl; subst hhv
    dsimp only [LLBC.Iris.ownValCells]; iintro ⟨Hcells₀, Hcells₁⟩
    icases ((BI.and_intro .rfl OwnValLoanFrac.frac_loan_isSome_iff).trans BI.persistent_and_sep_mp) $$ Hv₀
      with ⟨Hv₀, %hfl₀⟩
    icases ((BI.and_intro .rfl OwnValLoanFrac.frac_loan_isSome_iff).trans BI.persistent_and_sep_mp) $$ Hv₁
      with ⟨Hv₁, %hfl₁⟩
    have hcnt₀ : ∀ ℓ, v₀.countLoanShr ℓ ≤ 1 := fun ℓ => by
      have := hcnt ℓ; simp only [Val.countLoanShr] at this; omega
    have hcnt₁ : ∀ ℓ, v₁.countLoanShr ℓ ≤ 1 := fun ℓ => by
      have := hcnt ℓ; simp only [Val.countLoanShr] at this; omega
    have hdisj : ∀ ℓ, v₀.containsLoanShr ℓ = Bool.true → v₁.containsLoanShr ℓ = Bool.false := fun ℓ h₀ => by
      have h := hcnt ℓ; simp only [Val.countLoanShr] at h
      have p₀ := Val.containsLoanShr_iff_countLoanShr_pos.mp h₀
      cases h₁ : v₁.containsLoanShr ℓ
      · rfl
      · have p₁ := Val.containsLoanShr_iff_countLoanShr_pos.mp h₁; omega
    have hnone : ∀ {fl' : FracMap} {v' : Val} (hfl' : ∀ ℓ, (fl' ℓ).isSome = v'.containsLoanShr ℓ) ℓ,
        v'.containsLoanShr ℓ = Bool.false → fl' ℓ = none := fun hfl' ℓ h => by
      have := hfl' ℓ; rw [h] at this; exact Option.not_isSome_iff_eq_none.mp (by simp [this])
    have hF₀ : ∀ ℓ, v₀.containsLoanShr ℓ = Bool.true → F ℓ = fl₀ ℓ := fun ℓ h₀ => by
      rw [hF ℓ (by simp [Val.containsLoanShr, h₀]), hfl, FracMap.add_apply,
        hnone hfl₁ ℓ (hdisj ℓ h₀), optQpAdd_none_right]
    have hF₁ : ∀ ℓ, v₁.containsLoanShr ℓ = Bool.true →
        (fun ℓ' => if v₀.containsLoanShr ℓ' = Bool.true then none else F ℓ') ℓ = fl₁ ℓ := fun ℓ h₁ => by
      have h₀ : v₀.containsLoanShr ℓ = Bool.false := by
        cases h : v₀.containsLoanShr ℓ
        · rfl
        · rw [hdisj ℓ h] at h₁; cases h₁
      simp only [h₀, Bool.false_eq_true, ↓reduceIte]
      rw [hF ℓ (by simp [Val.containsLoanShr, h₁]), hfl, FracMap.add_apply, hnone hfl₀ ℓ h₀,
        optQpAdd_none_left]
    have hcov₁ : ∀ ℓ, ((fun ℓ' => if v₀.containsLoanShr ℓ' = Bool.true then none else F ℓ') ℓ).isSome =
        Bool.true → ℓ ∈ ls := fun ℓ h => by
      simp only at h; split at h
      · simp at h
      · exact hcov ℓ h
    let hvs₀ := loanHVs.take v₀.activeLoansMutData.length
    let hvs₁ := loanHVs.drop v₀.activeLoansMutData.length
    have hsplit : loanHVs = hvs₀ ++ hvs₁ := (List.take_append_drop _ _).symm
    have hlen₀ : hvs₀.length = v₀.activeLoansMutData.length :=
      List.length_take_of_le (by rw [hlen]; simp [Val.activeLoansMutData])
    have hlen₁ : hvs₁.length = v₁.activeLoansMutData.length := by
      have h := congrArg List.length hsplit; rw [hlen, List.length_append, hlen₀] at h
      simp only [Val.activeLoansMutData, List.length_append] at h; omega
    let slotSep : (Loan × Ty) → DataVal → IProp GF := fun p hv => iprop(∃ (v_llbc : LLBC.Val),
      ((L p.1) ↦mut[γt] v_llbc) ∗ ⌜OwnPlainValTy p.2 v_llbc hv⌝)
    ihave Hmut_sl : slotListSep_toabs slotSep (activeLoanMutTys v₀ ++ activeLoanMutTys v₁) (hvs₀ ++ hvs₁) $$ [Hmut]
    · rw [← hsplit, ← absMutLoanInputs_eq_slotListSep_toabs]
      simp only [activeLoanMutTys]; iexact Hmut
    icases (slotListSep_append_toabs slotSep (by rw [hlen₀, activeLoansMutData_eq_map_tys_lift, List.length_map])).1
      $$ Hmut_sl with ⟨Hmut₀, Hmut₁⟩
    ihave Hmut₀' : absMutLoanInputs (GF := GF) γt L (activeLoanMutTys v₀) hvs₀ $$ [Hmut₀]
    · rw [absMutLoanInputs_eq_slotListSep_toabs]; iexact Hmut₀
    ihave Hmut₁' : absMutLoanInputs (GF := GF) γt L (activeLoanMutTys v₁) hvs₁ $$ [Hmut₁]
    · rw [absMutLoanInputs_eq_slotListSep_toabs]; iexact Hmut₁
    imod (ih₀ (fb := fb₀) (fl := fl₀) (F := F) (a := a) hnb.1 henv.1 hnd.1 hcnt₀ hF₀ hcov hlen₀) $$
      Hmut₀' Hbag Hv₀ Hcells₀ with ⟨%w₀_out, %hv₀_out, %hres₀, Hbag₁, Hcells₀'⟩
    obtain ⟨hrec₀, hsz₀, hp₀⟩ := hres₀
    imod (ih₁ (fb := fb₁) (fl := fl₁) (F := fun ℓ' => if v₀.containsLoanShr ℓ' = Bool.true then none else F ℓ')
      (a := a.shift v₀_llbc.sizeof) hnb.2 henv.2 hnd.2.1 hcnt₁ hF₁ hcov₁ hlen₁) $$
      Hmut₁' Hbag₁ Hv₁ Hcells₁ with ⟨%w₁_out, %hv₁_out, %hres₁, Hbag₂, Hcells₁'⟩
    obtain ⟨hrec₁, hsz₁, hp₁⟩ := hres₁
    have hrec : reconstructBorrowedValITree (E := Eff) (.pair v₀ v₁) (.pair hv₀ hv₁)
        ((Val.pair v₀ v₁).activeLoansMutData.zip loanHVs) = LeanDev.ITree.ITree.ret (.pair hv₀_out hv₁_out) := by
      rw [hsplit]; simp only [Val.activeLoansMutData]; rw [List.zip_append hlen₀.symm]
      let t₀ := v₀.activeLoansMutData.zip hvs₀; let t₁ := v₁.activeLoansMutData.zip hvs₁
      have hzip_eq : t₀ ++ t₁ = ((activeLoanMutTys v₀ ++ activeLoanMutTys v₁).map toTypedSlot_toabs).zip (hvs₀ ++ hvs₁) := by
        rw [List.map_append, List.zip_append (by rw [hlen₀, activeLoansMutData_eq_map_tys_lift, List.length_map])]
        simp only [t₀, t₁, activeLoansMutData_eq_map_tys_lift]
      have hc₀ : reconstructBorrowedValITree (E := Eff) v₀ hv₀ (t₀ ++ t₁) = LeanDev.ITree.ITree.ret hv₀_out := by
        refine (reconstructBorrowedValITree_congr_table_lift fun p hp => ?_).trans hrec₀
        rw [activeLoansMutData_eq_map_tys_lift, List.mem_map] at hp
        rcases hp with ⟨p', hp', rfl⟩
        rw [hzip_eq, List.map_append, activeLoansMutData_eq_map_tys_lift]
        exact lookupLoanDataVal_append_left_toabs (by rw [hlen₀, activeLoansMutData_eq_map_tys_lift, List.length_map]) hp'
      have hc₁ : reconstructBorrowedValITree (E := Eff) v₁ hv₁ (t₀ ++ t₁) = LeanDev.ITree.ITree.ret hv₁_out := by
        refine (reconstructBorrowedValITree_congr_table_lift fun p hp => ?_).trans hrec₁
        rw [activeLoansMutData_eq_map_tys_lift, List.mem_map] at hp
        rcases hp with ⟨p', hp', rfl⟩
        rw [hzip_eq, List.map_append, activeLoansMutData_eq_map_tys_lift]
        refine lookupLoanDataVal_append_right_toabs (by rw [hlen₀, activeLoansMutData_eq_map_tys_lift, List.length_map]) fun hm => ?_
        have hm' : p'.1 ∈ v₀.activeLoansMutData.map Prod.fst := by
          rw [activeLoansMutData_eq_map_tys_lift, List.map_map]; simpa [toTypedSlot_toabs] using hm
        have hp_mem : p'.1 ∈ v₁.activeLoansMutData.map Prod.fst := by
          rw [activeLoansMutData_eq_map_tys_lift, List.map_map]; exact List.mem_map.mpr ⟨p', hp', rfl⟩
        exact hnd.2.2 p'.1 hm' p'.1 hp_mem rfl
      simp only [reconstructBorrowedValITree]; split
      · rename_i hem; simp only [List.isEmpty_iff, List.append_eq_nil_iff] at hem
        have hn₀ : hvs₀ = [] := List.eq_nil_of_length_eq_zero (by rw [hlen₀, ← activeLoansMutI_length_eq_lift, hem.1]; rfl)
        have hn₁ : hvs₁ = [] := List.eq_nil_of_length_eq_zero (by rw [hlen₁, ← activeLoansMutI_length_eq_lift, hem.2]; rfl)
        rw [hn₀, reconstructBorrowedValITree_eq_ret_of_empty_lift hem.1] at hrec₀
        rw [hn₁, reconstructBorrowedValITree_eq_ret_of_empty_lift hem.2] at hrec₁
        cases LeanDev.ITree.ret_inj.mp hrec₀; cases LeanDev.ITree.ret_inj.mp hrec₁; rfl
      · dsimp only [t₀, t₁] at hc₀ hc₁; rw [hc₀, LeanDev.ITree.bind_ret, hc₁, LeanDev.ITree.bind_ret]
    have hFeq : (fun ℓ => if v₁.containsLoanShr ℓ = Bool.true then none else
          (fun ℓ' => if v₀.containsLoanShr ℓ' = Bool.true then none else F ℓ') ℓ) =
        (fun ℓ => if (Val.pair v₀ v₁).containsLoanShr ℓ = Bool.true then none else F ℓ) := by
      funext ℓ; simp only [Val.containsLoanShr]
      rcases Bool.eq_false_or_eq_true (v₀.containsLoanShr ℓ) with h₀ | h₀ <;>
        rcases Bool.eq_false_or_eq_true (v₁.containsLoanShr ℓ) with h₁ | h₁ <;> simp [h₀, h₁]
    imodintro; iexists .pair w₀_out w₁_out, .pair hv₀_out hv₁_out
    isplitl []
    · ipureintro; exact ⟨hrec, by simp [LLBC.Val.sizeof, hsz₀, hsz₁], .pair hp₀ hp₁⟩
    rw [← hFeq]; isplitl [Hbag₂]; · iexact Hbag₂
    dsimp only [LLBC.Iris.ownValCells]; rw [hsz₀]; iframe Hcells₀' Hcells₁'
  | loanShr ℓ x ih =>
    intro fb fl F a w_llbc hv_u loanHVs hnb henv hnd hcnt hF hcov hlen
    iintro Hmut Hbag Hv Hcells
    icases ((BI.and_intro .rfl OwnValLoanFrac.frac_loan_isSome_iff).trans BI.persistent_and_sep_mp) $$ Hv
      with ⟨Hv, %hfl⟩
    have hcont : (Val.loanShr ℓ x).containsLoanShr ℓ = Bool.true := by simp [Val.containsLoanShr]
    have hFℓ : F ℓ = fl ℓ := hF ℓ hcont
    obtain ⟨q, hq⟩ : ∃ q, fl ℓ = some q := Option.isSome_iff_exists.mp (by rw [hfl ℓ]; exact hcont)
    have hmem : ℓ ∈ ls := hcov ℓ (by rw [hFℓ, hq]; rfl)
    icases (shrTokBag_extract_single γt L S (hFℓ.trans hq) hmem hls).1 $$ Hbag with ⟨Htok, Hbag'⟩
    have hcnt_node : (Val.loanShr ℓ x).countLoanShr ℓ ≤ 1 := hcnt ℓ
    ihave Htok' : optShrTok γt L S ℓ (fl ℓ) $$ [Htok]
    · rw [hq]; iexact Htok
    have hnil_nb : ∀ w : Val, w.hasNoBorrowsOrBot = Bool.true → valAllSymBs w = [] := fun w hw => by
      induction w <;> simp_all [Val.hasNoBorrowsOrBot, valAllSymBs]
    have hnil_x : valAllSymBs x = [] := hnil_nb x hnb
    ihave Hv_emp : OwnValLoanFrac (GF := GF) γt L S ρ fb fl (.loanShr ℓ x) w_llbc hv_u SymCtx.empty $$ [Hv]
    · iapply (OwnValLoanFrac.congr_symCtx_of_symB (S_sym₀ := S_sym) (S_sym₁ := SymCtx.empty) (fun σ hc => by
        have hm := mem_valAllSymBs_iff.mpr hc
        change σ ∈ valAllSymBs x at hm; rw [hnil_x] at hm; cases hm)).mp
      iexact Hv
    imod (OwnValLoanFrac.end_top_loanShr_at_hole hsub (v := .loanShr ℓ x) (w := x) (v' := x)
      (vh := .here) rfl rfl rfl hcnt_node) $$ Htok' Hv_emp with
      ⟨%x_llbc, %w_own, %v_llbc', %a_shr, %hlk, #Haddr_shr, Hmut_w, Hx_emp⟩
    ihave Hx : OwnValLoanFrac (GF := GF) γt L S ρ fb (fun ℓ' => if (ℓ' == ℓ) = true then none else fl ℓ')
        x v_llbc' hv_u S_sym $$ [Hx_emp]
    · iapply (OwnValLoanFrac.congr_symCtx_of_symB (S_sym₀ := SymCtx.empty) (S_sym₁ := S_sym) (fun σ hc => by
        have hm := mem_valAllSymBs_iff.mpr hc; rw [hnil_x] at hm; cases hm)).mp
      iexact Hx_emp
    obtain ⟨hll, hlu, hrel⟩ := hlk
    have hw_eq : w_llbc = .loanShr (L ℓ) x_llbc := by
      simpa [toLLBCValHole, LLBC.Val.lookup] using hll
    subst hw_eq
    have hv'_eq : v_llbc' = w_own := by
      simp only [toLLBCValHole, LLBC.Val.update] at hlu; exact (Option.some.inj hlu).symm
    subst hv'_eq
    ihave Haddr_a : ((L ℓ ↦addr a) : IProp GF) $$ [Hcells]
    · dsimp only [LLBC.Iris.ownValCells]; iexact Hcells
    icases (LLBC.Iris.mutLoanTok_addr_equiv (GF := GF)).1 $$ [Haddr_a Hmut_w] with ⟨_, Hcells_w⟩
    · iframe Haddr_a Hmut_w
    have hxF : ∀ ℓ', x.containsLoanShr ℓ' = Bool.true →
        (fun ℓ'' => if (ℓ'' == ℓ) = Bool.true then none else F ℓ'') ℓ' =
        (fun ℓ'' => if (ℓ'' == ℓ) = Bool.true then none else fl ℓ'') ℓ' := fun ℓ' h => by
      simp only; split
      · rfl
      · exact hF ℓ' (by simp [Val.containsLoanShr, h])
    have hxcov : ∀ ℓ', ((fun ℓ'' => if (ℓ'' == ℓ) = Bool.true then none else F ℓ'') ℓ').isSome = Bool.true →
        ℓ' ∈ ls := fun ℓ' h => by
      simp only at h; split at h
      · simp at h
      · exact hcov ℓ' h
    ihave Hmut' : absMutLoanInputs (GF := GF) γt L (activeLoanMutTys x) loanHVs $$ [Hmut]
    · dsimp only [activeLoanMutTys]; iexact Hmut
    imod (ih (fb := fb) (hv_u := hv_u) (a := a)
      (fl := fun ℓ'' => if (ℓ'' == ℓ) = Bool.true then none else fl ℓ'')
      (F := fun ℓ'' => if (ℓ'' == ℓ) = Bool.true then none else F ℓ'')
      hnb henv hnd (fun ℓ' => by have := hcnt ℓ'; simp only [Val.countLoanShr] at this; omega)
      hxF hxcov hlen) $$ Hmut' Hbag' Hx Hcells_w with
      ⟨%w_out, %hv_out, %hres, Hbag'', Hcells_out⟩
    obtain ⟨hrec, hsz_w, hp⟩ := hres
    have hFeq : (fun ℓ' => if x.containsLoanShr ℓ' = Bool.true then none else
          (fun ℓ'' => if (ℓ'' == ℓ) = Bool.true then none else F ℓ'') ℓ') =
        (fun ℓ' => if (Val.loanShr ℓ x).containsLoanShr ℓ' = Bool.true then none else F ℓ') := by
      funext ℓ'; simp only [Val.containsLoanShr]
      by_cases h : ℓ' = ℓ
      · subst h; simp
      · simp [h]
    imodintro; iexists w_out, hv_out
    isplitl []; · ipureintro; exact ⟨hrec, hsz_w.trans hrel.sizeof_eq.symm, hp⟩
    rw [← hFeq]; iframe Hbag'' Hcells_out
  | bot _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ =>
    intro _ _ _ _ _ _ _ hnb; cases hnb
  | ignored _ =>
    intro _ _ _ _ _ _ _ _ henv; cases henv

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem toabs_noBor_props_lift {v : Val} (h : v.hasNoBorrowsOrBot = Bool.true) :
    v.activeBorrowsMut = [] ∧ activeBorrowMutTys v = [] ∧ (∀ ℓ, valContainsBorrowShrRes ℓ v = Bool.false) ∧
    absValNoNestedRef v = Bool.true := by
  refine ⟨?_, ?_, fun ℓ => ?_, ?_⟩ <;>
    induction v <;> simp_all [Val.hasNoBorrowsOrBot, Val.activeBorrowsMut, Val.activeBorrowsMutI,
      activeBorrowMutTys, valContainsBorrowShrRes, absValNoNestedRef]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem toabs_plain_props_lift {v : Val} {ℓ : Loan} (h : v.isPlainVal = Bool.true) :
    absValNoNestedRef v = Bool.true ∧ v.containsLoanShr ℓ = Bool.false := by
  refine ⟨?_, ?_⟩ <;> induction v <;> simp_all [Val.isPlainVal, absValNoNestedRef, Val.containsLoanShr]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ToAbs.toabs_activeLoanMutTys_eq_lift {w : Val} {As : List RegionAbs}
    (h : ToAbs w As) (hnb : w.hasNoBorrowsOrBot = Bool.true) :
    (As.flatMap RegionAbs.vals).flatMap activeLoanMutTys = activeLoanMutTys w := by
  induction h with
  | empty hp =>
    have hem : ∀ v : Val, v.hasNoLoansOrBorrows = Bool.true → activeLoanMutTys v = [] := fun v hv => by
      induction v <;> simp_all [Val.hasNoLoansOrBorrows, activeLoanMutTys]
    simp [hem _ hp]
  | plain _ _ hp =>
    have hem : ∀ v : Val, v.isPlainVal = Bool.true → activeLoanMutTys v = [] := fun v hv => by
      induction v <;> simp_all [Val.isPlainVal, activeLoanMutTys]
    simp [hem _ hp]
  | sumLeft _ ih => exact ih hnb
  | sumRight _ ih => exact ih hnb
  | pair _ _ _ ihl ihr =>
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hnb
    simp [List.flatMap_append, ihl hnb.1, ihr hnb.2, activeLoanMutTys]
  | mutLoan | sharedLoan => simp [activeLoanMutTys]
  | sharedBorrow | mutBorrow | symB => cases hnb

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ToAbs.toabs_activeLoansMutData_eq_lift {w : Val} {As : List RegionAbs}
    (h : ToAbs w As) (hnb : w.hasNoBorrowsOrBot = Bool.true) :
    (As.flatMap RegionAbs.vals).flatMap Val.activeLoansMutData = w.activeLoansMutData := by
  induction h with
  | empty hp =>
    have hem : ∀ v : Val, v.hasNoLoansOrBorrows = Bool.true → v.activeLoansMutData = [] := fun v hv => by
      induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.activeLoansMutData]
    simp [hem _ hp]
  | plain _ _ hp =>
    have hem : ∀ v : Val, v.isPlainVal = Bool.true → v.activeLoansMutData = [] := fun v hv => by
      induction v <;> simp_all [Val.isPlainVal, Val.activeLoansMutData]
    simp [hem _ hp]
  | sumLeft _ ih => exact ih hnb
  | sumRight _ ih => exact ih hnb
  | pair _ _ _ ihl ihr =>
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hnb
    simp [List.flatMap_append, ihl hnb.1, ihr hnb.2, Val.activeLoansMutData]
  | mutLoan | sharedLoan => simp [Val.activeLoansMutData]
  | sharedBorrow | mutBorrow | symB => cases hnb

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ToAbs.toabs_borrows_of_noBor_lift {w : Val} {As : List RegionAbs}
    (h : ToAbs w As) (hnb : w.hasNoBorrowsOrBot = Bool.true) :
    (As.flatMap RegionAbs.vals).flatMap Val.activeBorrowsMut = [] ∧
    (As.flatMap RegionAbs.vals).flatMap activeBorrowMutTys = [] ∧
    (∀ B ∈ As, ∀ v ∈ B.vals, ∀ ℓ, valContainsBorrowShrRes ℓ v = Bool.false) ∧
    (∀ B ∈ As, ∀ v ∈ B.vals, absValNoNestedRef v = Bool.true) := by
  induction h with
  | empty _ => simp
  | plain _ _ hp =>
    have hb : ∀ v : Val, v.isPlainVal = Bool.true → v.hasNoBorrowsOrBot = Bool.true := fun v hv => by
      induction v <;> simp_all [Val.isPlainVal, Val.hasNoBorrowsOrBot]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := toabs_noBor_props_lift (hb _ hp)
    refine ⟨by simp [h₁], by simp [h₂], ?_, ?_⟩ <;>
      intro B hB v hv <;> simp only [List.mem_singleton] at hB <;> subst hB <;>
      simp only [List.mem_singleton] at hv <;> subst hv
    · exact h₃
    · exact h₄
  | mutLoan =>
    refine ⟨by simp [Val.activeBorrowsMut, Val.activeBorrowsMutI], by simp [activeBorrowMutTys], ?_, ?_⟩ <;>
      intro B hB v hv <;> simp only [List.mem_singleton] at hB <;> subst hB <;>
      simp only [List.mem_singleton] at hv <;> subst hv
    · intro ℓ; rfl
    · rfl
  | sharedLoan _ _ ℓ v =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := toabs_noBor_props_lift (v := v) (by simpa [Val.hasNoBorrowsOrBot] using hnb)
    refine ⟨by simp [Val.activeBorrowsMut, Val.activeBorrowsMutI] at *; simpa [Val.activeBorrowsMut, Val.activeBorrowsMutI] using h₁,
      by simp [activeBorrowMutTys, h₂], ?_, ?_⟩ <;>
      intro B hB v' hv' <;> simp only [List.mem_singleton] at hB <;> subst hB <;>
      simp only [List.mem_singleton] at hv' <;> subst hv'
    · intro ℓ'; simpa [valContainsBorrowShrRes] using h₃ ℓ'
    · simpa [absValNoNestedRef] using h₄
  | sumLeft _ ih | sumRight _ ih => exact ih hnb
  | pair _ _ _ ihl ihr =>
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hnb
    obtain ⟨a₁, a₂, a₃, a₄⟩ := ihl hnb.1; obtain ⟨b₁, b₂, b₃, b₄⟩ := ihr hnb.2
    refine ⟨by simp [List.flatMap_append, a₁, b₁], by simp [List.flatMap_append, a₂, b₂], ?_, ?_⟩ <;>
      intro B hB <;> rcases List.mem_append.mp hB with hl | hr
    · exact a₃ B hl
    · exact b₃ B hr
    · exact a₄ B hl
    · exact b₄ B hr
  | sharedBorrow | mutBorrow | symB => cases hnb

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ToAbs.toabs_noNestedRef_lift {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) (hno : v.hasOuterLoan = Bool.false) :
    ∀ A ∈ As, ∀ x ∈ A.vals, absValNoNestedRef x = Bool.true := by
  induction h with
  | empty _ => intro A hA; cases hA
  | plain _ _ hp =>
    intro A hA x hx; simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hx; subst hx
    exact (toabs_plain_props_lift (ℓ := default) hp).1
  | sharedBorrow =>
    intro A hA x hx; simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hx; subst hx; rfl
  | sharedLoan | mutLoan => simp [Val.hasOuterLoan] at hno
  | sumLeft _ ih | sumRight _ ih => exact ih (by simpa [Val.hasOuterLoan] using hno)
  | pair _ _ _ ihl ihr =>
    simp only [Val.hasOuterLoan, Bool.or_eq_false_iff] at hno
    intro A hA; rcases List.mem_append.mp hA with hl | hr
    · exact ihl hno.1 A hl
    · exact ihr hno.2 A hr
  | mutBorrow _ _ hnoBorBot hinner _ _ _ =>
    intro A hA x hx; simp only [List.mem_singleton] at hA; subst hA
    rcases List.mem_cons.mp hx with rfl | hx'
    · rfl
    · obtain ⟨B, hB, hxB⟩ := List.mem_flatMap.mp hx'
      exact (ToAbs.toabs_borrows_of_noBor_lift hinner hnoBorBot).2.2.2 B hB x hxB
  | symB =>
    intro A hA x hx; simp only [List.mem_singleton] at hA; subst hA; cases hx

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ToAbs.toabs_containsLoanShr_mem_lift {v : Val} {As : List RegionAbs} (h : ToAbs v As)
    (ℓ : Loan) : v.containsLoanShr ℓ = Bool.true → ∃ A ∈ As, A.containsLoanShr ℓ = Bool.true := by
  induction h with
  | empty hp =>
    intro hc; exfalso
    have : ∀ v : Val, v.hasNoLoansOrBorrows = Bool.true → v.containsLoanShr ℓ = Bool.false := fun v hv => by
      induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoanShr]
    rw [this _ hp] at hc; cases hc
  | plain _ _ hp _ => intro hc; rw [(toabs_plain_props_lift (ℓ := ℓ) hp).2] at hc; cases hc
  | sharedBorrow | mutLoan => intro hc; simp [Val.containsLoanShr] at hc
  | sharedLoan =>
    intro hc; exact ⟨_, List.mem_singleton_self _, by simp [RegionAbs.containsLoanShr, hc]⟩
  | sumLeft _ ih | sumRight _ ih => intro hc; exact ih (by simpa [Val.containsLoanShr] using hc)
  | pair _ _ _ ihl ihr =>
    intro hc; simp only [Val.containsLoanShr, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · obtain ⟨A, hA, hcA⟩ := ihl hc; exact ⟨A, List.mem_append_left _ hA, hcA⟩
    · obtain ⟨A, hA, hcA⟩ := ihr hc; exact ⟨A, List.mem_append_right _ hA, hcA⟩
  | mutBorrow _ _ _ _ _ _ _ _ ih =>
    intro hc
    obtain ⟨B, hB, hcB⟩ := ih (by simpa [Val.containsLoanShr] using hc)
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hcB ⊢
    obtain ⟨x, hx, hcx⟩ := hcB
    exact ⟨x, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨B, hB, hx⟩), hcx⟩
  | symB => intro hc; simp [Val.containsLoanShr] at hc

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem toabs_hasNoBorrows_of_noLoansOrBorrows_lift {v : Val} (h : v.hasNoLoansOrBorrows = Bool.true) :
    v.hasNoBorrows = Bool.true := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.hasNoBorrows]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem toabs_hasNoBorrows_of_plain_lift {v : Val} (h : v.isPlainVal = Bool.true) :
    v.hasNoBorrows = Bool.true := by
  induction v <;> simp_all [Val.isPlainVal, Val.hasNoBorrows]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem toabs_hasNoBorrows_of_noBorBot_lift {v : Val} (h : v.hasNoBorrowsOrBot = Bool.true) :
    v.hasNoBorrows = Bool.true := by
  induction v <;> simp_all [Val.hasNoBorrowsOrBot, Val.hasNoBorrows]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem toAbs_no_keyPres_lift {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    (∀ A ∈ As, ∀ p ∈ A.projs, ∃ σ τ R, p = .projBorrows σ τ R) ∧
    (∀ A ∈ As, ∀ w ∈ A.vals, ∀ σ, valContainsSymB σ w = Bool.true → valContainsSymB σ v = Bool.true) := by
  induction h with
  | empty => exact ⟨fun _ hA => (nomatch hA), fun _ hA => (nomatch hA)⟩
  | plain | sharedBorrow | sharedLoan | mutLoan =>
    refine ⟨(fun _ hA _ hp => by rcases List.mem_singleton.mp hA with rfl; cases hp),
      (fun _ hA _ hw _ hs => by rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hw with rfl; exact hs)⟩
  | sumLeft _ ih | sumRight _ ih =>
    exact ⟨ih.1, fun A hA w hw σ hs => by simpa [valContainsSymB] using ih.2 A hA w hw σ hs⟩
  | pair _ _ _ ihl ihr =>
    refine ⟨(fun A hA => by rcases List.mem_append.mp hA with h | h; exact ihl.1 A h; exact ihr.1 A h),
      (fun A hA w hw σ hs => by
        simp only [valContainsSymB, Bool.or_eq_true]
        rcases List.mem_append.mp hA with h | h
        · exact Or.inl (ihl.2 A h w hw σ hs)
        · exact Or.inr (ihr.2 A h w hw σ hs))⟩
  | mutBorrow _ _ _ _ _ _ _ _ ih =>
    refine ⟨(fun A hA p hp => by
      rcases List.mem_singleton.mp hA with rfl
      rcases List.mem_flatMap.mp hp with ⟨B, hB, hpB⟩; exact ih.1 B hB p hpB),
      (fun A hA w hw σ hs => by
        rcases List.mem_singleton.mp hA with rfl
        rcases List.mem_cons.mp hw with rfl | hmem
        · simp [valContainsSymB] at hs
        · rcases List.mem_flatMap.mp hmem with ⟨B, hB, hwB⟩
          simpa [valContainsSymB] using ih.2 B hB w hwB σ hs)⟩
  | symB =>
    exact ⟨(fun A hA p hp => by
      rcases List.mem_singleton.mp hA with rfl
      rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact ⟨_, _, _, rfl⟩),
      (fun A hA _ hw => by rcases List.mem_singleton.mp hA with rfl; cases hw)⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ToAbs.toabs_exists_containsLoan_lift {v : Val} {As : List RegionAbs} {ℓ : Loan}
    (hto : ToAbs v As) (hcon : v.containsLoan ℓ = Bool.true) :
    ∃ A ∈ As, A.containsLoan ℓ = Bool.true := by
  induction hto with
  | empty hp => rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at hcon; cases hcon
  | plain _ _ hp _ => rw [Val.containsLoan_false_of_isPlainVal hp ℓ] at hcon; cases hcon
  | sumLeft _ ih | sumRight _ ih => exact ih hcon
  | pair _ _ _ ihl ihr =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hcon
    rcases hcon with hl | hr
    · obtain ⟨A, hA, hc⟩ := ihl hl; exact ⟨A, List.mem_append_left _ hA, hc⟩
    · obtain ⟨A, hA, hc⟩ := ihr hr; exact ⟨A, List.mem_append_right _ hA, hc⟩
  | sharedBorrow a r ℓ' τ' _ =>
    exact ⟨_, List.mem_singleton.mpr rfl, by simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan, hcon]⟩
  | sharedLoan a r ℓ' w _ =>
    exact ⟨_, List.mem_singleton.mpr rfl, by simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan, hcon]⟩
  | mutLoan a r ℓ' τ' _ =>
    exact ⟨_, List.mem_singleton.mpr rfl, by simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan, hcon]⟩
  | @mutBorrow ℓ' w As_in a r τ' _ hinner _ _ _ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hcon
    rcases hcon with hEq | hw
    · exact ⟨_, List.mem_singleton.mpr rfl, by
        simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Val.containsLoan, hEq]⟩
    · obtain ⟨B, hB, hBc⟩ := ih hw
      have hno_kp : B.containsProjsLoan ℓ = Bool.false := by
        simp only [RegionAbs.containsProjsLoan, List.any_eq_false]
        intro p hp
        rcases (toAbs_no_keyPres_lift hinner).1 B hB p hp with ⟨_, _, _, rfl⟩
        simp [AbsProj.containsLoan]
      simp only [RegionAbs.containsLoan, hno_kp, Bool.or_false, RegionAbs.containsValsLoan,
        List.any_eq_true] at hBc
      obtain ⟨z, hz, hzc⟩ := hBc
      refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
      exact Or.inl ⟨z, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨B, hB, hz⟩), hzc⟩
  | symB => simp [Val.containsLoan] at hcon

private def optCellsNoAddr_lift (γt : LLBC.ThreadId) (hasPt : Bool) (v_llbc : LLBC.Val) : IProp GF :=
  if hasPt then LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v_llbc else iprop(emp)

private theorem optCellsNoAddr_unwrap_left_lift {γt : LLBC.ThreadId} {hasPt : Bool}
    {v₀ : LLBC.Val} {τ₁ : LLBC.Ty} :
    optCellsNoAddr_lift (GF := GF) γt hasPt (.left v₀ τ₁) ⊢
      optCellsNoAddr_lift (GF := GF) γt hasPt v₀ := by
  cases hasPt <;> dsimp only [optCellsNoAddr_lift, LLBC.Iris.ownValCellsNoAddr] <;> exact .rfl

private theorem optCellsNoAddr_unwrap_right_lift {γt : LLBC.ThreadId} {hasPt : Bool}
    {v₁ : LLBC.Val} {τ₀ : LLBC.Ty} :
    optCellsNoAddr_lift (GF := GF) γt hasPt (.right v₁ τ₀) ⊢
      optCellsNoAddr_lift (GF := GF) γt hasPt v₁ := by
  cases hasPt <;> dsimp only [optCellsNoAddr_lift, LLBC.Iris.ownValCellsNoAddr] <;> exact .rfl

private theorem optCellsNoAddr_split_pair_lift {γt : LLBC.ThreadId} {hasPt : Bool}
    {v₀ v₁ : LLBC.Val} :
    optCellsNoAddr_lift (GF := GF) γt hasPt (.pair v₀ v₁) ⊢
      optCellsNoAddr_lift (GF := GF) γt hasPt v₀ ∗ optCellsNoAddr_lift (GF := GF) γt hasPt v₁ := by
  cases hasPt
  · dsimp only [optCellsNoAddr_lift]; exact BI.emp_sep.mpr
  · dsimp only [optCellsNoAddr_lift, LLBC.Iris.ownValCellsNoAddr]; exact .rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem hasNoLoansOrBorrows_noBorShr_lift {v : Val} (h : v.hasNoLoansOrBorrows = Bool.true) :
    ∀ ℓ, valContainsBorrowShrRes ℓ v = Bool.false := fun ℓ => by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, valContainsBorrowShrRes]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem isPlainVal_props_lift {v : Val} (h : v.isPlainVal = Bool.true) :
    (∀ ℓ, valContainsBorrowShrRes ℓ v = Bool.false) ∧
    activeLoanMutTys v = [] ∧ activeBorrowMutTys v = [] ∧
    v.activeLoansMut = [] ∧ v.activeBorrowsMut = [] := by
  refine ⟨fun ℓ => ?_, ?_, ?_, ?_, ?_⟩ <;>
    induction v <;> simp_all [Val.isPlainVal, valContainsBorrowShrRes, activeLoanMutTys,
      activeBorrowMutTys, Val.activeLoansMut, Val.activeLoansMutI,
      Val.activeBorrowsMut, Val.activeBorrowsMutI]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ToAbs.containsBorrowShrRes_iff_lift {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) (ℓ : Loan) :
    (∃ A ∈ As, A.containsBorrowShrRes ℓ = Bool.true) ↔ v.containsBorrowShrRes ℓ = Bool.true := by
  induction h with
  | empty hplain =>
    have hno := hasNoLoansOrBorrows_noBorShr_lift hplain ℓ
    rw [valContainsBorrowShrRes_eq] at hno; simp [hno]
  | plain | sharedBorrow | sharedLoan | mutLoan =>
    simp [RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes]
  | sumLeft _ ih | sumRight _ ih =>
    simpa [Val.containsBorrowShrRes] using ih
  | pair _ _ _ ih_l ih_r =>
    simp only [List.mem_append, Val.containsBorrowShrRes, Bool.or_eq_true, ← ih_l, ← ih_r]
    constructor
    · rintro ⟨A, hl | hr, hcon⟩
      · exact Or.inl ⟨A, hl, hcon⟩
      · exact Or.inr ⟨A, hr, hcon⟩
    · rintro (⟨A, hl, hcon⟩ | ⟨A, hr, hcon⟩)
      · exact ⟨A, Or.inl hl, hcon⟩
      · exact ⟨A, Or.inr hr, hcon⟩
  | mutBorrow _ _ _ _ _ _ _ _ ih =>
    simp only [List.mem_singleton, exists_eq_left, RegionAbs.containsBorrowShrRes,
      List.any_cons, Val.containsBorrowShrRes, Bool.false_or, ← ih]
    simp only [List.any_eq_true, List.mem_flatMap]
    constructor
    · rintro ⟨w, ⟨B, hB, hw⟩, hcon⟩
      exact ⟨B, hB, w, hw, hcon⟩
    · rintro ⟨B, hB, w, hw, hcon_w⟩
      exact ⟨w, ⟨B, hB, hw⟩, hcon_w⟩
  | symB => simp [RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nodup_activeLoansMutData_of_env_lift {Ω : State} (hwf : PartialStateWF Ω)
    {id : Ident} {v : Val} (hget : Ω id = some v) :
    (v.activeLoansMutData.map Prod.fst).Nodup := by
  have hcv : ∀ w : Val, ∀ ℓ, ((w.activeLoansMutData).map Prod.fst).count ℓ = w.countLoanMut ℓ := by
    intro w ℓ; induction w with
    | loanMut ℓ' _ =>
      by_cases hll : ℓ' = ℓ <;> simp [Val.activeLoansMutData, Val.countLoanMut, hll]
      · intro h; exact hll h.symm
    | pair _ _ ih₀ ih₁ =>
      simp only [Val.activeLoansMutData, List.map_append, List.count_append, Val.countLoanMut, ih₀, ih₁]
    | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
    | _ => simp [Val.activeLoansMutData, Val.countLoanMut]
  refine nodup_of_count_le_one_toabs fun ℓ => ?_
  rw [hcv]
  exact (hwf.uniqueLoanMut ℓ).1 id v hget

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valAllSymBs_nil_of_noBorBot_lift {v : Val} (h : v.hasNoBorrowsOrBot = Bool.true) :
    valAllSymBs v = [] := by
  induction v <;> simp_all [Val.hasNoBorrowsOrBot, valAllSymBs]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valAllSymBs_nil_of_isPlainVal_lift {v : Val} (h : v.isPlainVal = Bool.true) :
    valAllSymBs v = [] := by
  induction v <;> simp_all [Val.isPlainVal, valAllSymBs]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem toAbs_projs_nil_of_noBorBot_lift {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) (hnb : v.hasNoBorrowsOrBot = Bool.true) :
    ∀ A ∈ As, A.projs = [] := by
  induction h with
  | empty => intro _ hA; cases hA
  | plain | sharedBorrow | sharedLoan | mutLoan =>
    intro A hA; rcases List.mem_singleton.mp hA with rfl; rfl
  | sumLeft _ ih | sumRight _ ih => exact ih hnb
  | pair _ _ _ ihl ihr =>
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hnb
    intro A hA; rcases List.mem_append.mp hA with h | h
    · exact ihl hnb.1 A h
    · exact ihr hnb.2 A h
  | mutBorrow | symB => cases hnb

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem toAbs_abs_valAllSymBs_nil_lift {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) (hno : v.hasOuterLoan = Bool.false) :
    ∀ A ∈ As, A.vals.flatMap valAllSymBs = [] := by
  intro A hA
  induction h generalizing A with
  | empty => cases hA
  | plain _ _ hp _ =>
    rcases List.mem_singleton.mp hA with rfl
    simp [valAllSymBs_nil_of_isPlainVal_lift hp]
  | sharedBorrow => rcases List.mem_singleton.mp hA with rfl; rfl
  | sharedLoan | mutLoan => simp [Val.hasOuterLoan] at hno
  | sumLeft _ ih | sumRight _ ih => exact ih (by simpa [Val.hasOuterLoan] using hno) A hA
  | pair _ _ _ ihl ihr =>
    simp only [Val.hasOuterLoan, Bool.or_eq_false_iff] at hno
    rcases List.mem_append.mp hA with h | h
    · exact ihl hno.1 A h
    · exact ihr hno.2 A h
  | @mutBorrow _ w As_m _ _ _ hnb hinner _ _ _ _ =>
    rcases List.mem_singleton.mp hA with rfl
    simp only [List.flatMap_cons, valAllSymBs, List.nil_append, List.flatMap_eq_nil_iff]
    intro z hz
    rcases List.mem_flatMap.mp hz with ⟨B, hB, hzB⟩
    refine List.eq_nil_iff_forall_not_mem.mpr fun σ hσ => ?_
    have hc := (toAbs_no_keyPres_lift hinner).2 B hB z hzB σ (mem_valAllSymBs_iff.mp hσ)
    have hnw := valAllSymBs_nil_of_noBorBot_lift hnb
    have hm := mem_valAllSymBs_iff.mpr hc
    rw [hnw] at hm; cases hm
  | symB => rcases List.mem_singleton.mp hA with rfl; rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem toAbs_proj_mem_lift {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    ∀ A ∈ As, ∀ p ∈ A.projs, p.symId ∈ valAllSymBs v := by
  induction h with
  | empty => intro _ hA; cases hA
  | plain | sharedBorrow | sharedLoan | mutLoan =>
    intro _ hA _ hp; rcases List.mem_singleton.mp hA with rfl; cases hp
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    intro A hA p hp; simp only [valAllSymBs, List.mem_append]
    rcases List.mem_append.mp hA with h | h
    · exact .inl (ihl A h p hp)
    · exact .inr (ihr A h p hp)
  | mutBorrow _ _ _ _ _ _ _ _ ih =>
    intro A hA p hp; rcases List.mem_singleton.mp hA with rfl
    rcases List.mem_flatMap.mp hp with ⟨B, hB, hpB⟩
    simpa [valAllSymBs] using ih B hB p hpB
  | symB =>
    intro A hA p hp; rcases List.mem_singleton.mp hA with rfl
    rcases List.mem_map.mp hp with ⟨_, _, rfl⟩
    simp [AbsProj.symId, valAllSymBs]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem toAbs_proj_symBTy_lift {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    ∀ A ∈ As, ∀ p ∈ A.projs, valHasSymBTy p.symId p.ty v := by
  induction h with
  | empty => intro _ hA; cases hA
  | plain | sharedBorrow | sharedLoan | mutLoan =>
    intro _ hA _ hp; rcases List.mem_singleton.mp hA with rfl; cases hp
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    intro A hA p hp; simp only [valHasSymBTy]
    rcases List.mem_append.mp hA with h | h
    · exact .inl (ihl A h p hp)
    · exact .inr (ihr A h p hp)
  | mutBorrow _ _ _ _ _ _ _ _ ih =>
    intro A hA p hp; rcases List.mem_singleton.mp hA with rfl
    rcases List.mem_flatMap.mp hp with ⟨B, hB, hpB⟩
    exact ih B hB p hpB
  | symB =>
    intro A hA p hp; rcases List.mem_singleton.mp hA with rfl
    rcases List.mem_map.mp hp with ⟨_, _, rfl⟩
    simp [AbsProj.symId, AbsProj.ty, valHasSymBTy]

private theorem toAbs_ownAbsList_lift {γt : LLBC.ThreadId}
    {E : CoPset} {R : Type} (hsub : ↑LLBC.Iris.syncN ⊆ E) {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} :
    ∀ {m_u : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
      {v : Val} {As : List RegionAbs} {k k_out : ContITree Eff R}
      {ρ_cur : SemEnv Eff} {fb fl : FracMap} {v_llbc : LLBC.Val} {hv_u : DataVal}
      {hasPt : Bool},
      ToAbsITree m_u v As k k_out →
      v.hasOuterLoan = Bool.false →
      v.isEnvVal = Bool.true →
      (v.activeLoansMutData.map Prod.fst).Nodup →
      (∀ ℓ, v.countLoanShr ℓ ≤ 1) →
      (hasPt = Bool.false → valHasNoBorrowMutAndLoans v = Bool.true) →
      (∀ ρ' : SemEnv Eff, ρ'.vars = ρ_cur.vars → m_u ρ' = LeanDev.ITree.ITree.ret hv_u) →
      optCellsNoAddr_lift (GF := GF) γt hasPt v_llbc -∗
      symRawShrBagOf γt S_sym (valAllSymBs v) -∗
      OwnValLoanFrac γt L S ρ_cur.vars fb fl v v_llbc hv_u S_sym -∗
      |={E}=> ∃ (ρ_out : SemEnv Eff) (fracsReq_As fracsOut_As : AbsId → FracMap),
        ⌜ρ_out.vars = ρ_cur.vars ∧
         (∀ a, a ∉ As.map RegionAbs.absId → ρ_out.getBack a = ρ_cur.getBack a) ∧
         (∀ A ∈ As, (ρ_out.getBack A.absId).isSome = Bool.true) ∧
         foldAbsFrac As fracsOut_As = fb ∧
         (∀ A ∈ As, ∀ ℓ, optQpLe (fracsReq_As A.absId ℓ) (fl ℓ)) ∧
         k_out ρ_cur = k ρ_out⌝ ∗
        OwnAbsList γt E L S S_sym ρ_out fracsReq_As fracsOut_As As := by
  intro m_u v As k k_out ρ_cur fb fl v_llbc hv_u hasPt htr
  induction htr generalizing ρ_cur fb fl v_llbc hv_u hasPt with
  | @empty _ w _ hplain =>
    intro _ _ _ _ _ _
    iintro _ _ Hvf
    have hnb : w.hasNoBorrows = Bool.true := toabs_hasNoBorrows_of_noLoansOrBorrows_lift hplain
    icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows hnb)).trans
      BI.persistent_and_sep_mp) $$ Hvf with ⟨_, %hf_eq⟩
    imodintro; iexists ρ_cur, (fun _ => FracMap.empty), (fun _ => FracMap.empty)
    isplitl []
    · ipureintro
      exact ⟨rfl, fun _ _ => rfl, fun _ hA => False.elim (List.not_mem_nil hA), hf_eq.symm,
        fun _ hA => False.elim (List.not_mem_nil hA), rfl⟩
    · dsimp only [OwnAbsList]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | @plain _ absId regions w k' hplain =>
    intro _ _ _ _ _ _
    iintro _ _ Hvf
    obtain ⟨hno, hl_nil, hb_nil, _, _⟩ := isPlainVal_props_lift hplain
    have hnb : w.hasNoBorrows = Bool.true := toabs_hasNoBorrows_of_plain_lift hplain
    icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows hnb)).trans
      BI.persistent_and_sep_mp) $$ Hvf with ⟨_, %hf_eq⟩
    let v_back : BackClosure Eff := fun _ => LeanDev.ITree.ITree.ret []
    let ρ_out := ρ_cur.setBack absId v_back
    imodintro; iexists ρ_out, (fun _ => FracMap.empty), (fun _ => FracMap.empty)
    isplitl []
    · ipureintro
      refine ⟨rfl, fun a ha => ?_, fun A hA => ?_, ?_, fun _ _ _ => optQpLe_none _, rfl⟩
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
        simp [ρ_out, SemEnv.getBack, SemEnv.setBack, ha]
      · simp only [List.mem_singleton] at hA; subst hA
        simp [ρ_out, SemEnv.getBack, SemEnv.setBack]
      · rw [foldAbsFrac_cons, foldAbsFrac_nil, FracMap.empty_add, hf_eq]
    · dsimp only [OwnAbsList]; iapply (BI.BigSepL.bigSepL_cons.trans BI.sep_emp).2
      dsimp only [OwnAbsEntry]
      isplitl []
      · iapply TriplesAddrAgree.of_noNested
        intro z hz; simp only [List.mem_singleton] at hz; subst hz
        exact valNoNestedLoanShr_of_valHasNoLoanShr
          (valHasNoLoanShr_of_valHasNoBorrowMutAndLoans (valHasNoBorrowMutAndLoans_of_isPlainVal hplain))
      iexists v_back, [], iprop(emp), iprop(emp)
      isplitl []
      · ipureintro; exact ⟨by simp [ρ_out, SemEnv.getBack, SemEnv.setBack], fun ℓ h => by simp [FracMap.empty] at h⟩
      isplitl []; · dsimp only [rawShrTokBag]; ipureintro; trivial
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      iapply (InterpAbs.of_det_noProjs rfl
        (fun ℓ => by
          simp only [FracMap.empty, Option.isSome_none, RegionAbs.containsTopBorrowShrRes,
            List.any_cons, List.any_nil, Bool.or_false]
          exact (Val.containsTopBorrowShrRes_false_of_containsBorrowShrRes_false
            (by simpa [valContainsBorrowShrRes_eq] using hno ℓ)).symm)
        (Or.inr rfl))
      iintro %loanHVs %hlen
      have hnl : loanHVs = [] := List.eq_nil_of_length_eq_zero (by
        rw [← loansMutData_length_toabs, loansMutData_eq_map_toabs] at hlen
        simpa [regionAbsLoanMutTys, hl_nil] using hlen)
      subst hnl
      iexists []
      isplitl []
      · ipureintro
        refine ⟨by rw [← borrowsMutData_length_toabs, borrowsMutData_eq_map_toabs]; simp [regionAbsBorrowMutTys, hb_nil],
          fun Φ_fail Ψ => ?_⟩
        dsimp only [v_back, LeanDev.ITree.Iris.wpMWithFail]; rw [LeanDev.ITree.Iris.wpWithFail_ret]
      iintro %ls_in ⟨%hls, _⟩ _ Hbag _
      imodintro; iexists ls_in; isplitl []
      · ipureintro; exact ⟨hls, fun ℓ h => by simp [FracMap.empty] at h⟩
      isplitl []
      · simp only [regionAbsBorrowMutTys, List.flatMap_cons, List.flatMap_nil, List.append_nil, hb_nil]
        dsimp only [absMutBorrowOutputs]; ipureintro; trivial
      · iexact Hbag
  | @sharedBorrow _ absId regions ℓ τ k' =>
    intro _ _ _ _ _ _
    iintro _ _ Hvf
    dsimp only [OwnValLoanFrac]
    icases Hvf with ⟨%q, %a_pl, %u_pl, %hv_s, %h, Hshr, Haddr⟩
    obtain ⟨_, hS, _, hf, _⟩ := h
    let v_back : BackClosure Eff := fun _ => LeanDev.ITree.ITree.ret []
    let ρ_out := ρ_cur.setBack absId v_back
    let f_out := fun a => if a == absId then FracMap.single ℓ q.toShrFrac else FracMap.empty
    imodintro; iexists ρ_out, (fun _ => FracMap.empty), f_out
    isplitl []
    · ipureintro
      refine ⟨rfl, fun a ha => ?_, fun A hA => ?_, ?_, fun _ _ _ => optQpLe_none _, rfl⟩
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
        simp [ρ_out, SemEnv.getBack, SemEnv.setBack, ha]
      · simp only [List.mem_singleton] at hA; subst hA
        simp [ρ_out, SemEnv.getBack, SemEnv.setBack]
      · simp [foldAbsFrac, f_out, hf]
    · dsimp only [OwnAbsList]; iapply (BI.BigSepL.bigSepL_cons.trans BI.sep_emp).2
      dsimp only [OwnAbsEntry]
      isplitl []
      · iapply TriplesAddrAgree.of_noNested
        intro z hz; simp only [List.mem_singleton] at hz; subst hz; rfl
      iexists v_back, [], iprop(emp), iprop(emp)
      isplitl []
      · ipureintro; exact ⟨by simp [ρ_out, SemEnv.getBack, SemEnv.setBack], fun ℓ' h => by simp [FracMap.empty] at h⟩
      isplitl []; · dsimp only [rawShrTokBag]; ipureintro; trivial
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      iapply (InterpAbs.of_det_noProjs rfl
        (fun ℓ' => by
          simp only [f_out, beq_self_eq_true, ↓reduceIte, FracMap.single, RegionAbs.containsTopBorrowShrRes,
            List.any_cons, List.any_nil, Bool.or_false, Val.containsTopBorrowShrRes]
          by_cases he : ℓ = ℓ'
          · subst he; simp
          · simp [he, Ne.symm he])
        (Or.inl (by rw [← loansMutData_length_toabs, loansMutData_eq_map_toabs]; simp [regionAbsLoanMutTys, activeLoanMutTys])))
      iintro %loanHVs %hlen
      have hnl : loanHVs = [] := List.eq_nil_of_length_eq_zero (by
        rw [← loansMutData_length_toabs, loansMutData_eq_map_toabs] at hlen
        simpa [regionAbsLoanMutTys, activeLoanMutTys] using hlen)
      subst hnl; iexists []
      isplitl []
      · ipureintro
        refine ⟨by rw [← borrowsMutData_length_toabs, borrowsMutData_eq_map_toabs]; simp [regionAbsBorrowMutTys, activeBorrowMutTys],
          fun Φ_fail Ψ => ?_⟩
        dsimp only [v_back, LeanDev.ITree.Iris.wpMWithFail]; rw [LeanDev.ITree.Iris.wpWithFail_ret]
      iintro %ls_in ⟨%hls, _⟩ _ Hbag _
      let ls_out := if ℓ ∈ ls_in then ls_in else ℓ :: ls_in
      have hnd' : ls_out.Nodup := by
        dsimp only [ls_out]; by_cases hm : ℓ ∈ ls_in <;> simp [hm, hls]
      have hcov_emp : ∀ ℓ', (FracMap.empty ℓ').isSome = Bool.true → ℓ' ∈ ls_in := fun _ h => by
        simp [FracMap.empty] at h
      ihave Hbag' : shrTokBag γt L S (f_out absId) ls_out $$ [Hshr Haddr Hbag]
      · simp only [f_out, beq_self_eq_true, ↓reduceIte]
        rw [← FracMap.add_empty (FracMap.single ℓ q.toShrFrac)]
        iapply (shrTokBag_deposit_single γt L S ℓ q.toShrFrac hls hcov_emp)
        isplitr [Hbag]
        · dsimp only [optShrTok]; iexists a_pl, u_pl, hv_s; isplitl []; (· ipureintro; exact hS)
          iframe Hshr Haddr
        · iexact Hbag
      imodintro; iexists ls_out; isplitl []
      · ipureintro; refine ⟨hnd', fun ℓ' h' => ?_⟩
        simp only [f_out, beq_self_eq_true, ↓reduceIte, FracMap.single] at h'
        split at h' <;> simp_all
        by_cases hm : ℓ ∈ ls_in <;> simp [ls_out, hm]
      isplitl []
      · simp only [regionAbsBorrowMutTys, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          activeBorrowMutTys]
        dsimp only [absMutBorrowOutputs]; ipureintro; trivial
      · iexact Hbag'
  | sharedLoan _ _ _ _ => intro hno; simp [Val.hasOuterLoan] at hno
  | mutLoan _ _ _ _ => intro hno; simp [Val.hasOuterLoan] at hno
  | @sumLeft m_u' v' τ₁ As' k' k_out' hinner ih =>
    intro hno henv hnd hcnt hopt hm_u
    iintro Hpt Hsb Hvf
    dsimp only [OwnValLoanFrac]
    icases Hvf with ⟨%v'_llbc, %τ₁_llbc, %hv', %h, Hvf'⟩
    obtain ⟨hvl, _, hhv⟩ := h
    subst hvl; subst hhv
    ihave Hpt' : optCellsNoAddr_lift (GF := GF) γt hasPt v'_llbc $$ [Hpt]
    · iapply optCellsNoAddr_unwrap_left_lift; iexact Hpt
    have hm_next : ∀ ρ' : SemEnv Eff, ρ'.vars = ρ_cur.vars →
        (fun ρ => LeanDev.ITree.ITree.bind (m_u' ρ)
          (fun | .inl dv' => LeanDev.ITree.ITree.ret dv' | _ => LeanDev.ITree.ITree.ub)) ρ' =
          LeanDev.ITree.ITree.ret hv' := fun ρ' hvars => by
      dsimp only; rw [hm_u ρ' hvars, LeanDev.ITree.bind_ret]
    ihave Hsb' : symRawShrBagOf γt S_sym (valAllSymBs v') $$ [Hsb]
    · dsimp only [valAllSymBs]; iexact Hsb
    imod (ih hno henv hnd hcnt hopt hm_next) $$ Hpt' Hsb' Hvf' with
      ⟨%ρ_out, %req', %out', %hres, Habs⟩
    imodintro; iexists ρ_out, req', out'
    isplitl []; · ipureintro; exact hres
    · iexact Habs
  | @sumRight m_u' v' τ₀ As' k' k_out' hinner ih =>
    intro hno henv hnd hcnt hopt hm_u
    iintro Hpt Hsb Hvf
    dsimp only [OwnValLoanFrac]
    icases Hvf with ⟨%v'_llbc, %τ₀_llbc, %hv', %h, Hvf'⟩
    obtain ⟨hvl, _, hhv⟩ := h
    subst hvl; subst hhv
    ihave Hpt' : optCellsNoAddr_lift (GF := GF) γt hasPt v'_llbc $$ [Hpt]
    · iapply optCellsNoAddr_unwrap_right_lift; iexact Hpt
    have hm_next : ∀ ρ' : SemEnv Eff, ρ'.vars = ρ_cur.vars →
        (fun ρ => LeanDev.ITree.ITree.bind (m_u' ρ)
          (fun | .inr dv' => LeanDev.ITree.ITree.ret dv' | _ => LeanDev.ITree.ITree.ub)) ρ' =
          LeanDev.ITree.ITree.ret hv' := fun ρ' hvars => by
      dsimp only; rw [hm_u ρ' hvars, LeanDev.ITree.bind_ret]
    ihave Hsb' : symRawShrBagOf γt S_sym (valAllSymBs v') $$ [Hsb]
    · dsimp only [valAllSymBs]; iexact Hsb
    imod (ih hno henv hnd hcnt hopt hm_next) $$ Hpt' Hsb' Hvf' with
      ⟨%ρ_out, %req', %out', %hres, Habs⟩
    imodintro; iexists ρ_out, req', out'
    isplitl []; · ipureintro; exact hres
    · iexact Habs
  | @pair m_u' v_l v_r As_l As_r k' k_mid k_out' hl hr hdisj ihl ihr =>
    intro hno henv hnd hcnt hopt hm_u
    simp only [Val.hasOuterLoan, Bool.or_eq_false_iff] at hno
    simp only [Val.isEnvVal, Bool.and_eq_true] at henv
    simp only [Val.activeLoansMutData, List.map_append, List.nodup_append] at hnd
    have hcnt_l : ∀ ℓ, v_l.countLoanShr ℓ ≤ 1 := fun ℓ => by
      have := hcnt ℓ; simp only [Val.countLoanShr] at this; omega
    have hcnt_r : ∀ ℓ, v_r.countLoanShr ℓ ≤ 1 := fun ℓ => by
      have := hcnt ℓ; simp only [Val.countLoanShr] at this; omega
    iintro Hpt Hsb Hvf
    ihave Hsb_app : symRawShrBagOf γt S_sym (valAllSymBs v_l ++ valAllSymBs v_r) $$ [Hsb]
    · dsimp only [valAllSymBs]; iexact Hsb
    icases (symRawShrBagOf_append (GF := GF) (γt := γt) (S_sym := S_sym)
      (valAllSymBs v_l) (valAllSymBs v_r)).mp $$ Hsb_app with ⟨Hsb_l, Hsb_r⟩
    dsimp only [OwnValLoanFrac]
    icases Hvf with ⟨%v_l_llbc, %v_r_llbc, %hv_l, %hv_r, %fb_l, %fb_r, %fl_l, %fl_r, %h, Hvf_l, Hvf_r⟩
    obtain ⟨hvl, hhv, hfb_eq, hfl_eq⟩ := h
    subst hvl; subst hhv
    icases optCellsNoAddr_split_pair_lift $$ Hpt with ⟨Hpt_l, Hpt_r⟩
    have hopt_l' : hasPt = Bool.false → valHasNoBorrowMutAndLoans v_l = Bool.true := fun h => by
      have := hopt h; simp only [valHasNoBorrowMutAndLoans, Bool.and_eq_true] at this; exact this.1
    have hopt_r' : hasPt = Bool.false → valHasNoBorrowMutAndLoans v_r = Bool.true := fun h => by
      have := hopt h; simp only [valHasNoBorrowMutAndLoans, Bool.and_eq_true] at this; exact this.2
    have hm_l : ∀ ρ' : SemEnv Eff, ρ'.vars = ρ_cur.vars →
        (fun ρ => LeanDev.ITree.ITree.bind (m_u' ρ)
          (fun | .pair dv_l _ => LeanDev.ITree.ITree.ret dv_l | _ => LeanDev.ITree.ITree.ub)) ρ' =
          LeanDev.ITree.ITree.ret hv_l := fun ρ' hvars => by
      dsimp only; rw [hm_u ρ' hvars, LeanDev.ITree.bind_ret]
    imod (ihl hno.1 henv.1 hnd.1 hcnt_l hopt_l' hm_l) $$ Hpt_l Hsb_l Hvf_l with
      ⟨%ρ₁, %req_l, %out_l, %hres_l, Habs_l⟩
    obtain ⟨hvars₁, hnot₁, hback_l, hf_l, hreq_l, hk_l⟩ := hres_l
    ihave Hvf_r' : OwnValLoanFrac γt L S ρ₁.vars fb_r fl_r v_r v_r_llbc hv_r S_sym $$ [Hvf_r]
    · rw [hvars₁]; iexact Hvf_r
    have hm_r : ∀ ρ' : SemEnv Eff, ρ'.vars = ρ₁.vars →
        (fun ρ => LeanDev.ITree.ITree.bind (m_u' ρ)
          (fun | .pair _ dv_r => LeanDev.ITree.ITree.ret dv_r | _ => LeanDev.ITree.ITree.ub)) ρ' =
          LeanDev.ITree.ITree.ret hv_r := fun ρ' hvars => by
      dsimp only; rw [hm_u ρ' (hvars.trans hvars₁), LeanDev.ITree.bind_ret]
    imod (ihr hno.2 henv.2 hnd.2.1 hcnt_r hopt_r' hm_r) $$ Hpt_r Hsb_r Hvf_r' with
      ⟨%ρ_out, %req_r, %out_r, %hres_r, Habs_r⟩
    obtain ⟨hvars_r, hnot_r, hback_r, hf_r, hreq_r, hk_r⟩ := hres_r
    have hback_l_out : ∀ A ∈ As_l, ρ_out.getBack A.absId = ρ₁.getBack A.absId := fun A hA =>
      hnot_r A.absId fun hm => hdisj A.absId (List.mem_map_of_mem hA) hm
    have hnot_out : ∀ a, a ∉ (As_l ++ As_r).map RegionAbs.absId → ρ_out.getBack a = ρ_cur.getBack a := fun a ha => by
      simp only [List.map_append, List.mem_append, not_or] at ha
      exact (hnot_r a ha.2).trans (hnot₁ a ha.1)
    let fracsReq : AbsId → FracMap := fun a => if a ∈ As_l.map RegionAbs.absId then req_l a else req_r a
    let fracsOut : AbsId → FracMap := fun a => if a ∈ As_l.map RegionAbs.absId then out_l a else out_r a
    have hql' : ∀ A ∈ As_l, fracsReq A.absId = req_l A.absId := fun A hA =>
      ite_eq_left_iff.mpr fun hn => absurd (List.mem_map_of_mem hA) hn
    have hqr' : ∀ A ∈ As_r, fracsReq A.absId = req_r A.absId := fun A hA =>
      ite_eq_right_iff.mpr fun hm => absurd (hdisj A.absId hm (List.mem_map_of_mem hA)) id
    have hfl' : ∀ A ∈ As_l, fracsOut A.absId = out_l A.absId := fun A hA =>
      ite_eq_left_iff.mpr fun hn => absurd (List.mem_map_of_mem hA) hn
    have hfr' : ∀ A ∈ As_r, fracsOut A.absId = out_r A.absId := fun A hA =>
      ite_eq_right_iff.mpr fun hm => absurd (hdisj A.absId hm (List.mem_map_of_mem hA)) id
    imodintro; iexists ρ_out, fracsReq, fracsOut
    isplitl []
    · ipureintro
      refine ⟨hvars_r.trans hvars₁, hnot_out, fun A hA => ?_, ?_, fun A hA ℓ => ?_, hk_l.trans hk_r⟩
      · rcases List.mem_append.mp hA with hl | hr
        · rw [hback_l_out A hl]; exact hback_l A hl
        · exact hback_r A hr
      · rw [foldAbsFrac_append, foldAbsFrac_congr hfl', foldAbsFrac_congr hfr', hf_l, hf_r, hfb_eq]
      · rw [hfl_eq, FracMap.add_apply]
        rcases List.mem_append.mp hA with hl | hr
        · rw [hql' A hl]; exact optQpLe_trans (hreq_l A hl ℓ) (optQpLe_add_left _ _)
        · rw [hqr' A hr]; exact optQpLe_trans (hreq_r A hr ℓ) (optQpLe_add_right _ _)
    · iapply (OwnAbsList.pushAbsList As_l As_r).2
      isplitl [Habs_l]
      · iapply (OwnAbsList.congr_fracs hql' hfl'); iapply (OwnAbsList.congr_env hback_l_out); iexact Habs_l
      · iapply (OwnAbsList.congr_fracs hqr' hfr'); iexact Habs_r
  | @mutBorrow m_u' ℓ_m w As_m absId regions τ_m k' hnoBorBot hinner hnotMem hsize hty =>
    intro hno henv hnd hcnt hopt hm_u
    cases hasPt with
    | false => simp [valHasNoBorrowMutAndLoans] at hopt
    | true =>
      iintro Hpt _ Hvf
      dsimp only [OwnValLoanFrac]
      icases Hvf with ⟨%w_llbc, %hvl, Hvf_w⟩
      subst hvl
      have hnb_w : w.hasNoBorrows = Bool.true := toabs_hasNoBorrows_of_noBorBot_lift hnoBorBot
      icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows hnb_w)).trans
        BI.persistent_and_sep_mp) $$ Hvf_w with ⟨Hvf_w, %hfb⟩
      icases ((BI.and_intro .rfl OwnValLoanFrac.frac_loan_isSome_iff).trans BI.persistent_and_sep_mp) $$ Hvf_w
        with ⟨Hvf_w, %hfl⟩
      icases ((BI.and_intro .rfl OwnValLoanFrac.toabs_shape_lift).trans BI.persistent_and_sep_mp) $$ Hvf_w
        with ⟨Hvf_w, %hshape⟩
      icases OwnValLoanFrac.addrAgree $$ Hvf_w with ⟨#HagW, Hvf_w⟩
      let loansTyped := (As_m.flatMap RegionAbs.vals).flatMap Val.activeLoansMutData
      let back : BackClosure Eff := fun inVals =>
        LeanDev.ITree.ITree.bind (reconstructBorrowedValITree w hv_u (loansTyped.zip inVals)) fun out_dv =>
          LeanDev.ITree.ITree.ret [out_dv]
      let ρ_out := ρ_cur.setBack absId back
      have hk_eq : synthesizeToAbsMutBorrowITree m_u' w As_m absId k' ρ_cur = k' ρ_out := by
        dsimp only [synthesizeToAbsMutBorrowITree]
        rw [hm_u ρ_cur rfl, LeanDev.ITree.bind_ret]
      have hlt_eq : loansTyped = w.activeLoansMutData := ToAbs.toabs_activeLoansMutData_eq_lift hinner hnoBorBot
      have hltys_eq : (As_m.flatMap RegionAbs.vals).flatMap activeLoanMutTys = activeLoanMutTys w :=
        ToAbs.toabs_activeLoanMutTys_eq_lift hinner hnoBorBot
      obtain ⟨hb1, hb2, hbrs, _⟩ := ToAbs.toabs_borrows_of_noBor_lift hinner hnoBorBot
      let A : RegionAbs :=
        { absId := absId, regions := regions,
          vals := .borrowMut ℓ_m (.ignored τ_m) :: As_m.flatMap RegionAbs.vals,
          projs := As_m.flatMap RegionAbs.projs }
      have hcbr : ∀ ℓ', RegionAbs.containsBorrowShrRes ℓ' A = Bool.false := fun ℓ' => by
        simp only [A, RegionAbs.containsBorrowShrRes, List.any_cons, Val.containsBorrowShrRes, Bool.false_or,
          List.any_eq_false]
        intro v' hv'; simp only [List.mem_flatMap] at hv'; rcases hv' with ⟨B, hB, hvB⟩
        rw [← valContainsBorrowShrRes_eq]; exact Bool.eq_false_iff.mp (hbrs B hB v' hvB ℓ')
      have hreqA : ∀ ℓ, (fl ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true := fun ℓ h => by
        rw [hfl ℓ] at h
        obtain ⟨B, hB, hcB⟩ := ToAbs.toabs_containsLoanShr_mem_lift hinner ℓ h
        simp only [A, RegionAbs.containsLoanShr, List.any_eq_true] at hcB ⊢
        obtain ⟨x, hx, hcx⟩ := hcB
        exact ⟨x, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨B, hB, hx⟩), hcx⟩
      imodintro; iexists ρ_out, (fun _ => fl), (fun _ => FracMap.empty)
      isplitl []
      · ipureintro
        refine ⟨rfl, fun a ha => ?_, fun B hB => ?_, ?_, fun _ _ ℓ => optQpLe_refl _, hk_eq⟩
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
          simp [ρ_out, SemEnv.getBack, SemEnv.setBack, ha]
        · simp only [List.mem_singleton] at hB; subst hB
          simp [ρ_out, SemEnv.getBack, SemEnv.setBack]
        · simp [foldAbsFrac, FracMap.empty_add, hfb]
      · dsimp only [OwnAbsList]; iapply (BI.BigSepL.bigSepL_cons.trans BI.sep_emp).2
        dsimp only [OwnAbsEntry]
        isplitl []
        · iapply (TriplesAddrAgree.mono (R := valShrTriples w) fun ℓs p ℓ ⟨z, hz, hT⟩ => by
            rcases List.mem_cons.mp hz with rfl | hz
            · cases hT
            · obtain ⟨C, hC, hzC⟩ := List.mem_flatMap.mp hz
              exact ToAbs.triples_sub hinner C hC z hzC ℓs p ℓ hT) $$ HagW
        iexists back, [], iprop(emp), iprop(emp)
        isplitl []
        · ipureintro; exact ⟨by simp [ρ_out, SemEnv.getBack, SemEnv.setBack], hreqA⟩
        isplitl []; · dsimp only [rawShrTokBag]; ipureintro; trivial
        isplitl []; · ipureintro; trivial
        isplitl []; · ipureintro; trivial
        have hprojs_nil : A.projs = [] := List.flatMap_eq_nil_iff.mpr (toAbs_projs_nil_of_noBorBot_lift hinner hnoBorBot)
        iapply (InterpAbs.of_det_noProjs hprojs_nil
          (fun ℓ' => by
            dsimp only [A] at hcbr
            rw [show (FracMap.empty ℓ').isSome = Bool.false from rfl,
              RegionAbs.containsTopBorrowShrRes_false_of_containsBorrowShrRes_false (hcbr ℓ')])
          (Or.inr rfl))
        iintro %loanHVs %hlen
        have hnumL : A.numLoansMut = w.activeLoansMutData.length := by
          rw [← loansMutData_length_toabs, loansMutData_eq_map_toabs]
          simp [A, regionAbsLoanMutTys, activeLoanMutTys, hltys_eq, activeLoansMutData_eq_map_tys_lift]
        have hlen_w : loanHVs.length = w.activeLoansMutData.length := hlen.trans hnumL
        obtain ⟨hv_out, hrec_lt⟩ := toabs_reconstructBorrowedValITree_of_shape_lift (loansTyped.zip loanHVs) hshape
        iexists [hv_out]
        isplitl []
        · ipureintro; refine ⟨?_, fun Φ_fail Ψ => ?_⟩
          · rw [← borrowsMutData_length_toabs, borrowsMutData_eq_map_toabs]
            simp [A, regionAbsBorrowMutTys, activeBorrowMutTys, hb2]
          · dsimp only [back, LeanDev.ITree.Iris.wpMWithFail]
            rw [hrec_lt, LeanDev.ITree.bind_ret, LeanDev.ITree.Iris.wpWithFail_ret]
        iintro %ls_in ⟨%hls, %hcov⟩ Hmut Hbag _
        ihave Hmut' : absMutLoanInputs (GF := GF) γt L (activeLoanMutTys w) loanHVs $$ [Hmut]
        · simp only [A, regionAbsLoanMutTys, List.flatMap_cons, activeLoanMutTys, List.nil_append, hltys_eq]
          iexact Hmut
        ihave Hpt_bm : (∃ a', ((L ℓ_m) ↦addr a') ∗ LLBC.Iris.ownValCells γt a' w_llbc) $$ [Hpt]
        · simp only [optCellsNoAddr_lift, ↓reduceIte, LLBC.Iris.ownValCellsNoAddr]; iexact Hpt
        icases Hpt_bm with ⟨%a, #Haddr_m, Hcells_w⟩
        imod (toabs_resolve_lift hsub hls (F := fl) (fl := fl)
          hnoBorBot henv hnd hcnt (fun _ _ => rfl) hcov hlen_w) $$ Hmut' Hbag Hvf_w Hcells_w with
          ⟨%w_out_llbc, %hv_out', %hres, Hbag', Hcells_out⟩
        obtain ⟨hrec', _, hp'⟩ := hres
        have heq_hv : hv_out' = hv_out := by
          have hrec'' := hrec'
          rw [← hlt_eq, hrec_lt] at hrec''
          cases LeanDev.ITree.ret_inj.mp hrec''; rfl
        subst heq_hv
        rw [hty] at hp'
        have hFe : (fun ℓ => if w.containsLoanShr ℓ = Bool.true then none else fl ℓ) = FracMap.empty := by
          funext ℓ; split
          · rfl
          · rename_i h
            have := hfl ℓ; rw [Bool.not_eq_true] at h
            rw [h] at this
            simpa [FracMap.empty] using this
        have hbag_eq : shrTokBag (GF := GF) γt L S (fun ℓ => if w.containsLoanShr ℓ = Bool.true then none else fl ℓ)
            ls_in ⊢ shrTokBag γt L S FracMap.empty ls_in := by rw [hFe]
        imodintro; iexists ls_in
        isplitl []; · ipureintro; exact ⟨hls, fun ℓ' h' => by simp [FracMap.empty] at h'⟩
        isplitl [Hcells_out]
        · simp only [A, regionAbsBorrowMutTys, List.flatMap_cons, activeBorrowMutTys, hb2, List.append_nil,
            absMutBorrowOutputs]
          isplitl [Hcells_out]
          · iexists w_out_llbc
            isplitl [Hcells_out]
            · dsimp only [LLBC.Iris.mutLoanTok]; iexists a; iframe Haddr_m Hcells_out
            · ipureintro; exact hp'
          · ipureintro; trivial
        · iapply hbag_eq; iexact Hbag'
  | @symB m_u' absId regions σ τ k' hflat hforget =>
    intro _ _ _ _ hopt hm_u
    cases hasPt with
    | false => simp [valHasNoBorrowMutAndLoans] at hopt
    | true =>
      iintro Hpt Hsb Hvf
      dsimp only [OwnValLoanFrac]
      icases Hvf with ⟨%shrOrig, %h⟩
      obtain ⟨_, hS_sym, hmatch, htok, _, hfb, _⟩ := h
      ihave Hraw : symRawShrTokBag (GF := GF) γt shrOrig $$ [Hsb]
      · dsimp only [valAllSymBs, symRawShrBagOf]
        rw [hS_sym]; dsimp only [SymReal.shrOrig]
        icases Hsb with ⟨H, _⟩; iexact H
      ihave Hcells : LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v_llbc $$ [Hpt]
      · simp only [optCellsNoAddr_lift, ↓reduceIte]; iexact Hpt
      let outVals := τ.distinctRegions.filterMap fun r => symGiveBackData? [r] τ hv_u
      let back : BackClosure Eff := fun _ => LeanDev.ITree.ITree.ret outVals
      let ρ_out := ρ_cur.setBack absId back
      have hk_eq : synthesizeToAbsSymBITree m_u' τ absId k' ρ_cur = k' ρ_out := by
        dsimp only [synthesizeToAbsSymBITree]
        rw [hm_u ρ_cur rfl, LeanDev.ITree.bind_ret]
      imod (toAbs_symB_ownAbsEntry (Eff := Eff) hsub hS_sym hmatch htok hforget hflat) $$ [Hraw Hcells] with HA
      · iframe Hraw Hcells
      imodintro; iexists ρ_out, (fun _ => FracMap.empty), (fun _ => FracMap.empty)
      isplitl []
      · ipureintro
        refine ⟨rfl, fun a ha => ?_, fun A hA => ?_, ?_, fun _ _ _ => optQpLe_none _, hk_eq⟩
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
          simp [ρ_out, SemEnv.getBack, SemEnv.setBack, ha]
        · simp only [List.mem_singleton] at hA; subst hA
          simp [ρ_out, SemEnv.getBack, SemEnv.setBack]
        · simp [foldAbsFrac, hfb]
      · dsimp only [OwnAbsList]; iapply (BI.BigSepL.bigSepL_cons.trans BI.sep_emp).2; iexact HA

private theorem toabs_optCellsNoAddr_noOuterLoan_lift {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} {f_bor f_loan : FracMap}
    {hasPt : Bool} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    (hopt : hasPt = Bool.false → valHasNoBorrowMutAndLoans v = Bool.true) :
    ⊢@{IProp GF} optCellsNoAddr_lift γt hasPt v_llbc -∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv S_sym -∗
      ⌜v.hasOuterLoan = Bool.false⌝ ∗ optCellsNoAddr_lift γt hasPt v_llbc ∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv S_sym := by
  cases hasPt with
  | false =>
    iintro Hpt Hv
    isplitl []; · ipureintro; exact toabs_hasOuterLoan_of_noBorrowMutAndLoans_lift (hopt rfl)
    iframe Hpt Hv
  | true =>
    iintro Hpt Hv
    ihave Hcells : LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v_llbc $$ [Hpt]
    · simp only [optCellsNoAddr_lift, ↓reduceIte]; iexact Hpt
    icases ((BI.and_intro .rfl (toabs_ownValCellsNoAddr_noOuterLoan_lift v_llbc)).trans
      BI.persistent_and_sep_mp) $$ Hcells with ⟨Hcells, %hno⟩
    icases ((BI.and_intro .rfl OwnValLoanFrac.toabs_hasOuterLoan_lift).trans
      BI.persistent_and_sep_mp) $$ Hv with ⟨Hv, %himp⟩
    isplitl []; · ipureintro; exact himp hno
    isplitl [Hcells]; · simp only [optCellsNoAddr_lift, ↓reduceIte]; iexact Hcells
    iexact Hv

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem toabs_containsLoanShr_unique_lift {Ω : State} (hu : Ω.UniqueLoanShr) {id₁ id₂ : Ident}
    {v₁ v₂ : Val} {ℓ : Loan} (hne : id₁ ≠ id₂) (h₁ : Ω id₁ = some v₁) (h₂ : Ω id₂ = some v₂)
    (hc : v₁.containsLoanShr ℓ = Bool.true) : v₂.containsLoanShr ℓ = Bool.false := by
  have h0 := (hu ℓ).2.1 id₁ id₂ v₁ v₂ hne h₁ h₂ (Val.containsLoanShr_iff_countLoanShr_pos.mp hc)
  cases hc₂ : v₂.containsLoanShr ℓ
  · rfl
  · have := Val.containsLoanShr_iff_countLoanShr_pos.mp hc₂; omega

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem toAbs_containsSym_imp_lift {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    ∀ A ∈ As, ∀ w ∈ A.vals, ∀ σ, w.containsSym σ = Bool.true → v.containsSym σ = Bool.true := by
  induction h with
  | empty => intro _ hA; cases hA
  | plain | sharedBorrow | sharedLoan | mutLoan =>
    intro A hA w hw σ hs
    rcases List.mem_singleton.mp hA with rfl
    rcases List.mem_singleton.mp hw with rfl
    exact hs
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    intro A hA w hw σ hs
    simp only [Val.containsSym, Bool.or_eq_true]
    rcases List.mem_append.mp hA with h | h
    · exact .inl (ihl A h w hw σ hs)
    · exact .inr (ihr A h w hw σ hs)
  | mutBorrow _ _ _ _ _ _ _ _ ih =>
    intro A hA w hw σ hs
    rcases List.mem_singleton.mp hA with rfl
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · cases hs
    · rcases List.mem_flatMap.mp hw with ⟨B, hB, hwB⟩
      exact ih B hB w hwB σ hs
  | symB =>
    intro A hA w hw
    rcases List.mem_singleton.mp hA with rfl
    cases hw

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem toAbs_waitsOn_nil_lift {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    ∀ A ∈ As, A.waitsOn = [] := by
  induction h with
  | empty => intro _ hA; cases hA
  | plain | sharedBorrow | sharedLoan | mutLoan | mutBorrow | symB =>
    intro A hA; rcases List.mem_singleton.mp hA with rfl; rfl
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    intro A hA; rcases List.mem_append.mp hA with h | h
    · exact ihl A h
    · exact ihr A h

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem toAbs_edgeOutTys_nil_lift {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    ∀ A ∈ As, A.edgeOutTys = [] := by
  induction h with
  | empty => intro _ hA; cases hA
  | plain | sharedBorrow | sharedLoan | mutLoan | mutBorrow | symB =>
    intro A hA; rcases List.mem_singleton.mp hA with rfl; rfl
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    intro A hA; rcases List.mem_append.mp hA with h | h
    · exact ihl A h
    · exact ihr A h

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem toAbs_childOutTys_nil_lift {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    ∀ A ∈ As, A.childOutTys = [] := by
  induction h with
  | empty => intro _ hA; cases hA
  | plain | sharedBorrow | sharedLoan | mutLoan | mutBorrow | symB =>
    intro A hA; rcases List.mem_singleton.mp hA with rfl; rfl
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    intro A hA; rcases List.mem_append.mp hA with h | h
    · exact ihl A h
    · exact ihr A h

/-! ### Main Lifted `toAbs` Soundness Theorem -/

theorem stateRel_toAbs_nested_sound {γt : LLBC.ThreadId} {M : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    (hsub : ↑LLBC.Iris.syncN ⊆ M)
    {Ω_l : State} {ρ : SemEnv Eff} {u : Unnamed} {v : Val} {As : List RegionAbs}
    {k_r k_l : ContITree Eff R} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (hlook : Ω_l (.unnamed u) = some v)
    (htoAbs : ToAbsITree (fun ρ => match ρ.getVar (.anon u) with
      | some dv => LeanDev.ITree.ITree.ret dv | none => LeanDev.ITree.ITree.ub) v As k_r k_l)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
    (hnonNested : ∀ A ∈ As, A.vals.all Val.noNestedMutSlots = Bool.true)
    (hctx_As : ∀ A ∈ As, ctx.consumers A.absId = [] ∧ ∀ cid, ctx.edgeChildTys A.absId cid = [])
    {S_sym_ext : SymCtx} :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_l ρ) Φ -∗
      LLBC.Iris.LUpd γt M
        iprop(∃ ρ', ⌜NestedReorgBaseWF ((Ω_l.erase (.unnamed u)).pushAbsList As) ρ'⌝ ∗
          OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
            ((Ω_l.erase (.unnamed u)).pushAbsList As) ρ' S_sym_ext ∗
          LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_r ρ') Φ) := by
  have hnolm : ∀ A ∈ As, ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false := by
    intro A hA p hp
    dsimp only [regionAbsLoanMutTys] at hp
    rw [List.mem_flatMap] at hp
    rcases hp with ⟨w, hw, hp⟩
    exact (Val.noNestedMutSlots_slots (List.all_eq_true.mp (hnonNested A hA) w hw)).1 p hp
  have hnobm : ∀ A ∈ As, ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.false := by
    intro A hA p hp
    dsimp only [regionAbsBorrowMutTys] at hp
    rw [List.mem_flatMap] at hp
    rcases hp with ⟨w, hw, hp⟩
    exact (Val.noNestedMutSlots_slots (List.all_eq_true.mp (hnonNested A hA) w hw)).2 p hp
  unfold OwnStateNestedBaseFrameAt OwnStateNested LLBC.Iris.LUpd
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
    %f_pool, %ls_pool, %hpin, %edges, ⟨⟨%hnd_abs, %hsb_nd, %hsb_some, %hproj_some,
      %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree,
      %hL_ext, %hS_ext, %hdag⟩, %hedges⟩, Henv, Habs, Hpool, Hsb⟩ Hwp Hth
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hlook).1 $$ Henv with ⟨Hid, Henv_rest⟩
  have herase_imp : ∀ {id' w}, (Ω_l.erase (.unnamed u)) id' = some w → Ω_l id' = some w := fun {id' w} hg => by
    rw [State.erase_apply] at hg; split at hg
    · cases hg
    · exact hg
  have herase_of : ∀ {id' w}, Ω_l id' = some w → id' ≠ .unnamed u → (Ω_l.erase (.unnamed u)) id' = some w :=
    fun {id' w} hg hne => by simp only [State.erase_apply, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hg
  have herase_ne : ∀ {id' w}, (Ω_l.erase (.unnamed u)) id' = some w → id' ≠ .unnamed u := fun {id' w} hg heq => by
    subst heq; simp [State.erase_apply] at hg
  have hnd_lm := nodup_activeLoansMutData_of_env_lift hwf.wf hlook
  have henv := hwf.wf.envIsEnvVal (.unnamed u) v hlook
  have hcnt : ∀ ℓ, v.countLoanShr ℓ ≤ 1 := fun ℓ => (hwf.uniqueLoanShr ℓ).1 _ _ hlook
  ihave Hpt_vf : LLBC.Iris.LUpd γt M iprop(∃ (hasPt : Bool) (v_llbc : LLBC.Val) (hv_u : DataVal),
      ⌜(v.isBot = Bool.false → ρ.vars.lookup? (.anon u) = some hv_u) ∧
        (hasPt = Bool.false → valHasNoBorrowMutAndLoans v = Bool.true)⌝ ∗
      optCellsNoAddr_lift (GF := GF) γt hasPt v_llbc ∗
      OwnValLoanFrac γt L S ρ.vars (fracsEnv (.unnamed u)) (loanFracsEnv (.unnamed u)) v v_llbc hv_u S_sym) $$ [Hid]
  · dsimp only [OwnIdEntry, OwnAnonEntry]; cases uMap u with
    | none =>
      icases Hid with ⟨%v_llbc, %hv_u, %h, Hvf⟩
      iapply LLBC.Iris.LUpd_intro
      iexists Bool.false, v_llbc, hv_u
      isplitl []; · ipureintro; exact ⟨h.2, fun _ => h.1⟩
      isplitl []; · simp only [optCellsNoAddr_lift, Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
      · iexact Hvf
    | some u_anon =>
      icases Hid with ⟨%v_llbc, %hv_u, %hlk, Hpt, Hvf⟩
      unfold LLBC.Iris.LUpd
      iintro Hth_in
      imod (LLBC.Iris.llbcThread_unpack_anon (GF := GF) (γt := γt) (u := u_anon) (v := v_llbc)) $$
        Hth_in Hpt with ⟨Hth_out, %_, Hcells⟩
      imodintro; isplitl [Hth_out]; · iexact Hth_out
      iexists Bool.true, v_llbc, hv_u
      isplitl []; · ipureintro; exact ⟨hlk, fun h => nomatch h⟩
      isplitl [Hcells]; · simp only [optCellsNoAddr_lift, ↓reduceIte]; iexact Hcells
      · iexact Hvf
  ihave Hpt_vf' : (LLBC.Iris.LLBCThread γt -∗ |={M}=> LLBC.Iris.LLBCThread γt ∗
      ∃ (hasPt : Bool) (v_llbc : LLBC.Val) (hv_u : DataVal),
        ⌜(v.isBot = Bool.false → ρ.vars.lookup? (.anon u) = some hv_u) ∧
          (hasPt = Bool.false → valHasNoBorrowMutAndLoans v = Bool.true)⌝ ∗
        optCellsNoAddr_lift (GF := GF) γt hasPt v_llbc ∗
        OwnValLoanFrac γt L S ρ.vars (fracsEnv (.unnamed u)) (loanFracsEnv (.unnamed u)) v v_llbc hv_u S_sym) $$ [Hpt_vf]
  · unfold LLBC.Iris.LUpd; iexact Hpt_vf
  imod Hpt_vf' $$ Hth with ⟨Hth, %hasPt, %v_llbc, %hv_u, ⟨%hlk_anon, %hopt_pt⟩, Hpt, Hvf⟩
  icases (toabs_optCellsNoAddr_noOuterLoan_lift hopt_pt) $$ Hpt Hvf with ⟨%hno_outer, Hpt, Hvf⟩
  icases ((BI.and_intro .rfl OwnValLoanFrac.frac_loan_isSome_iff).trans BI.persistent_and_sep_mp) $$ Hvf
    with ⟨Hvf, %hfl_iff⟩
  have hloan_u_none : ∀ ℓ, v.containsLoanShr ℓ = Bool.false → loanFracsEnv (.unnamed u) ℓ = none := fun ℓ h => by
    have := hfl_iff ℓ; rw [h] at this; exact Option.not_isSome_iff_eq_none.mp (by simp [this])
  have hfoldL := foldEnvFrac_delete loanFracsEnv hlook
  have hfoldE := foldEnvFrac_delete fracsEnv hlook
  have hshr_e' : ∀ ℓ, (∃ id w, (Ω_l.erase (.unnamed u)) id = some w ∧ w.containsLoanShr ℓ = Bool.true) →
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) ℓ =
        foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env (.unnamed u)) loanFracsEnv ℓ := by
    rintro ℓ ⟨id', w', hg, hc⟩
    rw [hshr_e ℓ ⟨id', w', herase_imp hg, hc⟩, hfoldL, FracMap.add_apply,
      hloan_u_none ℓ (toabs_containsLoanShr_unique_lift hwf.uniqueLoanShr (herase_ne hg) (herase_imp hg) hlook hc),
      optQpAdd_none_left]
  have hle_fl : ∀ ℓ, v.containsLoanShr ℓ = Bool.true →
      optQpLe (loanFracsEnv (.unnamed u) ℓ)
        (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) ℓ) := by
    intro ℓ hc
    rw [hshr_e ℓ ⟨_, _, hlook, hc⟩, hfoldL, FracMap.add_apply]
    exact optQpLe_add_left _ _
  cases hv_bot : v.isBot with
  | true =>
    have hbot : ∃ τ, v = .bot τ := by cases v <;> simp_all [Val.isBot]
    rcases hbot with ⟨τ, rfl⟩
    cases htoAbs with
    | plain _ _ hpl => cases hpl
    | empty _ =>
      ihave Hfrac_u : ⌜fracsEnv (.unnamed u) = FracMap.empty⌝ $$ [Hvf]
      · dsimp only [OwnValLoanFrac]; icases Hvf with ⟨%_, %h⟩; ipureintro; exact h.2.2.1
      icases Hfrac_u with %hf_emp
      have hfold_eq : foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env (.unnamed u)) fracsEnv =
          foldEnvFrac Ω_l.env fracsEnv := by
        rw [hfoldE, hf_emp, FracMap.empty_add]
      have hfind_eq : ∀ ℓ, ((Ω_l.erase (.unnamed u)).pushAbsList []).findSharedLoanVal? ℓ =
          Ω_l.findSharedLoanVal? ℓ :=
        fun ℓ => findSharedLoanVal?_toAbs hwf.uniqueLoanShr hlook (.empty (by rfl)) ℓ
      have hpush_nil : (Ω_l.erase (.unnamed u)).pushAbsList [] = Ω_l.erase (.unnamed u) := by
        cases h_e : Ω_l.erase (.unnamed u); simp [State.pushAbsList]
      have hwf' := NestedReorgBaseWF.preserves_toAbs (k_r := k_r) (k_l := k_r) hwf hlook
        (.empty (m_u := _) (k := k_r) (by rfl)) hnodup hfresh hnonNested
        (fun _ hA => False.elim (List.not_mem_nil hA)) (fun _ => rfl)
      rw [hpush_nil] at hwf' hfind_eq ⊢
      have hagree' : ShrCtxLocalEvalAgree qTargets (Ω_l.erase (.unnamed u)) ρ.vars S :=
        ShrCtxLocalEvalAgree.congr_state hagree (fun ℓ _ _ => hfind_eq ℓ) (fun ℓ _ => hfind_eq ℓ)
      have hcl_imp : ∀ ℓ, (Ω_l.erase (.unnamed u)).containsLoanShr ℓ → Ω_l.containsLoanShr ℓ := by
        rintro ℓ (⟨id', u', hg, hc⟩ | hA)
        · exact .inl ⟨id', u', herase_imp hg, hc⟩
        · exact .inr hA
      have hcm_imp : ∀ ℓ, (Ω_l.erase (.unnamed u)).containsLoanMut ℓ → Ω_l.containsLoanMut ℓ := by
        rintro ℓ (⟨id', u', hg, hc⟩ | hA)
        · exact .inl ⟨id', u', herase_imp hg, hc⟩
        · exact .inr hA
      have hc_imp : ∀ ℓ, Ω_l.containsLoan ℓ → (Ω_l.erase (.unnamed u)).containsLoan ℓ := by
        rintro ℓ (⟨id', u', hg, hc⟩ | hA)
        · by_cases heq : id' = .unnamed u
          · subst heq; rw [hlook] at hg; cases hg; simp [Val.containsLoan] at hc
          · exact .inl ⟨id', u', herase_of hg heq, hc⟩
        · exact .inr hA
      have hcb_imp : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → (Ω_l.erase (.unnamed u)).containsBorrowShrRes ℓ := by
        rintro ℓ (⟨id', u', hg, hc⟩ | hA)
        · by_cases heq : id' = .unnamed u
          · subst heq; rw [hlook] at hg; cases hg; simp [Val.containsBorrowShrRes] at hc
          · exact .inl ⟨id', u', herase_of hg heq, hc⟩
        · exact .inr hA
      have hperm_bot : (stateValSymBs Ω_l).Perm (stateValSymBs (Ω_l.erase (.unnamed u))) := by
        dsimp only [stateValSymBs, State.erase]
        have he := stateEnvSymBs_delete hlook
        simp only [valAllSymBs, List.nil_append] at he
        exact he.append_right _
      have hsb_nd' : (stateValSymBs (Ω_l.erase (.unnamed u))).Nodup := hperm_bot.nodup_iff.mp hsb_nd
      have hsb_some' : ∀ σ ∈ stateValSymBs (Ω_l.erase (.unnamed u)), (S_sym σ).isSome = Bool.true :=
        fun σ hm => hsb_some σ (hperm_bot.symm.subset hm)
      have hproj_some' : ∀ B ∈ (Ω_l.erase (.unnamed u)).abs, ∀ p ∈ B.projs,
          p.isPending = Bool.false →
            ∃ sr, S_sym p.symId = some sr ∧
              (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := hproj_some
      imodintro; isplitl [Hth]; · iexact Hth
      iexists ρ; isplitl []; · ipureintro; exact hwf'
      isplitr [Hwp]
      · iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
        isplitl []
        · ipureintro
          intro σ sr hs
          obtain ⟨⟨B, hB, τ', R', hp⟩, hnopl, hnv, hS_σ⟩ := hpin σ sr hs
          refine ⟨⟨B, hB, τ', R', hp⟩, hnopl, fun hc => ?_, hS_σ⟩
          apply hnv
          rcases hc with ⟨id, w, hg, hcw⟩ | ⟨C, hC, hcw⟩
          · exact .inl ⟨id, w, herase_imp hg, hcw⟩
          · exact .inr ⟨C, hC, hcw⟩
        iexists edges
        isplitl []
        · ipureintro
          dsimp only [State.erase]
          simp only [hfold_eq]
          refine ⟨⟨hnd_abs, hsb_nd', hsb_some', hproj_some', hls, hcov, fun ℓ h => hpool_res ℓ (hcl_imp ℓ h),
            fun ℓ h => hshr_e' ℓ h, hshr_a, fun ℓ q hq => ?_, hS,
            fun ℓ v_shr hf => hval ℓ v_shr ((hfind_eq ℓ).symm.trans hf), hagree',
            fun ℓ ℓ_pl he => ?_, hS_ext, hdag⟩, hedges⟩
          · obtain ⟨hb, hn, hf⟩ := hqt ℓ q hq
            exact ⟨hcb_imp ℓ hb, fun hc => hn (hcl_imp ℓ hc), hf⟩
          · obtain ⟨h1, h2, h3, h4⟩ := hL_ext ℓ ℓ_pl he
            exact ⟨hc_imp ℓ h1, fun hc => h2 (hcl_imp ℓ hc), fun hc => h3 (hcm_imp ℓ hc), h4⟩
        ihave Hsb' : symRawShrBagOf γt S_sym (stateValSymBs (Ω_l.erase (.unnamed u))) $$ [Hsb]
        · iapply (symRawShrBagOf_perm hperm_bot).mp; iexact Hsb
        dsimp only [State.erase]
        isplitr [Habs Hpool Hsb']; · iexact Henv_rest
        isplitr [Hpool Hsb']; · iexact Habs
        isplitl [Hpool]; · iexact Hpool
        · iexact Hsb'
      · iexact Hwp
  | false =>
    have hperm_sb : (stateValSymBs Ω_l).Perm (valAllSymBs v ++ stateValSymBs (Ω_l.erase (.unnamed u))) := by
      dsimp only [stateValSymBs, State.erase]
      simpa only [List.append_assoc] using (stateEnvSymBs_delete hlook).append_right _
    icases ((symRawShrBagOf_perm hperm_sb).trans (symRawShrBagOf_append _ _)).mp $$ Hsb with ⟨Hsb_v, Hsb_rem⟩
    icases OwnValLoanFrac.symB_shrSpineOK $$ Hvf with ⟨%hsym_ok, Hvf⟩
    imod (toAbs_ownAbsList_lift hsub htoAbs hno_outer henv hnd_lm hcnt hopt_pt
      (fun ρ' hvars => by simp only [SemEnv.getVar]; rw [hvars, hlk_anon hv_bot])) $$
      Hpt Hsb_v Hvf with ⟨%ρ', %fracsReq_As, %fracsOut_As, %hres, Habs_new⟩
    obtain ⟨hvars', hnot_back, _, hfold_As, hreq_As, hk_eq⟩ := hres
    have hsym' : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := fun σ => by rw [hvars']
    have hwf_res := NestedReorgBaseWF.preserves_toAbs hwf hlook htoAbs hnodup hfresh hnonNested
      (ToAbs.toabs_noNestedRef_lift htoAbs.toToAbs hno_outer) hsym'
    have hdisj_id : ∀ B ∈ Ω_l.abs, ∀ A ∈ As, B.absId ≠ A.absId := fun B hB A hA heq =>
      hfresh A hA (by simp only [State.containsAbsId]; exact ⟨B, hB, by simp [heq]⟩)
    have hnd_abs' : (((Ω_l.erase (.unnamed u)).pushAbsList As).abs.map RegionAbs.absId).Nodup := by
      simp only [State.pushAbsList, State.erase, List.map_append]
      exact List.nodup_append.mpr ⟨hnd_abs, hnodup, fun a hm₁ b hm₂ heq => by
        rcases List.mem_map.mp hm₁ with ⟨B, hB, rfl⟩; rcases List.mem_map.mp hm₂ with ⟨A, hA, rfl⟩
        exact hdisj_id B hB A hA heq⟩
    let fracsReq' : AbsId → FracMap := fun a => if a ∈ As.map RegionAbs.absId then fracsReq_As a else fracsReq a
    let fracsOut' : AbsId → FracMap := fun a => if a ∈ As.map RegionAbs.absId then fracsOut_As a else fracsOut a
    have hold : ∀ (f₁ f₂ : AbsId → FracMap), ∀ B ∈ Ω_l.abs,
        (if B.absId ∈ As.map RegionAbs.absId then f₁ B.absId else f₂ B.absId) = f₂ B.absId := fun f₁ f₂ B hB =>
      ite_eq_right_iff.mpr fun hm => by
        rcases List.mem_map.mp hm with ⟨A, hA, hAB⟩; exact absurd hAB.symm (hdisj_id B hB A hA)
    have hnew : ∀ (f₁ f₂ : AbsId → FracMap), ∀ A ∈ As,
        (if A.absId ∈ As.map RegionAbs.absId then f₁ A.absId else f₂ A.absId) = f₁ A.absId := fun f₁ f₂ A hA =>
      ite_eq_left_iff.mpr fun hn => absurd (List.mem_map_of_mem hA) hn
    have hfl_o : ∀ B ∈ Ω_l.abs, fracsOut' B.absId = fracsOut B.absId := hold _ _
    have hfl_n : ∀ A ∈ As, fracsOut' A.absId = fracsOut_As A.absId := hnew _ _
    have hrq_o : ∀ B ∈ Ω_l.abs, fracsReq' B.absId = fracsReq B.absId := hold _ _
    have hrq_n : ∀ A ∈ As, fracsReq' A.absId = fracsReq_As A.absId := hnew _ _
    have hfo_split : foldAbsFrac (Ω_l.abs ++ As) fracsOut' =
        FracMap.add (foldAbsFrac Ω_l.abs fracsOut) (fracsEnv (.unnamed u)) := by
      rw [foldAbsFrac_append, foldAbsFrac_congr hfl_o, foldAbsFrac_congr hfl_n, hfold_As]
    have hfold_tot : FracMap.add f_pool
          (FracMap.add (foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env (.unnamed u)) fracsEnv)
            (foldAbsFrac (Ω_l.abs ++ As) fracsOut')) =
        FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) := by
      rw [hfo_split, hfoldE]; funext ℓ
      simp only [FracMap.add_apply]; apply srQv_inj; intro p; simp only [srQv_add]; grind
    have hfind_eq : ∀ ℓ, ((Ω_l.erase (.unnamed u)).pushAbsList As).findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ :=
      fun ℓ => findSharedLoanVal?_toAbs hwf.uniqueLoanShr hlook htoAbs.toToAbs ℓ
    have hagree' : ShrCtxLocalEvalAgree qTargets ((Ω_l.erase (.unnamed u)).pushAbsList As) ρ'.vars S :=
      ShrCtxLocalEvalAgree.congr_state
        (ShrCtxLocalEvalAgree.congr_env hagree (fun σ _ => (hsym' σ).symm))
        (fun ℓ _ _ => hfind_eq ℓ) (fun ℓ _ => hfind_eq ℓ)
    have hmemΩ' : ∀ {B}, B ∈ ((Ω_l.erase (.unnamed u)).pushAbsList As).abs ↔ B ∈ Ω_l.abs ∨ B ∈ As := by
      intro B; simp [State.pushAbsList]
    have hcl_imp : ∀ ℓ, ((Ω_l.erase (.unnamed u)).pushAbsList As).containsLoanShr ℓ → Ω_l.containsLoanShr ℓ := by
      rintro ℓ (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact .inl ⟨id', u', herase_imp hg, hc⟩
      · rcases hmemΩ'.mp hB with hB₀ | hBA
        · exact .inr ⟨B, hB₀, hc⟩
        · exact .inl ⟨_, _, hlook, ToAbs.containsLoanShr_imp htoAbs.toToAbs B hBA hc⟩
    have hcm_imp : ∀ ℓ, ((Ω_l.erase (.unnamed u)).pushAbsList As).containsLoanMut ℓ → Ω_l.containsLoanMut ℓ := by
      rintro ℓ (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact .inl ⟨id', u', herase_imp hg, hc⟩
      · rcases hmemΩ'.mp hB with hB₀ | hBA
        · exact .inr ⟨B, hB₀, hc⟩
        · exact .inl ⟨_, _, hlook, ToAbs.containsLoanMut_imp htoAbs.toToAbs B hBA hc⟩
    have hc_imp : ∀ ℓ, Ω_l.containsLoan ℓ → ((Ω_l.erase (.unnamed u)).pushAbsList As).containsLoan ℓ := by
      rintro ℓ (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [hlook] at hg; cases hg
          obtain ⟨A, hA, hcA⟩ := ToAbs.toabs_exists_containsLoan_lift htoAbs.toToAbs hc
          exact .inr ⟨A, hmemΩ'.mpr (.inr hA), hcA⟩
        · exact .inl ⟨id', u', herase_of hg heq, hc⟩
      · exact .inr ⟨B, hmemΩ'.mpr (.inl hB), hc⟩
    have hcb_imp : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → ((Ω_l.erase (.unnamed u)).pushAbsList As).containsBorrowShrRes ℓ := by
      rintro ℓ (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [hlook] at hg; cases hg
          obtain ⟨A, hA, hcA⟩ := (ToAbs.containsBorrowShrRes_iff_lift htoAbs.toToAbs ℓ).mpr hc
          exact .inr ⟨A, hmemΩ'.mpr (.inr hA), hcA⟩
        · exact .inl ⟨id', u', herase_of hg heq, hc⟩
      · exact .inr ⟨B, hmemΩ'.mpr (.inl hB), hc⟩
    have hpush_sb : stateValSymBs ((Ω_l.erase (.unnamed u)).pushAbsList As) = stateValSymBs (Ω_l.erase (.unnamed u)) := by
      dsimp only [stateValSymBs, State.pushAbsList, State.erase]
      rw [List.flatMap_append]
      have hnil : As.flatMap (fun A => A.vals.flatMap valAllSymBs) = [] :=
        List.flatMap_eq_nil_iff.mpr fun A hA => toAbs_abs_valAllSymBs_nil_lift htoAbs.toToAbs hno_outer A hA
      rw [hnil, List.append_nil]
    have hsb_nd' : (stateValSymBs ((Ω_l.erase (.unnamed u)).pushAbsList As)).Nodup := by
      rw [hpush_sb]
      have hnd2 := hperm_sb.nodup_iff.mp hsb_nd
      rw [List.nodup_append] at hnd2; exact hnd2.2.1
    have hsb_some' : ∀ σ ∈ stateValSymBs ((Ω_l.erase (.unnamed u)).pushAbsList As), (S_sym σ).isSome = Bool.true := by
      rw [hpush_sb]
      exact fun σ hm => hsb_some σ (hperm_sb.symm.subset (List.mem_append_right _ hm))
    have hproj_some' : ∀ B ∈ ((Ω_l.erase (.unnamed u)).pushAbsList As).abs,
        ∀ p ∈ B.projs, p.isPending = Bool.false →
          ∃ sr, S_sym p.symId = some sr ∧
            (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
      intro B hB p hp hnp
      rcases hmemΩ'.mp hB with hB₀ | hBA
      · exact hproj_some B hB₀ p hp hnp
      · exact hsym_ok p.symId p.ty (toAbs_proj_symBTy_lift htoAbs.toToAbs B hBA p hp)
    have hedges' : HandoffEdgesWF ((Ω_l.erase (.unnamed u)).pushAbsList As) edges := fun e he => by
      obtain ⟨⟨P, hP, h1⟩, ⟨C, hC, h2, h3⟩⟩ := hedges e he
      exact ⟨⟨P, hmemΩ'.mpr (.inl hP), h1⟩, ⟨C, hmemΩ'.mpr (.inl hC), h2, h3⟩⟩
    have hexOut_nil : ∀ A ∈ As, edgesExtraOuts edges A.absId = [] := fun A hA => by
      dsimp only [edgesExtraOuts]
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro e he hbeq
      obtain ⟨⟨P, hP, hPid⟩, _⟩ := hedges e he
      exact hdisj_id P hP A hA (hPid.trans (beq_iff_eq.mp hbeq))
    have hexIn_nil : ∀ A ∈ As, edgesExtraIns edges A.absId = [] := fun A hA => by
      dsimp only [edgesExtraIns]
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro e he hbeq
      obtain ⟨_, ⟨C, hC, hCid, _⟩⟩ := hedges e he
      exact hdisj_id C hC A hA (hCid.trans (beq_iff_eq.mp hbeq))
    have hexShrOut_nil : ∀ A ∈ As, edgesExtraShrOuts edges A.absId = [] := fun A hA => by
      dsimp only [edgesExtraShrOuts]
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro e he hbeq
      obtain ⟨⟨P, hP, hPid⟩, _⟩ := hedges e he
      exact hdisj_id P hP A hA (hPid.trans (beq_iff_eq.mp hbeq))
    have hexShrIn_nil : ∀ A ∈ As, edgesExtraShrIns edges A.absId = [] := fun A hA => by
      dsimp only [edgesExtraShrIns]
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro e he hbeq
      obtain ⟨_, ⟨C, hC, hCid, _⟩⟩ := hedges e he
      exact hdisj_id C hC A hA (hCid.trans (beq_iff_eq.mp hbeq))
    have hwaits_As : ∀ A ∈ As, A.waitsOn = [] := toAbs_waitsOn_nil_lift htoAbs.toToAbs
    have hedgeOut_As : ∀ A ∈ As, A.edgeOutTys = [] := toAbs_edgeOutTys_nil_lift htoAbs.toToAbs
    have hnop_As : ∀ A ∈ As, ∀ p ∈ A.projs, p.isPending = Bool.false := fun A hA p hp => by
      obtain ⟨_, _, _, rfl⟩ := (toAbs_no_keyPres_lift htoAbs.toToAbs).1 A hA p hp; rfl
    ihave Habs_new_n : OwnAbsListNested (GF := GF) γt M L S S_sym ρ' ctx fracsReq_As fracsOut_As As
        (fun _ => []) (fun _ => []) (fun _ => []) (fun _ => []) $$ [Habs_new]
    · iapply (OwnAbsListNested.of_ownAbsList hwaits_As hnop_As hnolm hnobm
        (fun A hA => (hctx_As A hA).1)
        (fun A hA => by
          cases hs : A.isStatic
          · rfl
          · have hnc := htoAbs.toToAbs.not_contains_staticRegion A hA
            rw [RegionAbs.contains_staticRegion_of_isStatic hs] at hnc; cases hnc))
      iexact Habs_new
    imodintro; isplitl [Hth]; · iexact Hth
    iexists ρ'; isplitl []; · ipureintro; exact hwf_res
    isplitr [Hwp]
    · iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq', fracsOut', f_pool, ls_pool
      isplitl []
      · ipureintro
        intro σ sr hs
        obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hS_σ⟩ := hpin σ sr hs
        refine ⟨⟨B, hmemΩ'.mpr (.inl hB), τ, R, hp⟩, ?_, fun hc => ?_, hS_σ⟩
        · intro C hC p hpc hpl
          rcases hmemΩ'.mp hC with hC₀ | hCA
          · exact hnopl C hC₀ p hpc hpl
          · obtain ⟨σp, τp, Rp, rfl⟩ := (toAbs_no_keyPres_lift htoAbs.toToAbs).1 C hCA p hpc
            cases hpl
        · apply hnv
          rcases hc with ⟨id, w, hg, hcw⟩ | ⟨C, hC, hcw⟩
          · exact .inl ⟨id, w, herase_imp hg, hcw⟩
          · rcases hmemΩ'.mp hC with hC₀ | hCA
            · exact .inr ⟨C, hC₀, hcw⟩
            · simp only [RegionAbs.containsValsSym, List.any_eq_true] at hcw
              rcases hcw with ⟨w, hw, hcw⟩
              exact .inl ⟨.unnamed u, v, hlook, toAbs_containsSym_imp_lift htoAbs.toToAbs C hCA w hw σ hcw⟩
      iexists edges
      isplitl []
      · ipureintro; dsimp only [State.pushAbsList, State.erase] at hsb_nd' hsb_some' hproj_some' ⊢; rw [hfold_tot]
        refine ⟨⟨hnd_abs', hsb_nd', hsb_some', hproj_some', hls, hcov, fun ℓ h => hpool_res ℓ (hcl_imp ℓ h),
          fun ℓ h => hshr_e' ℓ h, fun ℓ B hB hc => ?_, fun ℓ q hq => ?_, hS,
          fun ℓ v_shr hf => ?_, hagree', fun ℓ ℓ_pl he => ?_, hS_ext, fun P hP => ?_⟩, hedges'⟩
        · simp only [List.mem_append] at hB
          rcases hB with hB₀ | hBA
          · rw [hrq_o B hB₀]; exact hshr_a ℓ B hB₀ hc
          · rw [hrq_n B hBA]
            exact optQpLe_trans (hreq_As B hBA ℓ) (hle_fl ℓ (ToAbs.containsLoanShr_imp htoAbs.toToAbs B hBA hc))
        · obtain ⟨hb, hn, hf⟩ := hqt ℓ q hq
          exact ⟨hcb_imp ℓ hb, fun hc => hn (hcl_imp ℓ hc), hf⟩
        · obtain ⟨u_pl, hv_s, hSℓ, hnl, hmv⟩ := hval ℓ v_shr ((hfind_eq ℓ).symm.trans hf)
          exact ⟨u_pl, hv_s, hSℓ, hnl, hmv.congr_env fun σ _ => (hsym' σ).symm⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hL_ext ℓ ℓ_pl he
          exact ⟨hc_imp ℓ h1, fun hc => h2 (hcl_imp ℓ hc), fun hc => h3 (hcm_imp ℓ hc), h4⟩
        · simp only [List.mem_append] at hP
          rcases hP with hP₀ | hPA
          · obtain ⟨hc_nd, hc_iff, he_eq, hc_eq⟩ := hdag P hP₀
            refine ⟨hc_nd, ?_, he_eq, hc_eq⟩
            intro cid
            rw [hc_iff]
            constructor
            · rintro ⟨C, hC, hCid, hCw⟩
              exact ⟨C, List.mem_append_left _ hC, hCid, hCw⟩
            · rintro ⟨C, hC, hCid, hCw⟩
              rcases List.mem_append.mp hC with hC₀ | hCA
              · exact ⟨C, hC₀, hCid, hCw⟩
              · rw [hwaits_As C hCA] at hCw; cases hCw
          · refine ⟨by rw [(hctx_As P hPA).1]; exact List.nodup_nil, ?_, ?_, ?_⟩
            · intro cid
              rw [(hctx_As P hPA).1]
              simp only [List.not_mem_nil, false_iff]
              rintro ⟨C, hC, _, hCw⟩
              rcases List.mem_append.mp hC with hC₀ | hCA
              · obtain ⟨D, hD, hDid⟩ := hwf.waitsOnWF.targets_exist C hC₀ P.absId hCw
                exact hdisj_id D hD P hPA hDid
              · rw [hwaits_As C hCA] at hCw; cases hCw
            · intro cid
              rw [(hctx_As P hPA).2 cid]
              simp [RegionAbs.edgeOutTysFor, hedgeOut_As P hPA]
            · rw [(hctx_As P hPA).1]
              simp [RegionAbs.consumers, hedgeOut_As P hPA]
      isplitr [Habs Habs_new_n Hpool Hsb_rem]
      · dsimp only [State.pushAbsList, State.erase]
        rw [hvars']; iexact Henv_rest
      isplitr [Hpool Hsb_rem]
      · dsimp only [State.pushAbsList, State.erase]
        iapply (OwnAbsListNested.pushAbsList_toabs Ω_l.abs As
          (edgesExtraOuts edges) (edgesExtraIns edges)
          (edgesExtraShrOuts edges) (edgesExtraShrIns edges)).2
        isplitl [Habs]
        · have hbo : ∀ B ∈ Ω_l.abs, ρ'.getBack B.absId = ρ.getBack B.absId := fun B hB =>
            hnot_back B.absId fun hm => by
              rcases List.mem_map.mp hm with ⟨A, hA, hAB⟩
              exact hdisj_id B hB A hA hAB.symm
          iapply (OwnAbsListNested.congr_fracs hrq_o hfl_o)
          dsimp only [OwnAbsListNested]
          iapply (BI.BigSepL.bigSepL_mono fun {k B} hB => ?_) $$ Habs
          exact OwnAbsEntryNested.congr_env (hbo B (List.mem_of_getElem? hB))
        · iapply (OwnAbsListNested.congr_fracs hrq_n hfl_n)
          iapply (OwnAbsListNested.congr_extra_toabs
            (extraOuts₀ := fun _ => []) (extraIn₀ := fun _ => [])
            (extraShrOuts₀ := fun _ => []) (extraShrIn₀ := fun _ => [])
            hexOut_nil hexIn_nil hexShrOut_nil hexShrIn_nil)
          iexact Habs_new_n
      · isplitl [Hpool]; · iexact Hpool
        · rw [← hpush_sb]; iexact Hsb_rem
    · rw [← hk_eq]; iexact Hwp

end NestedToAbs

end LeanDev.LLBCSharp.IrisWP
