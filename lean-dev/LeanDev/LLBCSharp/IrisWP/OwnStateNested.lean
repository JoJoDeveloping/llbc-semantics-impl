import LeanDev.LLBCSharp.IrisWP.OwnState
import LeanDev.LLBCSharp.IrisWP.OwnStateShrSpineBase

/-!
# Stage 1b Nested Ownership & Abstraction Semantic Model (`OwnStateNested`)

Companion module to `OwnState` implementing Amendment E abstract residual resources
(`NestedResCtx`: `resBor`, `resLoan`, `remAbs`, `childTys`, `loanChildSlot?`),
nested loan/borrow slot predicates, pending projector inputs/outputs, `childOut` waiting
inputs, `InterpAbsNested`, `OwnAbsEntryNested`, `OwnAbsListNested`, `OwnStateNested`,
Stage 1a lifting lemmas (`of_interpAbs`, `of_ownAbsEntry`, `of_ownAbsList`,
`of_ownStateWith`), and structural / `waitsOn` / `partialApplyChildOut` lemmas.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris

/-! ## Section 1: Amendment E Residual Context & Conditional Nested Slots -/

/-- Abstract residual resource context for Stage 1b nested abstractions `(abs_ρ', pipe_ρ, main_ρ)`.
    `resBor` bridges outer `.borrowMut ℓ (.ignored τ_in)` to `pipe_ρ`'s `.pendingProjLoans ℓ`;
    `resLoan` bridges outer `.loanMut ℓ τ_in` to `pipe_ρ`'s `.pendingProjBorrows ℓ`;
    `remAbs`, `childTys`, and `loanChildSlot?` bridge child residual outputs (`childOut`)
    to waiting parents and pending-borrow consumers. -/
structure NestedResCtx (GF : BundledGFunctors) where
  resBor : LLBCSharp.Loan → LLBC.Val → ShrList → IProp GF := fun _ _ _ => iprop(emp)
  resLoan : LLBCSharp.Loan → LLBC.Val → ShrList → DataVal → IProp GF := fun _ _ _ _ => iprop(emp)
  remAbs : AbsId → List DataVal → IProp GF := fun _ _ => iprop(emp)
  childTys : AbsId → List DataTy := fun _ => []
  loanChildSlot? : LLBCSharp.Loan → Option LLBCSharp.SlotKey := fun _ => none

instance {GF : BundledGFunctors} : Inhabited (NestedResCtx GF) := ⟨{}⟩

/-- Universal state-independent well-formedness of `NestedResCtx GF` preserved across all
    Stage 1b operational, reorganization, and state-relation rules:
    1. every redirected `loanChildSlot?` points to a `.childOut cid i` residual slot;
    2. `resLoan` is independent of the symbolic `DataVal` payload (`hv`);
    3. `resBor` is duplicable (`resBor ℓ v shr ⊢ resBor ℓ v shr ∗ resBor ℓ v shr`). -/
structure UniversalNestedCtxWF {GF : BundledGFunctors} (ctx : NestedResCtx GF) : Prop where
  loanChildSlot_isChildOut :
    ∀ ℓ k, ctx.loanChildSlot? ℓ = some k → ∃ cid i, k = LLBCSharp.SlotKey.childOut cid i
  hresLoan_indep :
    ∀ ℓ v shr hv₁ hv₂, ctx.resLoan ℓ v shr hv₁ ⊢ ctx.resLoan ℓ v shr hv₂
  hresBor_dup :
    ∀ ℓ v shr, ctx.resBor ℓ v shr ⊢ ctx.resBor ℓ v shr ∗ ctx.resBor ℓ v shr

theorem UniversalNestedCtxWF.empty {GF : BundledGFunctors} :
    UniversalNestedCtxWF ({} : NestedResCtx GF) where
  loanChildSlot_isChildOut := fun _ _ h => by cases h
  hresLoan_indep := fun _ _ _ _ _ => .rfl
  hresBor_dup := fun _ _ _ => BI.emp_sep.mpr

theorem UniversalNestedCtxWF.with_remAbs_childTys {GF : BundledGFunctors}
    {ctx : NestedResCtx GF} (h : UniversalNestedCtxWF ctx)
    (remAbs' : AbsId → List DataVal → IProp GF) (childTys' : AbsId → List DataTy) :
    UniversalNestedCtxWF { ctx with remAbs := remAbs', childTys := childTys' } where
  loanChildSlot_isChildOut := h.loanChildSlot_isChildOut
  hresLoan_indep := h.hresLoan_indep
  hresBor_dup := h.hresBor_dup

/-- Swap loan identifiers `ℓ_new ↔ ℓ_old` in a `NestedResCtx` (`resBor`, `resLoan`, `loanChildSlot?`),
    keeping `remAbs` and `childTys` unchanged. -/
def NestedResCtx.swapLoan {GF : BundledGFunctors} (ctx : NestedResCtx GF)
    (ℓ_new ℓ_old : LLBCSharp.Loan) : NestedResCtx GF :=
  let σ : LLBCSharp.Loan → LLBCSharp.Loan :=
    fun ℓ => if ℓ == ℓ_old then ℓ_new else if ℓ == ℓ_new then ℓ_old else ℓ
  { ctx with
    resBor := fun ℓ v shr => ctx.resBor (σ ℓ) v shr
    resLoan := fun ℓ v shr hv => ctx.resLoan (σ ℓ) v shr hv
    loanChildSlot? := fun ℓ => ctx.loanChildSlot? (σ ℓ) }

theorem UniversalNestedCtxWF.swapLoan {GF : BundledGFunctors}
    {ctx : NestedResCtx GF} (h : UniversalNestedCtxWF ctx)
    (ℓ_new ℓ_old : LLBCSharp.Loan) :
    UniversalNestedCtxWF (ctx.swapLoan ℓ_new ℓ_old) where
  loanChildSlot_isChildOut := fun _ k hk => h.loanChildSlot_isChildOut _ k hk
  hresLoan_indep := fun _ v shr hv₁ hv₂ => h.hresLoan_indep _ v shr hv₁ hv₂
  hresBor_dup := fun _ v shr => h.hresBor_dup _ v shr

section NestedAbsModel

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-- Whether `(ℓ, τ)` is a nested mutable slot (`τ.hasBorrows && τ.flatMut`). -/
def isNestedMutSlot (τ : LLBCSharp.Ty) : Bool :=
  τ.hasBorrows && τ.flatMut

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem countP_removeAbs_le (Ω : LLBCSharp.State) (aid : AbsId) (p : RegionAbs → Bool) :
    (Ω.removeAbs aid).abs.countP p ≤ Ω.abs.countP p := by
  dsimp only [LLBCSharp.State.removeAbs]
  generalize Ω.abs = xs
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    by_cases h : (a.absId != aid) = true
    · simp only [List.filter_cons, h, ↓reduceIte, List.countP_cons]
      cases p a <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, List.countP_cons]
      cases p a <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem Val.noNestedMutSlots_slots :
    ∀ {v : LLBCSharp.Val}, v.noNestedMutSlots = Bool.true →
      (∀ p ∈ activeLoanMutTys v, isNestedMutSlot p.2 = Bool.false) ∧
      (∀ p ∈ activeBorrowMutTys v, isNestedMutSlot p.2 = Bool.false)
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .borrowShr _ _, _ | .borrowRes _ _, _
  | .sym _ _, _ | .symB _ _, _ | .ignored _, _ =>
      ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | .left v _, h | .right v _, h | .loanShr _ v, h =>
      Val.noNestedMutSlots_slots (v := v) h
  | .pair v₀ v₁, h => by
      simp only [LLBCSharp.Val.noNestedMutSlots, Bool.and_eq_true] at h
      have ih₀ := Val.noNestedMutSlots_slots (v := v₀) h.1
      have ih₁ := Val.noNestedMutSlots_slots (v := v₁) h.2
      exact ⟨fun p hp => (List.mem_append.mp hp).elim (ih₀.1 p) (ih₁.1 p),
             fun p hp => (List.mem_append.mp hp).elim (ih₀.2 p) (ih₁.2 p)⟩
  | .loanMut _ τ, h => by
      simp only [LLBCSharp.Val.noNestedMutSlots, Bool.not_eq_true'] at h
      exact ⟨(fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact h),
             (fun _ hp => by cases hp)⟩
  | .borrowMut _ v, h => by
      simp only [LLBCSharp.Val.noNestedMutSlots, Bool.and_eq_true, Bool.not_eq_true'] at h
      have ih := Val.noNestedMutSlots_slots (v := v) h.2
      exact ⟨ih.1, fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact h.1⟩

/-- Conditional nested mutable-loan inputs matching `regionAbsLoanMutTys A` and `loanMutHVs`.
    For plain slots (`!(τ.hasBorrows && τ.flatMut)`), delegates to Stage 1a `OwnPlainValTy`;
    for nested slots (`τ.hasBorrows && τ.flatMut`), consumes `(L ℓ ↦mut[γt] v_gb)` and
    `symRawShrTokBag γt shr_gb` matched by `nestedIns` (`SymTyMatchesOwn` + `SymShrTokMatch`)
    so the exact `(v_gb, shr_gb, hv)` can be exported to `ctx.resLoan` in `absNestedLoanResiduals`. -/
def absMutLoanInputsNested (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) :
    List (LLBCSharp.Loan × LLBCSharp.Ty) → List DataVal → List (LLBC.Val × ShrList) → IProp GF
  | [], [], [] => iprop(emp)
  | (ℓ, τ) :: rest, hv :: hvs, nestedIns =>
      if isNestedMutSlot τ then
        match nestedIns with
        | (v_gb, shr_gb) :: resRest =>
            iprop(((L ℓ ↦mut[γt] v_gb) ∗
              symRawShrTokBag γt shr_gb ∗
              ⌜SymTyMatchesOwn τ v_gb hv ∧
               SymShrTokMatch shr_gb (symShrLeaves τ v_gb hv)⌝) ∗
              absMutLoanInputsNested γt L rest hvs resRest)
        | [] => iprop(False)
      else
        iprop((∃ (v_in_llbc : LLBC.Val),
          (L ℓ ↦mut[γt] v_in_llbc) ∗
          ⌜OwnPlainValTy τ v_in_llbc hv⌝) ∗
          absMutLoanInputsNested γt L rest hvs nestedIns)
  | _, _, _ => iprop(False)

/-- Residual `ctx.resLoan ℓ v_gb shr_gb hv` outputs produced by the full conjunct of an
    abstraction for each nested mutable-loan slot `(ℓ, τ)` consumed in `absMutLoanInputsNested`. -/
def absNestedLoanResiduals (ctx : NestedResCtx GF) :
    List (LLBCSharp.Loan × LLBCSharp.Ty) → List DataVal → List (LLBC.Val × ShrList) → IProp GF
  | [], [], [] => iprop(emp)
  | (ℓ, τ) :: rest, hv :: hvs, nestedIns =>
      if isNestedMutSlot τ then
        match nestedIns with
        | (v_gb, shr_gb) :: resRest =>
            iprop(ctx.resLoan ℓ v_gb shr_gb hv ∗
              absNestedLoanResiduals ctx rest hvs resRest)
        | [] => iprop(False)
      else
        absNestedLoanResiduals ctx rest hvs nestedIns
  | _, _, _ => iprop(False)

/-- Conditional nested mutable-borrow outputs matching `regionAbsBorrowMutTys A` and
    `outVals.take A.numBorrowsMut`, extending `absMutBorrowOutputsWithKP` with the
    nested case (`τ.hasBorrows && τ.flatMut`) producing `ctx.resBor ℓ v_new shr_new`. -/
def absMutBorrowOutputsWithKPNested (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan)
    (S_sym : SymCtx) (ctx : NestedResCtx GF) (projs : List LLBCSharp.AbsProj) :
    List (LLBCSharp.Loan × LLBCSharp.Ty) → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | (ℓ, τ) :: rest, hv :: hvs =>
      match absProjKeyPresFor? ℓ projs with
      | some (σ_old, τ_kp) =>
          iprop((∃ (v_out_llbc : LLBC.Val) (shr_new : ShrList),
            (L ℓ ↦mut[γt] v_out_llbc) ∗
            symRawShrTokBag γt shr_new ∗
            ⌜SymTyMatchesOwn τ_kp v_out_llbc hv ∧
             SymShrTokMatch shr_new (symShrLeaves τ_kp v_out_llbc hv) ∧
             (match S_sym σ_old with
              | some r_old =>
                  KeyPresMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
                    τ_kp r_old.lv r_old.shrOrig v_out_llbc shr_new
              | none => False)⌝) ∗
            absMutBorrowOutputsWithKPNested γt L S_sym ctx projs rest hvs)
      | none =>
          if isNestedMutSlot τ then
            iprop((∃ (v_new : LLBC.Val) (shr_new : ShrList),
              (L ℓ ↦mut[γt] v_new) ∗
              symRawShrTokBag γt shr_new ∗
              ctx.resBor ℓ v_new shr_new ∗
              ⌜SymTyMatchesOwn τ v_new hv ∧
               SymShrTokMatch shr_new (symShrLeaves τ v_new hv)⌝) ∗
              absMutBorrowOutputsWithKPNested γt L S_sym ctx projs rest hvs)
          else
            iprop((∃ (v_out_llbc : LLBC.Val),
              (L ℓ ↦mut[γt] v_out_llbc) ∗
              ⌜OwnPlainValTy τ v_out_llbc hv⌝) ∗
              absMutBorrowOutputsWithKPNested γt L S_sym ctx projs rest hvs)
  | _, _ => iprop(False)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absMutLoanInputsNested_eq_stage1a {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      (∀ p ∈ slots, isNestedMutSlot p.2 = Bool.false) →
      absMutLoanInputsNested (GF := GF) γt L slots hvs [] =
        absMutLoanInputs γt L slots hvs
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | (ℓ, τ) :: rest, hv :: hvs, h => by
    dsimp only [absMutLoanInputsNested, absMutLoanInputs]
    rw [h (ℓ, τ) List.mem_cons_self]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [absMutLoanInputsNested_eq_stage1a (fun p hp => h p (List.mem_cons_of_mem _ hp))]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absNestedLoanResiduals_eq_emp {ctx : NestedResCtx GF} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      slots.length = hvs.length →
      (∀ p ∈ slots, isNestedMutSlot p.2 = Bool.false) →
      absNestedLoanResiduals ctx slots hvs [] = iprop(emp)
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ | _ :: _, [], hlen, _ => by simp at hlen
  | (ℓ, τ) :: rest, hv :: hvs, hlen, h => by
    dsimp only [absNestedLoanResiduals]
    rw [h (ℓ, τ) List.mem_cons_self]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact absNestedLoanResiduals_eq_emp (Nat.succ.inj hlen)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absMutBorrowOutputsWithKPNested_eq_stage1a {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S_sym : SymCtx} {ctx : NestedResCtx GF}
    {projs : List LLBCSharp.AbsProj} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      (∀ p ∈ slots, isNestedMutSlot p.2 = Bool.false) →
      absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx projs slots hvs =
        absMutBorrowOutputsWithKP γt L S_sym projs slots hvs
  | [], [], _ => rfl
  | [], _ :: _, _ | _ :: _, [], _ => rfl
  | (ℓ, τ) :: rest, hv :: hvs, h => by
    dsimp only [absMutBorrowOutputsWithKPNested, absMutBorrowOutputsWithKP]
    cases absProjKeyPresFor? ℓ projs with
    | some pair =>
      rcases pair with ⟨σ_old, τ_kp⟩
      dsimp only
      rw [absMutBorrowOutputsWithKPNested_eq_stage1a (fun p hp => h p (List.mem_cons_of_mem _ hp))]
      rfl
    | none =>
      dsimp only
      rw [h (ℓ, τ) List.mem_cons_self]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [absMutBorrowOutputsWithKPNested_eq_stage1a (fun p hp => h p (List.mem_cons_of_mem _ hp))]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absMutLoanInputsNested_congr_loanMap {γt : LLBC.ThreadId}
    {L L' : LLBCSharp.Loan → LLBC.Loan} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal}
      {nestedIns : List (LLBC.Val × ShrList)},
      (∀ p ∈ slots, L' p.1 = L p.1) →
      absMutLoanInputsNested (GF := GF) γt L slots hvs nestedIns ⊢
        absMutLoanInputsNested γt L' slots hvs nestedIns
  | [], [], [], _ => .rfl
  | [], [], _ :: _, _ | [], _ :: _, _, _ | _ :: _, [], _, _ => .rfl
  | (ℓ, τ) :: rest, hv :: hvs, nestedIns, h => by
    dsimp only [absMutLoanInputsNested]
    have hhd : L' ℓ = L ℓ := h (ℓ, τ) List.mem_cons_self
    have htl : ∀ ns : List (LLBC.Val × ShrList),
        absMutLoanInputsNested (GF := GF) γt L rest hvs ns ⊢
          absMutLoanInputsNested γt L' rest hvs ns :=
      fun ns => absMutLoanInputsNested_congr_loanMap (γt := γt) (slots := rest) (hvs := hvs)
        (nestedIns := ns) (fun p hp => h p (List.mem_cons_of_mem _ hp))
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      cases nestedIns with
      | nil => exact .rfl
      | cons p resRest =>
        dsimp only
        iintro ⟨Hhd, Htl⟩
        isplitl [Hhd]
        · icases Hhd with ⟨Hpt, Hbag, %Hp⟩
          rw [hhd]; iframe Hpt Hbag; ipureintro; exact Hp
        · iapply (htl resRest); iexact Htl
    · simp only [hn, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hhd, Htl⟩
      isplitl [Hhd]
      · icases Hhd with ⟨%v_in, Hpt, %Hp⟩
        iexists v_in; rw [hhd]; iframe Hpt; ipureintro; exact Hp
      · iapply (htl nestedIns); iexact Htl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absMutBorrowOutputsWithKPNested_congr_loanMap {γt : LLBC.ThreadId}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S_sym : SymCtx} {ctx : NestedResCtx GF}
    {projs : List LLBCSharp.AbsProj} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      (∀ p ∈ slots, L' p.1 = L p.1) →
      absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx projs slots hvs ⊢
        absMutBorrowOutputsWithKPNested γt L' S_sym ctx projs slots hvs
  | [], [], _ => .rfl
  | [], _ :: _, _ | _ :: _, [], _ => .rfl
  | (ℓ, τ) :: rest, hv :: hvs, h => by
    dsimp only [absMutBorrowOutputsWithKPNested]
    have hhd : L' ℓ = L ℓ := h (ℓ, τ) List.mem_cons_self
    have htl := absMutBorrowOutputsWithKPNested_congr_loanMap (γt := γt) (S_sym := S_sym)
      (ctx := ctx) (projs := projs) (slots := rest) (hvs := hvs)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))
    cases absProjKeyPresFor? ℓ projs with
    | some pair =>
      rcases pair with ⟨σ_old, τ_kp⟩
      dsimp only
      iintro ⟨Hhd, Htl⟩
      isplitl [Hhd]
      · icases Hhd with ⟨%v_out, %shr_new, Hpt, Hbag, %Hp⟩
        iexists v_out, shr_new; rw [hhd]; iframe Hpt Hbag; ipureintro; exact Hp
      · iapply htl; iexact Htl
    | none =>
      dsimp only
      by_cases hn : isNestedMutSlot τ = Bool.true
      · simp only [hn, ↓reduceIte]
        iintro ⟨Hhd, Htl⟩
        isplitl [Hhd]
        · icases Hhd with ⟨%v_new, %shr_new, Hpt, Hbag, Hres, %Hp⟩
          iexists v_new, shr_new; rw [hhd]; iframe Hpt Hbag Hres; ipureintro; exact Hp
        · iapply htl; iexact Htl
      · simp only [hn, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨Hhd, Htl⟩
        isplitl [Hhd]
        · icases Hhd with ⟨%v_out, Hpt, %Hp⟩
          iexists v_out; rw [hhd]; iframe Hpt; ipureintro; exact Hp
        · iapply htl; iexact Htl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absMutBorrowOutputsWithKPNested_congr_symCtx {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S₀ S₁ : SymCtx} {ctx : NestedResCtx GF}
    {projs : List LLBCSharp.AbsProj} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      (∀ ℓ σ_old τ_kp, LLBCSharp.AbsProj.keyPres ℓ σ_old τ_kp ∈ projs → S₁ σ_old = S₀ σ_old) →
      absMutBorrowOutputsWithKPNested (GF := GF) γt L S₀ ctx projs slots hvs ⊢
        absMutBorrowOutputsWithKPNested γt L S₁ ctx projs slots hvs
  | [], [], _ => .rfl
  | [], _ :: _, _ | _ :: _, [], _ => .rfl
  | (ℓ, τ) :: rest, hv :: hvs, h => by
    dsimp only [absMutBorrowOutputsWithKPNested]
    have htl := absMutBorrowOutputsWithKPNested_congr_symCtx (γt := γt) (L := L)
      (ctx := ctx) (projs := projs) (slots := rest) (hvs := hvs) h
    cases hkp : absProjKeyPresFor? ℓ projs with
    | none =>
      dsimp only
      split <;> exact BI.sep_mono .rfl htl
    | some pair =>
      obtain ⟨σ_old, τ_kp⟩ := pair
      dsimp only
      rw [h ℓ σ_old τ_kp (absProjKeyPresFor?_mem hkp)]
      exact BI.sep_mono .rfl htl

/-! ## Section 2: Pending Projectors & `childOut` Waiting Inputs -/

/-- Atomic input resource for `.pendingProjLoans ℓ τ R` in the full conjunct. -/
def pendingProjLoanAtom (γt : LLBC.ThreadId) (ctx : NestedResCtx GF)
    (ℓ : LLBCSharp.Loan) (τ : LLBCSharp.Ty) (R : List LLBCSharp.RegionVar)
    (hv : DataVal) : IProp GF :=
  iprop(∃ (v_new : LLBC.Val) (shr_new : ShrList),
    ctx.resBor ℓ v_new shr_new ∗
    ProjResShr γt R shr_new τ v_new ∗
    ProjResMut γt R τ v_new hv)

/-- Atomic shared-only input resource for `.pendingProjLoans ℓ τ R`. -/
def pendingProjLoanShrAtom (γt : LLBC.ThreadId) (ctx : NestedResCtx GF)
    (ℓ : LLBCSharp.Loan) (τ : LLBCSharp.Ty) (R : List LLBCSharp.RegionVar) : IProp GF :=
  iprop(∃ (v_new : LLBC.Val) (shr_new : ShrList),
    ctx.resBor ℓ v_new shr_new ∗
    ProjResShr γt R shr_new τ v_new)

/-- Pending mutable+shared projector input resources matching `pendingProjLoansData`. -/
def absPendingProjInputs (γt : LLBC.ThreadId) (ctx : NestedResCtx GF) :
    List LLBCSharp.AbsProj → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | .pendingProjLoans ℓ τ R :: ps, hvs =>
      match giveBackDataTy? R τ with
      | some _ =>
          match hvs with
          | hv :: hvs' =>
              iprop(pendingProjLoanAtom γt ctx ℓ τ R hv ∗
                absPendingProjInputs γt ctx ps hvs')
          | [] => iprop(False)
      | none =>
          iprop(pendingProjLoanShrAtom γt ctx ℓ τ R ∗
            absPendingProjInputs γt ctx ps hvs)
  | .projLoans _ _ _ :: ps, hvs | .projBorrows _ _ _ :: ps, hvs
  | .pendingProjBorrows _ _ _ :: ps, hvs | .keyPres _ _ _ :: ps, hvs =>
      absPendingProjInputs γt ctx ps hvs
  | [], _ :: _ => iprop(False)

/-- Pending shared-only projector input resources matching `.pendingProjLoans` in `projs`. -/
def absPendingProjShrInputs (γt : LLBC.ThreadId) (ctx : NestedResCtx GF) :
    List LLBCSharp.AbsProj → IProp GF
  | [] => iprop(emp)
  | .pendingProjLoans ℓ τ R :: ps =>
      iprop(pendingProjLoanShrAtom γt ctx ℓ τ R ∗ absPendingProjShrInputs γt ctx ps)
  | _ :: ps => absPendingProjShrInputs γt ctx ps

/-- Atomic output shift for `.pendingProjBorrows ℓ τ R` in the full conjunct:
    transforms `ctx.resLoan ℓ v_gb shr_gb hv_in` into `ProjResShr ∗ ProjResMut`. -/
def pendingProjBorrowAtom (γt : LLBC.ThreadId) (M : CoPset) (ctx : NestedResCtx GF)
    (ℓ : LLBCSharp.Loan) (τ : LLBCSharp.Ty) (R : List LLBCSharp.RegionVar)
    (hv_in hv_ret : DataVal) : IProp GF :=
  iprop(∀ (v_gb : LLBC.Val) (shr_gb : ShrList),
    ctx.resLoan ℓ v_gb shr_gb hv_in ={M}=∗
      ProjResShr γt R shr_gb τ v_gb ∗
      ProjResMut γt R τ v_gb hv_ret)

/-- Atomic shared-only output shift for `.pendingProjBorrows ℓ τ R`. -/
def pendingProjBorrowShrAtom (γt : LLBC.ThreadId) (M : CoPset) (ctx : NestedResCtx GF)
    (ℓ : LLBCSharp.Loan) (τ : LLBCSharp.Ty) (R : List LLBCSharp.RegionVar) : IProp GF :=
  iprop(∀ (v_gb : LLBC.Val) (shr_gb : ShrList) (hv_gb : DataVal),
    ctx.resLoan ℓ v_gb shr_gb hv_gb ={M}=∗
      ProjResShr γt R shr_gb τ v_gb)

/-- Lookup the `DataVal` passed for outer loan `ℓ` in `inTable` via `ctx.loanChildSlot?`. -/
def lookupPendingLoanInVal (ctx : NestedResCtx GF)
    (inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal))
    (ℓ : LLBCSharp.Loan) (τ : LLBCSharp.Ty) : DataVal :=
  match ctx.loanChildSlot? ℓ with
  | some k => lookupSlotDataVal inTable (k, eraseTyData τ)
  | none => defaultValOfDataTy (eraseTyData τ)

/-- Pending mutable+shared projector output shifts matching `pendingProjBorrowsData`. -/
def absPendingProjOutputs (γt : LLBC.ThreadId) (M : CoPset) (ctx : NestedResCtx GF)
    (inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)) :
    List LLBCSharp.AbsProj → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | .pendingProjBorrows ℓ τ R :: ps, hvs =>
      match giveBackDataTy? R τ with
      | some _ =>
          match hvs with
          | hv_ret :: hvs' =>
              let hv_in := lookupPendingLoanInVal ctx inTable ℓ τ
              iprop(pendingProjBorrowAtom γt M ctx ℓ τ R hv_in hv_ret ∗
                absPendingProjOutputs γt M ctx inTable ps hvs')
          | [] => iprop(False)
      | none =>
          iprop(pendingProjBorrowShrAtom γt M ctx ℓ τ R ∗
            absPendingProjOutputs γt M ctx inTable ps hvs)
  | .projLoans _ _ _ :: ps, hvs | .projBorrows _ _ _ :: ps, hvs
  | .pendingProjLoans _ _ _ :: ps, hvs | .keyPres _ _ _ :: ps, hvs =>
      absPendingProjOutputs γt M ctx inTable ps hvs
  | [], _ :: _ => iprop(False)

/-- Pending shared-only projector output shifts matching `.pendingProjBorrows` in `projs`. -/
def absPendingProjShrOutputs (γt : LLBC.ThreadId) (M : CoPset) (ctx : NestedResCtx GF) :
    List LLBCSharp.AbsProj → IProp GF
  | [] => iprop(emp)
  | .pendingProjBorrows ℓ τ R :: ps =>
      iprop(pendingProjBorrowShrAtom γt M ctx ℓ τ R ∗ absPendingProjShrOutputs γt M ctx ps)
  | _ :: ps => absPendingProjShrOutputs γt M ctx ps

/-- Separating conjunction of child residual `ctx.remAbs cid childHVs` inputs matching
    `A.waitsOn` and `childOutHVs` sliced according to `ctx.childTys`. -/
def absChildOutInputs (ctx : NestedResCtx GF) :
    List AbsId → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | [], _ :: _ => iprop(False)
  | cid :: cids, hvs =>
      let n := (ctx.childTys cid).length
      if n ≤ hvs.length then
        iprop(ctx.remAbs cid (hvs.take n) ∗ absChildOutInputs ctx cids (hvs.drop n))
      else iprop(False)

/-- Pure-shared counterpart of `absChildOutInputs` (`ctx.remAbs` is full-conjunct only). -/
def absChildOutShrInputs (_ctx : NestedResCtx GF) : List AbsId → IProp GF
  | _ => iprop(emp)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absPendingProjInputs_emp_of_noPending {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} :
    ∀ {ps : List LLBCSharp.AbsProj},
      (∀ p ∈ ps, p.isPendingProjLoans = Bool.false) →
      (emp : IProp GF) ⊢ absPendingProjInputs γt ctx ps []
  | [], _ => .rfl
  | .pendingProjLoans _ _ _ :: _, h => by
    have := h _ List.mem_cons_self
    simp [LLBCSharp.AbsProj.isPendingProjLoans] at this
  | .projLoans _ _ _ :: ps, h | .projBorrows _ _ _ :: ps, h
  | .pendingProjBorrows _ _ _ :: ps, h | .keyPres _ _ _ :: ps, h =>
    absPendingProjInputs_emp_of_noPending (ps := ps)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absPendingProjShrInputs_emp_of_noPending {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} :
    ∀ {ps : List LLBCSharp.AbsProj},
      (∀ p ∈ ps, p.isPendingProjLoans = Bool.false) →
      (emp : IProp GF) ⊢ absPendingProjShrInputs γt ctx ps
  | [], _ => .rfl
  | .pendingProjLoans _ _ _ :: _, h => by
    have := h _ List.mem_cons_self
    simp [LLBCSharp.AbsProj.isPendingProjLoans] at this
  | .projLoans _ _ _ :: ps, h | .projBorrows _ _ _ :: ps, h
  | .pendingProjBorrows _ _ _ :: ps, h | .keyPres _ _ _ :: ps, h =>
    absPendingProjShrInputs_emp_of_noPending (ps := ps)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absPendingProjOutputs_emp_of_noPending {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)} :
    ∀ {ps : List LLBCSharp.AbsProj},
      (∀ p ∈ ps, p.isPendingProjBorrows = Bool.false) →
      (emp : IProp GF) ⊢ absPendingProjOutputs γt M ctx inTable ps []
  | [], _ => .rfl
  | .pendingProjBorrows _ _ _ :: _, h => by
    have := h _ List.mem_cons_self
    simp [LLBCSharp.AbsProj.isPendingProjBorrows] at this
  | .projLoans _ _ _ :: ps, h | .projBorrows _ _ _ :: ps, h
  | .pendingProjLoans _ _ _ :: ps, h | .keyPres _ _ _ :: ps, h =>
    absPendingProjOutputs_emp_of_noPending (ps := ps)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absPendingProjShrOutputs_emp_of_noPending {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} :
    ∀ {ps : List LLBCSharp.AbsProj},
      (∀ p ∈ ps, p.isPendingProjBorrows = Bool.false) →
      (emp : IProp GF) ⊢ absPendingProjShrOutputs γt M ctx ps
  | [], _ => .rfl
  | .pendingProjBorrows _ _ _ :: _, h => by
    have := h _ List.mem_cons_self
    simp [LLBCSharp.AbsProj.isPendingProjBorrows] at this
  | .projLoans _ _ _ :: ps, h | .projBorrows _ _ _ :: ps, h
  | .pendingProjLoans _ _ _ :: ps, h | .keyPres _ _ _ :: ps, h =>
    absPendingProjShrOutputs_emp_of_noPending (ps := ps)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absPendingProjOutputs_congr_inTable {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {t₀ t₁ : List ((LLBCSharp.SlotKey × DataTy) × DataVal)} :
    ∀ {ps : List LLBCSharp.AbsProj} {hvs : List DataVal},
      (∀ ℓ τ R k, .pendingProjBorrows ℓ τ R ∈ ps → ctx.loanChildSlot? ℓ = some k →
        lookupSlotDataVal t₁ (k, eraseTyData τ) = lookupSlotDataVal t₀ (k, eraseTyData τ)) →
      absPendingProjOutputs (GF := GF) γt M ctx t₀ ps hvs =
        absPendingProjOutputs γt M ctx t₁ ps hvs
  | [], [], _ | [], _ :: _, _ => rfl
  | .pendingProjBorrows ℓ τ R :: ps, hvs, h => by
    dsimp only [absPendingProjOutputs]
    cases hgb : giveBackDataTy? R τ with
    | none =>
      dsimp only
      rw [absPendingProjOutputs_congr_inTable (ps := ps) (hvs := hvs)
        (fun l t r k hm hk => h l t r k (List.mem_cons_of_mem _ hm) hk)]
    | some _ =>
      dsimp only
      cases hvs with
      | nil => rfl
      | cons hv hvs' =>
        dsimp only
        have hval : lookupPendingLoanInVal ctx t₀ ℓ τ = lookupPendingLoanInVal ctx t₁ ℓ τ := by
          dsimp only [lookupPendingLoanInVal]
          cases hk : ctx.loanChildSlot? ℓ with
          | none => rfl
          | some k => exact (h ℓ τ R k List.mem_cons_self hk).symm
        rw [hval, absPendingProjOutputs_congr_inTable (ps := ps) (hvs := hvs')
          (fun l t r k hm hk => h l t r k (List.mem_cons_of_mem _ hm) hk)]
  | .projLoans _ _ _ :: ps, hvs, h | .projBorrows _ _ _ :: ps, hvs, h
  | .pendingProjLoans _ _ _ :: ps, hvs, h | .keyPres _ _ _ :: ps, hvs, h =>
    absPendingProjOutputs_congr_inTable (ps := ps) (hvs := hvs)
      (fun l t r k hm hk => h l t r k (List.mem_cons_of_mem _ hm) hk)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem pendingProjBorrowAtom_congr_hv_in {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {ℓ : LLBCSharp.Loan} {τ : LLBCSharp.Ty}
    {R : List LLBCSharp.RegionVar} {hv₁ hv₂ hv_ret : DataVal}
    (hresLoan_indep : ∀ ℓ' v shr hv_a hv_b, ctx.resLoan ℓ' v shr hv_a ⊢ ctx.resLoan ℓ' v shr hv_b) :
    pendingProjBorrowAtom (GF := GF) γt M ctx ℓ τ R hv₁ hv_ret ⊢
      pendingProjBorrowAtom γt M ctx ℓ τ R hv₂ hv_ret := by
  dsimp only [pendingProjBorrowAtom]
  iintro H %v_gb %shr_gb Hres
  ihave Hres' := hresLoan_indep ℓ v_gb shr_gb hv₂ hv₁ $$ Hres
  iapply H $$ %v_gb %shr_gb Hres'

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absPendingProjOutputs_congr_any_inTable {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF}
    (hresLoan_indep : ∀ ℓ v shr hv₁ hv₂, ctx.resLoan ℓ v shr hv₁ ⊢ ctx.resLoan ℓ v shr hv₂)
    {t₀ t₁ : List ((LLBCSharp.SlotKey × DataTy) × DataVal)} :
    ∀ {ps : List LLBCSharp.AbsProj} {hvs : List DataVal},
      absPendingProjOutputs (GF := GF) γt M ctx t₀ ps hvs ⊢
        absPendingProjOutputs γt M ctx t₁ ps hvs
  | [], [] => .rfl
  | [], _ :: _ => .rfl
  | .pendingProjBorrows _ _ _ :: ps, hvs => by
    dsimp only [absPendingProjOutputs]
    cases giveBackDataTy? _ _ with
    | none =>
      exact BI.sep_mono .rfl (absPendingProjOutputs_congr_any_inTable hresLoan_indep (ps := ps) (hvs := hvs))
    | some _ =>
      cases hvs with
      | nil => exact .rfl
      | cons _ hvs' =>
        exact BI.sep_mono (pendingProjBorrowAtom_congr_hv_in hresLoan_indep)
          (absPendingProjOutputs_congr_any_inTable hresLoan_indep (ps := ps) (hvs := hvs'))
  | .projLoans _ _ _ :: ps, hvs | .projBorrows _ _ _ :: ps, hvs
  | .pendingProjLoans _ _ _ :: ps, hvs | .keyPres _ _ _ :: ps, hvs =>
    absPendingProjOutputs_congr_any_inTable hresLoan_indep (ps := ps) (hvs := hvs)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absPendingProjOutputs_congr_ctx_of_indep {γt : LLBC.ThreadId} {M : CoPset}
    {ctx₀ ctx₁ : NestedResCtx GF}
    (hres : ∀ ℓ v shr hv₁ hv₂, ctx₁.resLoan ℓ v shr hv₁ ⊢ ctx₀.resLoan ℓ v shr hv₂)
    {t₀ t₁ : List ((LLBCSharp.SlotKey × DataTy) × DataVal)} :
    ∀ {ps : List LLBCSharp.AbsProj} {hvs : List DataVal},
      absPendingProjOutputs (GF := GF) γt M ctx₀ t₀ ps hvs ⊢
        absPendingProjOutputs γt M ctx₁ t₁ ps hvs
  | [], [] => .rfl
  | [], _ :: _ => .rfl
  | .pendingProjBorrows ℓ τ R :: ps, hvs => by
    dsimp only [absPendingProjOutputs]
    cases giveBackDataTy? R τ with
    | none =>
      refine BI.sep_mono ?_ (absPendingProjOutputs_congr_ctx_of_indep hres (ps := ps) (hvs := hvs))
      dsimp only [pendingProjBorrowShrAtom]
      iintro H %v_gb %shr_gb %hv_gb Hres
      ihave Hres' := hres ℓ v_gb shr_gb hv_gb hv_gb $$ Hres
      iapply H $$ %v_gb %shr_gb %hv_gb Hres'
    | some _ =>
      cases hvs with
      | nil => exact .rfl
      | cons _ hvs' =>
        refine BI.sep_mono ?_ (absPendingProjOutputs_congr_ctx_of_indep hres (ps := ps) (hvs := hvs'))
        dsimp only [pendingProjBorrowAtom]
        iintro H %v_gb %shr_gb Hres
        ihave Hres' := hres ℓ v_gb shr_gb (lookupPendingLoanInVal ctx₁ t₁ ℓ τ) (lookupPendingLoanInVal ctx₀ t₀ ℓ τ) $$ Hres
        iapply H $$ %v_gb %shr_gb Hres'
  | .projLoans _ _ _ :: ps, hvs | .projBorrows _ _ _ :: ps, hvs
  | .pendingProjLoans _ _ _ :: ps, hvs | .keyPres _ _ _ :: ps, hvs =>
    absPendingProjOutputs_congr_ctx_of_indep hres (ps := ps) (hvs := hvs)

theorem RegionAbs.childOutSlotData_length (childTys : AbsId → List DataTy) (A : RegionAbs) :
    (A.childOutSlotData childTys).length =
      (A.waitsOn.map fun cid => (childTys cid).length).sum := by
  dsimp only [LLBCSharp.RegionAbs.childOutSlotData]
  rw [List.length_flatMap]
  congr 1; apply List.map_congr_left; intro cid _
  simp [List.length_mapIdx]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem absChildOutInputs_length {ctx : NestedResCtx GF} :
    ∀ {cids : List AbsId} {hvs : List DataVal},
      absChildOutInputs ctx cids hvs ⊢
        ⌜hvs.length = (cids.map fun cid => (ctx.childTys cid).length).sum⌝
  | [], [] => by iintro _; ipureintro; rfl
  | [], _ :: _ => BI.false_elim
  | cid :: cids, hvs => by
    dsimp only [absChildOutInputs]
    split
    · iintro ⟨_, Htl⟩
      ihave %hl := absChildOutInputs_length (cids := cids)
        (hvs := hvs.drop (ctx.childTys cid).length) $$ Htl
      ipureintro
      simp only [List.map_cons, List.sum_cons]
      rw [List.length_drop] at hl
      omega
    · exact BI.false_elim

/-! ## Section 3: `InterpAbsNested`, `OwnAbsEntryNested`, `OwnStateNested`, & Stage 1a Lifting -/

/-- Paired linear handoff obligation `(prodId → consId, pred)` generated by
    `splitPendingMutBorrow` and discharged when `prodId` ends into `consId`. -/
structure HandoffEdge (GF : BundledGFunctors) where
  prodId : AbsId
  consId : AbsId
  pred : List DataVal → IProp GF

def edgesExtraOuts {GF : BundledGFunctors} (edges : List (HandoffEdge GF)) (aid : AbsId) :
    List (AbsId × (List DataVal → IProp GF)) :=
  (edges.filter (fun e => e.prodId == aid)).map fun e => (e.consId, e.pred)

def edgesExtraIns {GF : BundledGFunctors} (edges : List (HandoffEdge GF)) (aid : AbsId) :
    List (AbsId × (List DataVal → IProp GF)) :=
  (edges.filter (fun e => e.consId == aid)).map fun e => (e.prodId, e.pred)

def HandoffEdgesWF {GF : BundledGFunctors} (Ω : LLBCSharp.State)
    (edges : List (HandoffEdge GF)) : Prop :=
  ∀ e ∈ edges,
    (∃ P ∈ Ω.abs, P.absId = e.prodId) ∧
    (∃ C ∈ Ω.abs, C.absId = e.consId ∧ e.prodId ∈ C.waitsOn)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem edgesExtraOuts_nil (aid : AbsId) :
    edgesExtraOuts (GF := GF) [] aid = [] := rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem edgesExtraIns_nil (aid : AbsId) :
    edgesExtraIns (GF := GF) [] aid = [] := rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem edgesExtraIns_nil_of_waitsOn_nil {Ω : LLBCSharp.State} {edges : List (HandoffEdge GF)}
    (hwf : HandoffEdgesWF Ω edges) (hnd : (Ω.abs.map LLBCSharp.RegionAbs.absId).Nodup)
    {C : LLBCSharp.RegionAbs} (hC : C ∈ Ω.abs) (hwaits : C.waitsOn = []) :
    edgesExtraIns edges C.absId = [] := by
  dsimp only [edgesExtraIns]
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro e he hc
  obtain ⟨_, ⟨C', hC', hid, hmem⟩⟩ := hwf e he
  have hCeq : C' = C := by
    have heq : C'.absId = C.absId := hid.trans (beq_iff_eq.mp hc)
    clear he hc hid hmem hwf
    have huniq : ∀ (xs : List LLBCSharp.RegionAbs),
        (xs.map LLBCSharp.RegionAbs.absId).Nodup →
        ∀ a b : LLBCSharp.RegionAbs, a ∈ xs → b ∈ xs → b.absId = a.absId → b = a := by
      intro xs hnd'
      induction xs with
      | nil => intro _ _ ha; cases ha
      | cons x xs ih =>
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd'
        intro a b ha hb hab
        rcases List.mem_cons.mp ha with rfl | ha
        · rcases List.mem_cons.mp hb with rfl | hb
          · rfl
          · exfalso; exact hnd'.1 ⟨b, hb, hab⟩
        · rcases List.mem_cons.mp hb with hbx | hb
          · exfalso; exact hnd'.1 ⟨a, ha, hbx ▸ hab.symm⟩
          · exact ih hnd'.2 a b ha hb hab
    exact huniq Ω.abs hnd C C' hC hC' heq
  subst hCeq; rw [hwaits] at hmem; cases hmem

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem edgesExtraOuts_append_singleton_prod (edges : List (HandoffEdge GF))
    (e : HandoffEdge GF) :
    edgesExtraOuts (GF := GF) (edges ++ [e]) e.prodId =
      edgesExtraOuts edges e.prodId ++ [(e.consId, e.pred)] := by
  simp [edgesExtraOuts, List.filter_append]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem edgesExtraOuts_append_singleton_ne_prod (edges : List (HandoffEdge GF))
    (e : HandoffEdge GF) {aid : AbsId} (hne : aid ≠ e.prodId) :
    edgesExtraOuts (GF := GF) (edges ++ [e]) aid = edgesExtraOuts edges aid := by
  simp [edgesExtraOuts, List.filter_append, beq_false_of_ne hne.symm]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem edgesExtraIns_append_singleton_cons (edges : List (HandoffEdge GF))
    (e : HandoffEdge GF) :
    edgesExtraIns (GF := GF) (edges ++ [e]) e.consId =
      edgesExtraIns edges e.consId ++ [(e.prodId, e.pred)] := by
  simp [edgesExtraIns, List.filter_append]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem edgesExtraIns_append_singleton_ne_cons (edges : List (HandoffEdge GF))
    (e : HandoffEdge GF) {aid : AbsId} (hne : aid ≠ e.consId) :
    edgesExtraIns (GF := GF) (edges ++ [e]) aid = edgesExtraIns edges aid := by
  simp [edgesExtraIns, List.filter_append, beq_false_of_ne hne.symm]

/-- Fold tagged extra output residuals evaluated at a child abstraction's `childVals`. -/
def extraOutsEval (extraOuts : List (AbsId × (List DataVal → IProp GF)))
    (childVals : List DataVal) : IProp GF :=
  extraOuts.foldr (fun p acc => iprop(p.2 childVals ∗ acc)) iprop(emp)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem extraOutsEval_append (xs ys : List (AbsId × (List DataVal → IProp GF)))
    (childVals : List DataVal) :
    extraOutsEval (GF := GF) (xs ++ ys) childVals ⊣⊢
      extraOutsEval xs childVals ∗ extraOutsEval ys childVals := by
  induction xs with
  | nil => exact BI.emp_sep.symm
  | cons x xs ih =>
    dsimp only [extraOutsEval, List.cons_append, List.foldr_cons]
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

/-- Extract the `childVals` list for `cid` from an input slot table `inTable`. -/
def extractChildVals (childTys : AbsId → List DataTy) (cid : AbsId)
    (inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)) : List DataVal :=
  ((childTys cid).mapIdx fun i t => (LLBCSharp.SlotKey.childOut cid i, t)).map
    (lookupSlotDataVal inTable)

/-- Evaluate waiting-parent `extraIn` predicates against `appliedTable ++ allIns`. -/
def extraInsEval (ctx : NestedResCtx GF)
    (extraIn : List (AbsId × (List DataVal → IProp GF)))
    (inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)) : IProp GF :=
  extraIn.foldr (fun p acc => iprop(p.2 (extractChildVals ctx.childTys p.1 inTable) ∗ acc)) iprop(emp)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem extraInsEval_nil (ctx : NestedResCtx GF)
    (inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)) :
    extraInsEval (GF := GF) ctx [] inTable = iprop(emp) := rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem extraInsEval_append (ctx : NestedResCtx GF)
    (xs ys : List (AbsId × (List DataVal → IProp GF)))
    (inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)) :
    extraInsEval (GF := GF) ctx (xs ++ ys) inTable ⊣⊢
      extraInsEval ctx xs inTable ∗ extraInsEval ctx ys inTable := by
  induction xs with
  | nil => exact BI.emp_sep.symm
  | cons x xs ih =>
    dsimp only [extraInsEval, List.cons_append, List.foldr_cons]
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem extraInsEval_congr_ctx {c₀ c₁ : NestedResCtx GF}
    {extraIn : List (AbsId × (List DataVal → IProp GF))}
    {inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    (hct : ∀ p ∈ extraIn, c₁.childTys p.1 = c₀.childTys p.1) :
    extraInsEval (GF := GF) c₀ extraIn inTable = extraInsEval c₁ extraIn inTable := by
  induction extraIn with
  | nil => rfl
  | cons p ps ih =>
    dsimp only [extraInsEval, List.foldr_cons, extractChildVals]
    rw [hct p List.mem_cons_self]
    change iprop(_ ∗ extraInsEval c₀ ps inTable) = iprop(_ ∗ extraInsEval c₁ ps inTable)
    rw [ih fun q hq => hct q (List.mem_cons_of_mem _ hq)]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem extraInsEval_congr_table (ctx : NestedResCtx GF)
    {extraIn : List (AbsId × (List DataVal → IProp GF))}
    {t₀ t₁ : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    (hlk : ∀ p ∈ extraIn, extractChildVals ctx.childTys p.1 t₀ = extractChildVals ctx.childTys p.1 t₁) :
    extraInsEval (GF := GF) ctx extraIn t₀ = extraInsEval ctx extraIn t₁ := by
  induction extraIn with
  | nil => rfl
  | cons p ps ih =>
    dsimp only [extraInsEval, List.foldr_cons]
    rw [hlk p List.mem_cons_self]
    change iprop(_ ∗ extraInsEval ctx ps t₀) = iprop(_ ∗ extraInsEval ctx ps t₁)
    rw [ih fun q hq => hlk q (List.mem_cons_of_mem _ hq)]

/-- Stage 1b semantic interpretation of region abstraction `A`, extending `InterpAbs` with
    nested loan/borrow slots, pending projectors, waiting `childOut` inputs, `appliedTable`
    (partially applied child inputs kept for `absPendingProjOutputs`), `resHeld`,
    tagged `extraOuts` linear residuals, and waiting `extraIn` consumer premises. -/
def InterpAbsNested (γt : LLBC.ThreadId) (M : CoPset)
    (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
    (ctx : NestedResCtx GF) (A : RegionAbs) (v_back : BackClosure Eff)
    (q_req : FracMap) (rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val))
    (appliedTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal))
    (projShrHeld projMutHeld resHeld : IProp GF) (f_out : FracMap)
    (extraOuts : List (AbsId × (List DataVal → IProp GF)) := [])
    (extraIn : List (AbsId × (List DataVal → IProp GF)) := []) : IProp GF :=
  iprop(
    ⌜∀ ℓ, (f_out ℓ).isSome = A.containsBorrowShrRes ℓ⌝ ∗
    ((⌜LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true⌝ -∗
      ∀ (ls_in : List LLBCSharp.Loan),
        ⌜ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
        shrTokBag γt L S q_req ls_in -∗
        rawShrTokBag γt rawHeld -∗
        projShrHeld -∗
        absProjShrInputs γt S_sym A.projs -∗
        absPendingProjShrInputs γt ctx A.projs -∗
        absChildOutShrInputs ctx A.waitsOn ={M}=∗
          ∃ (ls_out : List LLBCSharp.Loan),
            ⌜ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            shrTokBag γt L S f_out ls_out ∗
            absProjShrOutputs γt S_sym A.projs ∗
            absPendingProjShrOutputs γt M ctx A.projs) ∧
     (∀ (allIns : List DataVal) (nestedIns : List (LLBC.Val × ShrList))
        (Φ_panic : IProp GF) (Ψ : List DataVal → IProp GF)
        (ls_in : List LLBCSharp.Loan),
        ⌜allIns.length = (A.allInSlotData ctx.childTys).length ∧
          ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
        LeanDev.ITree.Iris.wpMWith (E := Eff) M Φ_panic (v_back allIns) Ψ -∗
        absMutLoanInputsNested γt L (regionAbsLoanMutTys A)
          (allIns.take A.numLoansMut) nestedIns -∗
        absProjMutInputs γt S_sym A.projs
          ((allIns.drop A.numLoansMut).take A.projLoansData.length) -∗
        absPendingProjInputs γt ctx A.projs
          ((allIns.drop A.numInSlots).take A.pendingProjLoansData.length) -∗
        absChildOutInputs ctx A.waitsOn
          (allIns.drop (A.numInSlots + A.pendingProjLoansData.length)) -∗
        projMutHeld -∗
        resHeld -∗
        extraInsEval ctx extraIn (appliedTable ++ (A.allInSlotData ctx.childTys).zip allIns) -∗
        shrTokBag γt L S q_req ls_in -∗
        rawShrTokBag γt rawHeld -∗
        projShrHeld -∗
        absProjShrInputs γt S_sym A.projs ={M}=∗
          ∃ (allOuts : List DataVal) (ls_out : List LLBCSharp.Loan),
            ⌜allOuts.length = A.allOutSlotData.length + (ctx.childTys A.absId).length ∧
              ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            Ψ allOuts ∗
            absMutBorrowOutputsWithKPNested γt L S_sym ctx A.projs (regionAbsBorrowMutTys A)
              ((allOuts.take A.allOutSlotData.length).take A.numBorrowsMut) ∗
            absProjMutOutputs γt S_sym A.projs
              (((allOuts.take A.allOutSlotData.length).take A.numOutSlots).drop A.numBorrowsMut) ∗
            absPendingProjOutputs γt M ctx (appliedTable ++ (A.allInSlotData ctx.childTys).zip allIns)
              A.projs ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) ∗
            absNestedLoanResiduals ctx (regionAbsLoanMutTys A)
              (allIns.take A.numLoansMut) nestedIns ∗
            ctx.remAbs A.absId (allOuts.drop A.allOutSlotData.length) ∗
            shrTokBag γt L S f_out ls_out ∗
            absProjShrOutputs γt S_sym A.projs ∗
            extraOutsEval extraOuts (allOuts.drop A.allOutSlotData.length))))

/-- Stage 1b ownership entry for an active region abstraction `A ∈ Ω.abs`, extending
    `OwnAbsEntry` with `ctx : NestedResCtx GF`, `appliedTable`, parked `resHeld`, and
    tagged `extraOuts`/`extraIn` linear handoff channels. -/
def OwnAbsEntryNested (γt : LLBC.ThreadId) (M : CoPset)
    (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx) (ρ : SemEnv Eff)
    (ctx : NestedResCtx GF) (q_req f_out : FracMap) (A : RegionAbs)
    (extraOuts : List (AbsId × (List DataVal → IProp GF)) := [])
    (extraIn : List (AbsId × (List DataVal → IProp GF)) := []) : IProp GF :=
  iprop(TriplesAddrAgree L S (NestedShrTriple A.vals) ∗
    ∃ (v_back : BackClosure Eff) (rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val))
      (appliedTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal))
      (projShrHeld projMutHeld resHeld : IProp GF),
    ⌜ρ.getBack A.absId = some v_back ∧
     (∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) ∧
     (∀ e ∈ appliedTable, ∀ aid ∈ A.waitsOn, ∀ i, e.1.1 ≠ LLBCSharp.SlotKey.childOut aid i) ∧
     (∀ p ∈ extraIn, p.1 ∈ A.waitsOn)⌝ ∗
    rawShrTokBag γt rawHeld ∗
    projShrHeld ∗
    projMutHeld ∗
    resHeld ∗
    InterpAbsNested γt M L S S_sym ctx A v_back q_req rawHeld appliedTable
      projShrHeld projMutHeld resHeld f_out extraOuts extraIn)

/-- Stage 1b ownership over the list of active region abstractions `Ω.abs`. -/
def OwnAbsListNested (γt : LLBC.ThreadId) (M : CoPset)
    (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx) (ρ : SemEnv Eff)
    (ctx : NestedResCtx GF) (fracsReq fracsOut : AbsId → FracMap)
    (abs : List RegionAbs)
    (extraOutsOf : AbsId → List (AbsId × (List DataVal → IProp GF)) := fun _ => [])
    (extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF)) := fun _ => []) : IProp GF :=
  [∗list] A ∈ abs, OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
    (extraOutsOf A.absId) (extraInOf A.absId)

/-- Stage 1b full thread-local simulation invariant extending `OwnStateWith` with
    `OwnAbsListNested`, pending `HandoffEdge`s, and guarding `hproj_some` by `p.isPending = Bool.false`. -/
def OwnStateNested (γt : LLBC.ThreadId) (M : CoPset)
    (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
    (uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed)
    (bMap : LLBCSharp.Var → Option PL.BlockId)
    (ctx : NestedResCtx GF)
    (fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap)
    (fracsAbsReq fracsAbsOut : AbsId → FracMap)
    (f_pool qTargets : FracMap)
    (ls_pool : List LLBCSharp.Loan)
    (L_ext : LLBCSharp.Loan → Option LLBC.Loan)
    (S_ext : ShrCtx)
    (Ω : State) (ρ : SemEnv Eff) : IProp GF :=
  let f_total := FracMap.add f_pool
    (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut))
  iprop(
    ∃ (edges : List (HandoffEdge GF)),
    ⌜((Ω.abs.map RegionAbs.absId).Nodup ∧
      (stateValSymBs Ω).Nodup ∧
      (∀ σ ∈ stateValSymBs Ω, (S_sym σ).isSome = Bool.true) ∧
      (∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) ∧
      ls_pool.Nodup ∧
      (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
      (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
      (∀ ℓ, (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
        f_total ℓ = foldEnvFrac Ω.env loanFracsEnv ℓ) ∧
      (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
        optQpLe (fracsAbsReq A.absId ℓ) (f_total ℓ)) ∧
      (∀ ℓ q, qTargets ℓ = some q →
        Ω.containsBorrowShrRes ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ f_total ℓ = some q) ∧
      (∀ ℓ, (f_total ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
      (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
        ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
      ShrCtxLocalEvalAgree qTargets Ω ρ.vars S ∧
      (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
        Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
      (∀ ℓ us, S_ext ℓ = some us →
        (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us) ∧
      (∀ B ∈ Ω.abs, ctx.childTys B.absId = B.childOutTys) ∧
      (∀ A ∈ Ω.abs,
        (∀ vs, ctx.remAbs A.absId vs ⊢ ctx.remAbs A.absId vs ∗ ctx.remAbs A.absId vs) ∨
        ((Ω.removeAbs A.absId).abs.countP fun C => C.waitsOn.contains A.absId) ≤ 1)) ∧
      HandoffEdgesWF Ω edges⌝ ∗
    ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v) ∗
    OwnAbsListNested γt M L S S_sym ρ ctx fracsAbsReq fracsAbsOut Ω.abs
      (edgesExtraOuts edges) (edgesExtraIns edges) ∗
    shrTokBag γt L S f_pool ls_pool ∗
    symRawShrBagOf γt S_sym (stateValSymBs Ω))

private theorem absMutLoanInputsNested_nil_of_non_nil_res
    (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBCSharp.Loan)
    (slots : List (LLBCSharp.Loan × LLBCSharp.Ty))
    (hnon : ∀ p ∈ slots, isNestedMutSlot p.2 = Bool.false) :
    ∀ (hvs : List DataVal) {nestedIns : List (LLBC.Val × ShrList)},
      absMutLoanInputsNested (GF := GF) γt L slots hvs nestedIns ⊢
        ⌜nestedIns = []⌝ ∗ absMutLoanInputsNested γt L slots hvs nestedIns := by
  induction slots with
  | nil =>
    intro hvs nestedIns
    cases hvs <;> cases nestedIns <;> dsimp only [absMutLoanInputsNested]
    · iintro _; isplitl []; · ipureintro; rfl
      · ipureintro; trivial
    all_goals exact BI.false_elim
  | cons p rest ih =>
    intro hvs nestedIns
    cases hvs with
    | nil =>
      dsimp only [absMutLoanInputsNested]; exact BI.false_elim
    | cons hv hvs' =>
      rcases p with ⟨ℓ, τ⟩
      dsimp only [absMutLoanInputsNested]
      rw [hnon (ℓ, τ) List.mem_cons_self]
      simp only [Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hhd, Htl⟩
      icases ih (fun q hq => hnon q (List.mem_cons_of_mem _ hq)) hvs' $$ Htl with ⟨%hn, Htl'⟩
      isplitl []; · ipureintro; exact hn
      iframe Hhd Htl'

/-- Lift a Stage 1a `InterpAbs` to `InterpAbsNested` when `A` has no waiting parents,
    no pending projectors, no nested loan/borrow slots, empty `childTys`, and `resHeld`. -/
theorem InterpAbsNested.of_interpAbs {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ctx : NestedResCtx GF} {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projMutHeld resHeld : IProp GF} {f_out : FracMap}
    (hwaits : A.waitsOn = [])
    (hnop : ∀ p ∈ A.projs, p.isPending = Bool.false)
    (hnolm : ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hnobm : ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hchild : ctx.childTys A.absId = [])
    (hrem : (emp : IProp GF) ⊢ ctx.remAbs A.absId [])
    (hres : resHeld ⊢ iprop(emp)) :
    InterpAbs (GF := GF) γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out ⊢
      InterpAbsNested γt M L S S_sym ctx A v_back q_req rawHeld []
        projShrHeld projMutHeld resHeld f_out := by
  have hno_pl : ∀ p ∈ A.projs, p.isPendingProjLoans = Bool.false := fun p hp => by
    have h := hnop p hp
    simp only [LLBCSharp.AbsProj.isPending, Bool.or_eq_false_iff] at h
    exact h.1
  have hno_pb : ∀ p ∈ A.projs, p.isPendingProjBorrows = Bool.false := fun p hp => by
    have h := hnop p hp
    simp only [LLBCSharp.AbsProj.isPending, Bool.or_eq_false_iff] at h
    exact h.2
  have hpl_nil : A.pendingProjLoansData = [] := by
    dsimp only [LLBCSharp.RegionAbs.pendingProjLoansData]
    rw [List.filterMap_eq_nil_iff]
    intro p hp
    cases p with
    | pendingProjLoans _ _ _ =>
      have := hno_pl _ hp; simp [LLBCSharp.AbsProj.isPendingProjLoans] at this
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => rfl
  have hpb_nil : A.pendingProjBorrowsData = [] := by
    dsimp only [LLBCSharp.RegionAbs.pendingProjBorrowsData]
    rw [List.filterMap_eq_nil_iff]
    intro p hp
    cases p with
    | pendingProjBorrows _ _ _ =>
      have := hno_pb _ hp; simp [LLBCSharp.AbsProj.isPendingProjBorrows] at this
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | keyPres _ _ _ => rfl
  have hall_in_eq : A.allInSlotData ctx.childTys = A.inSlotData :=
    RegionAbs.allInSlotData_of_no_pending_no_waits ctx.childTys hpl_nil hwaits
  have hall_out_eq : A.allOutSlotData = A.outSlotData :=
    RegionAbs.allOutSlotData_of_no_pending hpb_nil
  dsimp only [InterpAbs, InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi _ _
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi with ⟨%ls_out, %hls_out, Hshr_out, Hpso⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    iframe Hshr_out Hpso
    iapply (absPendingProjShrOutputs_emp_of_noPending hno_pb); ipureintro; trivial
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_in, %hnd, %hcov⟩
      Hwp Hmut Hpmut Hpend_in Hchild_in Hpm Hres _HexIn Hshr Hraw Hpsh Hpsi
    rw [hall_in_eq] at hlen_in
    have htake_le : A.numLoansMut ≤ allIns.length := by
      rw [hlen_in]
      dsimp only [LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.numLoansMut,
        LLBCSharp.RegionAbs.numLoansMutI]
      rw [List.length_append, List.length_map, LLBCSharp.RegionAbs.loansMutData_length]
      exact Nat.le_add_right _ _
    have hmut_len : (allIns.take A.numLoansMut).length = A.numLoansMut :=
      List.length_take_of_le htake_le
    icases absMutLoanInputsNested_nil_of_non_nil_res γt L
      (regionAbsLoanMutTys A) hnolm (allIns.take A.numLoansMut) $$ Hmut with ⟨%hn_nil, Hmut⟩
    irevert Hmut
    subst hn_nil
    rw [absMutLoanInputsNested_eq_stage1a hnolm]
    iintro Hmut
    have hproj_take_eq : (allIns.drop A.numLoansMut).take A.projLoansData.length =
        allIns.drop A.numLoansMut := by
      apply List.take_of_length_le
      rw [List.length_drop, hlen_in]
      dsimp only [LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.numLoansMut,
        LLBCSharp.RegionAbs.numLoansMutI]
      rw [List.length_append, List.length_map, LLBCSharp.RegionAbs.loansMutData_length]
      dsimp only [LLBCSharp.RegionAbs.numLoansMut, LLBCSharp.RegionAbs.numLoansMutI]
      omega
    irevert Hpmut; rw [hproj_take_eq]; iintro Hpmut
    have hres_emp : resHeld ⊢ emp := hres
    ihave _ := hres_emp $$ Hres
    have hlen_in' : allIns.length = A.numInSlots := hlen_in
    imod Hfun $$ %allIns %Φ_panic %Ψ %ls_in %⟨hlen_in', hnd, hcov⟩
      Hwp Hmut Hpmut Hpm Hshr Hraw Hpsh Hpsi with
      ⟨%retHVs, %ls_out, ⟨%hlen_out, %hls_out, %hcov_out⟩,
        HΨ, Hmut_out, Hp_out, Hshr_out, Hpso_out⟩
    imodintro
    iexists retHVs, ls_out
    have hlen_out_all : retHVs.length = A.allOutSlotData.length + (ctx.childTys A.absId).length := by
      rw [hall_out_eq, hchild, List.length_nil, Nat.add_zero]
      exact hlen_out
    have htake_all_out : retHVs.take A.allOutSlotData.length = retHVs := by
      apply List.take_of_length_le; rw [hall_out_eq]; exact Nat.le_of_eq hlen_out
    have hdrop_all_out : retHVs.drop A.allOutSlotData.length = [] := by
      apply List.drop_of_length_le; rw [hall_out_eq]; exact Nat.le_of_eq hlen_out
    have htake_nout : retHVs.take A.numOutSlots = retHVs := by
      apply List.take_of_length_le; exact Nat.le_of_eq hlen_out
    have hdrop_nout : retHVs.drop A.numOutSlots = [] := by
      apply List.drop_of_length_le; exact Nat.le_of_eq hlen_out
    isplitl []; · ipureintro; exact ⟨hlen_out_all, hls_out, hcov_out⟩
    rw [htake_all_out, hdrop_all_out, htake_nout, hdrop_nout]
    rw [absMutBorrowOutputsWithKPNested_eq_stage1a hnobm]
    iframe HΨ Hmut_out Hp_out Hshr_out Hpso_out
    isplitl []
    · iapply (absPendingProjOutputs_emp_of_noPending hno_pb); ipureintro; trivial
    isplitl []
    · rw [absNestedLoanResiduals_eq_emp (by rw [regionAbsLoanMutTys_length, hmut_len]) hnolm]
      ipureintro; trivial
    isplitl []
    · iapply hrem; ipureintro; trivial
    · dsimp only [extraOutsEval, List.foldr_nil]; ipureintro; trivial

/-- Lift a Stage 1a `OwnAbsEntry` into `OwnAbsEntryNested`. -/
theorem OwnAbsEntryNested.of_ownAbsEntry {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    (hwaits : A.waitsOn = [])
    (hnop : ∀ p ∈ A.projs, p.isPending = Bool.false)
    (hnolm : ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hnobm : ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hchild : ctx.childTys A.absId = [])
    (hrem : (emp : IProp GF) ⊢ ctx.remAbs A.absId []) :
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A := by
  dsimp only [OwnAbsEntry, OwnAbsEntryNested]
  iintro ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, %hmeta, Hraw, Hpsh, Hpmut, Hinterp⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, [], projShrHeld, projMutHeld, iprop(emp)
  isplitl []; · ipureintro; exact ⟨hmeta.1, hmeta.2, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  iframe Hraw Hpsh Hpmut
  isplitl []; · ipureintro; trivial
  iapply (InterpAbsNested.of_interpAbs hwaits hnop hnolm hnobm hchild hrem .rfl)
  iexact Hinterp

/-- Lift a Stage 1a `OwnAbsList` into `OwnAbsListNested`. -/
theorem OwnAbsListNested.of_ownAbsList {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs}
    (hwaits : ∀ A ∈ abs, A.waitsOn = [])
    (hnop : ∀ A ∈ abs, ∀ p ∈ A.projs, p.isPending = Bool.false)
    (hnolm : ∀ A ∈ abs, ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hnobm : ∀ A ∈ abs, ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hchild : ∀ A ∈ abs, ctx.childTys A.absId = [])
    (hrem : ∀ A ∈ abs, (emp : IProp GF) ⊢ ctx.remAbs A.absId []) :
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut abs ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs := by
  dsimp only [OwnAbsList, OwnAbsListNested]
  iapply (BI.BigSepL.bigSepL_mono (l := abs) fun {k A} hk => by
    have hA : A ∈ abs := List.mem_of_getElem? hk
    exact OwnAbsEntryNested.of_ownAbsEntry (hwaits A hA) (hnop A hA) (hnolm A hA)
      (hnobm A hA) (hchild A hA) (hrem A hA))

/-- Lift Stage 1a `OwnStateWith` into `OwnStateNested` under the trivial `NestedResCtx`. -/
theorem OwnStateNested.of_ownStateWith {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff}
    (hwaits : ∀ A ∈ Ω.abs, A.waitsOn = [])
    (hnop : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false)
    (hnolm : ∀ A ∈ Ω.abs, ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hnobm : ∀ A ∈ Ω.abs, ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hchildOut : ∀ A ∈ Ω.abs, A.childOutTys = [])
    (hproj_shr : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) :
    OwnStateWith (GF := GF) γt M L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNested γt M L S S_sym uMap bMap ({} : NestedResCtx GF)
        fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  dsimp only [OwnStateWith, OwnStateNested]
  iintro ⟨⟨%hnd, %hsb_nd, %hsb_some, %_hproj_some, %hrest⟩, Henv, Habs, Hpool, Hsb⟩
  rcases hrest with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  iexists []
  isplitl []
  · ipureintro
    exact ⟨⟨hnd, hsb_nd, hsb_some, hproj_shr,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      fun B hB => (hchildOut B hB).symm,
      fun _ _ => .inl fun _ => BI.emp_sep.mpr⟩,
      fun _ h => by cases h⟩
  iframe Henv Hpool Hsb
  rw [show edgesExtraOuts (GF := GF) [] = fun _ => [] from funext fun _ => rfl,
    show edgesExtraIns (GF := GF) [] = fun _ => [] from funext fun _ => rfl]
  iapply (OwnAbsListNested.of_ownAbsList hwaits hnop hnolm hnobm
    (fun _ _ => rfl) (fun _ _ => .rfl))
  iexact Habs

/-! ### `.symB` Type-Matched Spine Extraction Helpers -/

/-- Whether `.symB σ τ` occurs anywhere inside `v : LLBCSharp.Val`. -/
def valHasSymBTy (σ : LLBCSharp.SymId) (τ : LLBCSharp.Ty) : LLBCSharp.Val → Prop
  | .symB σ' τ' => σ = σ' ∧ τ = τ'
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _
  | .sym _ _ | .ignored _ => False
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => valHasSymBTy σ τ v
  | .pair v₀ v₁ => valHasSymBTy σ τ v₀ ∨ valHasSymBTy σ τ v₁

theorem valHasSymBTy_of_lookup {v u : LLBCSharp.Val} {vh : LLBCSharp.ValHole}
    {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty}
    (hlook : v.lookup vh = some u) (h : valHasSymBTy σ τ u) : valHasSymBTy σ τ v := by
  induction vh generalizing u with
  | here =>
    simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlook
    simpa [hlook] using h
  | step vh δ ih =>
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      cases hlook
      exact ih ‹_› (by simp [valHasSymBTy, h])

theorem ValMatchesLLBCShr.symB_shrSpineOK {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {S_sym : SymCtx} :
    ∀ {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal},
      ValMatchesLLBCShr L S ρ v u_pl hv S_sym →
      ∀ {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty}, valHasSymBTy σ τ v →
      ∃ sr, S_sym σ = some sr ∧ (τ.hasShrBorrows = Bool.false → ShrSpineOK τ sr.lv = Bool.true)
  | .lit _, _, _, _, _, _, h => by cases h
  | .rawPtr _ _ _, _, _, _, _, _, h => by cases h
  | .bot _, _, _, _, _, _, h => by cases h
  | .loanMut _ _, _, _, _, _, _, h => by cases h
  | .borrowShr _ _, _, _, _, _, _, h => by cases h
  | .borrowRes _ _, _, _, _, _, _, h => by cases h
  | .sym _ _, _, _, _, _, _, h => by cases h
  | .ignored _, _, _, _, _, _, h => by cases h
  | .symB _ _, u_pl, _, hm, _, _, ⟨rfl, rfl⟩ => by
    rcases hm with ⟨shrOrig, _, hS, hmatch, _, _⟩
    exact ⟨.shared u_pl shrOrig, hS, fun hno => ShrSpineOK_of_SymTyMatchesShr hmatch hno⟩
  | .pair v₀ v₁, _, _, hm, σ, τ, h => by
    rcases hm with ⟨_, _, _, _, _, _, hm₀, hm₁⟩
    rcases h with h₀ | h₁
    · exact ValMatchesLLBCShr.symB_shrSpineOK hm₀ h₀
    · exact ValMatchesLLBCShr.symB_shrSpineOK hm₁ h₁
  | .left v _, _, _, hm, _, _, h => by
    rcases hm with ⟨_, _, _, _, _, _, hm₀⟩
    exact ValMatchesLLBCShr.symB_shrSpineOK hm₀ h
  | .right v _, _, _, hm, _, _, h => by
    rcases hm with ⟨_, _, _, _, _, _, hm₀⟩
    exact ValMatchesLLBCShr.symB_shrSpineOK hm₀ h
  | .borrowMut _ v, _, _, hm, _, _, h => by
    rcases hm with ⟨_, _, hm₀⟩
    exact ValMatchesLLBCShr.symB_shrSpineOK hm₀ h
  | .loanShr _ v, _, _, hm, _, _, h =>
    ValMatchesLLBCShr.symB_shrSpineOK hm.2 h

theorem ValMatchesLLBCOwn.symB_shrSpineOK {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {S_sym : SymCtx} :
    ∀ {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal},
      ValMatchesLLBCOwn L S ρ v u_pl hv S_sym →
      ∀ {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty}, valHasSymBTy σ τ v →
      ∃ sr, S_sym σ = some sr ∧ (τ.hasShrBorrows = Bool.false → ShrSpineOK τ sr.lv = Bool.true)
  | .lit _, _, _, _, _, _, h => by cases h
  | .rawPtr _ _ _, _, _, _, _, _, h => by cases h
  | .bot _, _, _, _, _, _, h => by cases h
  | .loanMut _ _, _, _, _, _, _, h => by cases h
  | .borrowShr _ _, _, _, _, _, _, h => by cases h
  | .borrowRes _ _, _, _, _, _, _, h => by cases h
  | .sym _ _, _, _, _, _, _, h => by cases h
  | .ignored _, _, _, _, _, _, h => by cases h
  | .symB _ _, u_pl, _, hm, _, _, ⟨rfl, rfl⟩ => by
    rcases hm with ⟨shrOrig, _, hS, hmatch, _, _⟩
    exact ⟨.owned u_pl shrOrig, hS, fun hno => ShrSpineOK_of_SymTyMatchesOwn hmatch hno⟩
  | .pair v₀ v₁, _, _, hm, σ, τ, h => by
    rcases hm with ⟨_, _, _, _, _, _, hm₀, hm₁⟩
    rcases h with h₀ | h₁
    · exact ValMatchesLLBCOwn.symB_shrSpineOK hm₀ h₀
    · exact ValMatchesLLBCOwn.symB_shrSpineOK hm₁ h₁
  | .left v _, _, _, hm, _, _, h => by
    rcases hm with ⟨_, _, _, _, _, _, hm₀⟩
    exact ValMatchesLLBCOwn.symB_shrSpineOK hm₀ h
  | .right v _, _, _, hm, _, _, h => by
    rcases hm with ⟨_, _, _, _, _, _, hm₀⟩
    exact ValMatchesLLBCOwn.symB_shrSpineOK hm₀ h
  | .borrowMut _ v, _, _, hm, _, _, h => by
    rcases hm with ⟨_, _, hm₀⟩
    exact ValMatchesLLBCOwn.symB_shrSpineOK hm₀ h
  | .loanShr _ v, _, _, hm, _, _, h =>
    ValMatchesLLBCShr.symB_shrSpineOK hm.2 h

theorem OwnValLoanFrac.symB_shrSpineOK {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {S_sym : SymCtx} :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      ⌜∀ σ τ, valHasSymBTy σ τ v →
        ∃ sr, S_sym σ = some sr ∧ (τ.hasShrBorrows = Bool.false → ShrSpineOK τ sr.lv = Bool.true)⌝ ∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv S_sym := by
  iintro H
  icases OwnValLoanFrac.valMatchesLLBC $$ H with %hm
  isplitl []
  · ipureintro; exact fun σ τ h => hm.symB_shrSpineOK h
  · iexact H

theorem OwnIdEntry.symB_shrSpineOK {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val} :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracsEnv loanFracsEnv id v ⊢
      ⌜∀ σ τ, valHasSymBTy σ τ v →
        ∃ sr, S_sym σ = some sr ∧ (τ.hasShrBorrows = Bool.false → ShrSpineOK τ sr.lv = Bool.true)⌝ ∗
      OwnIdEntry γt L S S_sym ρ uMap bMap fracsEnv loanFracsEnv id v := by
  cases id with
  | var x =>
    unfold OwnIdEntry OwnVarEntry
    iintro ⟨%bi, %v_llbc, %hv, %hp, Hpt, Hv⟩
    icases OwnValLoanFrac.symB_shrSpineOK $$ Hv with ⟨%hok, Hv⟩
    isplitl []
    · ipureintro; exact hok
    · iexists bi, v_llbc, hv; isplitl []; · ipureintro; exact hp
      isplitl [Hpt]; · iexact Hpt
      · iexact Hv
  | unnamed u =>
    unfold OwnIdEntry OwnAnonEntry
    dsimp only
    cases hu : uMap u with
    | some u_pl =>
      dsimp only
      iintro ⟨%v_llbc, %hv, %hp, Hpt, Hv⟩
      icases OwnValLoanFrac.symB_shrSpineOK $$ Hv with ⟨%hok, Hv⟩
      isplitl []
      · ipureintro; exact hok
      · iexists v_llbc, hv; isplitl []; · ipureintro; exact hp
        isplitl [Hpt]; · iexact Hpt
        · iexact Hv
    | none =>
      dsimp only
      iintro ⟨%v_llbc, %hv, %hp, Hv⟩
      icases OwnValLoanFrac.symB_shrSpineOK $$ Hv with ⟨%hok, Hv⟩
      isplitl []
      · ipureintro; exact hok
      · iexists v_llbc, hv; isplitl []; · ipureintro; exact hp
        iexact Hv

theorem OwnIdMap.symB_shrSpineOK {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {env : LLBCSharp.Env} {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hget : Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) env id = some v) :
    ([∗map] id' ↦ v' ∈ env, OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracsEnv loanFracsEnv id' v') ⊢
      ⌜∀ σ τ, valHasSymBTy σ τ v →
        ∃ sr, S_sym σ = some sr ∧ (τ.hasShrBorrows = Bool.false → ShrSpineOK τ sr.lv = Bool.true)⌝ ∗
      ([∗map] id' ↦ v' ∈ env, OwnIdEntry γt L S S_sym ρ uMap bMap fracsEnv loanFracsEnv id' v') := by
  iintro Henv
  icases BI.BigSepM.bigSepM_lookup_acc (M := LLBCSharp.StateF) hget $$ Henv with ⟨Hid, Hclose⟩
  icases OwnIdEntry.symB_shrSpineOK $$ Hid with ⟨%hok, Hid⟩
  isplitl []
  · ipureintro; exact hok
  · iapply Hclose; iexact Hid

/-! ## Section 4: `InterpAbsNested` / `OwnAbsEntryNested` Congruence, Frame, & `waitsOn` Lemmas -/

/-- Absorb an arbitrary resource `R_extra` into an `OwnAbsEntryNested`'s parked `resHeld`. -/
theorem OwnAbsEntryNested.park_resHeld {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    (R_extra : IProp GF) :
    R_extra -∗
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn -∗
    OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn := by
  dsimp only [OwnAbsEntryNested]
  iintro HR ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    %hmeta, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, iprop(resHeld ∗ R_extra)
  isplitl []; · ipureintro; exact hmeta
  iframe Hraw Hpsh Hpmut
  isplitl [Hres HR]; · iframe Hres HR
  irevert Hinter
  dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · iapply BI.and_elim_l; iexact Hboth
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in %hpre
      Hwp Hmut Hpmut Hpend Hch Hpm ⟨Hres, _HR⟩ HexIn Hshr Hraw Hpsh Hpsi
    ihave Hgoal := Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %hpre
      Hwp Hmut Hpmut Hpend Hch Hpm Hres HexIn Hshr Hraw Hpsh Hpsi
    iexact Hgoal

theorem InterpAbsNested.congr_loanMap {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ctx : NestedResCtx GF} {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {appliedTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {projShrHeld projMutHeld resHeld : IProp GF} {f_out : FracMap}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    (hL : ∀ ℓ, A.containsLoan ℓ = Bool.true → L' ℓ = L ℓ)
    (hq : ∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) :
    InterpAbsNested (GF := GF) γt M L S S_sym ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn ⊢
      InterpAbsNested γt M L' S S_sym ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn := by
  dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in ⟨%hnodup, %hcov⟩ Hshr Hraw Hpsh Hpsi Hpend_s Hch_s
    have Hshr' : shrTokBag (GF := GF) γt L' S q_req ls_in ⊢ shrTokBag γt L S q_req ls_in :=
      shrTokBag_congr_loanMap fun ℓ _ hsome =>
        hL ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (hq ℓ hsome))
    ihave Hshr0 := Hshr' $$ Hshr
    imod Hrel $$ %hp %ls_in %⟨hnodup, hcov⟩ Hshr0 Hraw Hpsh Hpsi Hpend_s Hch_s with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    have Hshrout' : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L' S f_out ls_out :=
      shrTokBag_congr_loanMap fun ℓ _ hsome =>
        (hL ℓ (regionAbs_containsLoan_of_containsBorrowShrRes (by rw [← hfout]; exact hsome))).symm
    iframe Hpso Hpend_so
    iapply Hshrout'; iexact Hshr_out
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen, %hnodup, %hcov⟩
      Hwp Hmut Hpmut Hpend Hch Hpm Hres HexIn Hshr Hraw Hpsh Hpsi
    have Hmut' :
        absMutLoanInputsNested (GF := GF) γt L' (regionAbsLoanMutTys A)
          (allIns.take A.numLoansMut) nestedIns ⊢
        absMutLoanInputsNested γt L (regionAbsLoanMutTys A)
          (allIns.take A.numLoansMut) nestedIns :=
      absMutLoanInputsNested_congr_loanMap fun p hp =>
        (hL p.1 (mem_regionAbsLoanMutTys_containsLoan hp)).symm
    have Hshr' : shrTokBag (GF := GF) γt L' S q_req ls_in ⊢ shrTokBag γt L S q_req ls_in :=
      shrTokBag_congr_loanMap fun ℓ _ hsome =>
        hL ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (hq ℓ hsome))
    ihave Hmut0 := Hmut' $$ Hmut
    ihave Hshr0 := Hshr' $$ Hshr
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %⟨hlen, hnodup, hcov⟩
      Hwp Hmut0 Hpmut Hpend Hch Hpm Hres HexIn Hshr0 Hraw Hpsh Hpsi with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, Hshr_out, Hpso, Hextra⟩
    imodintro
    iexists allOuts, ls_out
    isplitl []; · ipureintro; exact hout
    have Hout' :
        absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx A.projs (regionAbsBorrowMutTys A)
          ((allOuts.take A.allOutSlotData.length).take A.numBorrowsMut) ⊢
        absMutBorrowOutputsWithKPNested γt L' S_sym ctx A.projs (regionAbsBorrowMutTys A)
          ((allOuts.take A.allOutSlotData.length).take A.numBorrowsMut) :=
      absMutBorrowOutputsWithKPNested_congr_loanMap fun p hp =>
        hL p.1 (mem_regionAbsBorrowMutTys_containsLoan hp)
    have Hshrout' : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L' S f_out ls_out :=
      shrTokBag_congr_loanMap fun ℓ _ hsome =>
        (hL ℓ (regionAbs_containsLoan_of_containsBorrowShrRes (by rw [← hfout]; exact hsome))).symm
    iframe HΨ Hpout Hpend_out HresLoan Hrem Hpso Hextra
    isplitl [Hbm]; · iapply Hout'; iexact Hbm
    · iapply Hshrout'; iexact Hshr_out

theorem OwnAbsEntryNested.congr_loanMap {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    (hL : ∀ ℓ, A.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn ⊢
      OwnAbsEntryNested γt M L' S S_sym ρ ctx q_req f_out A extraOuts extraIn := by
  dsimp only [OwnAbsEntryNested]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hback, %hq, %hdisj, %hexIn⟩, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
  isplitl []
  · iapply (TriplesAddrAgree.transfer fun ℓ_s p ℓ hT =>
      ⟨ℓ_s, ℓ, hT, hL ℓ_s (NestedShrTriple.regionAbs_containsLoan hT).1,
        hL ℓ (NestedShrTriple.regionAbs_containsLoan hT).2, rfl⟩) $$ Hag
  iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []; · ipureintro; exact ⟨hback, hq, hdisj, hexIn⟩
  iframe Hraw Hpsh Hpmut Hres
  iapply (InterpAbsNested.congr_loanMap hL hq); iexact Hinter

theorem InterpAbsNested.congr_shrCtx {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx}
    {ctx : NestedResCtx GF} {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {appliedTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {projShrHeld projMutHeld resHeld : IProp GF} {f_out : FracMap}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    (hS : ∀ ℓ, A.containsLoan ℓ = Bool.true → S' ℓ = S ℓ)
    (hq : ∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) :
    InterpAbsNested (GF := GF) γt M L S S_sym ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn ⊢
      InterpAbsNested γt M L S' S_sym ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn := by
  dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in ⟨%hnodup, %hcov⟩ Hshr Hraw Hpsh Hpsi Hpend_s Hch_s
    have Hshr' : shrTokBag (GF := GF) γt L S' q_req ls_in ⊢ shrTokBag γt L S q_req ls_in :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome =>
        hS ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (hq ℓ hsome))
    ihave Hshr0 := Hshr' $$ Hshr
    imod Hrel $$ %hp %ls_in %⟨hnodup, hcov⟩ Hshr0 Hraw Hpsh Hpsi Hpend_s Hch_s with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    have Hshrout' : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L S' f_out ls_out :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome =>
        (hS ℓ (regionAbs_containsLoan_of_containsBorrowShrRes (by rw [← hfout]; exact hsome))).symm
    iframe Hpso Hpend_so
    iapply Hshrout'; iexact Hshr_out
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen, %hnodup, %hcov⟩
      Hwp Hmut Hpmut Hpend Hch Hpm Hres HexIn Hshr Hraw Hpsh Hpsi
    have Hshr' : shrTokBag (GF := GF) γt L S' q_req ls_in ⊢ shrTokBag γt L S q_req ls_in :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome =>
        hS ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (hq ℓ hsome))
    ihave Hshr0 := Hshr' $$ Hshr
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %⟨hlen, hnodup, hcov⟩
      Hwp Hmut Hpmut Hpend Hch Hpm Hres HexIn Hshr0 Hraw Hpsh Hpsi with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, Hshr_out, Hpso, Hextra⟩
    imodintro
    iexists allOuts, ls_out
    isplitl []; · ipureintro; exact hout
    have Hshrout' : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L S' f_out ls_out :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome =>
        (hS ℓ (regionAbs_containsLoan_of_containsBorrowShrRes (by rw [← hfout]; exact hsome))).symm
    iframe HΨ Hbm Hpout Hpend_out HresLoan Hrem Hpso Hextra
    iapply Hshrout'; iexact Hshr_out

theorem OwnAbsEntryNested.congr_shrCtx {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    (hS : ∀ ℓ, A.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn ⊢
      OwnAbsEntryNested γt M L S' S_sym ρ ctx q_req f_out A extraOuts extraIn := by
  dsimp only [OwnAbsEntryNested]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hback, %hq, %hdisj, %hexIn⟩, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
  isplitl []
  · iapply (TriplesAddrAgree.transfer fun ℓ_s p ℓ hT =>
      ⟨ℓ_s, ℓ, hT, rfl, rfl, hS ℓ_s (NestedShrTriple.regionAbs_containsLoan hT).1⟩) $$ Hag
  iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []; · ipureintro; exact ⟨hback, hq, hdisj, hexIn⟩
  iframe Hraw Hpsh Hpmut Hres
  iapply (InterpAbsNested.congr_shrCtx hS hq); iexact Hinter

theorem InterpAbsNested.congr_symCtx {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {ctx : NestedResCtx GF} {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {appliedTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {projShrHeld projMutHeld resHeld : IProp GF} {f_out : FracMap}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    (hsym : ∀ σ, A.containsProjsSym σ = Bool.true → S_sym' σ = S_sym σ) :
    InterpAbsNested (GF := GF) γt M L S S_sym ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn ⊢
      InterpAbsNested γt M L S S_sym' ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn := by
  have hmem_sym : ∀ p ∈ A.projs, p.isPending = Bool.false → S_sym' p.symId = S_sym p.symId :=
    fun p hp hnp => hsym p.symId (by
      simp only [LLBCSharp.RegionAbs.containsProjsSym, List.any_eq_true]
      refine ⟨p, hp, ?_⟩
      exact (LLBCSharp.AbsProj.containsSym_iff_symId_of_not_pending hnp).mpr rfl)
  dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend_s Hch_s
    have Hpsi' : absProjShrInputs (GF := GF) γt S_sym' A.projs ⊢ absProjShrInputs γt S_sym A.projs :=
      absProjShrInputs_congr_symCtx fun σ τ R hm => (hmem_sym (.projLoans σ τ R) hm rfl).symm
    ihave Hpsi0 := Hpsi' $$ Hpsi
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi0 Hpend_s Hch_s with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    iframe Hshr_out Hpend_so
    iapply (absProjShrOutputs_congr_symCtx fun σ τ R hm =>
      hmem_sym (.projBorrows σ τ R) hm rfl) $$ Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in %hpre
      Hwp Hmut Hpmut Hpend Hch Hpm Hres HexIn Hshr Hraw Hpsh Hpsi
    have Hpmut' :
        absProjMutInputs (GF := GF) γt S_sym' A.projs
          ((allIns.drop A.numLoansMut).take A.projLoansData.length) ⊢
        absProjMutInputs γt S_sym A.projs
          ((allIns.drop A.numLoansMut).take A.projLoansData.length) :=
      absProjMutInputs_congr_symCtx fun σ τ R hm _ => (hmem_sym (.projLoans σ τ R) hm rfl).symm
    have Hpsi' : absProjShrInputs (GF := GF) γt S_sym' A.projs ⊢ absProjShrInputs γt S_sym A.projs :=
      absProjShrInputs_congr_symCtx fun σ τ R hm => (hmem_sym (.projLoans σ τ R) hm rfl).symm
    ihave Hpmut0 := Hpmut' $$ Hpmut
    ihave Hpsi0 := Hpsi' $$ Hpsi
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %hpre
      Hwp Hmut Hpmut0 Hpend Hch Hpm Hres HexIn Hshr Hraw Hpsh Hpsi0 with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, Hshr_out, Hpso, Hextra⟩
    imodintro
    iexists allOuts, ls_out
    isplitl []; · ipureintro; exact hout
    iframe HΨ Hpend_out HresLoan Hrem Hshr_out Hextra
    isplitl [Hbm]
    · iapply (absMutBorrowOutputsWithKPNested_congr_symCtx fun ℓ σ_old τ_kp hm =>
        hmem_sym (.keyPres ℓ σ_old τ_kp) hm rfl) $$ Hbm
    isplitl [Hpout]
    · iapply (absProjMutOutputs_congr_symCtx fun σ τ R hm _ =>
        hmem_sym (.projBorrows σ τ R) hm rfl) $$ Hpout
    · iapply (absProjShrOutputs_congr_symCtx fun σ τ R hm =>
        hmem_sym (.projBorrows σ τ R) hm rfl) $$ Hpso

theorem OwnAbsEntryNested.congr_symCtx {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    (hsym : ∀ σ, A.containsProjsSym σ = Bool.true → S_sym' σ = S_sym σ) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn ⊢
      OwnAbsEntryNested γt M L S S_sym' ρ ctx q_req f_out A extraOuts extraIn := by
  dsimp only [OwnAbsEntryNested]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    %hmeta, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []; · ipureintro; exact hmeta
  iframe Hraw Hpsh Hpmut Hres
  iapply (InterpAbsNested.congr_symCtx hsym); iexact Hinter

theorem OwnAbsEntryNested.congr_env {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    (hback : ρ'.getBack A.absId = ρ.getBack A.absId) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ' ctx q_req f_out A extraOuts extraIn := by
  dsimp only [OwnAbsEntryNested]
  rw [hback]

theorem OwnAbsListNested.congr_env {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    (hback : ∀ A ∈ abs, ρ'.getBack A.absId = ρ.getBack A.absId) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInOf ⊢
      OwnAbsListNested γt M L S S_sym ρ' ctx fracsReq fracsOut abs extraOutsOf extraInOf := by
  dsimp only [OwnAbsListNested]
  exact BI.BigSepL.bigSepL_mono fun {_ A} hk =>
    OwnAbsEntryNested.congr_env (hback A (List.mem_of_getElem? hk))

theorem OwnAbsListNested.congr_loanMap {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    (hL : ∀ A ∈ abs, ∀ ℓ, A.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInOf ⊢
      OwnAbsListNested γt M L' S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInOf := by
  dsimp only [OwnAbsListNested]
  exact BI.BigSepL.bigSepL_mono fun {_ A} hk =>
    OwnAbsEntryNested.congr_loanMap (hL A (List.mem_of_getElem? hk))

theorem OwnAbsListNested.congr_shrCtx {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    (hS : ∀ A ∈ abs, ∀ ℓ, A.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInOf ⊢
      OwnAbsListNested γt M L S' S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInOf := by
  dsimp only [OwnAbsListNested]
  exact BI.BigSepL.bigSepL_mono fun {_ A} hk =>
    OwnAbsEntryNested.congr_shrCtx (hS A (List.mem_of_getElem? hk))

theorem OwnAbsListNested.congr_symCtx {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    (hsym : ∀ A ∈ abs, ∀ σ, A.containsProjsSym σ = Bool.true → S_sym' σ = S_sym σ) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInOf ⊢
      OwnAbsListNested γt M L S S_sym' ρ ctx fracsReq fracsOut abs extraOutsOf extraInOf := by
  dsimp only [OwnAbsListNested]
  exact BI.BigSepL.bigSepL_mono fun {_ A} hk =>
    OwnAbsEntryNested.congr_symCtx (hsym A (List.mem_of_getElem? hk))

theorem RegionAbs.removeWaitsOn_of_not_mem {A : RegionAbs} {aid : AbsId}
    (hnot : aid ∉ A.waitsOn) : A.removeWaitsOn aid = A := by
  dsimp only [LLBCSharp.RegionAbs.removeWaitsOn]
  have hfilt : A.waitsOn.filter (fun id => id != aid) = A.waitsOn := by
    rw [List.filter_eq_self]
    intro id hid
    exact bne_iff_ne.mpr (fun h => hnot (h ▸ hid))
  rw [hfilt]

/-- Generic `waitsOn`-transformation lemma for `OwnAbsEntryNested`, handling both
    `removeWaitsOn` (`partialApplyChildOut`) and `rewriteWaitsOn`, while updating `extraIn`. -/
theorem OwnAbsEntryNested.transform_waitsOn {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A A_new : RegionAbs}
    {extraOuts extraIn extraIn_new : List (AbsId × (List DataVal → IProp GF))}
    (appliedExtra : List ((LLBCSharp.SlotKey × DataTy) × DataVal))
    (R_extra : IProp GF)
    (hmeta_eq : A_new.absId = A.absId ∧ A_new.vals = A.vals ∧ A_new.projs = A.projs)
    (hwaits_sub : ∀ aid ∈ A_new.waitsOn, aid ∈ A.waitsOn)
    (happliedExtra : ∀ e ∈ appliedExtra, ∀ aid ∈ A_new.waitsOn, ∀ i,
      e.1.1 ≠ LLBCSharp.SlotKey.childOut aid i)
    (hexIn_sub : ∀ p ∈ extraIn_new, p.1 ∈ A_new.waitsOn)
    (hback_rel : ∀ v_back, ρ.getBack A.absId = some v_back →
      ∃ back_new, ρ'.getBack A.absId = some back_new ∧
        (absChildOutShrInputs ctx A_new.waitsOn ⊢ absChildOutShrInputs ctx A.waitsOn) ∧
        (∀ remIns, remIns.length = (A_new.allInSlotData ctx.childTys).length →
          ∀ appliedTable,
          (∀ e ∈ appliedTable, ∀ aid ∈ A.waitsOn, ∀ i, e.1.1 ≠ LLBCSharp.SlotKey.childOut aid i) →
          (absChildOutInputs ctx A_new.waitsOn
              (remIns.drop (A_new.numInSlots + A_new.pendingProjLoansData.length)) ∗
            R_extra ∗
            extraInsEval ctx extraIn_new
              ((appliedTable ++ appliedExtra) ++ (A_new.allInSlotData ctx.childTys).zip remIns)) ⊢
            ∃ origIns,
              ⌜origIns.length = (A.allInSlotData ctx.childTys).length ∧
               origIns.take A.numLoansMut = remIns.take A_new.numLoansMut ∧
               (origIns.drop A.numLoansMut).take A.projLoansData.length =
                 (remIns.drop A_new.numLoansMut).take A_new.projLoansData.length ∧
               (origIns.drop A.numInSlots).take A.pendingProjLoansData.length =
                 (remIns.drop A_new.numInSlots).take A_new.pendingProjLoansData.length ∧
               (∀ ℓ τ R k, .pendingProjBorrows ℓ τ R ∈ A.projs →
                 ctx.loanChildSlot? ℓ = some k →
                 lookupSlotDataVal
                   ((appliedTable ++ appliedExtra) ++ (A_new.allInSlotData ctx.childTys).zip remIns)
                   (k, eraseTyData τ) =
                 lookupSlotDataVal
                   (appliedTable ++ (A.allInSlotData ctx.childTys).zip origIns)
                   (k, eraseTyData τ)) ∧
               (∀ Φ_panic Ψ, LeanDev.ITree.Iris.wpMWith (E := Eff) (GF := GF) M Φ_panic (back_new remIns) Ψ ⊢
                 LeanDev.ITree.Iris.wpMWith (E := Eff) (GF := GF) M Φ_panic (v_back origIns) Ψ)⌝ ∗
              absChildOutInputs ctx A.waitsOn
                (origIns.drop (A.numInSlots + A.pendingProjLoansData.length)) ∗
              extraInsEval ctx extraIn
                (appliedTable ++ (A.allInSlotData ctx.childTys).zip origIns))) :
    R_extra -∗
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn -∗
    OwnAbsEntryNested γt M L S S_sym ρ' ctx q_req f_out A_new extraOuts extraIn_new := by
  rcases hmeta_eq with ⟨hid, hvals, hprojs⟩
  have hrlm : regionAbsLoanMutTys A_new = regionAbsLoanMutTys A := by
    simp [regionAbsLoanMutTys, hvals]
  have hrbm : regionAbsBorrowMutTys A_new = regionAbsBorrowMutTys A := by
    simp [regionAbsBorrowMutTys, hvals]
  have hnlm : A_new.numLoansMut = A.numLoansMut := by
    rw [← regionAbsLoanMutTys_length A_new, hrlm, regionAbsLoanMutTys_length A]
  have hnbm : A_new.numBorrowsMut = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length A_new, hrbm, regionAbsBorrowMutTys_length A]
  have hnin : A_new.numInSlots = A.numInSlots := by
    simp [RegionAbs.numInSlots_eq, hnlm, hprojs]
  have hnout : A_new.numOutSlots = A.numOutSlots := by
    simp [RegionAbs.numOutSlots_eq, hnbm, hprojs]
  have hpj_l : A_new.projLoansData = A.projLoansData := by
    simp [LLBCSharp.RegionAbs.projLoansData, hprojs]
  have hppj_l : A_new.pendingProjLoansData = A.pendingProjLoansData := by
    simp [LLBCSharp.RegionAbs.pendingProjLoansData, hprojs]
  have haos : A_new.allOutSlotData = A.allOutSlotData := by
    simp [LLBCSharp.RegionAbs.allOutSlotData, LLBCSharp.RegionAbs.outSlotData,
      LLBCSharp.RegionAbs.borrowsMutData, LLBCSharp.RegionAbs.projBorrowsData,
      LLBCSharp.RegionAbs.pendingProjBorrowsData, hvals, hprojs]
  have hcb : ∀ ℓ, A_new.containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ := by
    intro ℓ; simp [LLBCSharp.RegionAbs.containsBorrowShrRes, hvals]
  have hcl : ∀ ℓ, A_new.containsLoanShr ℓ = A.containsLoanShr ℓ := by
    intro ℓ; simp [LLBCSharp.RegionAbs.containsLoanShr, hvals]
  dsimp only [OwnAbsEntryNested]
  iintro HR ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hback, %hqreq, %hdisj, _hexIn⟩, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
  obtain ⟨back_new, hback_new, hshr_ch, hfull_ch⟩ := hback_rel v_back hback
  isplitl []
  · simp only [hvals]; iexact Hag
  iexists back_new, rawHeld, (appliedTable ++ appliedExtra), projShrHeld, projMutHeld,
    iprop(resHeld ∗ R_extra)
  isplitl []
  · ipureintro
    refine ⟨by rw [hid]; exact hback_new, fun ℓ h => ?_, fun e he aid haid i => ?_, hexIn_sub⟩
    · rw [hcl]; exact hqreq ℓ h
    · rcases List.mem_append.mp he with he₀ | he₁
      · exact hdisj e he₀ aid (hwaits_sub aid haid) i
      · exact happliedExtra e he₁ aid haid i
  iframe Hraw Hpsh Hpmut
  isplitl [Hres HR]; · iframe Hres HR
  irevert Hinter
  dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; intro ℓ; rw [hcb, hfout]
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend_s Hch_s
    irevert Hpsi Hpend_s; rw [hprojs]; iintro Hpsi Hpend_s
    ihave Hch0 := hshr_ch $$ Hch_s
    ihave Hgoal := Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend_s Hch0
    iexact Hgoal
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %remIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_rem, %hnd, %hcov⟩
      Hwp Hmut Hpmut Hpend Hch Hpm ⟨Hres, HR_in⟩ HexIn Hshr Hraw Hpsh Hpsi
    ihave ⟨%origIns, ⟨%hlen_orig, %htk_lm, %htk_pl, %htk_ppl, %hlk_eq, %hwp_le⟩, Hch_orig, HexIn_orig⟩ :=
      hfull_ch remIns hlen_rem appliedTable hdisj $$ [Hch HR_in HexIn]
    · iframe Hch HR_in HexIn
    ihave Hwp_orig := hwp_le Φ_panic Ψ $$ Hwp
    irevert Hmut Hpmut Hpend Hpsi
    rw [hrlm, ← htk_lm, hprojs, ← htk_pl, ← htk_ppl]
    iintro Hmut Hpmut Hpend Hpsi
    imod Hfun $$ %origIns %nestedIns %Φ_panic %Ψ %ls_in %⟨hlen_orig, hnd, hcov⟩
      Hwp_orig Hmut Hpmut Hpend Hch_orig Hpm Hres HexIn_orig Hshr Hraw Hpsh Hpsi with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, Hshr_out, Hpso, Hextra⟩
    imodintro
    iexists allOuts, ls_out
    isplitl []
    · ipureintro; rw [haos, hid]; exact hout
    simp only [haos, hnbm, hrbm, hnout, htk_lm, hid]
    iframe HΨ Hbm Hpout HresLoan Hrem Hshr_out Hpso Hextra
    rw [absPendingProjOutputs_congr_inTable (t₀ := appliedTable ++ (A.allInSlotData ctx.childTys).zip origIns)
      (t₁ := (appliedTable ++ appliedExtra) ++ (A_new.allInSlotData ctx.childTys).zip remIns) hlk_eq]
    iexact Hpend_out

theorem OwnAbsEntryNested.removeWaitsOn_of_not_mem {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs} {aid : AbsId}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    (hnot : aid ∉ A.waitsOn) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out (A.removeWaitsOn aid) extraOuts extraIn := by
  rw [RegionAbs.removeWaitsOn_of_not_mem hnot]

/-- Append a tagged extra output residual `(targetId, P)` to an `OwnAbsEntryNested`
    by parking its generating resource `R_in` into `resHeld`. -/
theorem OwnAbsEntryNested.append_extraOut {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    (R_in : IProp GF) (extra : AbsId × (List DataVal → IProp GF))
    (hgen : ∀ childVals, R_in ⊢ extra.2 childVals) :
    R_in -∗
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn -∗
    OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A (extraOuts ++ [extra]) extraIn := by
  dsimp only [OwnAbsEntryNested]
  iintro HR ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    %hmeta, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, iprop(resHeld ∗ R_in)
  isplitl []; · ipureintro; exact hmeta
  iframe Hraw Hpsh Hpmut
  isplitl [Hres HR]; · iframe Hres HR
  irevert Hinter
  dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · iapply BI.and_elim_l; iexact Hboth
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in %hpre
      Hwp Hmut Hpmut Hpend Hch Hpm ⟨Hres, HR_in⟩ HexIn Hshr Hraw Hpsh Hpsi
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %hpre
      Hwp Hmut Hpmut Hpend Hch Hpm Hres HexIn Hshr Hraw Hpsh Hpsi with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, Hshr_out, Hpso, Hextra⟩
    imodintro
    iexists allOuts, ls_out
    isplitl []; · ipureintro; exact hout
    iframe HΨ Hbm Hpout Hpend_out HresLoan Hrem Hshr_out Hpso
    iapply (extraOutsEval_append extraOuts [extra] (allOuts.drop A.allOutSlotData.length)).mpr
    isplitl [Hextra]; · iexact Hextra
    · dsimp only [extraOutsEval, List.foldr_cons, List.foldr_nil]
      isplitr []; · iapply hgen; iexact HR_in
      · ipureintro; trivial

/-- Append a waiting `extraIn` consumer premise `(childId, P)` to an `OwnAbsEntryNested`
    given `childId ∈ A.waitsOn`, updating `A`'s full conjunct via `k_post`. -/
theorem OwnAbsEntryNested.append_extraIn {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    (extra : AbsId × (List DataVal → IProp GF))
    (hmem : extra.1 ∈ A.waitsOn) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A extraOuts (extraIn ++ [extra]) := by
  dsimp only [OwnAbsEntryNested]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hback, %hqreq, %hdisj, %hexIn⟩, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []
  · ipureintro
    refine ⟨hback, hqreq, hdisj, fun p hp => ?_⟩
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact hexIn p hp₀
    · rcases List.mem_singleton.mp hp₁ with rfl; exact hmem
  iframe Hraw Hpsh Hpmut Hres
  irevert Hinter
  dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · iapply BI.and_elim_l; iexact Hboth
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in %hpre
      Hwp Hmut Hpmut Hpend Hch Hpm Hres HexIn Hshr Hraw Hpsh Hpsi
    icases (extraInsEval_append ctx extraIn [extra]
      (appliedTable ++ (A.allInSlotData ctx.childTys).zip allIns)).mp $$ HexIn with
      ⟨HexIn₀, _⟩
    ihave Hgoal := Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %hpre
      Hwp Hmut Hpmut Hpend Hch Hpm Hres HexIn₀ Hshr Hraw Hpsh Hpsi
    iexact Hgoal

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem extraOutsEval_remapTarget (f : AbsId → AbsId)
    (extraOuts : List (AbsId × (List DataVal → IProp GF))) (childVals : List DataVal) :
    extraOutsEval (GF := GF) (extraOuts.map fun p => (f p.1, p.2)) childVals =
      extraOutsEval extraOuts childVals := by
  induction extraOuts with
  | nil => rfl
  | cons p ps ih =>
    dsimp only [List.map_cons, extraOutsEval, List.foldr_cons]
    change iprop(p.2 childVals ∗ extraOutsEval (ps.map fun p => (f p.1, p.2)) childVals) = _
    rw [ih]
    rfl

/-- Remapping `consId` targets in `extraOuts` preserves `OwnAbsEntryNested` definitionally. -/
theorem OwnAbsEntryNested.remapExtraOutTarget {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))} (f : AbsId → AbsId) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A
        (extraOuts.map fun p => (f p.1, p.2)) extraIn := by
  have heq : (fun allOuts : List DataVal =>
      extraOutsEval (GF := GF) (extraOuts.map fun p => (f p.1, p.2))
        (allOuts.drop A.allOutSlotData.length)) =
      (fun allOuts : List DataVal =>
        extraOutsEval (GF := GF) extraOuts (allOuts.drop A.allOutSlotData.length)) :=
    funext fun allOuts => extraOutsEval_remapTarget f extraOuts _
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    %hmeta, Hraw, Hpsh, Hpmut, Hres, %hfout, Hboth⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []; · ipureintro; exact hmeta
  iframe Hraw Hpsh Hpmut Hres
  isplitl []; · ipureintro; exact hfout
  isplit
  · iapply BI.and_elim_l; iexact Hboth
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in %hpre
      Hwp Hmut Hpmut Hpend Hch Hpm Hres HexIn Hshr Hraw Hpsh Hpsi
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %hpre
      Hwp Hmut Hpmut Hpend Hch Hpm Hres HexIn Hshr Hraw Hpsh Hpsi with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, Hshr_out, Hpso, Hextra⟩
    imodintro
    iexists allOuts, ls_out
    isplitl []; · ipureintro; exact hout
    iframe HΨ Hbm Hpout Hpend_out HresLoan Hrem Hshr_out Hpso
    rw [extraOutsEval_remapTarget]; iexact Hextra

/-- Remapping `consId` targets across `OwnAbsListNested` preserves all entries. -/
theorem OwnAbsListNested.remapExtraOutTarget {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    (f : AbsId → AbsId) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInOf ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs
        (fun aid => (extraOutsOf aid).map fun p => (f p.1, p.2)) extraInOf := by
  dsimp only [OwnAbsListNested]
  exact BI.BigSepL.bigSepL_mono fun _ => OwnAbsEntryNested.remapExtraOutTarget f

end NestedAbsModel

end LeanDev.LLBCSharp.IrisWP
