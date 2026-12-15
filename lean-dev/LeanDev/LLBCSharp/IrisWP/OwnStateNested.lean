import LeanDev.LLBCSharp.IrisWP.OwnState
import LeanDev.LLBCSharp.IrisWP.OwnStateShrSpineBase
import LeanDev.LLBCSharp.StateWF.StaticWFBase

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
    `consumers`, `edgeChildTys`, `remAbs`, `remAbsShr`, and `loanChildSlot?` bridge per-edge
    child residual outputs (`childOut prodId consId`) to waiting parents and pending-borrow consumers. -/
structure NestedResCtx (GF : BundledGFunctors) where
  resBor         : LLBCSharp.Loan → LLBC.Val → ShrList → IProp GF := fun _ _ _ => iprop(emp)
  resLoan        : LLBCSharp.Loan → LLBC.Val → ShrList → DataVal → IProp GF := fun _ _ _ _ => iprop(emp)
  consumers      : AbsId → List AbsId := fun _ => []
  edgeChildTys   : AbsId → AbsId → List DataTy := fun _ _ => []
  remAbs         : AbsId → AbsId → List DataVal → IProp GF := fun _ _ _ => iprop(emp)
  remAbsShr      : AbsId → AbsId → IProp GF := fun _ _ => iprop(emp)
  loanChildSlot? : LLBCSharp.Loan → Option LLBCSharp.SlotKey := fun _ => none

instance {GF : BundledGFunctors} : Inhabited (NestedResCtx GF) := ⟨{}⟩

/-- Total list of outgoing child residual types from producer `pid`, ordered along
    `ctx.consumers pid`. -/
def NestedResCtx.childTys {GF : BundledGFunctors} (ctx : NestedResCtx GF) (pid : AbsId) :
    List DataTy :=
  (ctx.consumers pid).flatMap (ctx.edgeChildTys pid)

/-- Universal state-independent well-formedness of `NestedResCtx GF` preserved across all
    Stage 1b operational, reorganization, and state-relation rules:
    1. every redirected `loanChildSlot?` points to a `.childOut p c i` residual slot;
    2. `resLoan` is independent of the symbolic `DataVal` payload (`hv`);
    3. `resLoan` is duplicable (`resLoan ℓ v shr hv ⊢ resLoan ℓ v shr hv ∗ resLoan ℓ v shr hv`);
    4. `resBor` is duplicable (`resBor ℓ v shr ⊢ resBor ℓ v shr ∗ resBor ℓ v shr`). -/
structure UniversalNestedCtxWF {GF : BundledGFunctors} (ctx : NestedResCtx GF) : Prop where
  loanChildSlot_isChildOut :
    ∀ ℓ k, ctx.loanChildSlot? ℓ = some k → ∃ p c i, k = LLBCSharp.SlotKey.childOut p c i
  hresLoan_indep :
    ∀ ℓ v shr hv₁ hv₂, ctx.resLoan ℓ v shr hv₁ ⊢ ctx.resLoan ℓ v shr hv₂
  hresLoan_dup :
    ∀ ℓ v shr hv, ctx.resLoan ℓ v shr hv ⊢ ctx.resLoan ℓ v shr hv ∗ ctx.resLoan ℓ v shr hv
  hresBor_dup :
    ∀ ℓ v shr, ctx.resBor ℓ v shr ⊢ ctx.resBor ℓ v shr ∗ ctx.resBor ℓ v shr

theorem UniversalNestedCtxWF.empty {GF : BundledGFunctors} :
    UniversalNestedCtxWF ({} : NestedResCtx GF) where
  loanChildSlot_isChildOut := fun _ _ h => by cases h
  hresLoan_indep := fun _ _ _ _ _ => .rfl
  hresLoan_dup := fun _ _ _ _ => BI.emp_sep.mpr
  hresBor_dup := fun _ _ _ => BI.emp_sep.mpr

def NestedResCtx.withEdges {GF : BundledGFunctors} (ctx : NestedResCtx GF)
    (consumers' : AbsId → List AbsId)
    (edgeChildTys' : AbsId → AbsId → List DataTy)
    (remAbs' : AbsId → AbsId → List DataVal → IProp GF)
    (remAbsShr' : AbsId → AbsId → IProp GF) : NestedResCtx GF :=
  { ctx with
    consumers := consumers'
    edgeChildTys := edgeChildTys'
    remAbs := remAbs'
    remAbsShr := remAbsShr' }

theorem UniversalNestedCtxWF.with_edges {GF : BundledGFunctors}
    {ctx : NestedResCtx GF} (h : UniversalNestedCtxWF ctx)
    (consumers' : AbsId → List AbsId)
    (edgeChildTys' : AbsId → AbsId → List DataTy)
    (remAbs' : AbsId → AbsId → List DataVal → IProp GF)
    (remAbsShr' : AbsId → AbsId → IProp GF) :
    UniversalNestedCtxWF (ctx.withEdges consumers' edgeChildTys' remAbs' remAbsShr') where
  loanChildSlot_isChildOut := h.loanChildSlot_isChildOut
  hresLoan_indep := h.hresLoan_indep
  hresLoan_dup := h.hresLoan_dup
  hresBor_dup := h.hresBor_dup

theorem UniversalNestedCtxWF.with_remAbs {GF : BundledGFunctors}
    {ctx : NestedResCtx GF} (h : UniversalNestedCtxWF ctx)
    (remAbs' : AbsId → AbsId → List DataVal → IProp GF)
    (remAbsShr' : AbsId → AbsId → IProp GF) :
    UniversalNestedCtxWF { ctx with remAbs := remAbs', remAbsShr := remAbsShr' } where
  loanChildSlot_isChildOut := h.loanChildSlot_isChildOut
  hresLoan_indep := h.hresLoan_indep
  hresLoan_dup := h.hresLoan_dup
  hresBor_dup := h.hresBor_dup

/-- Swap loan identifiers `ℓ_new ↔ ℓ_old` in a `NestedResCtx` (`resBor`, `resLoan`, `loanChildSlot?`),
    keeping `consumers`, `edgeChildTys`, `remAbs`, and `remAbsShr` unchanged. -/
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
  hresLoan_dup := fun _ v shr hv => h.hresLoan_dup _ v shr hv
  hresBor_dup := fun _ v shr => h.hresBor_dup _ v shr

section NestedAbsModel

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-- Whether `(ℓ, τ)` is a nested mutable slot (`τ.hasBorrows && τ.nestedMutShapeOk`). -/
def isNestedMutSlot (τ : LLBCSharp.Ty) : Bool :=
  τ.hasBorrows && τ.nestedMutShapeOk

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
@[simp] theorem isNestedMutSlot_of_flatMut {τ : LLBCSharp.Ty}
    (hb : τ.hasBorrows = Bool.true) (hf : τ.flatMut = Bool.true) :
    isNestedMutSlot τ = Bool.true := by
  simp [isNestedMutSlot, hb, LLBCSharp.Ty.flatMut_imp_nestedMutShapeOk hf]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem isNestedMutSlot_eq_of_flatMut {τ : LLBCSharp.Ty}
    (hf : τ.flatMut = Bool.true) :
    isNestedMutSlot τ = τ.hasBorrows := by
  simp [isNestedMutSlot, LLBCSharp.Ty.flatMut_imp_nestedMutShapeOk hf]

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
    `outVals.take A.numBorrowsMut`, extending `absMutBorrowOutputs` with the
    nested case (`τ.hasBorrows && τ.flatMut`) producing `ctx.resBor ℓ v_new shr_new`. -/
def absMutBorrowOutputsNested (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan)
    (ctx : NestedResCtx GF) :
    List (LLBCSharp.Loan × LLBCSharp.Ty) → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | (ℓ, τ) :: rest, hv :: hvs =>
      if isNestedMutSlot τ then
        iprop((∃ (v_new : LLBC.Val) (shr_new : ShrList),
          (L ℓ ↦mut[γt] v_new) ∗
          symRawShrTokBag γt shr_new ∗
          ctx.resBor ℓ v_new shr_new ∗
          ⌜SymTyMatchesOwn τ v_new hv ∧
           SymShrTokMatch shr_new (symShrLeaves τ v_new hv)⌝) ∗
          absMutBorrowOutputsNested γt L ctx rest hvs)
      else
        iprop((∃ (v_out_llbc : LLBC.Val),
          (L ℓ ↦mut[γt] v_out_llbc) ∗
          ⌜OwnPlainValTy τ v_out_llbc hv⌝) ∗
          absMutBorrowOutputsNested γt L ctx rest hvs)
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
theorem absMutBorrowOutputsNested_eq_stage1a {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {ctx : NestedResCtx GF} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      (∀ p ∈ slots, isNestedMutSlot p.2 = Bool.false) →
      absMutBorrowOutputsNested (GF := GF) γt L ctx slots hvs =
        absMutBorrowOutputs γt L slots hvs
  | [], [], _ => rfl
  | [], _ :: _, _ | _ :: _, [], _ => rfl
  | (ℓ, τ) :: rest, hv :: hvs, h => by
    dsimp only [absMutBorrowOutputsNested, absMutBorrowOutputs]
    rw [h (ℓ, τ) List.mem_cons_self]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [absMutBorrowOutputsNested_eq_stage1a (fun p hp => h p (List.mem_cons_of_mem _ hp))]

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
theorem absMutBorrowOutputsNested_congr_loanMap {γt : LLBC.ThreadId}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {ctx : NestedResCtx GF} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      (∀ p ∈ slots, L' p.1 = L p.1) →
      absMutBorrowOutputsNested (GF := GF) γt L ctx slots hvs ⊢
        absMutBorrowOutputsNested γt L' ctx slots hvs
  | [], [], _ => .rfl
  | [], _ :: _, _ | _ :: _, [], _ => .rfl
  | (ℓ, τ) :: rest, hv :: hvs, h => by
    dsimp only [absMutBorrowOutputsNested]
    have hhd : L' ℓ = L ℓ := h (ℓ, τ) List.mem_cons_self
    have htl := absMutBorrowOutputsNested_congr_loanMap (γt := γt)
      (ctx := ctx) (slots := rest) (hvs := hvs)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))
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
  | .pendingProjBorrows _ _ _ :: ps, hvs =>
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
  | .pendingProjLoans _ _ _ :: ps, hvs =>
      absPendingProjOutputs γt M ctx inTable ps hvs
  | [], _ :: _ => iprop(False)

/-- Pending shared-only projector output shifts matching `.pendingProjBorrows` in `projs`. -/
def absPendingProjShrOutputs (γt : LLBC.ThreadId) (M : CoPset) (ctx : NestedResCtx GF) :
    List LLBCSharp.AbsProj → IProp GF
  | [] => iprop(emp)
  | .pendingProjBorrows ℓ τ R :: ps =>
      iprop(pendingProjBorrowShrAtom γt M ctx ℓ τ R ∗ absPendingProjShrOutputs γt M ctx ps)
  | _ :: ps => absPendingProjShrOutputs γt M ctx ps

/-- Separating conjunction of per-edge child residual `ctx.remAbs prodId consId childHVs` inputs
    matching `A.waitsOn` and `childOutHVs` sliced according to `ctx.edgeChildTys prodId consId`. -/
def absChildOutInputs (ctx : NestedResCtx GF) (consId : AbsId) :
    List AbsId → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | [], _ :: _ => iprop(False)
  | prodId :: prodIds, hvs =>
      let n := (ctx.edgeChildTys prodId consId).length
      if n ≤ hvs.length then
        iprop(ctx.remAbs prodId consId (hvs.take n) ∗
          absChildOutInputs ctx consId prodIds (hvs.drop n))
      else iprop(False)

/-- Pure-shared per-edge child residual inputs `ctx.remAbsShr prodId consId` across `A.waitsOn`. -/
def absChildOutShrInputs (ctx : NestedResCtx GF) (consId : AbsId) : List AbsId → IProp GF
  | [] => iprop(emp)
  | prodId :: prodIds =>
      iprop(ctx.remAbsShr prodId consId ∗ absChildOutShrInputs ctx consId prodIds)

/-- Separating conjunction of per-edge child residual `ctx.remAbs prodId consId childHVs` outputs
    matching `ctx.consumers prodId` and `childOuts` sliced according to `ctx.edgeChildTys prodId consId`. -/
def absChildOutOutputs (ctx : NestedResCtx GF) (prodId : AbsId) :
    List AbsId → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | [], _ :: _ => iprop(False)
  | consId :: consIds, cvs =>
      let n := (ctx.edgeChildTys prodId consId).length
      if n ≤ cvs.length then
        iprop(ctx.remAbs prodId consId (cvs.take n) ∗
          absChildOutOutputs ctx prodId consIds (cvs.drop n))
      else iprop(False)

/-- Pure-shared per-edge child residual outputs `ctx.remAbsShr prodId consId` across `ctx.consumers prodId`. -/
def absChildOutShrOutputs (ctx : NestedResCtx GF) (prodId : AbsId) : List AbsId → IProp GF
  | [] => iprop(emp)
  | consId :: consIds =>
      iprop(ctx.remAbsShr prodId consId ∗ absChildOutShrOutputs ctx prodId consIds)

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
  | .pendingProjBorrows _ _ _ :: ps, h =>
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
  | .pendingProjBorrows _ _ _ :: ps, h =>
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
  | .pendingProjLoans _ _ _ :: ps, h =>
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
  | .pendingProjLoans _ _ _ :: ps, h =>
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
  | .pendingProjLoans _ _ _ :: ps, hvs, h =>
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
  | .pendingProjLoans _ _ _ :: ps, hvs =>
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
  | .pendingProjLoans _ _ _ :: ps, hvs =>
    absPendingProjOutputs_congr_ctx_of_indep hres (ps := ps) (hvs := hvs)

theorem RegionAbs.childOutSlotData_length (edgeChildTys : AbsId → AbsId → List DataTy)
    (A : RegionAbs) :
    (A.childOutSlotData edgeChildTys).length =
      (A.waitsOn.map fun pid => (edgeChildTys pid A.absId).length).sum := by
  dsimp only [LLBCSharp.RegionAbs.childOutSlotData]
  rw [List.length_flatMap]
  congr 1; apply List.map_congr_left; intro pid _
  simp [List.length_mapIdx]

/-! ## Section 3: `InterpAbsNested`, `OwnAbsEntryNested`, `OwnStateNested`, & Stage 1a Lifting -/

/-- Paired linear handoff obligation `(prodId → consId, pred, shrPred)` generated by
    `splitPendingMutBorrow` and discharged when `prodId` ends into `consId`. -/
structure HandoffEdge (GF : BundledGFunctors) where
  prodId : AbsId
  consId : AbsId
  pred : List DataVal → IProp GF
  shrPred : IProp GF := iprop(emp)

def edgesExtraOuts {GF : BundledGFunctors} (edges : List (HandoffEdge GF)) (aid : AbsId) :
    List (AbsId × (List DataVal → IProp GF)) :=
  (edges.filter (fun e => e.prodId == aid)).map fun e => (e.consId, e.pred)

def edgesExtraIns {GF : BundledGFunctors} (edges : List (HandoffEdge GF)) (aid : AbsId) :
    List (AbsId × (List DataVal → IProp GF)) :=
  (edges.filter (fun e => e.consId == aid)).map fun e => (e.prodId, e.pred)

def edgesExtraShrOuts {GF : BundledGFunctors} (edges : List (HandoffEdge GF)) (aid : AbsId) :
    List (AbsId × IProp GF) :=
  (edges.filter (fun e => e.prodId == aid)).map fun e => (e.consId, e.shrPred)

def edgesExtraShrIns {GF : BundledGFunctors} (edges : List (HandoffEdge GF)) (aid : AbsId) :
    List (AbsId × IProp GF) :=
  (edges.filter (fun e => e.consId == aid)).map fun e => (e.prodId, e.shrPred)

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
theorem edgesExtraShrOuts_nil (aid : AbsId) :
    edgesExtraShrOuts (GF := GF) [] aid = [] := rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem edgesExtraShrIns_nil (aid : AbsId) :
    edgesExtraShrIns (GF := GF) [] aid = [] := rfl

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
theorem edgesExtraShrIns_nil_of_waitsOn_nil {Ω : LLBCSharp.State} {edges : List (HandoffEdge GF)}
    (hwf : HandoffEdgesWF Ω edges) (hnd : (Ω.abs.map LLBCSharp.RegionAbs.absId).Nodup)
    {C : LLBCSharp.RegionAbs} (hC : C ∈ Ω.abs) (hwaits : C.waitsOn = []) :
    edgesExtraShrIns edges C.absId = [] := by
  dsimp only [edgesExtraShrIns]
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

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem edgesExtraShrOuts_append_singleton_prod (edges : List (HandoffEdge GF))
    (e : HandoffEdge GF) :
    edgesExtraShrOuts (GF := GF) (edges ++ [e]) e.prodId =
      edgesExtraShrOuts edges e.prodId ++ [(e.consId, e.shrPred)] := by
  simp [edgesExtraShrOuts, List.filter_append]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem edgesExtraShrOuts_append_singleton_ne_prod (edges : List (HandoffEdge GF))
    (e : HandoffEdge GF) {aid : AbsId} (hne : aid ≠ e.prodId) :
    edgesExtraShrOuts (GF := GF) (edges ++ [e]) aid = edgesExtraShrOuts edges aid := by
  simp [edgesExtraShrOuts, List.filter_append, beq_false_of_ne hne.symm]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem edgesExtraShrIns_append_singleton_cons (edges : List (HandoffEdge GF))
    (e : HandoffEdge GF) :
    edgesExtraShrIns (GF := GF) (edges ++ [e]) e.consId =
      edgesExtraShrIns edges e.consId ++ [(e.prodId, e.shrPred)] := by
  simp [edgesExtraShrIns, List.filter_append]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem edgesExtraShrIns_append_singleton_ne_cons (edges : List (HandoffEdge GF))
    (e : HandoffEdge GF) {aid : AbsId} (hne : aid ≠ e.consId) :
    edgesExtraShrIns (GF := GF) (edges ++ [e]) aid = edgesExtraShrIns edges aid := by
  simp [edgesExtraShrIns, List.filter_append, beq_false_of_ne hne.symm]

/-- Fold tagged extra shared handoff residuals. -/
def extraShrEval (extraShr : List (AbsId × IProp GF)) : IProp GF :=
  extraShr.foldr (fun p acc => iprop(p.2 ∗ acc)) iprop(emp)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem extraShrEval_nil :
    extraShrEval (GF := GF) [] = iprop(emp) := rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem extraShrEval_append (xs ys : List (AbsId × IProp GF)) :
    extraShrEval (GF := GF) (xs ++ ys) ⊣⊢
      extraShrEval xs ∗ extraShrEval ys := by
  induction xs with
  | nil => exact BI.emp_sep.symm
  | cons x xs ih =>
    dsimp only [extraShrEval, List.cons_append, List.foldr_cons]
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

/-- Slice of producer `prodId`'s `childVals` destined for consumer `consId`, walking
    `cs` and slicing by `(edgeChildTys prodId c).length`. -/
def edgeSliceAux (edgeChildTys : AbsId → AbsId → List DataTy)
    (prodId consId : AbsId) : List AbsId → List DataVal → List DataVal
  | [], _ => []
  | c :: cs, vs =>
      let n := (edgeChildTys prodId c).length
      if c == consId then vs.take n else edgeSliceAux edgeChildTys prodId consId cs (vs.drop n)

/-- Slice of `prodId`'s `childVals` for consumer `consId` in `ctx`. -/
def edgeSliceOf (ctx : NestedResCtx GF) (prodId consId : AbsId)
    (childVals : List DataVal) : List DataVal :=
  edgeSliceAux ctx.edgeChildTys prodId consId (ctx.consumers prodId) childVals

/-- Fold tagged extra output residuals evaluated at the consumer-specific slice of `childVals`. -/
def extraOutsEval (ctx : NestedResCtx GF) (prodId : AbsId)
    (extraOuts : List (AbsId × (List DataVal → IProp GF)))
    (childVals : List DataVal) : IProp GF :=
  extraOuts.foldr (fun p acc => iprop(p.2 (edgeSliceOf ctx prodId p.1 childVals) ∗ acc)) iprop(emp)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem extraOutsEval_append (ctx : NestedResCtx GF) (prodId : AbsId)
    (xs ys : List (AbsId × (List DataVal → IProp GF)))
    (childVals : List DataVal) :
    extraOutsEval (GF := GF) ctx prodId (xs ++ ys) childVals ⊣⊢
      extraOutsEval ctx prodId xs childVals ∗ extraOutsEval ctx prodId ys childVals := by
  induction xs with
  | nil => exact BI.emp_sep.symm
  | cons x xs ih =>
    dsimp only [extraOutsEval, List.cons_append, List.foldr_cons]
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

/-- Extract the `childVals` list for edge `(prodId → consId)` from an input slot table `inTable`. -/
def extractChildVals (edgeChildTys : AbsId → AbsId → List DataTy) (prodId consId : AbsId)
    (inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)) : List DataVal :=
  ((edgeChildTys prodId consId).mapIdx fun i t =>
    (LLBCSharp.SlotKey.childOut prodId consId i, t)).map
    (lookupSlotDataVal inTable)

/-- Evaluate waiting-parent `extraIn` predicates against `appliedTable ++ allIns`. -/
def extraInsEval (ctx : NestedResCtx GF) (consId : AbsId)
    (extraIn : List (AbsId × (List DataVal → IProp GF)))
    (inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)) : IProp GF :=
  extraIn.foldr (fun p acc => iprop(p.2 (extractChildVals ctx.edgeChildTys p.1 consId inTable) ∗ acc)) iprop(emp)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem extraInsEval_nil (ctx : NestedResCtx GF) (consId : AbsId)
    (inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)) :
    extraInsEval (GF := GF) ctx consId [] inTable = iprop(emp) := rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem extraInsEval_append (ctx : NestedResCtx GF) (consId : AbsId)
    (xs ys : List (AbsId × (List DataVal → IProp GF)))
    (inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)) :
    extraInsEval (GF := GF) ctx consId (xs ++ ys) inTable ⊣⊢
      extraInsEval ctx consId xs inTable ∗ extraInsEval ctx consId ys inTable := by
  induction xs with
  | nil => exact BI.emp_sep.symm
  | cons x xs ih =>
    dsimp only [extraInsEval, List.cons_append, List.foldr_cons]
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem extraInsEval_congr_ctx {c₀ c₁ : NestedResCtx GF} (consId : AbsId)
    {extraIn : List (AbsId × (List DataVal → IProp GF))}
    {inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    (hct : ∀ p ∈ extraIn, c₁.edgeChildTys p.1 consId = c₀.edgeChildTys p.1 consId) :
    extraInsEval (GF := GF) c₀ consId extraIn inTable =
      extraInsEval c₁ consId extraIn inTable := by
  induction extraIn with
  | nil => rfl
  | cons p ps ih =>
    dsimp only [extraInsEval, List.foldr_cons, extractChildVals]
    rw [hct p List.mem_cons_self]
    change iprop(_ ∗ extraInsEval c₀ consId ps inTable) = iprop(_ ∗ extraInsEval c₁ consId ps inTable)
    rw [ih fun q hq => hct q (List.mem_cons_of_mem _ hq)]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem extraInsEval_congr_table (ctx : NestedResCtx GF) (consId : AbsId)
    {extraIn : List (AbsId × (List DataVal → IProp GF))}
    {t₀ t₁ : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    (hlk : ∀ p ∈ extraIn,
      extractChildVals ctx.edgeChildTys p.1 consId t₀ =
        extractChildVals ctx.edgeChildTys p.1 consId t₁) :
    extraInsEval (GF := GF) ctx consId extraIn t₀ = extraInsEval ctx consId extraIn t₁ := by
  induction extraIn with
  | nil => rfl
  | cons p ps ih =>
    dsimp only [extraInsEval, List.foldr_cons]
    rw [hlk p List.mem_cons_self]
    change iprop(_ ∗ extraInsEval ctx consId ps t₀) = iprop(_ ∗ extraInsEval ctx consId ps t₁)
    rw [ih fun q hq => hlk q (List.mem_cons_of_mem _ hq)]

/-- Stage 1b semantic interpretation of region abstraction `A`, extending `InterpAbs` with
    nested loan/borrow slots, pending projectors, per-edge waiting `childOut` inputs/outputs,
    `appliedTable` (partially applied child inputs kept for `absPendingProjOutputs`), `resHeld`,
    tagged `extraOuts`/`extraIn` and `extraShrOuts`/`extraShrIn` linear handoff channels. -/
def InterpAbsNested (γt : LLBC.ThreadId) (M : CoPset)
    (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
    (ctx : NestedResCtx GF) (A : RegionAbs) (v_back : BackClosure Eff)
    (q_req : FracMap) (rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val))
    (appliedTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal))
    (projShrHeld projMutHeld resHeld : IProp GF) (f_out : FracMap)
    (extraOuts : List (AbsId × (List DataVal → IProp GF)) := [])
    (extraIn : List (AbsId × (List DataVal → IProp GF)) := [])
    (extraShrOuts : List (AbsId × IProp GF) := [])
    (extraShrIn : List (AbsId × IProp GF) := []) : IProp GF :=
  iprop(
    ⌜∀ ℓ, (f_out ℓ).isSome = A.containsTopBorrowShrRes ℓ⌝ ∗
    ((⌜LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true ∧ A.noPureShr = Bool.false⌝ -∗
      ∀ (ls_in : List LLBCSharp.Loan),
        ⌜ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
        shrTokBag γt L S q_req ls_in -∗
        rawShrTokBag γt rawHeld -∗
        projShrHeld -∗
        absProjShrInputs γt S_sym A.projs -∗
        absPendingProjShrInputs γt ctx A.projs -∗
        absChildOutShrInputs ctx A.absId A.waitsOn -∗
        extraShrEval extraShrIn ={M}=∗
          ∃ (ls_out : List LLBCSharp.Loan),
            ⌜ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            shrTokBag γt L S f_out ls_out ∗
            absProjShrOutputs γt S_sym A.projs ∗
            absPendingProjShrOutputs γt M ctx A.projs ∗
            absChildOutShrOutputs ctx A.absId (ctx.consumers A.absId) ∗
            extraShrEval extraShrOuts) ∧
     (∀ (allIns : List DataVal) (nestedIns : List (LLBC.Val × ShrList))
        (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : List DataVal → IProp GF)
        (ls_in : List LLBCSharp.Loan),
        ⌜allIns.length = (A.allInSlotData ctx.edgeChildTys).length ∧
          ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
        LeanDev.ITree.Iris.wpMWithFail (E := Eff) M Φ_fail (v_back allIns) Ψ -∗
        absMutLoanInputsNested γt L (regionAbsLoanMutTys A)
          (allIns.take A.numLoansMut) nestedIns -∗
        absProjMutInputs γt S_sym A.projs
          ((allIns.drop A.numLoansMut).take A.projLoansData.length) -∗
        absPendingProjInputs γt ctx A.projs
          ((allIns.drop A.numInSlots).take A.pendingProjLoansData.length) -∗
        absChildOutInputs ctx A.absId A.waitsOn
          (allIns.drop (A.numInSlots + A.pendingProjLoansData.length)) -∗
        absChildOutShrInputs ctx A.absId A.waitsOn -∗
        projMutHeld -∗
        resHeld -∗
        extraInsEval ctx A.absId extraIn (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip allIns) -∗
        extraShrEval extraShrIn -∗
        shrTokBag γt L S q_req ls_in -∗
        rawShrTokBag γt rawHeld -∗
        projShrHeld -∗
        absProjShrInputs γt S_sym A.projs ={M}=∗
          ∃ (allOuts : List DataVal) (ls_out : List LLBCSharp.Loan),
            ⌜allOuts.length = A.allOutSlotData.length + (ctx.childTys A.absId).length ∧
              ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            Ψ allOuts ∗
            absMutBorrowOutputsNested γt L ctx (regionAbsBorrowMutTys A)
              ((allOuts.take A.allOutSlotData.length).take A.numBorrowsMut) ∗
            absProjMutOutputs γt S_sym A.projs
              (((allOuts.take A.allOutSlotData.length).take A.numOutSlots).drop A.numBorrowsMut) ∗
            absPendingProjOutputs γt M ctx (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip allIns)
              A.projs ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) ∗
            absNestedLoanResiduals ctx (regionAbsLoanMutTys A)
              (allIns.take A.numLoansMut) nestedIns ∗
            absChildOutOutputs ctx A.absId (ctx.consumers A.absId) (allOuts.drop A.allOutSlotData.length) ∗
            absChildOutShrOutputs ctx A.absId (ctx.consumers A.absId) ∗
            shrTokBag γt L S f_out ls_out ∗
            absProjShrOutputs γt S_sym A.projs ∗
            extraOutsEval ctx A.absId extraOuts (allOuts.drop A.allOutSlotData.length) ∗
            extraShrEval extraShrOuts)))

/-- Alias for `LLBCSharp.Val.isStaticShrPayload` (unified in `Basic/Val.lean`). -/
abbrev Val.isStaticShrPayload : LLBCSharp.Val → Bool := LLBCSharp.Val.isStaticShrPayload

/-- Alias for `LLBCSharp.Val.isStaticAbsVal` (unified in `Basic/Val.lean`). -/
abbrev Val.isStaticAbsValExt : LLBCSharp.Val → Bool := LLBCSharp.Val.isStaticAbsVal

/-- Alias for `LLBCSharp.RegionAbs.staticWF` (unified in `Basic/State.lean`). -/
abbrev RegionAbs.staticWFExt (A : RegionAbs) : Bool := A.staticWF

/-- Alias for `LLBCSharp.State.StaticRegionsWF` (unified in `StateWF/StaticWFBase.lean`). -/
abbrev State.StaticRegionsWFExt (Ω : State) : Prop := Ω.StaticRegionsWF

theorem RegionAbs.staticWFExt_iff (A : RegionAbs) :
    A.staticWF = Bool.true ↔
      A.projs = [] ∧ A.waitsOn = [] ∧ A.edgeOutTys = [] ∧ A.noPureShr = Bool.false ∧
      ∀ v ∈ A.vals, v.isStaticAbsVal = Bool.true :=
  LLBCSharp.RegionAbs.staticWF_iff A

theorem RegionAbs.staticWF_imp_staticWFExt {A : RegionAbs}
    (h : A.staticWF = Bool.true) : RegionAbs.staticWFExt A = Bool.true := h

theorem State.StaticRegionsWFExt.staticWFExt_of_isStatic {Ω : State}
    (hwf : Ω.StaticRegionsWF) {A : RegionAbs} (hA : A ∈ Ω.abs)
    (hs : A.isStatic = Bool.true) : A.staticWF = Bool.true :=
  hwf.staticWF_of_isStatic hA hs

theorem State.StaticRegionsWFExt.not_contains_staticRegion_of_not_isStatic {Ω : State}
    (hwf : Ω.StaticRegionsWF) {A : RegionAbs} (hA : A ∈ Ω.abs)
    (hns : A.isStatic = Bool.false) :
    A.regions.contains LLBCSharp.staticRegion = Bool.false :=
  hwf.not_contains_staticRegion_of_not_isStatic hA hns

/-- Stage 1b ownership entry for an active region abstraction `A ∈ Ω.abs`, extending
    `OwnAbsEntry` with `ctx : NestedResCtx GF`, `appliedTable`, parked `resHeld`, and
    tagged `extraOuts`/`extraIn` and `extraShrOuts`/`extraShrIn` linear handoff channels. -/
def OwnAbsEntryNested (γt : LLBC.ThreadId) (M : CoPset)
    (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx) (ρ : SemEnv Eff)
    (ctx : NestedResCtx GF) (q_req f_out : FracMap) (A : RegionAbs)
    (extraOuts : List (AbsId × (List DataVal → IProp GF)) := [])
    (extraIn : List (AbsId × (List DataVal → IProp GF)) := [])
    (extraShrOuts : List (AbsId × IProp GF) := [])
    (extraShrIn : List (AbsId × IProp GF) := []) : IProp GF :=
  iprop(TriplesAddrAgree L S (NestedShrTriple A.vals) ∗
    if A.isStatic then
      ∃ (v_back : BackClosure Eff),
        ⌜ρ.getBack A.absId = some v_back ∧
         (∀ ℓ, q_req ℓ = none) ∧ (∀ ℓ, f_out ℓ = none) ∧
         A.staticWF = Bool.true ∧
         extraOuts = [] ∧ extraIn = [] ∧ extraShrOuts = [] ∧ extraShrIn = []⌝
    else
      ∃ (v_back : BackClosure Eff) (rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val))
        (appliedTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal))
        (projShrHeld projMutHeld resHeld : IProp GF),
      ⌜ρ.getBack A.absId = some v_back ∧
       (∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) ∧
       (∀ e ∈ appliedTable, ∀ aid ∈ A.waitsOn, ∀ i, e.1.1 ≠ LLBCSharp.SlotKey.childOut aid A.absId i) ∧
       (∀ p ∈ extraIn, p.1 ∈ A.waitsOn)⌝ ∗
      rawShrTokBag γt rawHeld ∗
      projShrHeld ∗
      projMutHeld ∗
      resHeld ∗
      InterpAbsNested γt M L S S_sym ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn)

/-- Stage 1b ownership over the list of active region abstractions `Ω.abs`. -/
def OwnAbsListNested (γt : LLBC.ThreadId) (M : CoPset)
    (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx) (ρ : SemEnv Eff)
    (ctx : NestedResCtx GF) (fracsReq fracsOut : AbsId → FracMap)
    (abs : List RegionAbs)
    (extraOutsOf : AbsId → List (AbsId × (List DataVal → IProp GF)) := fun _ => [])
    (extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF)) := fun _ => [])
    (extraShrOutsOf : AbsId → List (AbsId × IProp GF) := fun _ => [])
    (extraShrInOf : AbsId → List (AbsId × IProp GF) := fun _ => []) : IProp GF :=
  [∗list] A ∈ abs, OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
    (extraOutsOf A.absId) (extraInOf A.absId) (extraShrOutsOf A.absId) (extraShrInOf A.absId)

/-- Stage 1b full thread-local simulation invariant extending `OwnStateWith` with
    `OwnAbsListNested`, pending `HandoffEdge`s, guarding `hproj_some` by `p.isPending = Bool.false`,
    and per-edge DAG transpose coherence (`consumers`, `edgeChildTys`). -/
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
      (∀ P ∈ Ω.abs,
        (ctx.consumers P.absId).Nodup ∧
        (∀ cid, cid ∈ ctx.consumers P.absId ↔ ∃ C ∈ Ω.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
        (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
        ctx.consumers P.absId = P.consumers)) ∧
      HandoffEdgesWF Ω edges⌝ ∗
    ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v) ∗
    OwnAbsListNested γt M L S S_sym ρ ctx fracsAbsReq fracsAbsOut Ω.abs
      (edgesExtraOuts edges) (edgesExtraIns edges)
      (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ∗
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
    no pending projectors, no nested loan/borrow slots, empty `consumers`, and `resHeld`. -/
theorem InterpAbsNested.of_interpAbs {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ctx : NestedResCtx GF} {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrHeld projMutHeld resHeld : IProp GF} {f_out : FracMap}
    (hwaits : A.waitsOn = [])
    (hnop : ∀ p ∈ A.projs, p.isPending = Bool.false)
    (hnolm : ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hnobm : ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hcons : ctx.consumers A.absId = [])
    (hres : resHeld ⊢ iprop(emp)) :
    InterpAbs (GF := GF) γt M L S S_sym A v_back q_req rawHeld projShrHeld projMutHeld f_out ⊢
      InterpAbsNested γt M L S S_sym ctx A v_back q_req rawHeld []
        projShrHeld projMutHeld resHeld f_out := by
  have hchild : ctx.childTys A.absId = [] := by simp [NestedResCtx.childTys, hcons]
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
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ => rfl
  have hpb_nil : A.pendingProjBorrowsData = [] := by
    dsimp only [LLBCSharp.RegionAbs.pendingProjBorrowsData]
    rw [List.filterMap_eq_nil_iff]
    intro p hp
    cases p with
    | pendingProjBorrows _ _ _ =>
      have := hno_pb _ hp; simp [LLBCSharp.AbsProj.isPendingProjBorrows] at this
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ => rfl
  have hall_in_eq : A.allInSlotData ctx.edgeChildTys = A.inSlotData :=
    RegionAbs.allInSlotData_of_no_pending_no_waits ctx.edgeChildTys hpl_nil hwaits
  have hall_out_eq : A.allOutSlotData = A.outSlotData :=
    RegionAbs.allOutSlotData_of_no_pending hpb_nil
  dsimp only [InterpAbs, InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi _ _ _
    imod Hrel $$ %hp.1 %ls_in %hnd Hshr Hraw Hpsh Hpsi with ⟨%ls_out, %hls_out, Hshr_out, Hpso⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    iframe Hshr_out Hpso
    isplitl []
    · iapply (absPendingProjShrOutputs_emp_of_noPending hno_pb); ipureintro; trivial
    isplitl []
    · rw [hcons]; dsimp only [absChildOutShrOutputs]; ipureintro; trivial
    · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_fail %Ψ %ls_in ⟨%hlen_in, %hnd, %hcov⟩
      Hwp Hmut Hpmut Hpend_in Hchild_in _Hchild_shr Hpm Hres _HexIn _HexShrIn Hshr Hraw Hpsh Hpsi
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
    imod Hfun $$ %allIns %Φ_fail %Ψ %ls_in %⟨hlen_in', hnd, hcov⟩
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
    rw [absMutBorrowOutputsNested_eq_stage1a hnobm]
    iframe HΨ Hmut_out Hp_out Hshr_out Hpso_out
    isplitl []
    · iapply (absPendingProjOutputs_emp_of_noPending hno_pb); ipureintro; trivial
    isplitl []
    · rw [absNestedLoanResiduals_eq_emp (by rw [regionAbsLoanMutTys_length, hmut_len]) hnolm]
      ipureintro; trivial
    isplitl []
    · rw [hcons]; dsimp only [absChildOutOutputs]; ipureintro; trivial
    isplitl []
    · rw [hcons]; dsimp only [absChildOutShrOutputs]; ipureintro; trivial
    isplitl []
    · dsimp only [extraOutsEval, List.foldr_nil]; ipureintro; trivial
    · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial

/-- Introduce `OwnAbsEntryNested` for a `'static` region abstraction from `RegionAbs.staticWFExt`. -/
theorem OwnAbsEntryNested.of_staticExt {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {v_back : BackClosure Eff}
    (hs : A.isStatic = Bool.true)
    (hback : ρ.getBack A.absId = some v_back)
    (hq : ∀ ℓ, q_req ℓ = none)
    (hf : ∀ ℓ, f_out ℓ = none)
    (hwf : RegionAbs.staticWFExt A = Bool.true) :
    TriplesAddrAgree (GF := GF) L S (NestedShrTriple A.vals) ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A := by
  dsimp only [OwnAbsEntryNested]
  simp only [hs, ↓reduceIte]
  iintro Hag
  isplitl [Hag]; · iexact Hag
  iexists v_back
  ipureintro
  exact ⟨hback, hq, hf, hwf, trivial, trivial, trivial, trivial⟩

/-- Introduce `OwnAbsEntryNested` for a `'static` region abstraction (`A.isStatic = true`). -/
theorem OwnAbsEntryNested.of_static {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {v_back : BackClosure Eff}
    (hs : A.isStatic = Bool.true)
    (hback : ρ.getBack A.absId = some v_back)
    (hq : ∀ ℓ, q_req ℓ = none)
    (hf : ∀ ℓ, f_out ℓ = none)
    (hwf : A.staticWF = Bool.true) :
    TriplesAddrAgree (GF := GF) L S (NestedShrTriple A.vals) ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A :=
  OwnAbsEntryNested.of_staticExt hs hback hq hf (RegionAbs.staticWF_imp_staticWFExt hwf)

/-- Lift a Stage 1a `OwnAbsEntry` into `OwnAbsEntryNested` (for non-`'static` abstractions). -/
theorem OwnAbsEntryNested.of_ownAbsEntry {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    (hwaits : A.waitsOn = [])
    (hnop : ∀ p ∈ A.projs, p.isPending = Bool.false)
    (hnolm : ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hnobm : ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hcons : ctx.consumers A.absId = [])
    (hnotStatic : A.isStatic = Bool.false) :
    OwnAbsEntry (GF := GF) γt M L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A := by
  dsimp only [OwnAbsEntry, OwnAbsEntryNested]
  simp only [hnotStatic, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hag, %v_back, %rawHeld, %projShrHeld, %projMutHeld, %hmeta, Hraw, Hpsh, Hpmut, Hinterp⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, [], projShrHeld, projMutHeld, iprop(emp)
  isplitl []; · ipureintro; exact ⟨hmeta.1, hmeta.2, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  iframe Hraw Hpsh Hpmut
  isplitl []; · ipureintro; trivial
  iapply (InterpAbsNested.of_interpAbs hwaits hnop hnolm hnobm hcons .rfl)
  iexact Hinterp

/-- Lift a Stage 1a `OwnAbsList` into `OwnAbsListNested` (for non-`'static` abstractions). -/
theorem OwnAbsListNested.of_ownAbsList {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs}
    (hwaits : ∀ A ∈ abs, A.waitsOn = [])
    (hnop : ∀ A ∈ abs, ∀ p ∈ A.projs, p.isPending = Bool.false)
    (hnolm : ∀ A ∈ abs, ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hnobm : ∀ A ∈ abs, ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hcons : ∀ A ∈ abs, ctx.consumers A.absId = [])
    (hnotStatic : ∀ A ∈ abs, A.isStatic = Bool.false) :
    OwnAbsList (GF := GF) γt M L S S_sym ρ fracsReq fracsOut abs ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs := by
  dsimp only [OwnAbsList, OwnAbsListNested]
  iapply (BI.BigSepL.bigSepL_mono (l := abs) fun {k A} hk => by
    have hA : A ∈ abs := List.mem_of_getElem? hk
    exact OwnAbsEntryNested.of_ownAbsEntry (hwaits A hA) (hnop A hA) (hnolm A hA)
      (hnobm A hA) (hcons A hA) (hnotStatic A hA))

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

/-! ## Section 4: `InterpAbsNested` / `OwnAbsEntryNested` Congruence, Frame, & `waitsOn` Lemmas -/

theorem InterpAbsNested.congr_loanMap {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ctx : NestedResCtx GF} {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {appliedTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {projShrHeld projMutHeld resHeld : IProp GF} {f_out : FracMap}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hL : ∀ ℓ, A.containsLoan ℓ = Bool.true → L' ℓ = L ℓ)
    (hq : ∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) :
    InterpAbsNested (GF := GF) γt M L S S_sym ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn ⊢
      InterpAbsNested γt M L' S S_sym ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn := by
  dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in ⟨%hnodup, %hcov⟩ Hshr Hraw Hpsh Hpsi Hpend_s Hch_s HexShrIn
    have Hshr' : shrTokBag (GF := GF) γt L' S q_req ls_in ⊢ shrTokBag γt L S q_req ls_in :=
      shrTokBag_congr_loanMap fun ℓ _ hsome =>
        hL ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (hq ℓ hsome))
    ihave Hshr0 := Hshr' $$ Hshr
    imod Hrel $$ %hp %ls_in %⟨hnodup, hcov⟩ Hshr0 Hraw Hpsh Hpsi Hpend_s Hch_s HexShrIn with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_so, HexShrOut⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    have Hshrout' : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L' S f_out ls_out :=
      shrTokBag_congr_loanMap fun ℓ _ hsome =>
        (hL ℓ (regionAbs_containsLoan_of_containsTopBorrowShrRes (by rw [← hfout]; exact hsome))).symm
    iframe Hpso Hpend_so Hch_so HexShrOut
    iapply Hshrout'; iexact Hshr_out
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_fail %Ψ %ls_in ⟨%hlen, %hnodup, %hcov⟩
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShrIn Hshr Hraw Hpsh Hpsi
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
    imod Hfun $$ %allIns %nestedIns %Φ_fail %Ψ %ls_in %⟨hlen, hnodup, hcov⟩
      Hwp Hmut0 Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShrIn Hshr0 Hraw Hpsh Hpsi with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, HremShr, Hshr_out, Hpso, Hextra, HextraShr⟩
    imodintro
    iexists allOuts, ls_out
    isplitl []; · ipureintro; exact hout
    have Hout' :
        absMutBorrowOutputsNested (GF := GF) γt L ctx (regionAbsBorrowMutTys A)
          ((allOuts.take A.allOutSlotData.length).take A.numBorrowsMut) ⊢
        absMutBorrowOutputsNested γt L' ctx (regionAbsBorrowMutTys A)
          ((allOuts.take A.allOutSlotData.length).take A.numBorrowsMut) :=
      absMutBorrowOutputsNested_congr_loanMap fun p hp =>
        hL p.1 (mem_regionAbsBorrowMutTys_containsLoan hp)
    have Hshrout' : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L' S f_out ls_out :=
      shrTokBag_congr_loanMap fun ℓ _ hsome =>
        (hL ℓ (regionAbs_containsLoan_of_containsTopBorrowShrRes (by rw [← hfout]; exact hsome))).symm
    iframe HΨ Hpout Hpend_out HresLoan Hrem HremShr Hpso Hextra HextraShr
    isplitl [Hbm]; · iapply Hout'; iexact Hbm
    · iapply Hshrout'; iexact Hshr_out

theorem OwnAbsEntryNested.congr_loanMap {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hL : ∀ ℓ, A.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L' S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn := by
  dsimp only [OwnAbsEntryNested]
  cases hs : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      ⟨%hback, %hq, %hdisj, %hexIn⟩, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
    isplitl []
    · iapply (TriplesAddrAgree.transfer fun ℓ_s p ℓ hT =>
        ⟨ℓ_s, ℓ, hT, hL ℓ_s (NestedShrTriple.regionAbs_containsLoan hT).1,
          hL ℓ (NestedShrTriple.regionAbs_containsLoan hT).2, rfl⟩) $$ Hag
    iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
    isplitl []; · ipureintro; exact ⟨hback, hq, hdisj, hexIn⟩
    iframe Hraw Hpsh Hpmut Hres
    iapply (InterpAbsNested.congr_loanMap hL hq); iexact Hinter
  · iintro ⟨#Hag, Hrest⟩
    isplitl []
    · iapply (TriplesAddrAgree.transfer fun ℓ_s p ℓ hT =>
        ⟨ℓ_s, ℓ, hT, hL ℓ_s (NestedShrTriple.regionAbs_containsLoan hT).1,
          hL ℓ (NestedShrTriple.regionAbs_containsLoan hT).2, rfl⟩) $$ Hag
    iexact Hrest

theorem InterpAbsNested.congr_shrCtx {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx}
    {ctx : NestedResCtx GF} {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {appliedTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {projShrHeld projMutHeld resHeld : IProp GF} {f_out : FracMap}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hS : ∀ ℓ, A.containsLoan ℓ = Bool.true → S' ℓ = S ℓ)
    (hq : ∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) :
    InterpAbsNested (GF := GF) γt M L S S_sym ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn ⊢
      InterpAbsNested γt M L S' S_sym ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn := by
  dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in ⟨%hnodup, %hcov⟩ Hshr Hraw Hpsh Hpsi Hpend_s Hch_s HexShrIn
    have Hshr' : shrTokBag (GF := GF) γt L S' q_req ls_in ⊢ shrTokBag γt L S q_req ls_in :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome =>
        hS ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (hq ℓ hsome))
    ihave Hshr0 := Hshr' $$ Hshr
    imod Hrel $$ %hp %ls_in %⟨hnodup, hcov⟩ Hshr0 Hraw Hpsh Hpsi Hpend_s Hch_s HexShrIn with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_so, HexShrOut⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    have Hshrout' : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L S' f_out ls_out :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome =>
        (hS ℓ (regionAbs_containsLoan_of_containsTopBorrowShrRes (by rw [← hfout]; exact hsome))).symm
    iframe Hpso Hpend_so Hch_so HexShrOut
    iapply Hshrout'; iexact Hshr_out
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_fail %Ψ %ls_in ⟨%hlen, %hnodup, %hcov⟩
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShrIn Hshr Hraw Hpsh Hpsi
    have Hshr' : shrTokBag (GF := GF) γt L S' q_req ls_in ⊢ shrTokBag γt L S q_req ls_in :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome =>
        hS ℓ (LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (hq ℓ hsome))
    ihave Hshr0 := Hshr' $$ Hshr
    imod Hfun $$ %allIns %nestedIns %Φ_fail %Ψ %ls_in %⟨hlen, hnodup, hcov⟩
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShrIn Hshr0 Hraw Hpsh Hpsi with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, HremShr, Hshr_out, Hpso, Hextra, HextraShr⟩
    imodintro
    iexists allOuts, ls_out
    isplitl []; · ipureintro; exact hout
    have Hshrout' : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L S' f_out ls_out :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome =>
        (hS ℓ (regionAbs_containsLoan_of_containsTopBorrowShrRes (by rw [← hfout]; exact hsome))).symm
    iframe HΨ Hbm Hpout Hpend_out HresLoan Hrem HremShr Hpso Hextra HextraShr
    iapply Hshrout'; iexact Hshr_out

theorem OwnAbsEntryNested.congr_shrCtx {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hS : ∀ ℓ, A.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S' S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn := by
  dsimp only [OwnAbsEntryNested]
  cases hs : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      ⟨%hback, %hq, %hdisj, %hexIn⟩, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
    isplitl []
    · iapply (TriplesAddrAgree.transfer fun ℓ_s p ℓ hT =>
        ⟨ℓ_s, ℓ, hT, rfl, rfl, hS ℓ_s (NestedShrTriple.regionAbs_containsLoan hT).1⟩) $$ Hag
    iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
    isplitl []; · ipureintro; exact ⟨hback, hq, hdisj, hexIn⟩
    iframe Hraw Hpsh Hpmut Hres
    iapply (InterpAbsNested.congr_shrCtx hS hq); iexact Hinter
  · iintro ⟨#Hag, Hrest⟩
    isplitl []
    · iapply (TriplesAddrAgree.transfer fun ℓ_s p ℓ hT =>
        ⟨ℓ_s, ℓ, hT, rfl, rfl, hS ℓ_s (NestedShrTriple.regionAbs_containsLoan hT).1⟩) $$ Hag
    iexact Hrest

theorem InterpAbsNested.congr_symCtx {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {ctx : NestedResCtx GF} {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {appliedTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {projShrHeld projMutHeld resHeld : IProp GF} {f_out : FracMap}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hsym : ∀ σ, A.containsProjsSym σ = Bool.true → S_sym' σ = S_sym σ) :
    InterpAbsNested (GF := GF) γt M L S S_sym ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn ⊢
      InterpAbsNested γt M L S S_sym' ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn := by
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
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend_s Hch_s HexShrIn
    have Hpsi' : absProjShrInputs (GF := GF) γt S_sym' A.projs ⊢ absProjShrInputs γt S_sym A.projs :=
      absProjShrInputs_congr_symCtx fun σ τ R hm => (hmem_sym (.projLoans σ τ R) hm rfl).symm
    ihave Hpsi0 := Hpsi' $$ Hpsi
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi0 Hpend_s Hch_s HexShrIn with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_so, HexShrOut⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    iframe Hshr_out Hpend_so Hch_so HexShrOut
    iapply (absProjShrOutputs_congr_symCtx fun σ τ R hm =>
      hmem_sym (.projBorrows σ τ R) hm rfl) $$ Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_fail %Ψ %ls_in %hpre
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShrIn Hshr Hraw Hpsh Hpsi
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
    imod Hfun $$ %allIns %nestedIns %Φ_fail %Ψ %ls_in %hpre
      Hwp Hmut Hpmut0 Hpend Hch Hch_s Hpm Hres HexIn HexShrIn Hshr Hraw Hpsh Hpsi0 with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, HremShr, Hshr_out, Hpso, Hextra, HextraShr⟩
    imodintro
    iexists allOuts, ls_out
    isplitl []; · ipureintro; exact hout
    iframe HΨ Hbm Hpend_out HresLoan Hrem HremShr Hshr_out Hextra HextraShr
    isplitl [Hpout]
    · iapply (absProjMutOutputs_congr_symCtx fun σ τ R hm _ =>
        hmem_sym (.projBorrows σ τ R) hm rfl) $$ Hpout
    · iapply (absProjShrOutputs_congr_symCtx fun σ τ R hm =>
        hmem_sym (.projBorrows σ τ R) hm rfl) $$ Hpso

theorem OwnAbsEntryNested.congr_symCtx {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hsym : ∀ σ, A.containsProjsSym σ = Bool.true → S_sym' σ = S_sym σ) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym' ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn := by
  dsimp only [OwnAbsEntryNested]
  cases hs : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      %hmeta, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
    isplitl []; · iexact Hag
    iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
    isplitl []; · ipureintro; exact hmeta
    iframe Hraw Hpsh Hpmut Hres
    iapply (InterpAbsNested.congr_symCtx hsym); iexact Hinter
  · iintro H; iexact H

theorem OwnAbsEntryNested.congr_env {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hback : ρ'.getBack A.absId = ρ.getBack A.absId) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ' ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn := by
  dsimp only [OwnAbsEntryNested]
  rw [hback]

theorem OwnAbsEntryNested.congr_env_back {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hback : if A.isStatic then (ρ'.getBack A.absId).isSome = (ρ.getBack A.absId).isSome
             else ρ'.getBack A.absId = ρ.getBack A.absId) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ' ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn := by
  dsimp only [OwnAbsEntryNested]
  cases hs : A.isStatic <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hback ⊢
  · rw [hback]
  · iintro ⟨#Hag, %v_back, %hlook, %hrest⟩
    have hsome : (ρ'.getBack A.absId).isSome = Bool.true := by rw [hback, hlook]; rfl
    obtain ⟨v_back', hlook'⟩ := Option.isSome_iff_exists.mp hsome
    isplitl []; · iexact Hag
    iexists v_back'
    ipureintro; exact ⟨hlook', hrest⟩

theorem OwnAbsListNested.congr_env {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (hback : ∀ A ∈ abs, ρ'.getBack A.absId = ρ.getBack A.absId) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S S_sym ρ' ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
  dsimp only [OwnAbsListNested]
  exact BI.BigSepL.bigSepL_mono fun {_ A} hk =>
    OwnAbsEntryNested.congr_env (hback A (List.mem_of_getElem? hk))

theorem OwnAbsListNested.congr_env_back {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (hback : ∀ A ∈ abs,
      if A.isStatic then (ρ'.getBack A.absId).isSome = (ρ.getBack A.absId).isSome
      else ρ'.getBack A.absId = ρ.getBack A.absId) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S S_sym ρ' ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
  dsimp only [OwnAbsListNested]
  exact BI.BigSepL.bigSepL_mono fun {_ A} hk =>
    OwnAbsEntryNested.congr_env_back (hback A (List.mem_of_getElem? hk))

theorem OwnAbsListNested.congr_loanMap {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (hL : ∀ A ∈ abs, ∀ ℓ, A.containsLoan ℓ = Bool.true → L' ℓ = L ℓ) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L' S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
  dsimp only [OwnAbsListNested]
  exact BI.BigSepL.bigSepL_mono fun {_ A} hk =>
    OwnAbsEntryNested.congr_loanMap (hL A (List.mem_of_getElem? hk))

theorem OwnAbsListNested.congr_shrCtx {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (hS : ∀ A ∈ abs, ∀ ℓ, A.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S' S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
  dsimp only [OwnAbsListNested]
  exact BI.BigSepL.bigSepL_mono fun {_ A} hk =>
    OwnAbsEntryNested.congr_shrCtx (hS A (List.mem_of_getElem? hk))

theorem OwnAbsListNested.congr_symCtx {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (hsym : ∀ A ∈ abs, ∀ σ, A.containsProjsSym σ = Bool.true → S_sym' σ = S_sym σ) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S S_sym' ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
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
    `removeWaitsOn` (`partialApplyChildOut`) and `rewriteWaitsOn`, while updating `extraIn` and `extraShrIn`. -/
theorem OwnAbsEntryNested.transform_waitsOn {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A A_new : RegionAbs}
    {extraOuts extraIn extraIn_new : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn extraShrIn_new : List (AbsId × IProp GF)}
    (appliedExtra : List ((LLBCSharp.SlotKey × DataTy) × DataVal))
    (R_extra R_shr_extra : IProp GF)
    (hmeta_eq : A_new.absId = A.absId ∧ A_new.vals = A.vals ∧ A_new.projs = A.projs)
    (hnoPure : A_new.noPureShr = A.noPureShr := by rfl)
    (hwaits_sub : ∀ aid ∈ A_new.waitsOn, aid ∈ A.waitsOn)
    (happliedExtra : ∀ e ∈ appliedExtra, ∀ aid ∈ A_new.waitsOn, ∀ i,
      e.1.1 ≠ LLBCSharp.SlotKey.childOut aid A_new.absId i)
    (hexIn_sub : ∀ p ∈ extraIn_new, p.1 ∈ A_new.waitsOn)
    (hback_rel : ∀ v_back, ρ.getBack A.absId = some v_back →
      ∃ back_new, ρ'.getBack A.absId = some back_new ∧
        (absChildOutShrInputs ctx A_new.absId A_new.waitsOn ∗ R_shr_extra ∗
            extraShrEval extraShrIn_new ⊢
          absChildOutShrInputs ctx A.absId A.waitsOn ∗ extraShrEval extraShrIn) ∧
        (∀ remIns, remIns.length = (A_new.allInSlotData ctx.edgeChildTys).length →
          ∀ appliedTable,
          (∀ e ∈ appliedTable, ∀ aid ∈ A.waitsOn, ∀ i, e.1.1 ≠ LLBCSharp.SlotKey.childOut aid A.absId i) →
          (absChildOutInputs ctx A_new.absId A_new.waitsOn
              (remIns.drop (A_new.numInSlots + A_new.pendingProjLoansData.length)) ∗
            R_extra ∗
            extraInsEval ctx A_new.absId extraIn_new
              ((appliedTable ++ appliedExtra) ++ (A_new.allInSlotData ctx.edgeChildTys).zip remIns)) ⊢
            ∃ origIns,
              ⌜origIns.length = (A.allInSlotData ctx.edgeChildTys).length ∧
               origIns.take A.numLoansMut = remIns.take A_new.numLoansMut ∧
               (origIns.drop A.numLoansMut).take A.projLoansData.length =
                 (remIns.drop A_new.numLoansMut).take A_new.projLoansData.length ∧
               (origIns.drop A.numInSlots).take A.pendingProjLoansData.length =
                 (remIns.drop A_new.numInSlots).take A_new.pendingProjLoansData.length ∧
               (∀ ℓ τ R k, .pendingProjBorrows ℓ τ R ∈ A.projs →
                 ctx.loanChildSlot? ℓ = some k →
                 lookupSlotDataVal
                   ((appliedTable ++ appliedExtra) ++ (A_new.allInSlotData ctx.edgeChildTys).zip remIns)
                   (k, eraseTyData τ) =
                 lookupSlotDataVal
                   (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip origIns)
                   (k, eraseTyData τ)) ∧
               (∀ Φ_fail Ψ, LeanDev.ITree.Iris.wpMWithFail (E := Eff) (GF := GF) M Φ_fail (back_new remIns) Ψ ⊢
                 LeanDev.ITree.Iris.wpMWithFail (E := Eff) (GF := GF) M Φ_fail (v_back origIns) Ψ)⌝ ∗
              absChildOutInputs ctx A.absId A.waitsOn
                (origIns.drop (A.numInSlots + A.pendingProjLoansData.length)) ∗
              extraInsEval ctx A.absId extraIn
                (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip origIns)))
    (hregions : A_new.regions = A.regions := by rfl)
    (hedgeOut : A_new.edgeOutTys = A.edgeOutTys := by rfl)
    (hexShrIn_nil : A.waitsOn = [] → extraShrIn_new = [] := by
      first | (intro _; rfl) | (intro hnil; exfalso; simp_all)) :
    R_extra -∗
    R_shr_extra -∗
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A
      extraOuts extraIn extraShrOuts extraShrIn -∗
    OwnAbsEntryNested γt M L S S_sym ρ' ctx q_req f_out A_new
      extraOuts extraIn_new extraShrOuts extraShrIn_new := by
  rcases hmeta_eq with ⟨hid, hvals, hprojs⟩
  have hisStatic : A_new.isStatic = A.isStatic := by simp [LLBCSharp.RegionAbs.isStatic, hregions]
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
  have hcb : ∀ ℓ, A_new.containsTopBorrowShrRes ℓ = A.containsTopBorrowShrRes ℓ := by
    intro ℓ; simp [LLBCSharp.RegionAbs.containsTopBorrowShrRes, hvals]
  have hcl : ∀ ℓ, A_new.containsLoanShr ℓ = A.containsLoanShr ℓ := by
    intro ℓ; simp [LLBCSharp.RegionAbs.containsLoanShr, hvals]
  dsimp only [OwnAbsEntryNested]
  rw [hisStatic]
  cases hs : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro HR HR_shr ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      ⟨%hback, %hqreq, %hdisj, _hexIn⟩, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
    obtain ⟨back_new, hback_new, hshr_ch, hfull_ch⟩ := hback_rel v_back hback
    isplitl []
    · simp only [hvals]; iexact Hag
    iexists back_new, rawHeld, (appliedTable ++ appliedExtra), iprop(projShrHeld ∗ R_shr_extra),
      projMutHeld, iprop(resHeld ∗ R_extra)
    isplitl []
    · ipureintro
      refine ⟨by rw [hid]; exact hback_new, fun ℓ h => ?_, fun e he aid haid i => ?_, hexIn_sub⟩
      · rw [hcl]; exact hqreq ℓ h
      · rcases List.mem_append.mp he with he₀ | he₁
        · rw [hid]; exact hdisj e he₀ aid (hwaits_sub aid haid) i
        · exact happliedExtra e he₁ aid haid i
    iframe Hraw
    isplitl [Hpsh HR_shr]; · iframe Hpsh HR_shr
    iframe Hpmut
    isplitl [Hres HR]; · iframe Hres HR
    irevert Hinter
    dsimp only [InterpAbsNested]
    iintro ⟨%hfout, Hboth⟩
    isplitl []; · ipureintro; intro ℓ; rw [hcb, hfout]
    isplit
    · icases BI.and_elim_l $$ Hboth with Hrel
      iintro %hp %ls_in %hnd Hshr Hraw ⟨Hpsh, HR_shr_in⟩ Hpsi Hpend_s Hch_s HexShrIn
      irevert Hpsi Hpend_s; rw [hprojs]; iintro Hpsi Hpend_s
      ihave ⟨Hch0, HexShr0⟩ := hshr_ch $$ [Hch_s HR_shr_in HexShrIn]
      · iframe Hch_s HR_shr_in HexShrIn
      have hp0 : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true ∧ A.noPureShr = Bool.false :=
        ⟨hp.1, hnoPure ▸ hp.2⟩
      ihave Hgoal := Hrel $$ %hp0 %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend_s Hch0 HexShr0
      rw [hid]
      iexact Hgoal
    · icases BI.and_elim_r $$ Hboth with Hfun
      iintro %remIns %nestedIns %Φ_fail %Ψ %ls_in ⟨%hlen_rem, %hnd, %hcov⟩
        Hwp Hmut Hpmut Hpend Hch Hch_s Hpm ⟨Hres, HR_in⟩ HexIn HexShrIn Hshr Hraw ⟨Hpsh, HR_shr_in⟩ Hpsi
      ihave ⟨%origIns, ⟨%hlen_orig, %htk_lm, %htk_pl, %htk_ppl, %hlk_eq, %hwp_le⟩, Hch_orig, HexIn_orig⟩ :=
        hfull_ch remIns hlen_rem appliedTable (by simpa [hid] using hdisj) $$ [Hch HR_in HexIn]
      · iframe Hch HR_in HexIn
      ihave ⟨Hch_s_orig, HexShr0⟩ := hshr_ch $$ [Hch_s HR_shr_in HexShrIn]
      · iframe Hch_s HR_shr_in HexShrIn
      ihave Hwp_orig := hwp_le Φ_fail Ψ $$ Hwp
      irevert Hmut Hpmut Hpend Hpsi
      rw [hrlm, ← htk_lm, hprojs, ← htk_pl, ← htk_ppl]
      iintro Hmut Hpmut Hpend Hpsi
      imod Hfun $$ %origIns %nestedIns %Φ_fail %Ψ %ls_in %⟨hlen_orig, hnd, hcov⟩
        Hwp_orig Hmut Hpmut Hpend Hch_orig Hch_s_orig Hpm Hres HexIn_orig HexShr0 Hshr Hraw Hpsh Hpsi with
        ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, HremShr, Hshr_out, Hpso, Hextra, HextraShr⟩
      imodintro
      iexists allOuts, ls_out
      isplitl []
      · ipureintro; rw [haos, hid]; exact hout
      simp only [haos, hnbm, hrbm, hnout, htk_lm, hid]
      iframe HΨ Hbm Hpout HresLoan Hrem HremShr Hshr_out Hpso Hextra HextraShr
      rw [absPendingProjOutputs_congr_inTable (t₀ := appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip origIns)
        (t₁ := (appliedTable ++ appliedExtra) ++ (A_new.allInSlotData ctx.edgeChildTys).zip remIns) hlk_eq]
      iexact Hpend_out
  · iintro _HR _HR_shr ⟨#Hag, %v_back, %hback, %hq, %hf, %hwf, %heo, _hei, %heso, _hesi⟩
    obtain ⟨back_new, hback_new, _, _⟩ := hback_rel v_back hback
    obtain ⟨hp_nil, hw_nil, heo_nil, hnp_f, hvals_ok⟩ := (RegionAbs.staticWFExt_iff A).mp hwf
    have hw_new : A_new.waitsOn = [] := List.eq_nil_iff_forall_not_mem.mpr fun aid haid => by
      have hm := hwaits_sub aid haid; rw [hw_nil] at hm; cases hm
    have hei_new : extraIn_new = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
      have hm := hexIn_sub p hp; rw [hw_new] at hm; cases hm
    have hwf_new : RegionAbs.staticWFExt A_new = Bool.true := (RegionAbs.staticWFExt_iff A_new).mpr
      ⟨hprojs.trans hp_nil, hw_new, hedgeOut.trans heo_nil, hnoPure.trans hnp_f,
        fun v hv => hvals_ok v (hvals ▸ hv)⟩
    isplitl []
    · simp only [hvals]; iexact Hag
    iexists back_new
    ipureintro
    exact ⟨hid ▸ hback_new, hq, hf, hwf_new, heo, hei_new, heso, hexShrIn_nil hw_nil⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem extraShrEval_remapTarget (f : AbsId → AbsId)
    (extraShr : List (AbsId × IProp GF)) :
    extraShrEval (GF := GF) (extraShr.map fun p => (f p.1, p.2)) =
      extraShrEval extraShr := by
  induction extraShr with
  | nil => rfl
  | cons p ps ih =>
    dsimp only [List.map_cons, extraShrEval, List.foldr_cons]
    change iprop(p.2 ∗ extraShrEval (ps.map fun p => (f p.1, p.2))) = _
    rw [ih]
    rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem extraOutsEval_remapTarget (ctx : NestedResCtx GF) (prodId : AbsId) (f : AbsId → AbsId)
    (extraOuts : List (AbsId × (List DataVal → IProp GF))) (childVals : List DataVal)
    (hslice : ∀ p ∈ extraOuts, edgeSliceOf ctx prodId (f p.1) childVals = edgeSliceOf ctx prodId p.1 childVals) :
    extraOutsEval (GF := GF) ctx prodId (extraOuts.map fun p => (f p.1, p.2)) childVals =
      extraOutsEval ctx prodId extraOuts childVals := by
  induction extraOuts with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, extraOutsEval, List.foldr_cons]
    rw [hslice p List.mem_cons_self]
    change iprop(_ ∗ extraOutsEval ctx prodId (ps.map fun p => (f p.1, p.2)) childVals) = _
    rw [ih fun q hq => hslice q (List.mem_cons_of_mem _ hq)]
    rfl

/-- Remapping `consId` targets in `extraOuts` and `extraShrOuts` preserves `OwnAbsEntryNested`
    whenever consumer edge slices are preserved. -/
theorem OwnAbsEntryNested.remapExtraOutTarget {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)} (f : AbsId → AbsId)
    (hslice : ∀ p ∈ extraOuts, ∀ vs,
      edgeSliceOf ctx A.absId (f p.1) vs = edgeSliceOf ctx A.absId p.1 vs) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A
        extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A
        (extraOuts.map fun p => (f p.1, p.2)) extraIn
        (extraShrOuts.map fun p => (f p.1, p.2)) extraShrIn := by
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  cases hs : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      %hmeta, Hraw, Hpsh, Hpmut, Hres, %hfout, Hboth⟩
    isplitl []; · iexact Hag
    iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
    isplitl []; · ipureintro; exact hmeta
    iframe Hraw Hpsh Hpmut Hres
    isplitl []; · ipureintro; exact hfout
    isplit
    · icases BI.and_elim_l $$ Hboth with Hrel
      iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend_s Hch_s HexShrIn
      imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend_s Hch_s HexShrIn with
        ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_so, HexShrOut⟩
      imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
      iframe Hshr_out Hpso Hpend_so Hch_so
      rw [extraShrEval_remapTarget]; iexact HexShrOut
    · icases BI.and_elim_r $$ Hboth with Hfun
      iintro %allIns %nestedIns %Φ_fail %Ψ %ls_in %hpre
        Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShrIn Hshr Hraw Hpsh Hpsi
      imod Hfun $$ %allIns %nestedIns %Φ_fail %Ψ %ls_in %hpre
        Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShrIn Hshr Hraw Hpsh Hpsi with
        ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, HremShr, Hshr_out, Hpso, Hextra, HextraShr⟩
      imodintro
      iexists allOuts, ls_out
      isplitl []; · ipureintro; exact hout
      iframe HΨ Hbm Hpout Hpend_out HresLoan Hrem HremShr Hshr_out Hpso
      isplitl [Hextra]
      · rw [extraOutsEval_remapTarget ctx A.absId f extraOuts _ fun p hp => hslice p hp _]
        iexact Hextra
      · rw [extraShrEval_remapTarget]; iexact HextraShr
  · iintro ⟨#Hag, %v_back, %hback, %hq, %hf, %hwf, %heo, %hei, %heso, %hesi⟩
    isplitl []; · iexact Hag
    iexists v_back
    ipureintro
    simp [hback, hq, hf, hwf, heo, hei, heso, hesi]

/-- Remapping `consId` targets across `OwnAbsListNested` preserves all entries. -/
theorem OwnAbsListNested.remapExtraOutTarget {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (f : AbsId → AbsId)
    (hslice : ∀ A ∈ abs, ∀ p ∈ extraOutsOf A.absId, ∀ vs,
      edgeSliceOf ctx A.absId (f p.1) vs = edgeSliceOf ctx A.absId p.1 vs) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs
        (fun aid => (extraOutsOf aid).map fun p => (f p.1, p.2)) extraInOf
        (fun aid => (extraShrOutsOf aid).map fun p => (f p.1, p.2)) extraShrInOf := by
  dsimp only [OwnAbsListNested]
  exact BI.BigSepL.bigSepL_mono fun {_ A} hk =>
    OwnAbsEntryNested.remapExtraOutTarget f (hslice A (List.mem_of_getElem? hk))

end NestedAbsModel

end LeanDev.LLBCSharp.IrisWP
